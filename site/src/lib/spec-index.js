// Global index of the specification, computed by scanning spec/ on the file system.
//
// Node only. It is used by the markdown plugin (src/lib/markdown/) to number headings and
// resolve [[ref:...]] cross references, and by the site's server load functions to build
// the table of contents. Both read the same index, so numbers are consistent everywhere.

import fs from 'node:fs';
import path from 'node:path';
import process from 'node:process';
import { parse as parse_yaml } from 'yaml';

/**
 * @typedef {object} HeadingEntry
 * @property {string | null} id      explicit id, null when the author gave none
 * @property {string} title          heading text without the {#id} suffix (markdown inline syntax kept)
 * @property {number} depth          markdown depth (2 for ##)
 * @property {number} level          nesting level below the chapter (1 = clause level)
 * @property {string} number         display number, e.g. "9.1.2" or "A.3"
 *
 * @typedef {object} ClauseEntry
 * @property {string} file           absolute path
 * @property {string} key            vite glob key, e.g. "/spec/09-control-flow/01-if.md"
 * @property {boolean} index         true for the chapter's index.md
 * @property {string} id
 * @property {string} title
 * @property {string} number         "9.1" (the chapter number for index.md)
 * @property {boolean} placeholder
 * @property {HeadingEntry[]} headings
 * @property {{ informative: boolean, line: number }[]} grammar_blocks
 *
 * @typedef {object} ChapterEntry
 * @property {string} dir            folder name, e.g. "09-control-flow"
 * @property {string} slug           route segment, e.g. "control-flow"
 * @property {string} number         "9" or "A"
 * @property {boolean} annex
 * @property {string} id
 * @property {string} title
 * @property {boolean} placeholder
 * @property {ClauseEntry[]} clauses index.md first (when present), then clause files
 *
 * @typedef {object} IdEntry
 * @property {'chapter' | 'clause' | 'heading' | 'req'} kind
 * @property {string} chapter        chapter slug
 * @property {string} number         number of the section (for req: of the enclosing section)
 * @property {string} title          title (for req: the requirement id)
 * @property {string} anchor         element id on the chapter page
 * @property {string} file
 *
 * @typedef {object} SpecIndex
 * @property {ChapterEntry[]} chapters
 * @property {Record<string, IdEntry>} ids
 * @property {Record<string, { chapter: string, anchor: string, file: string }>} nonterminals
 * @property {Record<string, string>} operations   abstract operation name -> heading id
 * @property {Map<string, ClauseEntry>} files     absolute path -> clause
 * @property {string[]} warnings
 */

/** repository root, which holds spec/; the site is built from site/, the tools run from the root */
export const ROOT = path.resolve(process.env.SPEC_ROOT ?? (fs.existsSync('spec') ? '.' : '..'));
export const SPEC_DIR = path.join(ROOT, 'spec');

const CHAPTER_DIR = /^(\d+)-(.+)$/;
const FENCE_OPEN = /^ {0,3}(`{3,}|~{3,})\s*([^`\s]*)(.*)$/;
const HEADING = /^ {0,3}(#{1,6})[ \t]+(.*?)(?:[ \t]+#+)?[ \t]*$/;
const HEADING_ID = /[ \t]*\{#([^}\s]+)\}[ \t]*$/;
const REQ = /\[\[req:([^\]\s]+)\]\]/g;
const PRODUCTION = /^([A-Za-z_][A-Za-z0-9_]*)[ \t]*::=/;
const OPERATION = /^([A-Z][A-Za-z0-9]*)\s*\(/;
const EXTERNAL = /External nonterminal\s+`?@([A-Za-z][A-Za-z0-9]*)`?/;

/**
 * Splits a source into frontmatter data and body.
 * @param {string} source
 * @returns {{ data: Record<string, any>, body: string, body_line: number }}
 */
export function split_frontmatter(source) {
	const text = source.replace(/\r\n?/g, '\n');
	const match = /^---\n([\s\S]*?)\n---[ \t]*(?:\n|$)/.exec(text);
	if (!match) return { data: {}, body: text, body_line: 1 };
	let data = {};
	try {
		data = parse_yaml(match[1]) ?? {};
	} catch {
		data = {};
	}
	return { data, body: text.slice(match[0].length), body_line: match[0].split('\n').length };
}

/**
 * Strips inline code spans from a line (approximation of CommonMark code spans on one line).
 * @param {string} line
 */
function strip_code_spans(line) {
	return line.replace(/(`+)(?:(?!\1)[\s\S])*?\1/g, (m) => ' '.repeat(m.length));
}

/**
 * Scans the body of one clause file.
 * @param {string} body
 * @param {number} first_line
 */
function scan_body(body, first_line) {
	const lines = body.split('\n');
	/** @type {{ id: string | null, title: string, depth: number, line: number }[]} */
	const headings = [];
	/** @type {{ id: string, heading: number, line: number }[]} */
	const reqs = [];
	/** @type {{ informative: boolean, line: number, productions: string[] }[]} */
	const grammar = [];

	/** @type {{ char: string, len: number, lang: string, block: any } | null} */
	let fence = null;
	let in_comment = false;
	let last_nonblank = '';

	for (let i = 0; i < lines.length; i++) {
		const line = lines[i];
		const line_no = first_line + i;

		if (fence) {
			const close = /^ {0,3}(`{3,}|~{3,})[ \t]*$/.exec(line);
			if (close && close[1][0] === fence.char && close[1].length >= fence.len) {
				fence = null;
			} else if (fence.block) {
				const m = PRODUCTION.exec(line);
				if (m) fence.block.productions.push(m[1]);
			}
			continue;
		}

		if (in_comment) {
			if (line.includes('-->')) in_comment = false;
			continue;
		}

		const open = FENCE_OPEN.exec(line);
		if (open) {
			const lang = open[2].toLowerCase();
			let block = null;
			if (lang === 'grammar') {
				block = {
					informative: /<!--\s*grammar:\s*informative\s*-->/.test(last_nonblank),
					line: line_no,
					productions: []
				};
				grammar.push(block);
			}
			fence = { char: open[1][0], len: open[1].length, lang, block };
			last_nonblank = line;
			continue;
		}

		if (/^\s*<!--/.test(line) && !line.includes('-->')) {
			in_comment = true;
			continue;
		}

		const h = HEADING.exec(line);
		if (h) {
			let text = h[2];
			let id = null;
			const idm = HEADING_ID.exec(text);
			if (idm) {
				id = idm[1];
				text = text.slice(0, idm.index);
			}
			headings.push({ id, title: text.trim(), depth: h[1].length, line: line_no });
		} else {
			for (const m of strip_code_spans(line).matchAll(REQ)) {
				reqs.push({ id: m[1], heading: headings.length - 1, line: line_no });
			}
		}

		if (line.trim() !== '') last_nonblank = line;
	}

	return { headings, reqs, grammar };
}

/**
 * Turns a 2-digit annex prefix (90..99) into a letter.
 * @param {number} prefix
 */
function annex_letter(prefix) {
	return String.fromCharCode(65 + (prefix - 90));
}

/** @param {string} dir */
function list_md(dir) {
	return fs
		.readdirSync(dir, { withFileTypes: true })
		.filter((d) => d.isFile() && d.name.endsWith('.md'))
		.map((d) => d.name);
}

/** @param {string} name */
function file_order(name) {
	if (name === 'index.md') return -1;
	const m = /^(\d+)/.exec(name);
	return m ? Number(m[1]) : Number.MAX_SAFE_INTEGER;
}

/** @returns {string} a cheap signature of the spec directory (names + mtimes) */
function signature() {
	if (!fs.existsSync(SPEC_DIR)) return '';
	let sig = '';
	for (const d of fs.readdirSync(SPEC_DIR, { withFileTypes: true })) {
		if (!d.isDirectory()) continue;
		const dir = path.join(SPEC_DIR, d.name);
		sig += d.name + '/';
		for (const f of list_md(dir)) {
			const st = fs.statSync(path.join(dir, f));
			sig += f + ':' + st.mtimeMs + ':' + st.size + ';';
		}
	}
	return sig;
}

/** @type {{ sig: string, index: SpecIndex } | null} */
let cache = null;

/**
 * Returns the spec index, rebuilding it when any file under spec/ changed.
 * @returns {SpecIndex}
 */
export function get_spec_index() {
	const sig = signature();
	if (cache && cache.sig === sig) return cache.index;
	const index = build_index();
	cache = { sig, index };
	return index;
}

/** @returns {SpecIndex} */
function build_index() {
	/** @type {SpecIndex} */
	const index = {
		chapters: [],
		ids: {},
		nonterminals: {},
		operations: {},
		files: new Map(),
		warnings: []
	};

	if (!fs.existsSync(SPEC_DIR)) return index;

	const dirs = fs
		.readdirSync(SPEC_DIR, { withFileTypes: true })
		.filter((d) => d.isDirectory() && CHAPTER_DIR.test(d.name))
		.map((d) => d.name)
		.sort((a, b) => Number(CHAPTER_DIR.exec(a)?.[1]) - Number(CHAPTER_DIR.exec(b)?.[1]) || a.localeCompare(b));

	/** @type {Set<string>} */
	const slugs = new Set();

	/**
	 * @param {string} id
	 * @param {IdEntry} entry
	 */
	const define = (id, entry) => {
		const existing = index.ids[id];
		if (existing) {
			index.warnings.push(
				`duplicate id "${id}" in ${path.relative(ROOT, entry.file)} (first defined in ${path.relative(ROOT, existing.file)})`
			);
			return;
		}
		index.ids[id] = entry;
	};

	for (const dir of dirs) {
		const m = /** @type {RegExpExecArray} */ (CHAPTER_DIR.exec(dir));
		const prefix = Number(m[1]);
		const annex = m[1].length === 2 && prefix >= 90;
		// the folder prefix is the chapter number, so numbers stay stable while chapters are added
		const number = annex ? annex_letter(prefix) : String(prefix);
		let slug = m[2];
		if (slugs.has(slug)) slug = dir;
		slugs.add(slug);

		const abs_dir = path.join(SPEC_DIR, dir);
		const files = list_md(abs_dir).sort((a, b) => file_order(a) - file_order(b) || a.localeCompare(b));

		/** @type {ChapterEntry} */
		const chapter = {
			dir,
			slug,
			number,
			annex,
			id: `sec-${slug}`,
			title: slug.replace(/-/g, ' ').replace(/^./, (c) => c.toUpperCase()),
			placeholder: false,
			clauses: []
		};

		if (!files.includes('index.md')) {
			index.warnings.push(`chapter ${dir} has no index.md`);
		}

		/** counters for levels 1.. below the chapter */
		/** @type {number[]} */
		const counters = [];
		/** @param {number} level */
		const next_number = (level) => {
			while (counters.length < level - 1) counters.push(0);
			counters.length = level;
			counters[level - 1] = (counters[level - 1] ?? 0) + 1;
			return [number, ...counters].join('.');
		};

		for (const name of files) {
			const file = path.join(abs_dir, name);
			const source = fs.readFileSync(file, 'utf8');
			const { data, body, body_line } = split_frontmatter(source);
			const is_index = name === 'index.md';
			const rel = path.relative(ROOT, file);

			if (typeof data.id !== 'string') index.warnings.push(`${rel}: frontmatter has no id`);
			if (typeof data.title !== 'string') index.warnings.push(`${rel}: frontmatter has no title`);

			const id = typeof data.id === 'string' ? data.id : is_index ? chapter.id : `sec-${dir}-${name.replace(/\.md$/, '')}`;
			const title = typeof data.title === 'string' ? data.title : name.replace(/\.md$/, '');

			const clause_number = is_index ? number : next_number(1);

			/** @type {ClauseEntry} */
			const clause = {
				file,
				key: `/spec/${dir}/${name}`,
				index: is_index,
				id,
				title,
				number: clause_number,
				placeholder: data.placeholder === true,
				headings: [],
				grammar_blocks: []
			};

			if (is_index) {
				chapter.id = id;
				chapter.title = title;
				chapter.placeholder = clause.placeholder;
				define(id, { kind: 'chapter', chapter: slug, number, title, anchor: id, file });
			} else {
				define(id, { kind: 'clause', chapter: slug, number: clause_number, title, anchor: id, file });
			}

			const scan = scan_body(body, body_line);

			for (const h of scan.headings) {
				if (h.depth === 1) {
					index.warnings.push(`${rel}:${h.line}: level-1 headings are not allowed in clause files (use frontmatter title)`);
				}
				const level = Math.max(1, is_index ? h.depth - 1 : h.depth);
				const heading_number = next_number(level);
				clause.headings.push({ id: h.id, title: h.title, depth: h.depth, level, number: heading_number });
				if (h.id) {
					define(h.id, { kind: 'heading', chapter: slug, number: heading_number, title: h.title, anchor: h.id, file });
					const op = OPERATION.exec(h.title.replace(/`/g, ''));
					if (op && !index.operations[op[1]]) index.operations[op[1]] = h.id;
					const ext = EXTERNAL.exec(h.title);
					if (ext) index.nonterminals['@' + ext[1]] = { chapter: slug, anchor: h.id, file };
				} else {
					index.warnings.push(`${rel}:${h.line}: heading "${h.title}" has no {#id}`);
				}
			}

			for (const r of scan.reqs) {
				const h = r.heading >= 0 ? clause.headings[r.heading] : null;
				define(r.id, {
					kind: 'req',
					chapter: slug,
					number: h ? h.number : clause_number,
					title: r.id,
					anchor: `req-${r.id}`,
					file
				});
			}

			for (const g of scan.grammar) {
				clause.grammar_blocks.push({ informative: g.informative, line: g.line });
				if (g.informative) continue;
				for (const name of g.productions) {
					const existing = index.nonterminals[name];
					if (existing) {
						index.warnings.push(`nonterminal ${name} defined twice (${rel} and ${path.relative(ROOT, existing.file)})`);
						continue;
					}
					index.nonterminals[name] = { chapter: slug, anchor: `prod-${name}`, file };
				}
			}

			chapter.clauses.push(clause);
			index.files.set(file, clause);
		}

		index.chapters.push(chapter);
	}

	return index;
}

/**
 * Href of an anchor on a chapter page.
 * @param {string} base        the site base path ('' or '/svelte.spec')
 * @param {string} chapter     chapter slug
 * @param {string} [anchor]
 * @param {string} [from]      chapter slug of the page the link is on; same-page links become '#anchor'
 */
export function href_for(base, chapter, anchor, from) {
	if (anchor && from === chapter) return `#${anchor}`;
	return `${base}/${chapter}${anchor ? `#${anchor}` : ''}`;
}

/**
 * A JSON-serializable table of contents for the site.
 * @param {SpecIndex} index
 */
export function toc(index) {
	return index.chapters.map((c) => ({
		slug: c.slug,
		number: c.number,
		annex: c.annex,
		id: c.id,
		title: c.title,
		placeholder: c.placeholder,
		clauses: c.clauses.map((cl) => ({
			key: cl.key,
			index: cl.index,
			id: cl.id,
			title: cl.title,
			number: cl.number,
			placeholder: cl.placeholder,
			headings: cl.headings
				.filter((h) => h.id)
				.map((h) => ({ id: /** @type {string} */ (h.id), title: h.title, number: h.number, level: h.level }))
		}))
	}));
}
