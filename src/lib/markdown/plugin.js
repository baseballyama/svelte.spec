// mdsvex 1.x plugin bundle implementing the spec markup extensions (CONTRIBUTING.md section 4):
//
// - `## Title {#sec-foo}`  heading ids (the `{#...}` is parsed by mdsvex as a mustache node,
//                          which this plugin removes before rendering), section numbers, and
//                          heading levels shifted one down inside clause files
// - `[[req:some.id]]`      requirement badges
// - `[[ref:id]]`           cross references to clauses, headings and requirements
// - ```grammar            ECMA-262 style productions with linked nonterminals
// - ```algorithm          numbered steps
// - `> NOTE` / `> EXAMPLE` informative notes
//
// It runs as a sequential parse plugin, so it sees the complete tree of each document.

import fs from 'node:fs';
import path from 'node:path';
import process from 'node:process';
import { get_spec_index, SPEC_DIR } from '../spec-index.js';
import { become, mount } from './tree.js';
import { ref_link, render_algorithm, render_grammar, req_marker } from './render.js';

/** the base path baked into cross-page links (same env var as svelte.config.js) */
export const BASE = process.env.BASE_PATH ?? '';

/** messages already printed (the SSR and client builds both compile every document) */
const printed = new Set();

const NOTE = /^(NOTE|EXAMPLE)\b(?:[ \t]+(\d+))?[ \t]*:?[ \t]*/;

/**
 * @param {any} ctx
 * @returns {import('./render.js').RenderContext & { clause: import('../spec-index.js').ClauseEntry | undefined, file: string }}
 */
function render_context(ctx) {
	const s = ctx.scratch;
	if (!s.rctx) {
		const index = get_spec_index();
		const file = path.resolve(ctx.filename ?? '');
		const clause = index.files.get(file);
		let chapter = '';
		if (clause) {
			chapter = index.chapters.find((c) => c.clauses.includes(clause))?.slug ?? '';
		} else if (file.startsWith(SPEC_DIR + path.sep)) {
			chapter = index.chapters.find((c) => file.startsWith(path.join(SPEC_DIR, c.dir) + path.sep))?.slug ?? '';
		}
		s.rctx = {
			index,
			base: BASE,
			chapter,
			clause,
			file,
			// printed directly: ctx.warn would repeat the message without the file name
			/** @type {(code: string, message: string) => void} */
			warn: (code, message) => {
				const where = path.relative(process.cwd(), file);
				const line = `[spec] ${where}: ${message} (${code})`;
				if (!printed.has(line)) console.warn(line);
				printed.add(line);
			}
		};
	}
	return s.rctx;
}

/**
 * The source text of the document (positions index it with line ends normalized).
 * @param {any} ctx
 * @returns {string}
 */
function source_of(ctx) {
	if (ctx.scratch.source === undefined) {
		try {
			ctx.scratch.source = fs.readFileSync(ctx.filename, 'utf8').replace(/\r\n?/g, '\n');
		} catch {
			ctx.scratch.source = '';
		}
	}
	return ctx.scratch.source;
}

/** @type {import('mdsvex/compile').ParsePlugin} */
const parse_plugin = /** @type {any} */ ({
	name: 'spec',
	sequential: true,

	heading: {
		/** @param {any} node @param {any} ctx */
		parse(node, ctx) {
			const rctx = render_context(ctx);

			// find a trailing {#id} mustache
			/** @type {string | null} */
			let id = null;
			for (let c = node.last_child; c; c = c.prev) {
				if (c.type === 'mustache') {
					const pos = c.position;
					const text = pos ? source_of(ctx).slice(pos.start.offset, pos.end.offset) : '';
					const m = /^\{#([^}\s]+)\}$/.exec(text);
					if (m) {
						id = m[1];
						c.remove();
					}
					break;
				}
				if (c.type !== 'text' || c.text_content.trim() !== '') break;
			}

			const ordinal = (ctx.scratch.headings = (ctx.scratch.headings ?? 0) + 1) - 1;
			const clause = rctx.clause;
			const entry = clause
				? (id ? clause.headings.find((x) => x.id === id) : undefined) ?? clause.headings[ordinal]
				: undefined;

			if (!id) rctx.warn('missing_heading_id', `heading "${node.text_content.trim()}" has no {#id}`);

			const depth = node.depth;
			const shifted = clause && !clause.index ? Math.min(6, depth + 1) : depth;
			node.type = 'html';
			node.attrs.tag = `h${shifted}`;
			node.attrs.attributes = id ? { id, class: 'sec-heading' } : { class: 'sec-heading' };

			if (entry) {
				const num = node.prepend('html', {
					tag: id ? 'a' : 'span',
					attributes: id ? { class: 'secnum', href: `#${id}` } : { class: 'secnum' }
				});
				num.append('text', entry.number);
			}
		}
	},

	block_quote: {
		/** @param {any} node */
		parse(node) {
			const m = NOTE.exec(node.text_content.trimStart());
			if (m) node.attrs.class = m[1] === 'NOTE' ? 'note' : 'example';
		}
	},

	code_fence: {
		/** @param {any} node @param {any} ctx */
		parse(node, ctx) {
			const lang = String(node.info ?? '').trim().split(/\s+/)[0];
			if (lang !== 'grammar' && lang !== 'algorithm') return;
			const rctx = render_context(ctx);
			const code = node.text_content;

			if (lang === 'grammar') {
				const ordinal = (ctx.scratch.grammar = (ctx.scratch.grammar ?? 0) + 1) - 1;
				const block = rctx.clause?.grammar_blocks[ordinal];
				let informative = block?.informative ?? false;
				const prev = node.prev;
				if (prev && /comment/.test(prev.type) && /grammar:\s*informative/.test(prev.text_content)) informative = true;
				become(node, /** @type {any} */ (render_grammar(code, { ...rctx, informative })));
			} else {
				become(node, /** @type {any} */ (render_algorithm(code, rctx)));
			}
		}
	},

	/**
	 * @param {any} run
	 * @param {any} ctx
	 */
	text(run, ctx) {
		const text = run.text;

		// NOTE / EXAMPLE label at the start of the first paragraph of a block quote
		const para = run.parent;
		if (
			para?.type === 'paragraph' &&
			para.parent?.type === 'block_quote' &&
			para.prev === null &&
			para.text_content.startsWith(text)
		) {
			const m = NOTE.exec(text);
			if (m) {
				const label = m[1] === 'NOTE' ? 'Note' : 'Example';
				const span = run.replace(0, m[0].length, 'html', { tag: 'span', attributes: { class: 'note-label' } });
				span.append('text', m[2] ? `${label} ${m[2]}` : label);
			}
		}

		if (!text.includes('[[')) return;
		const rctx = render_context(ctx);
		for (const m of text.matchAll(/\[\[(req|ref):([^\]\s]+)\]\]/g)) {
			const tree = /** @type {any} */ (m[1] === 'req' ? req_marker(m[2]) : ref_link(m[2], rctx));
			const view = run.replace(m.index, m.index + m[0].length, 'html', { tag: tree.tag, attributes: tree.attrs });
			mount(view, tree.children);
		}
	}
});

/**
 * The mdsvex plugin bundle. `fences` claims the custom languages so the highlighter never
 * sees them (this plugin turns them into elements).
 * @returns {import('mdsvex/compile').Bundle}
 */
export function spec_markdown() {
	return { name: 'spec', parse: parse_plugin, fences: ['grammar', 'algorithm'] };
}

