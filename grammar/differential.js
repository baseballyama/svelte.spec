// Differential test: run the spec grammar (from `Component`) and the reference
// parser on a corpus of .svelte files and compare
//   1. acceptance, and
//   2. for accepted files, the kinds and [start, end) spans of the top-level nodes.

import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { compiler } from './reference.js';
import { preprocess } from './externals.js';
import { referenceKinds, grammarKinds, kindMatches } from './node-map.js';

const here = import.meta.dirname;
export const repoRoot = path.resolve(here, '..');
export const defaultReferenceRepo = process.env.SVELTE_REPO ?? path.resolve(repoRoot, '..', 'svelte');

/**
 * @typedef {import('./peg.js').Node} Node
 * @typedef {ReturnType<typeof import('./peg.js').compileGrammar>} Grammar
 * @typedef {{ kind: string, start: number, end: number }} Span
 * @typedef {{ name: string, start: number, end: number }} GrammarSpan
 * @typedef {{
 *   file: string,
 *   status: 'match' | 'mismatch' | 'allowed',
 *   category: string,
 *   detail?: string,
 *   snippet?: string,
 *   ms?: number
 * }} FileResult
 */

/**
 * The corpus: every .svelte file below a `samples` directory of the reference
 * test suite, plus every .svelte file of this repository's conformance suite.
 * @param {{ referenceRepo?: string, filter?: string }} [opts]
 * @returns {string[]}
 */
export function listCorpus(opts = {}) {
	const referenceTests = path.join(opts.referenceRepo ?? defaultReferenceRepo, 'packages/svelte/tests');
	/** @type {string[]} */
	const files = [];
	/** @param {string} dir @param {boolean} inSamples */
	const walk = (dir, inSamples) => {
		let entries;
		try {
			entries = fs.readdirSync(dir, { withFileTypes: true });
		} catch {
			return;
		}
		entries.sort((a, b) => (a.name < b.name ? -1 : a.name > b.name ? 1 : 0));
		for (const e of entries) {
			if (e.name === 'node_modules' || e.name === '_output' || e.name.startsWith('.')) continue;
			const full = path.join(dir, e.name);
			if (e.isDirectory()) walk(full, inSamples || e.name === 'samples');
			else if (inSamples && e.name.endsWith('.svelte')) files.push(full);
		}
	};
	// Prefer the files tracked by git (excludes generated test output such as _actual.svelte).
	const tracked = gitFiles(referenceTests);
	if (tracked) {
		for (const f of tracked) if (/(^|\/)samples\//.test(f) && f.endsWith('.svelte')) files.push(path.join(referenceTests, f));
	} else {
		walk(referenceTests, false);
	}
	walk(path.join(repoRoot, 'tests/suite'), true);
	return opts.filter ? files.filter((f) => f.includes(/** @type {string} */ (opts.filter))) : files;
}

/**
 * @param {string} dir
 * @returns {string[] | null} paths relative to dir, sorted, or null if not a git checkout
 */
function gitFiles(dir) {
	try {
		const out = execFileSync('git', ['ls-files', '-z', '--', '.'], { cwd: dir, encoding: 'utf8', maxBuffer: 1 << 28 });
		return out.split('\0').filter(Boolean).sort();
	} catch {
		return null;
	}
}

/**
 * Reference acceptance and top-level nodes.
 * @param {string} source
 */
export function referenceParse(source) {
	try {
		const ast = /** @type {any} */ (compiler.parse(source, { modern: true }));
		/** @type {Span[]} */
		const nodes = [];
		for (const node of ast.fragment.nodes) nodes.push(refSpan(node));
		for (const key of ['instance', 'module', 'css']) if (ast[key]) nodes.push(refSpan(ast[key]));
		if (ast.options) nodes.push({ kind: 'SvelteOptions', start: ast.options.start, end: ast.options.end });
		nodes.sort((a, b) => a.start - b.start);
		return { ok: true, nodes };
	} catch (/** @type {any} */ e) {
		return {
			ok: false,
			code: typeof e?.code === 'string' ? e.code : 'internal_error',
			message: String(e?.message ?? e).split('\n')[0],
			position: Array.isArray(e?.position) ? e.position[0] : undefined
		};
	}
}

/** @param {any} node @returns {Span} */
function refSpan(node) {
	return { kind: referenceKinds[node.type] ?? `?${node.type}`, start: node.start, end: node.end };
}

/**
 * The outermost nodes below the root whose nonterminal is listed in node-map.js.
 * @param {Node} root
 * @param {Int32Array} cpToU16
 * @returns {GrammarSpan[]}
 */
export function grammarTopLevel(root, cpToU16) {
	/** @type {GrammarSpan[]} */
	const out = [];
	/** @param {Node} node */
	const visit = (node) => {
		for (const child of node.children) {
			if (child.name in grammarKinds) {
				out.push({ name: child.name, start: cpToU16[child.start], end: cpToU16[child.end] });
			} else {
				visit(child);
			}
		}
	};
	visit(root);
	return out;
}

/**
 * One-line excerpt around a UTF-16 offset with a caret.
 * @param {string} text
 * @param {number} pos
 */
export function snippetAt(text, pos) {
	const lineStart = text.lastIndexOf('\n', pos - 1) + 1;
	let lineEnd = text.indexOf('\n', pos);
	if (lineEnd === -1) lineEnd = text.length;
	let from = lineStart;
	let to = lineEnd;
	if (pos - from > 60) from = pos - 60;
	if (to - pos > 60) to = pos + 60;
	const line = text.slice(from, to).replace(/\t/g, ' ').replace(/\r/g, ' ');
	const lineNo = text.slice(0, pos).split('\n').length;
	const col = pos - lineStart + 1;
	return `${lineNo}:${col}: ${line}\n${' '.repeat(String(lineNo).length + String(col).length + 4 + (pos - from))}^`;
}

/**
 * A normalized description of the construct starting at `pos`, for grouping.
 * @param {string} text
 * @param {number} pos
 */
export function lexeme(text, pos) {
	const rest = text.slice(pos, pos + 40);
	let m;
	if ((m = /^<\/?svelte:[A-Za-z-]+/.exec(rest))) return JSON.stringify(m[0]);
	if ((m = /^<!--/.exec(rest))) return '"<!--"';
	if ((m = /^(<\/?)[A-Z][\w.$]*/.exec(rest))) return JSON.stringify(m[1] + 'Component');
	if ((m = /^(<\/?)(script|style|textarea|title|slot|template)\b/i.exec(rest))) return JSON.stringify(m[0]);
	if ((m = /^(<\/?)[A-Za-z!][^\s/>]*/.exec(rest))) return JSON.stringify(m[1] + 'element');
	if ((m = /^\{\s*[#:@/][a-z]*/.exec(rest))) return JSON.stringify(m[0].replace(/\s+/g, ''));
	if (rest.startsWith('{')) return '"{expression"';
	if (rest === '') return 'end of input';
	return 'text';
}

/**
 * Compare one file.
 * @param {Grammar} grammar
 * @param {string} source
 * @param {Set<string>} earlyCodes
 * @returns {Omit<FileResult, 'file'>}
 */
export function compareSource(grammar, source, earlyCodes) {
	const ref = referenceParse(source);
	const pre = preprocess(source);

	let peg;
	const t0 = performance.now();
	try {
		peg = grammar.parse(pre.text, 'Component', { ts: pre.ts, lfOnly: pre.lfOnly });
	} catch (/** @type {any} */ e) {
		return { status: 'mismatch', category: 'grammar-exception', detail: String(e?.message ?? e) };
	}
	const ms = performance.now() - t0;

	if (ref.ok && !peg.ok) {
		const pos = peg.failure.pos < 0 ? 0 : peg.cpToU16[Math.min(peg.failure.pos, peg.length)];
		// innermost rule that is not a white space helper, and the construct it started at
		let k = peg.failure.rules.length - 1;
		while (k > 0 && peg.failure.rules[k].startsWith('_')) k--;
		const rule = peg.failure.rules[k] ?? '(start)';
		const ruleStart = peg.cpToU16[Math.min(peg.failure.starts[k] ?? 0, peg.length)];
		return {
			status: 'mismatch',
			category: `false-reject @ ${rule} near ${lexeme(pre.text, ruleStart)}`,
			detail: `grammar rejects (expected ${peg.failure.expected.slice(0, 6).join(' | ')}; rules ${peg.failure.rules.join(' > ')})`,
			snippet: snippetAt(pre.text, pos),
			ms
		};
	}

	if (!ref.ok && peg.ok) {
		const snippet = ref.position !== undefined ? snippetAt(pre.text, Math.min(ref.position, pre.text.length)) : undefined;
		if (earlyCodes.has(/** @type {string} */ (ref.code))) {
			return { status: 'allowed', category: `early-error ${ref.code}`, detail: ref.message, snippet, ms };
		}
		return {
			status: 'mismatch',
			category: `false-accept ${ref.code}`,
			detail: `reference rejects with ${ref.code}: ${ref.message}`,
			snippet,
			ms
		};
	}

	if (!ref.ok) return { status: 'match', category: 'both-reject', ms };

	// both accept: compare top-level nodes
	const refNodes = /** @type {Span[]} */ (ref.nodes);
	const pegNodes = peg.tree ? grammarTopLevel(peg.tree, peg.cpToU16) : [];
	const n = Math.max(refNodes.length, pegNodes.length);
	for (let i = 0; i < n; i++) {
		const r = refNodes[i];
		const g = pegNodes[i];
		if (!r || !g || !kindMatches(g.name, r.kind) || r.start !== g.start || r.end !== g.end) {
			const at = r?.start ?? g?.start ?? 0;
			const what = !r
				? `extra grammar node ${g.name}`
				: !g
					? `missing node for reference ${r.kind}`
					: !kindMatches(g.name, r.kind)
						? `${r.kind} vs ${g.name}`
						: `${r.kind} span`;
			return {
				status: 'mismatch',
				category: `top-level ${!r ? 'extra' : !g ? 'missing' : kindMatches(g.name, r.kind) ? 'span' : 'kind'}: ${what}`,
				detail:
					`node #${i}: reference ${r ? `${r.kind} [${r.start},${r.end})` : '(none)'}, ` +
					`grammar ${g ? `${g.name} [${g.start},${g.end})` : '(none)'}`,
				snippet: snippetAt(pre.text, Math.min(at, pre.text.length)),
				ms
			};
		}
	}
	return { status: 'match', category: 'both-accept', ms };
}

/**
 * @param {Grammar} grammar
 * @param {{
 *   files?: string[],
 *   referenceRepo?: string,
 *   filter?: string,
 *   earlyCodes?: Set<string>,
 *   reportPath?: string,
 *   specDir?: string,
 *   log?: (s: string) => void,
 *   maxExamples?: number,
 *   maxCategories?: number
 * }} [opts]
 */
export function runDifferential(grammar, opts = {}) {
	const log = opts.log ?? ((s) => console.log(s));
	const files = opts.files ?? listCorpus({ referenceRepo: opts.referenceRepo, filter: opts.filter });
	const earlyCodes = opts.earlyCodes ?? loadEarlyErrorCodes();
	const t0 = performance.now();

	/** @type {FileResult[]} */
	const results = [];
	for (const file of files) {
		const source = fs.readFileSync(file, 'utf8');
		const r = compareSource(grammar, source, earlyCodes);
		results.push({ file: path.relative(repoRoot, file), ...r });
	}
	const elapsed = (performance.now() - t0) / 1000;

	/** @type {Map<string, FileResult[]>} */
	const byCategory = new Map();
	for (const r of results) {
		if (!byCategory.has(r.category)) byCategory.set(r.category, []);
		/** @type {FileResult[]} */ (byCategory.get(r.category)).push(r);
	}
	const count = (/** @type {string} */ s) => results.filter((r) => r.status === s).length;
	const summary = {
		files: results.length,
		match: count('match'),
		allowed: count('allowed'),
		mismatch: count('mismatch'),
		bothAccept: byCategory.get('both-accept')?.length ?? 0,
		bothReject: byCategory.get('both-reject')?.length ?? 0,
		seconds: Math.round(elapsed * 10) / 10
	};
	const categories = [...byCategory.entries()]
		.map(([category, rs]) => ({
			category,
			status: rs[0].status,
			count: rs.length,
			examples: rs.slice(0, 20).map(({ file, detail, snippet }) => ({ file, detail, snippet }))
		}))
		.sort((a, b) => (a.status === b.status ? b.count - a.count : a.status === 'mismatch' ? -1 : 1));

	const slowest = [...results]
		.sort((a, b) => (b.ms ?? 0) - (a.ms ?? 0))
		.slice(0, 5)
		.map((r) => ({ file: r.file, ms: Math.round(r.ms ?? 0) }));

	const report = {
		generated: new Date().toISOString(),
		specDir: opts.specDir ? path.relative(repoRoot, opts.specDir) : undefined,
		summary,
		categories,
		slowest,
		mismatches: results
			.filter((r) => r.status === 'mismatch')
			.map(({ file, category, detail }) => ({ file, category, detail }))
	};

	const reportPath = opts.reportPath ?? path.join(here, '.report.json');
	fs.writeFileSync(reportPath, JSON.stringify(report, null, '\t') + '\n');

	// ---- console summary ----
	const maxExamples = opts.maxExamples ?? 2;
	const maxCategories = opts.maxCategories ?? 25;
	log(
		`differential: ${summary.files} files in ${summary.seconds}s: ` +
			`${summary.match} match (${summary.bothAccept} both accept, ${summary.bothReject} both reject), ` +
			`${summary.allowed} early errors accepted by the grammar, ${summary.mismatch} mismatches`
	);
	const mismatchCats = categories.filter((c) => c.status === 'mismatch');
	if (mismatchCats.length) {
		log(`\nmismatches by category (${mismatchCats.length} categories):`);
		for (const c of mismatchCats.slice(0, maxCategories)) {
			log(`  ${String(c.count).padStart(5)}  ${c.category}`);
			for (const ex of c.examples.slice(0, maxExamples)) {
				log(`         ${ex.file}`);
				if (ex.detail) log(`           ${ex.detail}`);
				if (ex.snippet) log(ex.snippet.split('\n').map((l) => '           ' + l).join('\n'));
			}
		}
		if (mismatchCats.length > maxCategories) {
			log(`  ... ${mismatchCats.length - maxCategories} more categories`);
		}
	}
	const allowedCats = categories.filter((c) => c.status === 'allowed');
	if (allowedCats.length) {
		log(`\nreference early errors accepted by the grammar (allowed by grammar/early-error-codes.json):`);
		for (const c of allowedCats) log(`  ${String(c.count).padStart(5)}  ${c.category}`);
	}
	log(`\nfull report: ${path.relative(process.cwd(), reportPath)}`);

	return report;
}

export function loadEarlyErrorCodes() {
	const data = JSON.parse(fs.readFileSync(path.join(here, 'early-error-codes.json'), 'utf8'));
	return new Set(Object.keys(data.codes));
}
