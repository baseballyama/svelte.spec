#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-00-front-01) for the white space code
 * points of sec-white-space from the Lean model of the syntax (formal/lean/SvelteSyntax,
 * Pkg00Front01.lean, Annex D.4):
 *
 * - `svelte-model white-space` gives the code points that the nonterminal `__` of the generated
 *   grammar matches, over all code points (theorem `mem_points`);
 * - ws-<code point>: for each of them, a component with that code point at `_` and `__` positions
 *   of blocks, tags, a start tag and an end tag. The model constructs its abstract syntax (`ast`)
 *   and renders it (`render`), which gives the expected HTML;
 * - not-<code point>-<position>: for the code points next to each range of the list, and for the
 *   ones that are close to white space in other standards or invisible, a component with that code
 *   point where `__` is required (after `#if`) and where `_` is allowed (before the `}` of an end
 *   tag). The model rejects it, with the code of `ast` (notation.ws.not-other);
 * - blocks-<code point>: the same as ws-<code point> for `{:else if}`, `{#await}`, `{#key}`,
 *   `{#snippet}`, `{@render}`, `{@const}` and `{@attach}`;
 * - named-<code point>-<position>: U+200B, U+0085 and U+180E, which notation.ws.not-other names, at
 *   each other position of a block or tag where `__` is required;
 * - end-of-input: the end of the source text where `__` is required.
 *
 *   node tools/lean-packages/00-front-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { astItem, runAst, BIN } from '../lean-syntax/front.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-00-front-01');
const check = process.argv.includes('--check');

/** @param {string} command @param {any} input */
const model = (command, input) =>
	JSON.parse(execFileSync(BIN, [command], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 26 }));

/** @type {number[]} */
const points = model('white-space', { from: 0, count: 0x110000 });
const isWs = new Set(points);
const hex = (/** @type {number} */ c) => c.toString(16).toUpperCase().padStart(4, '0');

/**
 * The requirement that names a white space code point (sec-white-space).
 * @param {number} c
 */
function requirement(c) {
	if (c <= 0x20) return 'notation.ws.ascii';
	if (c >= 0x2000 && c <= 0x200a) return 'notation.ws.general-punctuation-spaces';
	/** @type {Record<number, string>} */
	const names = { 0xa0: 'nbsp', 0x1680: 'ogham', 0x2028: 'line-separators', 0x2029: 'line-separators', 0x202f: 'narrow-nbsp', 0x205f: 'math-space', 0x3000: 'ideographic-space', 0xfeff: 'bom' };
	if (!names[c]) throw new Error(`U+${hex(c)} is white space in the model, but no requirement names it`);
	return `notation.ws.${names[c]}`;
}

/** The component of the accepted code points: every `~` is the code point. */
const ACCEPT = `<script>
	let xs = ['a', 'b'];
</script>

<p>{#if~xs~}<b~class="k"~title~=~"t"~>if</b~>{~:else~}no{~/if~}{#each~xs~as~x~,~i~}<i>{~x~}{~i~}</i>{~/each~}{@html~'h'~}</p>
`;

/** The other blocks and tags whose productions use `_` and `__`. */
const ACCEPT_BLOCKS = `<script>
	let xs = ['a', 'b'];
</script>

{#snippet~s~(a)~}<u>{a}</u>{/snippet~}
<p>{#if !xs}no{:else~if~xs~}<b>if</b>{~/if~}{#await~xs~then~v~}<i>{v}</i>{~/await~}{#key~xs~}<i>key</i>{~/key~}{#each~xs~as~x~}{@const~y~=~x~}<i>{y}</i>{/each}{@render~s(1)~}</p>
<p~{@attach~() => {}~}~>attach</p>
`;

/** Each other position of a block or tag where `__` is required (notation.ws.not-other). */
const REQUIRED = {
	'else-if': ['{#if false}a{:else~if true}b{/if}', 'between :else and if'],
	'else-if-expression': ['{#if false}a{:else if~true}b{/if}', 'after :else if'],
	each: ['{#each~[1] as x}{x}{/each}', 'after #each'],
	'each-as': ['{#each [1] as~x}{x}{/each}', 'after as'],
	key: ['{#key~1}a{/key}', 'after #key'],
	await: ['{#await~1}a{/await}', 'after #await'],
	'await-then': ['{#await 1 then~x}{x}{/await}', 'after then of an opening tag'],
	'await-catch': ['{#await 1 catch~x}{x}{/await}', 'after catch of an opening tag'],
	'then-clause': ['{#await 1}a{:then~x}{x}{/await}', 'after :then'],
	'catch-clause': ['{#await 1}a{:catch~x}{x}{/await}', 'after :catch'],
	snippet: ['{#snippet~s()}a{/snippet}', 'after #snippet'],
	render: ['{#snippet s()}a{/snippet}{@render~s()}', 'after @render'],
	html: ["{@html~'a'}", 'after @html'],
	const: ['{#if true}{@const~x = 1}{x}{/if}', 'after @const'],
	attach: ['<p {@attach~() => {}}>a</p>', 'after @attach']
};

/** Where a code point that is not white space is put. */
const REJECT = {
	required: { source: `{#if~true}yes{/if}\n`, where: 'does not satisfy the required white space after #if', spec: ['notation.ws.not-other', 'notation.syntax-error.expected-whitespace'] },
	optional: { source: `{#if true}yes{/if~}\n`, where: 'is not accepted before the } of an end tag', spec: ['notation.ws.not-other'] }
};

/** The neighbours of the ranges of the list, the code points that the requirement names, and
 *  others that are invisible or that other standards treat as spaces or separators. */
const others = [
	...new Set([
		...points.flatMap((c) => [c - 1, c + 1]),
		...[0x1c, 0x1d, 0x1e, 0x1f, 0x85, 0xad, 0x180e, 0x200b, 0x200c, 0x200d, 0x2060, 0x2800, 0x3164, 0xe0020]
	])
]
	.filter((c) => !isWs.has(c))
	.sort((a, b) => a - b);

/** @type {Array<{ name: string, spec: string[], description: string, source: string, accept: boolean }>} */
const CASES = [
	...points.map((c) => ({
		name: `ws-${hex(c).toLowerCase()}`,
		spec: [requirement(c)],
		description: `U+${hex(c)} is white space at the _ and __ positions of blocks, tags, a start tag and an end tag`,
		source: ACCEPT.replaceAll('~', String.fromCodePoint(c)),
		accept: true
	})),
	...points.map((c) => ({
		name: `blocks-${hex(c).toLowerCase()}`,
		spec: [requirement(c)],
		description: `U+${hex(c)} is white space at the _ and __ positions of else if, await, key, snippet, render, const and attach`,
		source: ACCEPT_BLOCKS.replaceAll('~', String.fromCodePoint(c)),
		accept: true
	})),
	...[0x200b, 0x85, 0x180e].flatMap((c) =>
		Object.entries(REQUIRED).map(([position, [source, where]]) => ({
			name: `named-${hex(c).toLowerCase()}-${position}`,
			// between :else and if, the code is that of the end of an else tag
			spec: position === 'else-if' ? ['notation.ws.not-other'] : ['notation.ws.not-other', 'notation.syntax-error.expected-whitespace'],
			description: `U+${hex(c)} is not white space: it does not satisfy the required white space ${where}`,
			source: `${source.replaceAll('~', String.fromCodePoint(c))}\n`,
			accept: false
		}))
	),
	...others.flatMap((c) =>
		Object.entries(REJECT).map(([position, r]) => ({
			name: `not-${hex(c).toLowerCase()}-${position}`,
			spec: r.spec,
			description: `U+${hex(c)} is not white space: it ${r.where}`,
			source: r.source.replaceAll('~', String.fromCodePoint(c)),
			accept: false
		}))
	),
	{
		name: 'end-of-input',
		spec: ['notation.ws.not-other', 'notation.syntax-error.expected-whitespace'],
		description: 'The end of the source text does not satisfy the required white space after #if',
		source: '{#if',
		accept: false
	}
];

/**
 * The fragment of `ast` as `render` reads it: the parameters of a snippet are the text between the
 * parentheses, which `ast` includes (@SnippetParameters matches them).
 * @param {any} value
 * @returns {any}
 */
function forRender(value) {
	if (Array.isArray(value)) return value.map(forRender);
	if (value === null || typeof value !== 'object') return value;
	const out = Object.fromEntries(Object.entries(value).map(([k, v]) => [k, forRender(v)]));
	const text = out.snippetBlock?.b.parameters.text;
	if (text !== undefined) {
		if (!/^\(.*\)$/s.test(text)) throw new Error(`snippet parameters: ${text}`);
		out.snippetBlock.b.parameters.text = text.slice(1, -1);
	}
	return out;
}

const outs = await runAst(CASES.map((c) => astItem(c.source)), { command: { cmd: BIN, args: ['ast'], cwd: ROOT } });

const header = `// Generated by tools/lean-packages/00-front-01.js from the Lean model of the syntax
// (formal/lean/SvelteSyntax, Pkg00Front01.lean, Annex D.4). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @type {Map<string, string>} relative path -> content */
const files = new Map();
for (const [i, c] of CASES.entries()) {
	const o = outs[i];
	if (o.ok !== c.accept) throw new Error(`${c.name}: the model ${o.ok ? 'accepts' : `rejects (${o.error?.code})`} the source text`);
	let expect;
	if (c.accept) {
		const r = model('render', { main: 'Main', components: [{ name: 'Main', props: [], fragment: forRender(o.component.fragment) }], steps: [[['xs', "['a', 'b']"]]] });
		const html = r.steps?.[0]?.html;
		if (typeof html !== 'string') throw new Error(`${c.name}: ${JSON.stringify(r)}`);
		expect = `kind: 'runtime',\n\tcompileOptions: { runes: true },\n\thtml: ${JSON.stringify(html)}`;
	} else {
		expect = `kind: 'compile-error',\n\tcompileOptions: { runes: true },\n\terror: { code: ${JSON.stringify(o.error.code)} }`;
	}
	files.set(`${c.name}/main.svelte`, c.source);
	files.set(
		`${c.name}/test.js`,
		`${header}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	${expect}
});
`
	);
}

/** @type {string[]} */
const existing = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => !e.isDirectory()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
let changed = 0;
for (const [f, text] of files) {
	const p = path.join(OUT, f);
	if (fs.existsSync(p) && fs.readFileSync(p, 'utf8') === text) continue;
	changed++;
	if (check) console.error(`would change: ${path.relative(ROOT, p)}`);
	else {
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
}
for (const f of existing) {
	if (files.has(f)) continue;
	changed++;
	const p = path.join(OUT, f);
	if (check) console.error(`extra: ${path.relative(ROOT, p)}`);
	else {
		fs.rmSync(p);
		if (fs.readdirSync(path.dirname(p)).length === 0) fs.rmdirSync(path.dirname(p));
	}
}
console.log(`${CASES.length} tests, ${changed} files ${check ? 'out of date' : 'written'}`);
if (check && changed) process.exit(1);
