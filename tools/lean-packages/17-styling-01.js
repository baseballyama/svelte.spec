#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-01) for the syntax of style sheets
 * (sec-style-sheet-syntax) and for the escapes of selector names (css.analysis.escapes) from the Lean
 * model (`svelte-model css-source`, formal/lean/SvelteStyle/Pkg17Styling01Command.lean), which runs the
 * definitions that the theorems of formal/lean/SvelteSyntax/Pkg17Styling01*.lean and
 * formal/lean/SvelteStyle/Pkg17Styling01.lean are about.
 *
 * Each case is the content of a top-level `style` element. The model says whether the component is
 * accepted, the code of its syntax error otherwise, and which selectors are unused; the test checks
 * the error code, or the acceptance and the multiset of warnings. Accepted contents end with a rule
 * `.unused { }` (or contain other unused selectors), so that a declaration or a comment that is read
 * too far changes the warnings.
 *
 * Families: `accept-*` and `random-*` (css.syntax.accept; the random contents are put together from
 * parts and then damaged by removing, doubling or replacing one code point), `cdo-*`
 * (css.syntax.cdo-cdc), `colon-*` (css.syntax.lenient-declaration), `custom-*`
 * (css.syntax.custom-property-empty), `value-*` (css.syntax.strings-and-urls), `nested-*`
 * (css.syntax.nested-rules), `nth-*` (css.syntax.nth) and `escape-*` (css.analysis.escapes).
 *
 * Not generated: escapes on which the reference is known to be wrong (the NOTEs of
 * sec-style-sheet-syntax-identifiers and css.analysis.escapes): an escape that is not hexadecimal in
 * the name of an attribute selector, and hexadecimal escapes for zero, a surrogate or a value above
 * U+10FFFF; An+B expressions with a negative number and no `+`, or a number before `N`
 * (sec-annex-f-css-nth-sign), and `url` in another case (sec-annex-f-css-url-case), for which the tests
 * 17-styling/syntax-nth-negative-and-uppercase, 17-styling/syntax-url-case-insensitive and
 * 90-formal-syntax-full/css-{nth,url}-* are expected failures of the reference; contents whose last comment, string or URL is ended after the end tag, which the grammar
 * accepts although they are not well-formed by themselves (reported by the package).
 *
 *   node tools/lean-packages/17-styling-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-01');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- the template -------------------------------------------------------------------------------

/** @typedef {{ tag: string, attrs: Record<string, string>, kids?: El[] }} El */
/** @type {El[]} */
const TREE = [
	{
		tag: 'div',
		attrs: { class: 'x' },
		kids: [
			{ tag: 'p', attrs: { class: 'a a:b', id: 'i' } },
			{ tag: 'p', attrs: { class: 'c 1st', 'data-x': 'v' }, kids: [{ tag: 'span', attrs: { id: 'a.b' } }] }
		]
	}
];
/** @param {El} e @returns {string} */
const html = (e) =>
	`<${e.tag}${Object.entries(e.attrs).map(([k, v]) => ` ${k}="${v}"`).join('')}>${e.kids ? e.kids.map(html).join('') : 't'}</${e.tag}>`;
let nextElement = 0;
/** The JSON form of `SvelteStyle.Node`. @param {El} e @returns {any} */
const nodeJson = (e) => ({
	el: {
		id: nextElement++,
		tag: e.tag,
		attrs: Object.entries(e.attrs).map(([name, s]) => ({ attr: { name, v: { text: { s } } } })),
		kids: e.kids ? e.kids.map(nodeJson) : ['text']
	}
});
const TEMPLATE = TREE.map(nodeJson);
const MARKUP = `\n\n${TREE.map(html).join('')}\n`;

// ---- cases --------------------------------------------------------------------------------------

/**
 * `expect`: what the case is meant to show, checked against the model: `ok` or `error`.
 * `after`: text after the end tag, which ends a comment of the content: the component is accepted
 * although the content alone is not well-formed (notation.external.style-sheet.first-complete).
 * @typedef {{ name: string, content: string, spec: string[], expect?: 'ok' | 'error', after?: string }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {string} family @param {string[]} spec @param {'ok' | 'error'} expect @param {string[]} list */
const add = (family, spec, expect, list) => {
	let k = cases.filter((c) => c.name.startsWith(`${family}-`)).length;
	for (const content of list) cases.push({ name: `${family}-${String(k++).padStart(2, '0')}`, content, spec, expect });
};
const TAIL = '\n.unused { }';

const ACCEPT = ['css.syntax.accept'];
add('accept', ACCEPT, 'ok', [
	'',
	' /* only a comment */ ',
	'p { color: red; }',
	'p{}span{}',
	`div > p.a + p, span { color: red }${TAIL}`,
	`p::before { content: "</style>"; }${TAIL}`,
	`p { a: url(</style>); }${TAIL}`,
	`p { a: "</style"; }${TAIL}`
]);
add('accept', ACCEPT, 'error', [
	'p',
	'p { color: red;',
	'p { color: red; } }',
	'p { color: red; } /* open',
	'color: red;',
	'{ color: red; }',
	'p { color: red; } ; span { }',
	'p { color }',
	'@media { p { }',
	'p[ { }',
	'<p { }'
]);

const CDO = ['css.syntax.cdo-cdc'];
add('cdo', CDO, 'ok', [
	`<!-- p { color: red; } -->${TAIL}`,
	`<!--${TAIL}`,
	`-->${TAIL}`,
	`p { } <!-- --> <!-- /* x */ --> --> span { }${TAIL}`,
	`<!--<!---->@media print { p { } }<!--.a { }-->${TAIL}`,
	`p { }<!--${TAIL}\n-->`,
	// in a block they begin an item: a property that begins with `<!--` or `-->`, or a selector
	`p { <!-- a: b; color: red; }${TAIL}`,
	`p { color: red; --> b: c; }${TAIL}`,
	`p { --> a; .d { } }${TAIL}`,
	`p { <!-- --> }${TAIL}`
]);
add('cdo', CDO, 'error', [
	'p { <!-- }',
	'p { <!-- span { } }',
	'p { color: red; <!-- .a { color: red; } --> }',
	'@media print { <!-- p { } }',
	'<!- p { }',
	'< !-- p { }',
	'<!-> p { }'
]);

const COLON = ['css.syntax.lenient-declaration'];
add('colon', COLON, 'ok', [
	`p { color red; }${TAIL}`,
	`p { color red }${TAIL}`,
	`p { color\n\tred; background: blue; margin 0 1px }${TAIL}`,
	`p { --x y; }${TAIL}`,
	`p { color "; }"; .d { } }${TAIL}`,
	`p { color url(;}); .d { } }${TAIL}`,
	`@font-face { font-family x; }${TAIL}`,
	`p { color /* a */ red /* ; */; }${TAIL}`,
	`p { url x; url-x /**/ y; ur l; }${TAIL}`,
	// properties that are no names
	`p { a;b c; }${TAIL}`,
	`p { *zoom 1; 1x 2; \\63 olor red; .d x }${TAIL}`
]);
add('colon', COLON, 'error', ['p { color ; }', 'p { color /**/ }', 'p { a;b; }', 'p { a;b { } }', 'p { .d; .d { } }', 'p{:}', 'p { : ; }']);

const CUSTOM = ['css.syntax.custom-property-empty'];
add('custom', CUSTOM, 'ok', [
	`p { --x: ; }${TAIL}`,
	`p { --x:; }${TAIL}`,
	`p { --x: }${TAIL}`,
	`p { --x:}${TAIL}`,
	`p { --x :\n\t; .d { } }${TAIL}`,
	`p { --x ; }${TAIL}`,
	`p { --x: /* a; */ /* } */ ; }${TAIL}`,
	`p { --: ; }${TAIL}`,
	`p { --long-NAME_1: ; --y: 1; --z: ; }${TAIL}`
]);
add('custom', CUSTOM, 'error', ['p { x: ; }', 'p { x: }', 'p { -x: /**/ ; }']);

const VALUE = ['css.syntax.strings-and-urls'];
add('value', VALUE, 'ok', [
	`p { content: ";"; }${TAIL}`,
	`p { content: '{}{;'; }${TAIL}`,
	`p { content: "}" ";" '{'; color: red; }${TAIL}`,
	`p { content: "a\\"}"; }${TAIL}`,
	`p { content: '\\';}'; }${TAIL}`,
	`p { content: "'"; } span { content: '"'; }${TAIL}`,
	`p { background: url(a;b{c}d); }${TAIL}`,
	`p { background: url(";{}"); }${TAIL}`,
	`p { background: url(';}'), url( {;} ); }${TAIL}`,
	`p { background: url(\\);}); }${TAIL}`,
	`p { background: u/**/r/*;*/l/*}*/(;}); }${TAIL}`,
	`p { background: \\url(;}); }${TAIL}`,
	`p { content: "url(;}"; color: ")"; }${TAIL}`,
	`p { content: "/*;"; color: "*/"; }${TAIL}`,
	`p { background: url(/*;}); }${TAIL}`,
	`@import "a;b{}.css";${TAIL}`,
	`@import url(a;b{}.css) screen;${TAIL}`
]);
add('value', VALUE, 'error', ['p { background: ur(;}); }', 'p { background: curl (;}); }', 'p { content: "; }', 'p { background: url(; }']);

const NESTED = ['css.syntax.nested-rules'];
/** @type {Record<string, string>} */
const ITEM = { d: 'color: red;', r: '.a { margin: 0; }', u: '.d { margin: 0; }', a: '@media print { color: blue; .d { } }', s: '@layer x;' };
const kinds = ['d', 'r', 'u', 'a', 's'];
add('nested', NESTED, 'ok', [
	...kinds.flatMap((k) => kinds.filter((l) => l !== k).map((l) => `div { ${ITEM[k]} ${ITEM[l]} ${ITEM[k]} }${TAIL}`)),
	`div{${kinds.map((k) => ITEM[k]).join('')}}${TAIL}`,
	`div { /**/ ${kinds.toReversed().map((k) => ITEM[k]).join('/* ; } */\n')} color: red }${TAIL}`,
	`div { p { span { color: red; & { } .d { } } > .d { } } }${TAIL}`,
	`div { a:hover { } color:red; p:not(.d) { } }${TAIL}`,
	`@media print { div { @supports (a: b) { p { } .d { } } } }${TAIL}`
]);

const NTH = ['css.syntax.nth'];
const EXPR = ['2n', '-2n+1', '1', '-3n + 2', '+2n', '+3', 'n', '-n+3', 'N', '-N', '+n', '2n + 1', '2n +1', '2n- 1', '2n - 1', '10n+10', '0', 'even', 'odd'];
add('nth', NTH, 'ok', [
	...EXPR.map((e) => `p:nth-child(${e}) { }${TAIL}`),
	...EXPR.map((e) => `p:nth-child(${e} of .a) { }${TAIL}`),
	`p:nth-last-child( 2n-1 ) { }${TAIL}`,
	`p:nth-of-type(\n-2n+1\n) { }${TAIL}`,
	`p:nth-child(/**/2n) { }${TAIL}`,
	`p:nth-child(-2n+1 of .a, .c) { }${TAIL}`,
	`p:nth-child(2n of#i) { }${TAIL}`,
	`p:nth-child(-n+2 of p:not(.d)) span { }${TAIL}`,
	// lists of arguments, `of` with combinators, and white space at or above U+00A0
	`p:nth-child(2n+1 of div > .a, div .c + .d) { }${TAIL}`,
	`p:is(.a, 2n , +3 of .c) { }${TAIL}`,
	`p:nth-child(2n+1\u00a0) { }${TAIL}`,
	`p::part(2n) { }${TAIL}`
]);
add('nth', NTH, 'error', ['p:nth-child(-2n/**/) { }', 'p:nth-child(2 n) { }', 'p:nth-child(2n+) { }', 'p:nth-child(2n of) { }', 'p:nth-child() { }', 'p:nth-child(2n, ) { }', 'p:nth-child(2n of .a, > ) { }']);

const ESCAPE = ['css.analysis.escapes'];
add('escape', ESCAPE, 'ok', [
	// classes: `a`, `a:b`, `c`, `1st`
	`.a\\:b { } .a\\:c { }`,
	`.\\63 { } .\\64 { }`,
	`.\\63  { } .\\000063 { } .\\00063 { } .\\0063 { }`,
	`.\\31 st { } .\\32 st { }`,
	`.\\000031st { } .\\31\tst { } .\\31\nst { }`,
	`.a\\3a b { } .a\\3A b { } .a\\00003ab { } .a\\3ab { }`,
	`p.\\61\\:\\62 { } p.\\61\\;\\62 { }`,
	`.\\x { } .\\y { }`,
	// ids: `i`, `a.b`
	`#\\69 { } #\\6a { }`,
	`#a\\.b { } #a\\2e b { } #a\\,b { }`,
	`#\\00069 { } #\\49 { }`,
	// types
	`\\70 { } \\71 { }`,
	`s\\70 an { } s\\pan { } s\\p { }`,
	`\\50 { } \\000070 { }`,
	`di\\76  \\70 > \\73pan { } di\\76  \\70 > \\73 pan { }`,
	// attribute names: `data-x`
	`[data\\2d x] { } [data\\2dx] { } [data\\2d y] { }`,
	`[ \\64 ata-x ] { } [\\64 ata-x="v"] { } [\\64 ata-x="w"] { }`,
	`[\\00069d] { } [\\69 d="i"] { } [\\69 d="j"] { }`,
	`svg|\\70 { } svg|\\71 { } *|\\70 { } *|\\71 { } s\\76 g|p { }`,
	`*|s\\70 an { } *|s\\pan { }`,
	`[\\44 ATA-X] { } [cl\\61ss~="c"] { } [cl\\61 ss~="c"] { }`
]);

// ---- random contents: mulberry32 -----------------------------------------------------------------
let seed = 170100;
function rand() {
	seed = (seed + 0x6d2b79f5) >>> 0;
	let t = seed;
	t = Math.imul(t ^ (t >>> 15), t | 1);
	t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
	return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
/** @template T @param {T[]} xs @returns {T} */
const pick = (xs) => xs[Math.floor(rand() * xs.length)];
const SELECTORS = ['p', '.a', '#i', '*', 'div p', 'div>p', 'p + p', '.d', '[data-x]', '[data-x="v"]', "[id~='i' i]", 'p:nth-child(-2n+1)', 'p:not(.d, .c)', '.a\\:b', 'p, .d', 'a|p', 'span::before', '50%'];
const VALUES = ['red', '0 1px', '";}"', "'{'", 'url(;)', 'url("}")', 'a /*;*/ b', '\\;', 'calc(1px + 2px)', '#fff', '!important'];
const SEP = ['', ' ', '\n', '/* } */', ' /**/ '];
/** @param {number} depth @returns {string} */
const item = (depth) => {
	const r = rand();
	if (r < 0.45 || depth === 0) return `${pick(['color', '--x', 'margin', '-a'])}${pick([':', ': ', ' ', ' : '])}${pick(VALUES)};`;
	if (r < 0.8) return rule(depth - 1);
	return rand() < 0.5 ? '@layer x;' : `@media (a:b){${block(depth - 1)}}`;
};
/** @param {number} depth @returns {string} */
const block = (depth) => pick(SEP) + Array.from({ length: Math.floor(rand() * 4) }, () => item(depth) + pick(SEP)).join('');
/** @param {number} depth @returns {string} */
const rule = (depth) => `${pick(SELECTORS)}${pick(['', ' '])}{${block(depth)}}`;
const NOISE = ['{', '}', ';', ':', '"', "'", '(', ')', '\\', '/', '*', '@', '<', '-', ',', ' ', '[', ']', '.', '#', 'x', '1', '&', '>', '|', '='];
const sheet = () => pick(['', '<!--', ' ']) + Array.from({ length: 1 + Math.floor(rand() * 2) }, () => (rand() < 0.85 ? rule(2) : `@media print{${rule(1)}}`) + pick([...SEP, '-->'])).join('') + TAIL;
/** @param {string} s */
const damage = (s) => {
	const k = Math.floor(rand() * (s.length - TAIL.length));
	const r = rand();
	return r < 0.4 ? s.slice(0, k) + s.slice(k + 1) : r < 0.5 ? s.slice(0, k) + s[k] + s.slice(k) : s.slice(0, k) + pick(NOISE) + s.slice(k + (rand() < 0.5 ? 1 : 0));
};
const RANDOM_OK = 50;
const RANDOM_ERROR = 50;
const candidates = Array.from({ length: 900 }, (_, k) => (k % 6 === 0 ? sheet() : damage(sheet())));

// ---- the model ----------------------------------------------------------------------------------

/** @param {string[]} contents @param {string[]} [afters] @returns {any[]} */
const run = (contents, afters = []) =>
	JSON.parse(
		execFileSync(BIN, ['css-source'], {
			input: JSON.stringify(contents.map((content, k) => ({ content, markup: `${afters[k] ?? ''}${MARKUP}`, template: TEMPLATE }))),
			encoding: 'utf8',
			maxBuffer: 1 << 28
		})
	);

const randomRuns = run(candidates);
{
	let ok = 0;
	let bad = 0;
	const seen = new Set();
	/** @type {Map<string, number>} */
	const codes = new Map();
	candidates.forEach((content, k) => {
		const r = randomRuns[k];
		// the early errors of selectors are the subject of other packages; an escape at a place chosen at
		// random can be one of those on which the reference is known to be wrong
		if (seen.has(content) || r.analysis?.errors.length || content.replaceAll('.a\\:b', '').replaceAll('\\;', '').includes('\\')) return;
		if (r.syntaxError === null ? ok === RANDOM_OK : bad === RANDOM_ERROR) return;
		if (r.wellFormed !== (r.syntaxError === null)) throw new Error(`the content and the component differ: ${content}`);
		if (r.syntaxError !== null) {
			const n = codes.get(r.syntaxError) ?? 0;
			if (n >= 15) return;
			codes.set(r.syntaxError, n + 1);
		}
		seen.add(content);
		cases.push(
			r.syntaxError === null
				? { name: `random-ok-${String(ok++).padStart(2, '0')}`, content, spec: ACCEPT }
				: { name: `random-error-${String(bad++).padStart(2, '0')}`, content, spec: ACCEPT }
		);
	});
	if (ok !== RANDOM_OK) throw new Error(`only ${ok} random accepted contents`);
	if (bad < 40) throw new Error(`only ${bad} random rejected contents`);
}

cases.push(
	{ name: 'accept-crossing-00', content: 'p{a/*b: c;}', after: '*/;', spec: ACCEPT, expect: 'ok' }
);
const results = run(
	cases.map((c) => c.content),
	cases.map((c) => c.after ?? '')
);

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	if (r.error) throw new Error(`${c.name}: ${r.error}`);
	const accepted = r.syntaxError === null;
	if (c.expect && accepted !== (c.expect === 'ok')) throw new Error(`${c.name}: the model says ${r.syntaxError ?? 'accepted'} for ${c.content}`);
	if (accepted && r.analysis.errors.length) throw new Error(`${c.name}: early errors ${r.analysis.errors}`);
	if (r.wellFormed !== (accepted && !c.after)) throw new Error(`${c.name}: the content and the component differ`);
	const warnings = accepted ? Array(r.analysis.warnings).fill('css_unused_selector') : [];
	const text = c.content.trim().replace(/\s+/g, ' ');
	const description = accepted
		? c.after
			? `The content ${text}, followed by ${c.after} after the end tag, is accepted`
			: `${text ? `The content ${text}` : 'A content without rules'} is accepted; ${r.analysis.warnings} of its selectors are unused`
		: `The content ${text} is not a well-formed style sheet: ${r.syntaxError}`;
	files.set(`${c.name}/main.svelte`, `<style>${c.content}</style>${c.after ?? ''}${MARKUP}`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-01.js from the Lean model of style sheets
// (formal/lean/SvelteSyntax/Pkg17Styling01*.lean, Annex D.4, and formal/lean/SvelteStyle/Pkg17Styling01.lean,
// Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(description)},
	${accepted ? `kind: 'compile',\n\twarnings: ${JSON.stringify(warnings)}` : `kind: 'compile-error',\n\terror: { code: ${JSON.stringify(r.syntaxError)} }`}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
	for (const [name, text] of files) {
		if (!found.includes(name)) problems.push(`missing: ${name}`);
		else if (fs.readFileSync(path.join(OUT, name), 'utf8') !== text) problems.push(`different: ${name}`);
	}
	for (const name of found) if (!files.has(name)) problems.push(`extra: ${name}`);
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [name, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, name)), { recursive: true });
		fs.writeFileSync(path.join(OUT, name), text);
	}
	console.log(`wrote ${cases.length} tests`);
}
