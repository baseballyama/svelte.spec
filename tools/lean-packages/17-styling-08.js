#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-08) for the specificity of
 * effective selectors (sec-scoped-styles-runtime) from the Lean model of styling
 * (formal/lean/SvelteStyle, `svelte-model css-specificity`, which runs the definitions that the
 * theorems of Pkg17Styling08*.lean are about).
 *
 * Each test has one tested rule and fixes the specificity (A,B,C) that the model gives it on one
 * element, with two competing global rules after it that match every element:
 *
 * - one with exactly the specificity (A,B,C), which wins because it is later (`z-index`);
 * - one with the next lower specificity, or a much lower one in C if C is 0, which loses (`order`).
 *
 * The first element of the component also contains elements that `{@html ...}` creates: a tested rule
 * whose selector lost its scope requirement, or has it on the wrong relative selector, would apply to
 * them, also where the specificity does not show it (`:where(p)`).
 *
 * Families: `plain-*` (css.scope.specificity), `nested-*` (css.scope.specificity-nested), `is-*`
 * (css.scope.specificity-is), `where-*` (css.scope.where), `global-*` (css.global.nested-rules) and
 * `random-*` (selectors made at random from the same parts). The tests check the winning rule of
 * both properties for every element, and the css_unused_selector warnings.
 *
 * Not generated: complex selectors with two pseudo-classes that each add (0,1,0), such as
 * `:is(p) :is(span)`, where the algorithm of sec-scopecomplexselector and the reference add
 * (0,2,0), against the text of css.scope.specificity-is (reported by the package); unused
 * arguments in the selector list of a global block rule, which the reference does not remove;
 * selectors in which all arguments of a `:not(...)` are removed.
 *
 *   node tools/lean-packages/17-styling-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-08');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

const PLAIN = 'css.scope.specificity';
const NESTED = 'css.scope.specificity-nested';
const IS = 'css.scope.specificity-is';
const WHERE = 'css.scope.where';
const GLOBAL = 'css.global.nested-rules';

// ---- the template -------------------------------------------------------------------------------

/** @typedef {{ tag: string, cls?: string, id?: string, kids?: El[] }} El */
/** @type {El[]} */
const TREE = [
	{
		tag: 'div',
		cls: 'x',
		kids: [
			{ tag: 'p', cls: 'a k', id: 'i', kids: [{ tag: 'span', cls: 'c' }] },
			{ tag: 'p', cls: 'b', kids: [{ tag: 'span', cls: 'a' }] }
		]
	},
	{ tag: 'section', cls: 'y', kids: [{ tag: 'p', cls: 'a', kids: [{ tag: 'em', cls: 'c' }] }] }
];

/** @param {El} e @returns {string} */
const html = (e) =>
	`<${e.tag}${e.cls ? ` class="${e.cls}"` : ''}${e.id ? ` id="${e.id}"` : ''}>${e.kids ? e.kids.map(html).join('') : 't'}</${e.tag}>`;
/** What `{@html ...}` renders at the end of the first element: elements without the scope. */
const FOREIGN = ['p', 'span', 'em', 'i'];
const foreignHtml = FOREIGN.map((tag) => `<${tag}>h</${tag}>`).join('');
const elementCount = (/** @type {El[]} */ l) => l.reduce((/** @type {number} */ n, e) => n + 1 + elementCount(e.kids ?? []), 0);

let nextElement = 0;
/** The JSON form of `SvelteStyle.Node`. @param {El} e @returns {any} */
const nodeJson = (e) => ({
	el: {
		id: nextElement++,
		tag: e.tag,
		attrs: [
			...(e.cls ? [{ attr: { name: 'class', v: { text: { s: e.cls } } } }] : []),
			...(e.id ? [{ attr: { name: 'id', v: { text: { s: e.id } } } }] : [])
		],
		kids: e.kids ? e.kids.map(nodeJson) : ['text']
	}
});
const TEMPLATE = TREE.map(nodeJson);
TEMPLATE[0].el.kids.push('html');
const markup = TREE.map(html).join('').replace('</div>', `{@html '${foreignHtml}'}</div>`);

// ---- selectors ----------------------------------------------------------------------------------

/**
 * Parse the CSS selectors that this script writes (type, class, id, `&`, pseudo-classes, the four
 * combinators) into the JSON form of `List SvelteStyle.Cx`. Ids are unique in the style sheet.
 * @param {string} text @param {{ n: number }} ids
 */
function parseSelectors(text, ids) {
	let i = 0;
	const peek = (/** @type {RegExp} */ re) => {
		re.lastIndex = i;
		return re.exec(text);
	};
	const eat = (/** @type {RegExp} */ re) => {
		const m = peek(re);
		if (m) i = re.lastIndex;
		return m;
	};
	/** @returns {any} */
	function simple() {
		let m;
		if (eat(/&/y)) return 'nest';
		if ((m = eat(/\.([a-z]+)/y))) return { cls: { name: m[1] } };
		if ((m = eat(/#([a-z]+)/y))) return { id: { name: m[1] } };
		if ((m = eat(/\*|[a-z]+/y))) return { type: { name: m[0], ns: null } };
		if ((m = eat(/:([a-z-]+)/y))) {
			if (!eat(/\(/y)) return { pc: { name: m[1], args: null } };
			const args = list();
			if (!eat(/\)/y)) throw new Error(`) expected in ${text} at ${i}`);
			return { pc: { name: m[1], args } };
		}
		return null;
	}
	/** @returns {any[]} */
	function list() {
		const out = [];
		do {
			eat(/\s*/y);
			const id = ids.n++;
			const rels = [];
			for (;;) {
				const c = eat(/\s*([>+~])\s*/y);
				const space = !c && rels.length > 0 && eat(/\s+/y);
				if (!c && !space && rels.length > 0) break;
				const rid = ids.n++;
				const sels = [];
				for (let s; (s = simple()); ) sels.push(s);
				if (!sels.length) {
					if (space) break;
					throw new Error(`selector expected in ${text} at ${i}`);
				}
				const comb = c ? { '>': 'child', '+': 'next', '~': 'sub' }[c[1]] : space ? 'desc' : null;
				rels.push({ id: rid, comb, sels });
			}
			out.push({ id, rels });
		} while (eat(/\s*,/y));
		return out;
	}
	const out = list();
	if (i !== text.length) throw new Error(`cannot parse ${text} at ${i}`);
	return out;
}

/** A selector that matches every element, with the specificity (a,b,c). @param {number[]} s */
const probe = ([a, b, c]) => `:global(${a + b + c === 0 ? ':where(*)' : ':not(#q)'.repeat(a) + ':not(.q)'.repeat(b) + ':not(q)'.repeat(c)})`;

// ---- cases --------------------------------------------------------------------------------------

/**
 * A case: the selectors of the rules around the tested rule, outermost first, then that of the
 * tested rule. `@` at the start of an outer one makes it an at-rule.
 * @typedef {{ name: string, rules: string[], spec: string[] }} Case
 */
/** @type {Case[]} */
const cases = [];
const add = (/** @type {string} */ family, /** @type {string[]} */ spec, /** @type {(string | string[])[]} */ list) =>
	list.forEach((r, k) => cases.push({ name: `${family}-${String(k).padStart(2, '0')}`, rules: Array.isArray(r) ? r : [r], spec }));

add('plain', [PLAIN], [
	'p',
	'*',
	'.a',
	'#i',
	'div p',
	'div > p.a span',
	'div * span',
	'.x .a .c',
	'p + p',
	'.a ~ p span',
	'section p#i, .a',
	// the subject is global, or something before it is
	'p :global(span)',
	':global(.x) p',
	':global(.x) p span',
	'p:global(.a)',
	':global(div) :global(.a)',
	// `:root` is not scoped; in the third, `.S` occurs only inside `:where(...)`
	':root p',
	':root .x p',
	':root:has(p) p',
	':root:has(p):has(.c) .a',
	['@media screen', 'div p'],
	['@supports (color: red)', '.x .a']
]);
add('nested', [NESTED], [
	['div', 'p'],
	['.x', 'p', 'span'],
	['div', '.a, #i'],
	['.x', '& p'],
	['.x', '&.x'],
	['.x', '> p'],
	['#i, section', 'span, em'],
	['div, .y', 'p.a'],
	['.x', ':is(p, .c)'],
	['.x', '&:has(p):has(span)'],
	['.x', 'p:not(.b .c)'],
	['.x', ':global(.a)', 'span'],
	['.x', ':global.x p'],
	['.x', '@media screen', 'p'],
	['@media screen', 'div', 'p'],
	[':root p', 'span'],
	[':global(.x), section', 'p'],
	[':global(.x)', 'p', 'span']
]);
add('is', [IS], [
	// a relative selector consisting only of `:is(...)`
	':is(p)',
	':is(p, .a)',
	':is(p, #i, .c)',
	':is(div p, .y .c)',
	':is(#i span, .b)',
	':is(:is(p, .c))',
	':is(p, :global(span))',
	':is(p, :global(#i))',
	':global(.x) :is(p)',
	':is(p) :global(span)',
	':global(section) :is(p, em) :global(.c)',
	// (0,1,0) is added outside
	'p:is(.a, .b)',
	'p:is(#i, .a)',
	'div :is(p, .c)',
	':is(p, .y) span',
	'p:has(.c)',
	'p:has(> .a, em)',
	':has(> span)',
	'div:has(p):has(.c)',
	'p:not(.b)',
	'p:not(.x .b)',
	':not(p, div)',
	':not(.x p, .y)',
	'p:is(.a):not(.y .a):has(span)',
	':is(p):is(.a)',
	// unused arguments are removed
	'p:is(#z, .a)',
	':is(#z .a, p)',
	'p:is(:is(#z, .a), .k)',
	'p:has(#z, .c)'
]);
add('where', [WHERE], [
	':where(p)',
	':where(#i, p)',
	':where(.x p)',
	':where(:is(p, .c))',
	':where(div) > :where(p)',
	':global(.x) :where(p)',
	// another relative selector receives `.S`
	':where(.x) p',
	':where(#i) span',
	'p :where(span)',
	':where(p) :is(span, .c)',
	[':global(.x)', ':where(p)'],
	['.x', ':where(p)'],
	['.x', ':where(& p)']
]);
add('global', [GLOBAL], [
	[':global(.x)', 'p'],
	[':global(.x)', 'p span'],
	[':global(.x)', 'p, .c'],
	[':global(.x)', '> .a'],
	[':global(.x)', '& p'],
	[':global(.x)', 'p &, & .a'],
	[':global(#i), :global(section)', '.c'],
	[':global(.x .a)', 'span'],
	[':global(.x)', ':global(.a)', 'span'],
	[':global(div)', '@media screen', 'p'],
	['@media screen', ':global(.x)', 'p'],
	[':global(.x)', ':is(p, .c)'],
	[':global(.x)', '&:has(p)'],
	[':global(.x)', 'p:has(span):not(.b .c)'],
	[':root', 'p'],
	// not scoped: the specificity of CSS nesting
	[':global(.x)', '&.x'],
	[':global(.x)', ':global(p)'],
	// no element of the component might match, but the selector is used (IsNestedInGlobalParent)
	[':global(.x)', '& i']
]);

// ---- random selectors: mulberry32 ----------------------------------------------------------------
let seed = 170800;
function rand() {
	seed = (seed + 0x6d2b79f5) >>> 0;
	let t = seed;
	t = Math.imul(t ^ (t >>> 15), t | 1);
	t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
	return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
}
/** @template T @param {T[]} xs @returns {T} */
const pick = (xs) => xs[Math.floor(rand() * xs.length)];
const RANDOM = 60;
const BASIC = ['div', 'p', 'section', 'span', 'em', '.x', '.y', '.a', '.b', '.c', '#i'];
const COMB = [' ', ' ', ' > ', ' + ', ' ~ '];
const some = (/** @type {number} */ n, /** @type {() => string} */ f) => Array.from({ length: 1 + Math.floor(rand() * n) }, f).join(', ');
/** @param {number} depth @returns {string} */
const pseudo = (depth) => `:${pick(['is', 'where', 'has', 'not'])}(${some(3, () => complex(depth - 1))})`;
// `:global(...)` only outside of arguments: the reference breaks the CSS when it removes an unused
// selector that ends with it (sec-annex-f-css-unused-global)
/** @param {number} depth @returns {string} */
const compound = (depth) => pick(BASIC) + (rand() < 0.3 ? pick(['.a', '.x', '.c', depth === 2 ? ':global(.a)' : '.b']) : '') + (depth > 0 && rand() < 0.6 ? pseudo(depth) : '');
/** @param {number} depth @returns {string} */
const complex = (depth) => (rand() < 0.45 ? compound(depth) : compound(depth) + pick(COMB) + compound(depth));
const OUTER = [[], [], [], ['.x'], ['div, .y'], [':global(.x)'], [':global(section), :global(.x)']];
/** @type {Case[]} */
const candidates = [];
for (let k = 0; k < 1500; k++) {
	const outer = pick(OUTER);
	const sel = complex(2);
	const spec = [outer.length === 0 ? PLAIN : outer[0].startsWith(':global') ? GLOBAL : NESTED];
	if (/:(is|has|not)\(/.test(sel)) spec.push(IS);
	candidates.push({ name: '', rules: [...outer, sel], spec });
}

// ---- the model ----------------------------------------------------------------------------------

/** The style sheet: the tested rule (props `z-index`, `order`) and the probes, as items and as text. @param {Case} c @param {number[][]} probes */
function sheet(c, probes) {
	const ids = { n: 1 };
	const decls = (/** @type {string[]} */ props, /** @type {number} */ v) => props.map((prop) => ({ decl: { prop, value: String(v) } }));
	/** @type {any[]} */
	let items = [];
	const top = items;
	/** @type {string[]} */
	const text = [];
	c.rules.forEach((r, k) => {
		const last = k === c.rules.length - 1;
		const block = last ? decls(['z-index', 'order', 'rule-1'], 1) : [];
		text.push(`${'\t'.repeat(k + 1)}${r} {${last ? ' z-index: 1; order: 1; }' : ''}`);
		const at = /^@(\S+) (.*)$/.exec(r);
		items.push(at ? { at: { name: at[1], prelude: at[2], block } } : { rule: { sel: parseSelectors(r, ids), block } });
		items = block;
	});
	for (let k = c.rules.length - 1; k > 0; k--) text.push(`${'\t'.repeat(k)}}`);
	probes.forEach((s, k) => {
		const prop = ['z-index', 'order'][k];
		top.push({ rule: { sel: parseSelectors(probe(s), ids), block: decls([prop, `rule-${k + 2}`], 2) } });
		text.push(`\t${probe(s)} { ${prop}: 2; }`);
	});
	return { items: top, text: text.join('\n') };
}
/** @param {{ items: any[] }[]} sheets @returns {any[]} */
const run = (sheets) =>
	JSON.parse(
		execFileSync(BIN, ['css-specificity'], {
			input: JSON.stringify(sheets.map((s) => ({ template: TEMPLATE, html: FOREIGN, sheet: s.items, props: ['z-index', 'order'] }))),
			encoding: 'utf8',
			maxBuffer: 1 << 28
		})
	);
/** The number of the rule that wins. @param {any} w */
const ruleOf = (w) => (w === null ? 0 : Number(w.props.find((/** @type {string} */ p) => p.startsWith('rule-')).slice(5)));

/** @param {Case} c @param {any} r */
function assertOk(c, r) {
	if (r.error) throw new Error(`${c.rules}: ${r.error}`);
	if (r.errors.length) throw new Error(`${c.rules}: early errors ${r.errors}`);
	if (!r.syn || !r.wf) throw new Error(`${c.rules}: outside the hypotheses of the theorems`);
}
/** The largest specificity with which the tested rule applies to an element, if it does. @param {any} r @returns {number[] | null} */
function tested(r) {
	const all = r.winners.filter((/** @type {any[]} */ w) => ruleOf(w[0]) === 1).map((/** @type {any[]} */ w) => w[0].spc);
	return all.sort((/** @type {number[]} */ s, /** @type {number[]} */ t) => t[0] - s[0] || t[1] - s[1] || t[2] - s[2])[0] ?? null;
}

const randomRuns = run(candidates.map((c) => sheet(c, [])));
{
	let k = 0;
	const seen = new Set();
	candidates.forEach((c, j) => {
		const s = tested(randomRuns[j]);
		// at most one test for each shape: the names of selectors replaced by their kinds
		const shape = c.rules.join('{').replace(/\b[a-z]+\b(?=[^(a-z-]|$)/g, 't');
		if (!s || k === RANDOM || seen.has(shape)) return;
		// a `:not(...)` or `:has(...)` without arguments left is not valid CSS
		if (randomRuns[j].rules.some((/** @type {any} */ r) => r.sel.some((/** @type {string} */ t) => t.includes('()')))) return;
		seen.add(shape);
		cases.push({ ...c, name: `random-${String(k++).padStart(2, '0')}` });
	});
	if (k !== RANDOM) throw new Error(`only ${k} random cases`);
}

const first = run(cases.map((c) => sheet(c, [])));
const sheets = cases.map((c, k) => {
	assertOk(c, first[k]);
	const s = tested(first[k]);
	if (!s) throw new Error(`${c.name}: the rule ${c.rules.join(' { ')} applies to no element`);
	const [a, b, d] = s;
	const lower = d > 0 ? [a, b, d - 1] : b > 0 ? [a, b - 1, 12] : a > 0 ? [a - 1, 12, 12] : null;
	return { spc: s, lowered: lower !== null, ...sheet(c, lower ? [s, lower] : [s]) };
});
const second = run(sheets);

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = second[k];
	assertOk(c, r);
	const expected = r.winners.map((/** @type {any[]} */ w) => w.map((v) => [0, 1, 2, 2][ruleOf(v)]));
	if (expected.length !== elementCount(TREE) + FOREIGN.length) throw new Error(`${c.name}: ${expected.length} elements`);
	// the probe of equal specificity wins everywhere, the lower one not everywhere
	if (expected.some((/** @type {number[]} */ e) => e[0] !== 2)) throw new Error(`${c.name}: the probe of equal specificity does not win`);
	if (!expected.some((/** @type {number[]} */ e) => e[1] === 1)) throw new Error(`${c.name}: the lower probe wins everywhere`);
	files.set(`${c.name}/main.svelte`, `${markup}\n\n<style>\n${sheets[k].text}\n</style>\n`);
	files.set(
		`${c.name}/test.js`,
		`// Generated by tools/lean-packages/17-styling-08.js from the Lean model of styling
// (formal/lean/SvelteStyle/Pkg17Styling08*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';

/** For each element in document order: the values of z-index and order that win the cascade. */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`The effective rule of ${c.rules.join(' { ')} has the specificity (${sheets[k].spc}): a later global rule of that specificity wins${sheets[k].lowered ? ', and one of a lower specificity loses' : ''}; it applies to no element created by {@html ...} unless the selector is global`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: ${JSON.stringify(Array(r.warnings).fill('css_unused_selector'))},

	test({ target, assert, window }) {
		const els = [...target.querySelectorAll('*')];
		const actual = els.map((el) => {
			const style = window.getComputedStyle(el);
			return [Number(style.getPropertyValue('z-index')) || 0, Number(style.getPropertyValue('order')) || 0];
		});
		assert.deepEqual(actual, expected);
	}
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
