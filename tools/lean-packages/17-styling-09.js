#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-09) for the effective style sheet: its at-rules and
 * the rules in them, unused selectors, and keyframes (sec-effective-style-sheet, sec-css-keyframes), from the Lean model
 * (`svelte-model css-sheet`, formal/lean/SvelteStyle/Pkg17Styling09Command.lean), which runs `effSheet`, `readCss` and
 * `pruneU`, the definitions that the theorems of formal/lean/SvelteStyle/Pkg17Styling09*.lean are about.
 *
 * Each case is a page with elements of the component and of others (child components, `{@html ...}`) and a style sheet in
 * which `@` in a block is replaced by a `z-index` of its own. `!` stands before every complex selector that is
 * reported; the script fails if the model does not report exactly these. The test reads the style sheets of the document
 * through the CSSOM and compares with the model: for each declaration, in order, the at-rules around it, the elements of
 * the page that its rule matches, and the keyframes that it refers to; and the list of at-rules with their preludes and the
 * content of keyframes. No generated CSS text and no scoped name is compared: a scoped keyframes name (`*k` in the
 * expected values) only has to differ from `k` and from the other names, and to be the same everywhere.
 * With `acquire`, every element of the page then gets more classes and attributes, and the elements are compared again.
 * `variants` repeats a case with other compile options: with `css: "injected"` the reference takes other ways through its
 * transformation (it cuts selectors, rules and white space out instead of commenting them out), and with `cssHash` the
 * scoped keyframes names have another form.
 *
 * At-rules that no browser keeps (unknown ones, `@-moz-keyframes`) are left out of the comparison (`DROPPED`): only their effect
 * on the rest is observed.
 *
 * Not generated, because the reference differs from the specification and other tests show it (Annex F): keyframes names
 * next to `!important`, a comment or white space before the colon, or inside a string; `@KEYFRAMES`; an unused
 * complex selector with `:global(...)` at the end of a selector list.
 *
 *   node tools/lean-packages/17-styling-09.js           write the tests
 *   node tools/lean-packages/17-styling-09.js --check   compare them with the files, write nothing
 *
 * SVELTE_MODEL_BIN names another svelte-model than formal/lean/.lake/build/bin/svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-09');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- pages: source text, `SvelteStyle.Node` and `DomNode` --------------------------------------------

/** @typedef {{ html: (p: Page) => string, json: (p: Page) => any, dom: (more: string) => any }} El  `dom` runs after `json` */
class Page {
	id = 0;
	/** @type {Map<string, string>} */
	files = new Map();
	/** @param {string} text */
	component(text) {
		for (const [name, t] of this.files) if (t === text) return name;
		const name = `C${this.files.size}`;
		this.files.set(name, text);
		return name;
	}
}
/** `p.a.b`: an element name and classes. @param {string} name */
const parse = (name) => {
	const [tag, ...classes] = name.split('.');
	const cls = classes.length ? classes.join(' ') : null;
	const with_ = (/** @type {string} */ more) => (more ? `${cls === null ? '' : `${cls} `}${more}` : cls);
	return { tag, cls, with_, open: cls === null ? `<${tag}>` : `<${tag} class="${cls}">` };
};
/** An element of the component. @param {string} name @param {...El} kids @returns {El} */
const el = (name, ...kids) => {
	const { tag, cls, open, with_ } = parse(name);
	let own = -1;
	return {
		html: (p) => `${open}${kids.map((k) => k.html(p)).join('')}</${tag}>`,
		json: (p) => {
			own = p.id++;
			const attrs = cls === null ? [] : [{ attr: { name: 'class', v: { text: { s: cls } } } }];
			return { el: { id: own, tag, attrs, kids: kids.map((k) => k.json(p)) } };
		},
		dom: (more) => ({ mk: { tag, cls: with_(more), own, kids: kids.map((k) => k.dom(more)) } })
	};
};
/** An element that is not of the component. @param {string} name @param {...any} kids */
const other = (name, ...kids) => {
	const { tag, open, with_ } = parse(name);
	return {
		text: `${open}${kids.map((k) => k.text).join('')}</${tag}>`,
		/** @param {string} more @returns {any} */
		dom: (more) => ({ mk: { tag, cls: with_(more), own: null, kids: kids.map((k) => k.dom(more)) } })
	};
};
/** A child component that renders `o`. @param {any} o @returns {El} */
const child = (o) => ({ html: (p) => `<${p.component(`${o.text}\n`)} />`, json: () => ({ comp: { kids: [] } }), dom: o.dom });
/** `{@html ...}` that renders `o`. @param {any} o @returns {El} */
const raw = (o) => ({ html: () => `{@html ${JSON.stringify(o.text).replaceAll('\\"', "'")}}`, json: () => 'html', dom: o.dom });

// ---- cases -----------------------------------------------------------------------------------------

const PAGE = () => [
	el('div.x', el('p.a', el('b')), child(other('p.a', other('b'))), raw(other('b'))),
	el('p', el('b')),
	child(other('div.x', other('p')))
];

/** Compile options for a second test of a case, as source text. @type {Record<string, string>} */
const VARIANTS = {
	injected: '{ css: "injected" }',
	hash: '{ cssHash: () => "my_scope" }'
};
/** @type {{ name: string, req: string[], what: string, els: El[], css: string, acquire?: { classes: string, attrs: [string, string][] }, options?: string, variants?: string[] }[]} */
const CASES = [
	{
		name: 'conditional',
		req: ['css.scope.at-rules', 'css.scope.at-rules-other'],
		what: 'rules in @media, @supports, @layer and @container, also nested in each other, are scoped and pruned like the same rules outside of them',
		els: PAGE(),
		css: `
	p { @ }
	.x p, !.u { @ }
	@media (min-width: 1px) {
		p { @ }
		.x p, !.u { @ }
		!.u { @ }
		div > p b { @ }
		:global(p) b { @ }
	}
	@supports (display: grid) {
		p { @ }
		@media print {
			.a b { @ }
			!i { @ }
		}
	}
	@layer one {
		p { @ }
		@layer two { b { @ } }
	}
	@layer { b { @ } }
	@container (min-width: 1px) {
		p { @ }
		!.u { @ }
	}
	@container side (min-width: 2px) {
		.x > p { @ > b { @ } }
	}`
	},
	{
		name: 'conditional-nested',
		variants: ['injected'],
		req: ['css.scope.at-rules'],
		what: 'an at-rule in a rule: its rules are nested rules of that rule and scoped as such, its declarations belong to that rule; and global blocks work in at-rules and around them',
		els: PAGE(),
		css: `
	div {
		@
		@media all {
			p { @ }
			> p { @ }
			& { @ }
			!.u & { @ }
			@supports (display: grid) { &.x b, !i { @ } }
		}
		@container (min-width: 1px) { b { @ } }
		@layer one { :global(b) { @ } }
	}
	!.u { @media all { !p { @ } } }
	@media all {
		:global { p { @ } }
		div :global { b { @ } }
		:global(p) { @ }
	}
	:global {
		@media all { p > b { @ } }
	}
	p :global { @supports (display: grid) { b { @ } } }`
	},
	{
		name: 'at-rules-other',
		variants: ['injected'],
		req: ['css.scope.at-rules-other', 'css.scope.at-rules'],
		what: 'other at-rules keep their names, preludes, content and order, and the rules in them are scoped',
		els: PAGE(),
		css: `
	@import url("other.css") layer(zero) print;
	@namespace svg url("http://www.w3.org/2000/svg");
	@layer three, one;
	@layer two;
	@font-face { font-family: MyFont; src: url("a.woff"); }
	@layer one { p { @ } }
	@page :first { margin: 1cm; }
	@page :left { @top-left { content: "a"; } }
	@property --size { syntax: "*"; inherits: false; }
	@starting-style { p { @ } !.u { @ } }
	@counter-style thumbs { symbols: "a"; system: cyclic; }
	@layer three.sub, two.sub;
	@font-face { font-family: Other; src: url("b.woff"); }
	@media all { @starting-style { .x p { @ } } @layer four; @font-face { font-family: Third; } }
	p { @ }`
	},
	{
		name: 'at-rules-statement',
		variants: ['injected'],
		req: ['css.scope.at-rules-other'],
		what: 'an at-rule without a block in the block of a rule, and unknown at-rules anywhere, do not change the declarations and rules beside them',
		els: PAGE(),
		css: `
	p { @apply --x; @ }
	p { @apply --x, .y !important; @ b { @apply --y; @ } }
	@unknown foo, bar;
	.x p, !.u { @tailwind base; @ @apply --z; > b { @ } }
	@unknown (a) { p { @ } !.u { @ } }
	p { @ @unknown; }
	:global { @apply --x; b { @apply --x; @ } }`
	},
	{
		name: 'unused',
		req: ['css.scope.unused'],
		what: 'an unused complex selector matches no element, not even after the elements have got the classes and attributes that it requires',
		acquire: { classes: 'u v', attrs: [['title', 't'], ['data-n', '1']] },
		els: PAGE(),
		css: `
	!.u { @ }
	!.u, p { @ }
	p, !p.u, .x { @ }
	!div.v p { @ }
	!p.u { !b { @ } }
	p {
		@
		!&.u { @ }
		!.u &, & b { @ }
		!.v { @ }
	}
	p:is(.a, !.u) { @ }
	p:where(!.v, .a) b { @ }
	!p:not(.a).v { @ }
	:global(.v) b { @ }
	!.u :global(b) { @ }
	!p[title] { @ }
	!b[data-n='1'], !.x[title], b { @ }
	p:is(![title], .a, ![data-n]) b { @ }
	:global([title]) b { @ }
	@media all { !.u { @ } }`
	},
	...['external', 'injected'].map((css) => ({
		name: `unused-removal-${css}`,
		req: ['css.scope.unused-removal'],
		what: `removing unused complex selectors at the start, in the middle and at the end of a list, and rules without another selector, changes no other selector, rule or declaration (css: "${css}")`,
		options: css === 'injected' ? VARIANTS.injected : undefined,
		els: PAGE(),
		css: `
	!.u, p { @ }
	p, !.u { @ }
	!.u, !.v, p, !i, !u, b, !.w { @ }
	p, !.u > b, b { @ }
	!.u,p,!.v,b{@}
	!.u[title="a, b */ { }"], p { @ }
	p /* one, two */, /* three */ !.u /* , four */, b { @ }
	!.u /* } */ { @ }
	!.u { @ !p { @ } @media all { @ } }
	p { @ }
	p:is(!.u, .a, !.v) { @ }
	p:is(.a, !.u):where(!.v, .a) b { @ }
	div:has(.u, p) { @ }
	!:is(.u, .v) p { @ }
	.x { !.u, p { @ } !.v { @ } b { @ } }
	@media all { !.u { @ } }
	b { @ }`
	})),
	{
		name: 'keyframes-reference',
		variants: ['injected', 'hash'],
		req: ['css.keyframes.reference', 'css.keyframes.unknown'],
		what: 'references to local keyframes become the scoped name, before and after the at-rule and in every rule; other names stay',
		els: PAGE(),
		css: `
	p { @ animation-name: k; }
	@keyframes k { from { top: 1px; } }
	b { @ animation: 1s k }
	p { @ animation-name: k, other, j,k ,	kk; }
	@media all { p { @ animation: 1s j, k 2s linear infinite; } @keyframes j { to { top: 2px; } } }
	p { b { @ animation-name:k } }
	:global(b) { @ -webkit-animation: k 1s; }
	:global { b { @ -webkit-animation-name: j; } }
	p { @ ANIMATION-NAME: k; }
	p { @ Animation: 3s k ; animation-duration: 4s; }
	p { @ animation-name: K, -k, k-k, k1, j; }
	p { @ animation: 1s other; }
	p { @ animation-name: "other", none; }
	p { @ font-family: k; }`
	},
	{
		name: 'keyframes-global-block',
		variants: ['injected'],
		req: ['css.keyframes.global-block', 'css.keyframes.unknown'],
		what: 'keyframes in a global block keep their names and references to them stay, unless a local at-rule has the same name; -global- is removed everywhere',
		els: PAGE(),
		css: `
	:global {
		@keyframes g { from { top: 1px; } }
		@keyframes both { from { top: 2px; } }
		@keyframes -global-one { from { top: 3px; } }
		@media all { @keyframes deep { from { top: 4px; } } }
		b { @ animation-name: g, both, one, deep; }
	}
	@keyframes both { from { top: 5px; } }
	@keyframes -global-two { from { top: 6px; } }
	p { @ animation-name: g, both, one, two, deep; }
	p { @ animation: g 1s, 2s both; }`
	},
	{
		name: 'keyframes-vendor',
		variants: ['injected'],
		req: ['css.keyframes.vendor', 'css.keyframes.reference', 'css.keyframes.unused-exempt'],
		what: 'vendor-prefixed keyframes at-rules are scoped like @keyframes, references follow, and their selectors are not reported',
		els: PAGE(),
		css: `
	@-webkit-keyframes w { from { top: 1px; } 50%, to { top: 2px; } }
	@-moz-keyframes m { from { top: 1px; } }
	@-o-keyframes o { from { top: 1px; } }
	@-ms-keyframes s { from { top: 1px; } }
	@-webkit-keyframes k { from { top: 3px; } }
	@keyframes k { from { top: 3px; } }
	:global { @-webkit-keyframes g { from { top: 4px; } } }
	@-webkit-keyframes -global-h { from { top: 5px; } }
	p { @ animation-name: w, m, o, s, k, g, h; }`
	},
	{
		name: 'keyframes-exempt',
		variants: ['injected'],
		req: ['css.keyframes.unused-exempt', 'css.keyframes.unknown'],
		what: 'the selectors in keyframes are not reported, and keyframes are kept with their content although no element of the component refers to them',
		els: [child(other('p'))],
		css: `
	@keyframes k { from { top: 1px; left: 2px; } 25%, 75.5% { top: 3px; } to { top: 4px; } }
	@keyframes j { 0% { top: 5px; } 100% { top: 6px; } }
	@media all { @keyframes i { from { top: 7px; } } }
	@layer one { @supports (display: grid) { @keyframes h { to { top: 8px; } } } }
	!p { @ animation: 1s k; }
	@keyframes -global-g { from { top: 9px; } }`
	}
];

// ---- the model ------------------------------------------------------------------------------------

const HASH = 'S';
/** At-rules that the CSSOM does not have. */
const DROPPED = new Set(['unknown', 'apply', 'tailwind', '-moz-keyframes', '-o-keyframes', '-ms-keyframes']);
/** At-rules with descriptors in their block. */
const DESCRIPTORS = new Set(['font-face', 'page', 'property', 'counter-style']);
/** At-rules with one declaration in an at-rule of `DESCRIPTORS`: a part of the text of its block. */
const PARTS = new Set(['top-left']);
const isKf = (/** @type {string} */ name) => /^(-webkit-)?keyframes$/.test(name);

const cases = CASES.flatMap((c) => [
	c,
	...(c.variants ?? []).map((v) => ({ ...c, name: `${c.name}-${v}`, what: `${c.what} (compile options ${VARIANTS[v]})`, options: VARIANTS[v] }))
]).map((c) => {
	let n = 0;
	// `@` alone is a declaration of its own
	const css = `${c.css.replace(/@(?![\w-])/g, () => `z-index: ${++n};`)}\n`;
	/** @type {number[]} */
	const marks = [];
	let sheet = '';
	for (let i = 0; i < css.length; i++) {
		if (css[i] === '!' && !css.startsWith('!important', i)) marks.push(sheet.length);
		else sheet += css[i];
	}
	const page = new Page();
	const markup = c.els.map((e) => e.html(page)).join('\n');
	const template = c.els.map((e) => e.json(page));
	const mk = (/** @type {string} */ tag, /** @type {any[]} */ kids) => ({ mk: { tag, cls: null, own: null, kids } });
	const dom = (/** @type {string} */ more) => mk('html', [mk('body', [mk('main', c.els.map((e) => e.dom(more)))])]);
	const doms = [dom(''), ...(c.acquire ? [dom(c.acquire.classes)] : [])];
	return { ...c, sheet, marks, markup, template, doms, components: page.files };
});
/** @type {any[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-sheet'], {
		input: JSON.stringify(cases.map((c) => ({ content: c.sheet, template: c.template, doms: c.doms, gains: c.acquire ? [[], c.acquire.attrs] : [], hash: HASH }))),
		encoding: 'utf8',
		maxBuffer: 1 << 28
	})
);

/** A keyframes name of the model, `*k` for the scoped name of `k`. @param {string} name */
const marked = (name) => (name.startsWith(`svelte-${HASH}-`) ? `*${name.slice(`svelte-${HASH}-`.length)}` : name);
/** The names in a value of `animation-name` or, with one name in each part, of `animation`. @param {string} value */
const names = (value) =>
	value.split(',').map((part) => {
		const words = part.trim().split(/\s+/).filter((w) => !/^(\d+s|linear|infinite)$/.test(w));
		if (words.length !== 1) throw new Error(`not one name in ${JSON.stringify(part)}`);
		return marked(words[0]);
	});

// ---- the tests ------------------------------------------------------------------------------------

const HEADER = `// Generated by tools/lean-packages/17-styling-09.js from the Lean model of the effective style sheet
// (formal/lean/SvelteStyle/Pkg17Styling09*.lean, Annex D.8). Do not edit: regenerate.
`;

/** @type {Map<string, string>} */
const files = new Map();
files.set(
	'_lib/sheet.js',
	`${HEADER}
/** @typedef {{ around: string[], decl: string, names: string[], els: Element[] }} Rule */

/** The at-rule and its prelude, as the CSSOM gives them. @param {any} rule */
const label = (rule) => rule.cssText.split(/[{;]/)[0].trim();
/** The text of a block. @param {string} text */
const body = (text) => text.slice(text.indexOf('{') + 1, text.lastIndexOf('}')).trim();

/**
 * Reads the style sheets of the document: \`rules\`, for each rule with a \`z-index\`, in order, the at-rules around it, this
 * declaration, the keyframes names of its animation, and the elements that it matches; and \`ats\`, the at-rules in
 * order, with the content of those that have no rules, and of keyframes.
 * @param {Document} document
 * @param {Element[]} elements
 */
export function read(document, elements) {
	/** @type {Rule[]} */
	const rules = [];
	/** @type {string[][]} */
	const ats = [];
	/** @param {any} list @param {string[]} around @param {string | null} parent */
	const walk = (list, around, parent) => {
		for (const rule of list) {
			const kind = rule.constructor.name;
			if (kind === 'CSSStyleRule' || kind === 'CSSNestedDeclarations') {
				// a nested selector has its & in the CSSOM, also where it is implied
				const selector =
					kind === 'CSSNestedDeclarations' ? parent : parent ? rule.selectorText.replaceAll('&', \`:is(\${parent})\`) : rule.selectorText;
				const z = rule.style.getPropertyValue('z-index');
				if (z) {
					const names = rule.style.getPropertyValue('animation-name');
					rules.push({ around, decl: z, names: names ? names.split(', ') : [], els: elements.filter((el) => el.matches(selector)) });
				}
				if (rule.cssRules) walk(rule.cssRules, around, selector);
			} else if (kind === 'CSSKeyframesRule') {
				ats.push(['@keyframes', rule.name, ...[...rule.cssRules].map((r) => \`\${r.keyText} { \${r.style.cssText} }\`)]);
			} else if (rule.cssRules && kind !== 'CSSPageRule') {
				ats.push([label(rule)]);
				walk(rule.cssRules, [...around, label(rule)], parent);
			} else {
				ats.push(rule.cssText.includes('{') ? [label(rule), body(rule.cssText)] : [label(rule)]);
			}
		}
	};
	for (const sheet of document.styleSheets) walk(sheet.cssRules, [], null);
	return { rules, ats };
}

/**
 * Compares what \`read\` gives with the model. A name \`*k\` stands for the scoped keyframes name of \`k\`.
 * @param {import('node:assert/strict')} assert
 * @param {Element} target
 * @param {{ rules: [string[], string, string[], number[]][], ats: string[][], acquire?: { classes: string, attrs: [string, string][] }, after?: number[][] }} expected
 */
export function compare(assert, target, expected) {
	const document = target.ownerDocument;
	const elements = [...target.querySelectorAll('*')];
	const { rules, ats } = read(document, elements);
	/** The scoped name of each local name, as it is first seen. @type {Map<string, string>} */
	const scoped = new Map();
	/** The name \`found\` as the model writes it, if it can stand for \`name\`. @param {string} found @param {string | undefined} name */
	const shown = (found, name) => {
		if (name?.[0] !== '*') return found;
		const k = name.slice(1);
		if (!scoped.has(k) && found !== k && ![...scoped.values()].includes(found)) scoped.set(k, found);
		return scoped.get(k) === found ? name : found;
	};
	/** The number of the elements. @param {Rule[]} l */
	const where = (l) => l.map((r) => r.els.map((el) => elements.indexOf(el)));
	assert.deepEqual(
		ats.map((a, i) => (a[0] === '@keyframes' ? [a[0], shown(a[1], expected.ats[i]?.[1]), ...a.slice(2)] : a)),
		expected.ats
	);
	const found = where(rules);
	assert.deepEqual(
		rules.map((r, i) => [r.around, r.decl, r.names.map((name, j) => shown(name, expected.rules[i]?.[2][j])), found[i]]),
		expected.rules
	);
	if (expected.acquire) {
		for (const el of elements) {
			el.classList.add(...expected.acquire.classes.split(' '));
			for (const [name, value] of expected.acquire.attrs) el.setAttribute(name, value);
		}
		assert.deepEqual(where(read(document, elements).rules), expected.after);
	}
}
`
);

cases.forEach((c, i) => {
	const r = results[i];
	const fail = (/** @type {string} */ why) => {
		throw new Error(`${c.name}: ${why}: ${JSON.stringify(r, null, 1)}`);
	};
	if (r.syntaxError || !r.parsed || r.errors.length) fail('not a style sheet of the model');
	if (JSON.stringify(r.warnings) !== JSON.stringify(c.marks)) {
		const at = (/** @type {number[]} */ l) => l.map((n) => JSON.stringify(c.sheet.slice(n, n + 12))).join(' ');
		fail(`the model reports ${at(r.warnings)} and the marks are at ${at(c.marks)}`);
	}
	const label = (/** @type {string[]} */ [name, prelude]) => `@${name}${prelude ? ` ${prelude}` : ''}`;
	/** @type {any[]} */
	const rules = [];
	/** @type {number[][]} */
	const after = [];
	/** The declarations of the at-rules with descriptors, in order. @type {Map<string, string[]>} */
	const descriptors = new Map();
	for (const d of r.decls) {
		const last = d.around.at(-1);
		if (d.around.some((/** @type {string[]} */ a) => DROPPED.has(a[0]))) continue;
		if (last && PARTS.has(last[0])) {
			const l = label(d.around.at(-2));
			descriptors.set(l, [...(descriptors.get(l) ?? []), `${label(last)} { ${d.prop}: ${d.value}; }`]);
		} else if (last && DESCRIPTORS.has(last[0])) {
			const l = label(last);
			descriptors.set(l, [...(descriptors.get(l) ?? []), `${d.prop}: ${d.value};`]);
		} else if (d.prop === 'z-index') {
			const els = d.applies.map((/** @type {number[]} */ a) => a.filter((n) => n > 2).map((n) => n - 3));
			rules.push([d.around.map(label), d.value, [], els[0]]);
			if (c.acquire) after.push(els[1]);
		} else if (/^(-webkit-)?animation(-name)?$/i.test(d.prop)) {
			// it follows the `z-index` of its rule
			rules.at(-1)[2] = names(d.value);
		} else if (d.prop !== 'animation-duration' && d.prop !== 'font-family') fail(`a declaration that the test does not read: ${d.prop}`);
	}
	/** @type {string[][]} */
	const ats = [];
	/** How many at-rules of each label with descriptors have been listed. */
	const seen = new Map();
	for (const a of r.ats) {
		if (DROPPED.has(a.name) || PARTS.has(a.name)) continue;
		if (isKf(a.name)) {
			const key = (/** @type {string} */ s) => s.split(', ').map((x) => (x === 'from' ? '0%' : x === 'to' ? '100%' : x)).join(', ');
			ats.push([
				'@keyframes',
				marked(a.prelude),
				...a.frames.map((/** @type {any} */ f) => `${key(f.sel)} { ${f.decls.map((/** @type {string[]} */ [p, v]) => `${p}: ${v};`).join(' ')} }`)
			]);
			continue;
		}
		const l = label([a.name, a.prelude]);
		if (!DESCRIPTORS.has(a.name)) {
			ats.push([l]);
			continue;
		}
		// several `@font-face` have the same label: each has one `font-family`, which comes first
		const all = descriptors.get(l) ?? [];
		const starts = all.flatMap((d, n) => (n === 0 || (a.name === 'font-face' && d.startsWith('font-family:')) ? [n] : []));
		const k = seen.get(l) ?? 0;
		seen.set(l, k + 1);
		ats.push([l, all.slice(starts[k], starts[k + 1]).join(' ')]);
	}
	if (rules.some((x) => new Set(x[3]).size !== x[3].length)) fail('an element twice');

	const script = c.components.size
		? `<script>\n${[...c.components.keys()].map((n) => `\timport ${n} from './${n}.svelte';`).join('\n')}\n</script>\n\n`
		: '';
	files.set(`${c.name}/main.svelte`, `${script}${c.markup}\n\n<style>${c.sheet}</style>\n`);
	for (const [n, text] of c.components) files.set(`${c.name}/${n}.svelte`, text);
	const list = (/** @type {any[]} */ l) => (l.length ? `[\n${l.map((x) => `\t\t${JSON.stringify(x)}`).join(',\n')}\n\t]` : '[]');
	const acquire = c.acquire
		? `,\n\t/** Classes and attributes that every element of the page then gets, and the elements of each rule after that. */\n\t/** @type {{ classes: string, attrs: [string, string][] }} */\n\tacquire: ${JSON.stringify(c.acquire)},\n\tafter: ${list(after)}`
		: '';
	files.set(
		`${c.name}/test.js`,
		`${HEADER}import { defineTest } from '#harness';
import { compare } from '../_lib/sheet.js';

const expected = {
	/** For each rule, in order: the at-rules around it, its z-index, the keyframes that it refers to (*k: the scoped name of k),
	 *  and the elements of the page that it matches, in document order from 0. @type {[string[], string, string[], number[]][]} */
	rules: ${list(rules)},
	/** The at-rules in order. @type {string[][]} */
	ats: ${list(ats)}${acquire}
};

export default defineTest({
	spec: ${JSON.stringify(c.req)},
	description: ${JSON.stringify(`${c.what[0].toUpperCase()}${c.what.slice(1)} (client and hydrate only: server rendering has no style sheet in the document)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],${c.options ? `\n\tcompileOptions: ${c.options},` : ''}
	warnings: ${JSON.stringify(c.marks.map(() => 'css_unused_selector'))},

	test({ target, assert }) {
		compare(assert, target, expected);
	}
});
`
	);
});

if (check) {
	/** @type {string[]} */
	const problems = [];
	const found = fs.existsSync(OUT)
		? fs
				.readdirSync(OUT, { recursive: true, withFileTypes: true })
				.filter((e) => e.isFile())
				.map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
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
