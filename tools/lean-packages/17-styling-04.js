#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-17-styling-04) for the analysis of simple
 * selectors (sec-relativeselectormightapply, sec-attributemightmatch) from the Lean model
 * (`svelte-model css-simple`, formal/lean/SvelteStyle/Pkg17Styling04Command.lean), which runs
 * `pruneSimple`, the definition that the theorems of formal/lean/SvelteStyle/Pkg17Styling04*.lean are
 * about.
 *
 * Each family is one small template with the selectors that might match one of its elements (`used`) and
 * selectors that match none (`unused`). They go to two tests, `<family>-used`, which expects no warning, and
 * `<family>-unused`, which expects one warning per selector: so a selector that changes sides makes exactly
 * one test fail, and two such changes cannot hide each other. The model decides the sides; the script fails if
 * it disagrees with the lists, or if a style sheet does not satisfy the hypotheses of the theorem
 * `prune_simple` (`plain`). With `applied`, the `-used` test also mounts the component and compares, for
 * every element, the scope and the properties that the rules give it with those of the model.
 *
 * Not generated, because the reference is known to be wrong there: attributes whose values the reference
 * compares with another case-sensitivity than the HTML Standard, such as `lang` and `role`
 * (sec-annex-f-css-attr-case); a spread attribute after an attribute of the same name
 * (sec-annex-f-css-spread-after); falsy literals other than `''` on the left of `&&`
 * (sec-annex-f-css-gather-falsy); a `class` or `style` attribute without a value before a `class:` or
 * `style:` directive; a selector that writes the name of a `bind:` directive in another letter case, or a
 * `bind:` directive after an attribute whose name differs from it only in letter case; the flags `I` and
 * `S` in upper case; and names or values that contain U+212A KELVIN SIGN (reported by the package).
 *
 *   node tools/lean-packages/17-styling-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-17-styling-04');
const BIN = path.resolve(process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model'));
const check = process.argv.includes('--check');

// ---- expressions: source text, form for Gather (`SvelteStyle.GExpr`), value at runtime -------------

/** @typedef {{ js: string, g: any, val: any }} Ex */
/** The values of literals that are not strings. @type {Record<string, any>} */
const LITERALS = { '%3': { num: { s: '3' } }, '%0': { num: { s: '0' } }, '%false': { bool: { b: false } }, '%null': 'null' };
/** @param {string} s @returns {Ex} */
const str = (s) => ({ js: `'${s}'`, g: { lit: { s } }, val: s });
/** @param {number | boolean | null} v @returns {Ex} */
const prim = (v) => ({ js: String(v), g: { lit: { s: `%${v}` } }, val: v });
/** An expression that Gather does not know: a variable. @param {string} js @param {any} val @returns {Ex} */
const other = (js, val) => ({ js, g: 'other', val });
/** The variables of the script. */
const yes = other('yes', true);
const no = other('no', false);
const word = other('word', 'w');
/** @param {Ex} t @param {Ex} a @param {Ex} b @returns {Ex} */
const cond = (t, a, b) => ({ js: `(${t.js} ? ${a.js} : ${b.js})`, g: { cond: { a: a.g, b: b.g } }, val: t.val ? a.val : b.val });
/** @param {Ex} a @param {Ex} b @returns {Ex} */
const and = (a, b) => ({ js: `(${a.js} && ${b.js})`, g: { and_: { a: a.g, b: b.g } }, val: a.val && b.val });
/** @param {Ex} a @param {Ex} b @returns {Ex} */
const or = (a, b) => ({ js: `(${a.js} || ${b.js})`, g: { or_: { a: a.g, b: b.g } }, val: a.val || b.val });
/** @param {Ex} a @param {Ex} b @returns {Ex} */
const co = (a, b) => ({ js: `(${a.js} ?? ${b.js})`, g: { or_: { a: a.g, b: b.g } }, val: a.val ?? b.val });
/** @param {...Ex} xs @returns {Ex} */
const arr = (...xs) => ({ js: `[${xs.map((x) => x.js).join(', ')}]`, g: { arr: { xs: xs.map((x) => x.g) } }, val: xs.map((x) => x.val) });
/** @param {[string, Ex][]} ps property keys as they are written @returns {Ex} */
const obj = (...ps) => {
	const known = ps.every(([k]) => !/^\[|^\.\.\./.test(k));
	const keys = ps.map(([k]) => k.replace(/^'(.*)'$/, '$1'));
	return {
		js: `{ ${ps.map(([k, v]) => (k.startsWith('...') ? k : `${k}: ${v.js}`)).join(', ')} }`,
		g: { obj: { keys: known ? keys : null } },
		val: Object.fromEntries(ps.map(([, v], i) => [keys[i], v.val]))
	};
};
/** The class string of a value (sec-class-attribute-runtime). @param {any} v @returns {string} */
const clsx = (v) =>
	typeof v === 'string' || typeof v === 'number'
		? String(v || '')
		: Array.isArray(v)
			? v.map(clsx).filter(Boolean).join(' ')
			: v && typeof v === 'object'
				? Object.keys(v).filter((k) => v[k]).join(' ')
				: '';

// ---- elements: source text and `SvelteStyle.Node` --------------------------------------------------

/** @typedef {{ html: string, json: any }} At */
/** @typedef {{ html: () => string, json: () => any }} El */
/** @param {string} name @param {string | null | Ex | (string | Ex)[]} [v] text, nothing, an expression, or chunks @returns {At} */
const at = (name, v) => {
	if (v === undefined || v === null) return { html: name, json: { attr: { name, v: 'none' } } };
	if (typeof v === 'string') return { html: `${name}="${v}"`, json: { attr: { name, v: { text: { s: v } } } } };
	const cs = Array.isArray(v) ? v : [v];
	const text = cs.map((c) => (typeof c === 'string' ? c : `{${c.js}}`)).join('');
	const single = cs.length === 1 && name === 'class'; // an array or object is joined, another value converted
	const json = cs.map((c) => (typeof c === 'string' ? { text: { s: c } } : { expr: { g: c.g, rt: single && typeof c.val === 'object' ? clsx(c.val) : String(c.val) } }));
	return { html: `${name}=${Array.isArray(v) ? `"${text}"` : text}`, json: { attr: { name, v: { chunks: { cs: json } } } } };
};
/** @param {string} name @param {Ex} v @returns {At} */
const cls = (name, v) => ({ html: `class:${name}={${v.js}}`, json: { classDir: { name, on: !!v.val } } });
/** @param {string} name @returns {At} */
const sty = (name) => ({ html: `style:${name}="red"`, json: { styleDir: { name } } });
/** @param {string} name @returns {At} */
const bind = (name) => ({ html: `bind:${name}={state}`, json: { bind: { name } } });
/** @param {string} js @param {[string, string][]} rt the attributes that it sets @returns {At} */
const spread = (js, rt) => ({ html: `{...${js}}`, json: { spread: { rt } } });
let nextElement = 0;
/** @param {string} tag @param {At[]} [attrs] @param {El[]} [kids] @returns {El} */
const el = (tag, attrs = [], kids = []) => ({
	html: () =>
		`<${tag}${attrs.map((a) => ` ${a.html}`).join('')}${tag === 'input' ? ' />' : `>${kids.map((k) => k.html()).join('') || 'x'}</${tag}>`}`,
	json: () => ({ el: { id: nextElement++, tag, attrs: attrs.map((a) => a.json), kids: kids.length ? kids.map((k) => k.json()) : ['text'] } })
});
/** `<svelte:element this={tag}>`, the tag unknown to the analysis. @param {string} tag @param {At[]} [attrs] @returns {El} */
const dyn = (tag, attrs = []) => ({
	html: () => `<svelte:element this={tags.${tag}}${attrs.map((a) => ` ${a.html}`).join('')}>x</svelte:element>`,
	json: () => ({ dyn: { id: nextElement++, rt: tag, attrs: attrs.map((a) => a.json), kids: ['text'] } })
});

const SCRIPT = {
	yes: "const yes = Date.now() > 0;",
	no: "const no = Date.now() < 0;",
	word: "const word = Date.now() > 0 ? 'w' : '';",
	tags: "const tags = { p: 'p' };",
	attrs: "const attrs = { id: 'z', class: 'z', title: 'z' };",
	state: "let state = $state('z');"
};

// ---- families --------------------------------------------------------------------------------------

/** @type {{ name: string, req: string, applied?: boolean, els: El[], used: string[], unused: string[] }[]} */
const FAMILIES = [
	{
		name: 'type',
		req: 'css.analysis.type',
		applied: true,
		els: [el('div', [], [el('p')]), el('my-el')],
		used: ['p', 'P', 'DiV', 'MY-el', '*'],
		unused: ['q', 'pp', 'di', 'my', 'p.a']
	},
	{
		// a prefix that is not declared matches nothing in a browser, but the analysis ignores it
		name: 'type-namespace',
		req: 'css.analysis.type',
		els: [el('p')],
		used: ['svg|p', '*|P', 'svg|*'],
		unused: ['svg|q', '*|q']
	},
	{
		name: 'type-dynamic',
		req: 'css.analysis.type',
		els: [dyn('p', [at('id', 'i')])],
		used: ['q', 'p', '*', 'q#i'],
		unused: ['q#j', 'p.a']
	},
	{
		name: 'class-static',
		req: 'css.analysis.class-static',
		applied: true,
		els: [el('p', [at('class', ' a  b-c\td ')]), el('q', [at('class')]), el('b')],
		used: ['.a', '.b-c', '.d', '.d.a', 'p.a'],
		unused: ['.b', '.c', '.A', '.b-', '.a-b', '.a.b', 'q.a', 'b.a']
	},
	{
		name: 'class-dynamic',
		req: 'css.analysis.class-dynamic',
		applied: true,
		els: [el('p', [at('class', ['a ', cond(yes, str('b'), str('d e')), ' f', cond(no, str('-g'), str('')), 'h i'])])],
		used: ['.a', '.b', '.d', '.e', '.f-gh', '.fh', '.i', '.a.b.i'],
		unused: ['.f', '.h', '.ab', '.bf', '.de', '.ef', '.-gh', '.-g']
	},
	{
		name: 'class-unknown',
		req: 'css.analysis.class-dynamic',
		els: [el('p', [at('class', word)]), el('q', [at('class', ['a ', word])]), el('b', [at('class', cond(yes, str('b'), word))]), el('i', [at('class', 'a')])],
		used: ['p.z', 'q.z', 'b.z'],
		unused: ['i.z']
	},
	{
		name: 'class-directive',
		req: 'css.analysis.class-directive',
		applied: true,
		els: [
			el('p', [cls('x', yes)]),
			el('q', [at('class', 'a'), cls('x', no), cls('y', yes)]),
			el('b', [cls('x', yes), at('class', cond(yes, str('b'), str('c')))]),
			el('i', [cls('x', yes), at('class')])
		],
		used: ['p.x', 'q.x', 'q.y', 'q.a.y', 'b.x', 'b.b.x', 'i.x', '[class~="x"]', 'q[class="q"]'],
		unused: ['p.y', 'p.X', 'p.xx', 'q.b', 'b.y', 'i.y', 'p[class~="y"]']
	},
	{
		name: 'class-array',
		req: 'css.analysis.class-object-array',
		applied: true,
		els: [
			el('p', [
				at(
					'class',
					arr(
						str('a'),
						and(yes, str('b')),
						arr(cond(no, str('c'), str('d e'))),
						obj(['f', yes], ["'g h'", yes], ['3', no]),
						or(str('i'), str('j')),
						co(str('k'), str('l')),
						and(prim(0), str('m')),
						and(prim(false), str('n')),
						and(str('o'), str('q')),
						and(no, obj(['r', yes])),
						prim(3)
					)
				)
			])
		],
		used: ['.a', '.b', '.c', '.d.e', '.f', '.g', '.h', '.\\33 ', '.i', '.j', '.k', '.l', '.m', '.n', '.q', '.r'],
		unused: ['.false', '.\\30 ', '.NaN', '.o', '.gh', '.de', '.true', '.z']
	},
	{
		name: 'class-object',
		req: 'css.analysis.class-object-array',
		applied: true,
		els: [el('p', [at('class', obj(['a', yes], ["'b c'", yes], ['d', no]))])],
		used: ['.a', '.b', '.c', '.d', '.a.b.d'],
		unused: ['.bc', '.false', '.yes', '.z']
	},
	{
		name: 'class-array-unknown',
		req: 'css.analysis.class-object-array',
		els: [
			el('p', [at('class', arr(str('a'), word))]),
			el('q', [at('class', obj(['a', yes], ['[word]', yes]))]),
			el('b', [at('class', obj(['a', yes], ['...attrs', yes]))]),
			el('i', [at('class', arr(arr(and(word, word))))]),
			el('u', [at('class', arr())]),
			el('s', [at('title', obj(['a', yes]))])
		],
		used: ['p.z', 'q.z', 'b.z', 'i.z', 's[title="z"]'],
		unused: ['u.z', 's.a']
	},
	{
		name: 'falsy-unknown',
		req: 'css.analysis.attribute-values-falsy',
		applied: true,
		els: [el('p', [at('title', and(no, str('x')))]), el('q', [at('class', and(no, str('x')))])],
		used: ['[title="x"]', '[title="false"]', '[title="0"]', '[title="NaN"]', '[title=""]', '[title]', 'q.x', 'q.false', 'q.\\30 ', 'q.NaN'],
		unused: ['[title="true"]', '[title="null"]', '[title="undefined"]', '[title="y"]', 'q.true', 'q.null', 'q.undefined', 'q.y']
	},
	{
		name: 'falsy-known',
		req: 'css.analysis.attribute-values-falsy',
		els: [
			el('p', [at('title', and(str(''), str('x')))]),
			el('q', [at('title', cond(yes, str('y'), and(cond(yes, str(''), str('t')), str('x'))))]),
			el('b', [at('title', and(str('t'), str('x')))]),
			el('i', [at('title', and(prim(null), str('x')))]),
			el('u', [at('title', or(and(no, str('x')), str('y')))])
		],
		used: ['p[title=""]', 'p[title="x"]', 'q[title=""]', 'q[title="x"]', 'q[title="y"]', 'b[title="x"]', 'i[title="x"]', 'u[title="0"]', 'u[title="y"]'],
		unused: ['p[title="false"]', 'q[title="t"]', 'q[title="0"]', 'b[title="t"]', 'b[title=""]', 'i[title="null"]', 'i[title=""]']
	},
	{
		name: 'spread',
		req: 'css.analysis.spread',
		applied: true,
		els: [el('p', [spread('attrs', [['id', 'z'], ['class', 'z'], ['title', 'z']])]), el('q', [at('id', 'a')])],
		used: ['p#z', 'p.z', 'p[title]', 'p[title="z"]', 'p[data-x$="y" s]', 'p#y.y'],
		unused: ['q#z', 'q.z', 'q[title]', 'b#z']
	},
	{
		name: 'spread-place',
		req: 'css.analysis.spread',
		els: [
			el('p', [spread('attrs', []), at('id', 'a'), at('class', 'a'), at('title')]),
			el('q', [at('class', 'a'), at('lang', 'en'), cls('b', yes), spread('attrs', [])])
		],
		used: ['p#z', 'p.z', 'p[title="z"]', 'q#z', 'q.z', 'q[title="z"]', 'q[class="z"]'],
		unused: ['b.z']
	},
	{
		name: 'id',
		req: 'css.analysis.id',
		applied: true,
		els: [el('p', [at('id', 'a b')]), el('q', [at('id', cond(yes, str('c'), str('d')))]), el('b', [at('id', ['e', cond(yes, str('1'), str('2'))])]), el('i')],
		used: ['#a\\ b', '#c', '#d', 'q#c', '#e1', '#e2'],
		unused: ['#a', '#b', '#A\\ b', '#cd', 'p#c', '#e', '#\\31 ', 'i#c']
	},
	{
		name: 'id-unknown',
		req: 'css.analysis.id',
		els: [el('p', [at('id', word)]), el('q', [at('id')]), el('b', [at('class', 'z'), at('title', 'z')])],
		used: ['p#z', 'p#y'],
		unused: ['q#z', 'b#z']
	},
	{
		name: 'attribute-matchers',
		req: 'css.analysis.attribute',
		applied: true,
		els: [el('p', [at('title', 'ab cd-e')]), el('q', [at('data-l', 'en-US'), at('data-e', '')])],
		used: [
			'[title]',
			'[TITLE]',
			'[title="ab cd-e"]',
			'[title~="ab"]',
			'[title~="cd-e"]',
			'[title^="ab c"]',
			'[title$="-e"]',
			'[title*="b c"]',
			'[data-l|="en"]',
			'[data-l|="en-US"]',
			'[data-e=""]'
		],
		unused: [
			'[title="ab"]',
			'[title~="cd"]',
			'[title~="b"]',
			'[title^="b"]',
			'[title$="d"]',
			'[title*="bc"]',
			'[title|="ab"]',
			'[data-l|="e"]',
			'[data-l|="en-"]',
			'[data-e="x"]',
			'[data-e^="x"]',
			'[titl]',
			'q[title]'
		]
	},
	{
		name: 'attribute-boolean',
		req: 'css.analysis.attribute',
		applied: true,
		els: [el('p', [at('data-b'), at('title', 'x')])],
		used: ['[data-b]', '[DATA-b]'],
		unused: ['[data-b=""]', '[data-b="data-b"]', '[data-b^=""]', '[data-b*="x"]', '[data-b~=""]']
	},
	{
		name: 'attribute-dynamic',
		req: 'css.analysis.attribute',
		applied: true,
		els: [el('p', [at('title', ['a', cond(yes, str('b'), str('c'))])]), el('q', [at('title', word)])],
		used: ['p[title="ab"]', 'p[title="ac"]', 'p[title$="c"]', 'p[title^="a"]', 'q[title]', 'q[title="w"]', 'q[title$="z"]'],
		unused: ['p[title="a"]', 'p[title="abc"]', 'p[title$="a"]']
	},
	{
		name: 'attribute-case',
		req: 'css.analysis.attribute-case',
		applied: true,
		els: [el('p', [at('data-t', 'Ab')]), el('q', [at('type', 'Button'), at('dir', 'LTR')])],
		used: ['[data-t="aB" i]', '[data-t^="a" i]', '[data-t="Ab" s]', '[type="BUTTON"]', '[TYPE="button"]', '[type$="ON" i]', '[type="Button" s]', '[dir="ltr"]'],
		unused: ['[data-t="ab"]', '[data-t^="a" s]', '[data-t="b" i]', '[type="button" s]', '[TYPE="BUTTON" s]', '[type="ltr"]']
	},
	{
		name: 'attribute-open',
		req: 'css.analysis.attribute-open',
		els: [el('details', [at('id', 'i')]), el('dialog'), el('p')],
		used: ['details[open]', 'details#i[open]', 'details[OPEN]', 'details[open=""]', 'details[open^="x" i]', 'dialog[open]', 'dialog[open="y" s]'],
		unused: ['p[open]', 'details[opened]', 'dialog[title]', 'dialog#i[open]']
	},
	{
		name: 'attribute-bind',
		req: 'css.analysis.attribute-directives',
		els: [el('input', [at('title', 'a'), bind('value')]), el('p'), el('input', [bind('value'), at('VALUE', 'a'), at('title', 'b')])],
		used: ['input[value]', 'input[value="q"]', 'input[value^="q" s]', 'input[title="a"][value~="q"]', '[title="b"][value="q"]'],
		unused: ['input[title="z"]', 'input[checked]', 'p[value]', 'input#z']
	},
	{
		name: 'attribute-style',
		req: 'css.analysis.attribute-directives',
		els: [el('p', [sty('color')]), el('q', [at('style', 'top: 0'), sty('color')]), el('b', [sty('color'), at('style', 'top: 0')]), el('i', [at('style', 'top: 0')])],
		used: ['p[style]', 'p[style*="red"]', 'p[STYLE="q" i]', 'q[style*="red"]', 'b[style*="red"]', 'i[style="top: 0"]'],
		unused: ['i[style*="red"]', 'p[color]', 'p[class]']
	},
	{
		name: 'pseudo',
		req: 'css.analysis.pseudo',
		els: [el('p', [at('class', 'a')])],
		used: [
			':hover',
			'p:hover',
			'.a:focus:not-a-known-one',
			':first-child.a',
			'p:nth-child(2n + 1)',
			'p:nth-child(2n of .z)',
			'p:dir(rtl)',
			'p:lang(en, fr)',
			'p:host-context(.z)',
			'p::before',
			'::selection',
			'p::slotted(.z)',
			'.a:hover::after'
		],
		unused: ['q:hover', '.z:first-child', ':hover.z', 'q:nth-child(2n of p)', 'q:lang(en)', '.z::before', 'q::slotted(p)', 'p:hover[title]::after']
	}
];

// ---- the model ------------------------------------------------------------------------------------

/** Properties whose computed value jsdom gives as declared, none of them inherited. @type {[string, string][]} */
const PROPS = [
	['border-top-style', 'dotted'],
	['border-right-style', 'dotted'],
	['border-bottom-style', 'dotted'],
	['border-left-style', 'dotted'],
	['float', 'left'],
	['clear', 'both'],
	['position', 'relative'],
	['table-layout', 'fixed'],
	['vertical-align', 'top'],
	['z-index', '3'],
	['margin-top', '3px'],
	['margin-right', '3px'],
	['margin-bottom', '3px'],
	['margin-left', '3px'],
	['padding-top', '3px'],
	['padding-right', '3px']
];

/** @type {{ name: string, req: string, side: string, applied: boolean, sels: string[], sheet: string, markup: string, template: any[] }[]} */
const cases = [];
for (const f of FAMILIES) {
	for (const side of ['used', 'unused']) {
		const sels = side === 'used' ? f.used : f.unused;
		const applied = side === 'used' && !!f.applied;
		if (applied && sels.length > PROPS.length) throw new Error(`${f.name}: more selectors than properties`);
		const rules = sels.map((s, k) => `\t${s} { ${applied ? PROPS[k].join(': ') : 'color: red'}; }`);
		// `.probe` shows which elements bear the scope
		const els = applied ? [...f.els, el('i', [at('class', 'probe')])] : f.els;
		if (applied) rules.push('\t.probe { outline-style: dotted; }');
		nextElement = 0;
		cases.push({
			name: `${f.name}-${side}`,
			req: f.req,
			side,
			applied,
			sels,
			sheet: `\n${rules.join('\n')}\n`,
			markup: els.map((e) => e.html()).join('\n'),
			template: els.map((e) => e.json())
		});
	}
}
const literals = Object.entries(LITERALS);
/** @type {any[]} */
const results = JSON.parse(
	execFileSync(BIN, ['css-simple'], {
		input: JSON.stringify(cases.map((c) => ({ content: c.sheet, template: c.template, literals }))),
		encoding: 'utf8'
	})
);

// ---- the tests ------------------------------------------------------------------------------------

/** @type {Map<string, string>} */
const files = new Map();
cases.forEach((c, k) => {
	const r = results[k];
	if (r.syntaxError || !r.plain || r.analysis.errors.length) throw new Error(`${c.name}: the model says ${JSON.stringify(r)}`);
	const used = r.used.slice(0, c.sels.length);
	const wrong = c.sels.filter((_, i) => used[i] !== (c.side === 'used'));
	if (wrong.length) throw new Error(`${c.name}: the model disagrees on ${wrong.join(', ')}`);
	const warnings = Array(r.analysis.warnings).fill('css_unused_selector');
	if (warnings.length !== (c.side === 'used' ? 0 : c.sels.length)) throw new Error(`${c.name}: ${warnings.length} warnings`);
	const script = Object.entries(SCRIPT)
		.filter(([n]) => new RegExp(`\\b${n}\\b`).test(c.markup.replaceAll(/"[^"{}]*"/g, '')))
		.map(([, s]) => `\t${s}\n`);
	files.set(`${c.name}/main.svelte`, `${script.length ? `<script>\n${script.join('')}</script>\n\n` : ''}${c.markup}\n\n<style>${c.sheet}</style>\n`);
	const head = `// Generated by tools/lean-packages/17-styling-04.js from the Lean model of the analysis of simple
// selectors (formal/lean/SvelteStyle/Pkg17Styling04*.lean, Annex D.8). Do not edit: regenerate.
import { defineTest } from '#harness';
`;
	const spec = JSON.stringify([c.req, ...(c.applied ? ['css.scope.mark'] : []), 'css.unused.warning']);
	files.set(
		`${c.name}/test.js`,
		!c.applied
			? `${head}
export default defineTest({
	spec: ${spec},
	description: ${JSON.stringify(c.side === 'used' ? 'Each selector might match an element: none is reported as unused' : 'No selector might match an element: each is reported as unused')},
	kind: ${c.side === 'used' ? "'compile'" : "'compile-warning'"},
	warnings: ${JSON.stringify(warnings)}
});
`
			: `${head}
/** For each element, in document order: whether it bears the scope, and the selectors whose rules apply to it. */
const expected = [
${r.analysis.applied.map((/** @type {any} */ a) => `\t${JSON.stringify({ scoped: a.scoped, rules: a.props.map((/** @type {string} */ p) => PROPS.findIndex(([q]) => q === p)).filter((/** @type {number} */ i) => i >= 0).map((/** @type {number} */ i) => c.sels[i]).sort() })}`).join(',\n')}
];
/** The property that the rule of each selector sets. */
const PROPS = {
${c.sels.map((s, i) => `\t${JSON.stringify(s)}: ${JSON.stringify(PROPS[i])}`).join(',\n')}
};

export default defineTest({
	spec: ${spec},
	description: 'Each selector might match an element: none is reported as unused, and its rule applies to the elements that it matches (client and hydrate only: server rendering has no computed styles)',
	kind: 'runtime',
	modes: ['client', 'hydrate'],
	warnings: [],

	test({ target, assert, window }) {
		const actual = [...target.querySelectorAll('*')].map((el) => {
			const style = window.getComputedStyle(el);
			const rules = Object.keys(PROPS).filter((s) => style.getPropertyValue(PROPS[s][0]) === PROPS[s][1]);
			el.classList.add('probe');
			return { scoped: window.getComputedStyle(el).getPropertyValue('outline-style') === 'dotted', rules: rules.sort() };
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
