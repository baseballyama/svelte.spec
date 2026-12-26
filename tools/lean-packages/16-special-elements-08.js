#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-08) for the namespace in which
 * `svelte:element` creates its element, from the Lean model
 * (formal/lean/SvelteRender/Pkg16SpecialElements08*.lean, `svelte-model element-namespaces`).
 *
 * A test mounts (or hydrates) a page and assigns its state a few times. After each flush it compares the
 * namespace and the local name of every element of the target, in document order, with the model, and checks
 * that the elements that the model keeps are the same nodes and that the others are new.
 *
 * Cases in which the HTML parser gives the server-rendered elements other namespaces than the client (it does
 * not know the static namespace of a `svelte:element` or its `xmlns` attribute) run on the client only. The
 * reference creates `svelte:element` with the static namespace MathML in the SVG namespace on the client
 * (sec-annex-f-element-mathml); only the cases named `mathml-*` have such elements.
 *
 *   node tools/lean-packages/16-special-elements-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-08';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const HTML = 'http://www.w3.org/1999/xhtml';
const SVG = 'http://www.w3.org/2000/svg';
const MATH = 'http://www.w3.org/1998/Math/MathML';

// ---- templates: each node has its source and its abstract syntax --------------------------------------
/** @typedef {{ src: string, ast: any }} N */
const span = { start: 0, stop: 0 };
const js = (/** @type {string} */ text, kind = 'expression') => ({ kind, span, text });
const asts = (/** @type {N[]} */ ns) => ns.map((n) => n.ast);
const indent = (/** @type {N[]} */ ns) => ns.map((n) => n.src.replace(/^/gm, '\t') + '\n').join('');

/** An attribute: `true` for no value, a string for a text, `{ e }` for an expression, a list of strings and
 * `{ e }` for several chunks. @param {[string, any]} a */
function attr([name, v]) {
	const chunk = (/** @type {any} */ c) => (typeof c === 'string' ? { text: { raw: c, data: c, span } } : { expression: { expr: js(c.e), span } });
	const text = (/** @type {any} */ c) => (typeof c === 'string' ? c : `{${c.e}}`);
	const value = v === true ? 'boolean' : v.e ? { expression: { expr: js(v.e), shorthand: false, span } } : { chunks: { quote: 'double', chunks: [v].flat().map(chunk) } };
	const src = v === true ? name : v.e ? `${name}={${v.e}}` : `${name}="${[v].flat().map(text).join('')}"`;
	return { src: ` ${src}`, ast: { attribute: { a: { name, nameSpan: span, value, span } } } };
}
/** @param {any} form @param {string} name @param {[string, any][]} attributes @param {N[]} children @returns {N} */
function element(form, name, attributes, children) {
	const as = attributes.map(attr);
	const start = `<${name}${as.map((a) => a.src).join('')}`;
	return {
		src: children.length ? `${start}>\n${indent(children)}</${name}>` : `${start}></${name}>`,
		ast: { element: { e: { form, name, nameSpan: span, attributes: as.map((a) => a.ast), children: asts(children), ending: 'endTag', span } } }
	};
}
const el = (/** @type {string} */ name, /** @type {N[]} */ ...children) => element('regular', name, [], children);
/** A svelte:element with the tag expression `tag` and an xmlns attribute if `x` is given. @param {string} tag @param {any} [x] @param {N[]} children */
const se = (tag, x, ...children) => element({ special: { kind: 'element' } }, 'svelte:element', x === undefined ? [['this', { e: tag }]] : [['this', { e: tag }], ['xmlns', x]], children);
const special = (/** @type {string} */ kind, /** @type {N[]} */ ...children) => element({ special: { kind } }, `svelte:${kind}`, [], children);
const comp = (/** @type {string} */ name, /** @type {[string, any][]} */ props, /** @type {N[]} */ ...children) => element('component', name, props, children);
/** @param {string} test @param {N[]} body @param {N[]} [alt] @returns {N} */
const iff = (test, body, alt) => ({
	src: `{#if ${test}}\n${indent(body)}${alt ? `{:else}\n${indent(alt)}` : ''}{/if}`,
	ast: { ifBlock: { b: { branches: [{ test: js(test), body: asts(body), span }], alternate: alt ? asts(alt) : null, span } } }
});
/** @param {string} list @param {string} pattern @param {string | null} key @param {N[]} body @param {N[]} [fallback] @returns {N} */
const each = (list, pattern, key, body, fallback) => ({
	src: `{#each ${list} as ${pattern}${key ? ` (${key})` : ''}}\n${indent(body)}${fallback ? `{:else}\n${indent(fallback)}` : ''}{/each}`,
	ast: { eachBlock: { b: { expression: js(list), context: js(pattern, 'pattern'), index: null, key: key ? js(key) : null, body: asts(body), fallback: fallback ? asts(fallback) : null, span } } }
});
/** @param {string} e @param {N[]} body @returns {N} */
const key = (e, ...body) => ({ src: `{#key ${e}}\n${indent(body)}{/key}`, ast: { keyBlock: { b: { expression: js(e), body: asts(body), span } } } });
/** @param {string} e @param {string} name @param {N[]} body @returns {N} */
const then = (e, name, ...body) => ({
	src: `{#await ${e} then ${name}}\n${indent(body)}{/await}`,
	ast: { awaitBlock: { b: { expression: js(e), pending: null, thenClause: { pattern: js(name, 'pattern'), body: asts(body), inOpeningTag: true, span }, catchClause: null, span } } }
});
/** @param {string} name @param {string} params @param {N[]} body @returns {N} */
const snippet = (name, params, ...body) => ({
	src: `{#snippet ${name}(${params})}\n${indent(body)}{/snippet}`,
	ast: { snippetBlock: { b: { name: { name, span }, typeParameters: null, parameters: js(params, 'parameters'), body: asts(body), span } } }
});
/** @param {string} call @returns {N} */
const render = (call) => ({ src: `{@render ${call}}`, ast: { renderTag: { t: { expr: js(call), span } } } });

// ---- cases -----------------------------------------------------------------------------------------------
/** @typedef {{ props: string[], template: N[] }} File */
/** @typedef {{ name: string, spec: string[], what: string, modes: string[], options?: any, main: N[], comps?: Record<string, File>, steps: Record<string, string>[] }} Case */
const [PARENT, FOREIGN, TAG, XMLNS, OTHER, MATHML, DYNAMIC] = ['svg-parent', 'foreign-object', 'svg-tag', 'xmlns', 'xmlns-other', 'mathml', 'dynamic-xmlns'].map((x) => `svelte-element.ns.${x}`);
const BOTH = ['client', 'hydrate'];
const CLIENT = ['client'];

/** @type {Case[]} */
const cases = [
	{
		name: 'svg-parent', spec: [PARENT], modes: BOTH,
		what: 'a svelte:element in an svg element, directly, in every block, in a boundary, in g, in a and in another svelte:element of an svg, is an SVG element, at first and when an update creates it',
		main: [
			el('p', se('h')),
			el('svg',
				se('t'),
				iff('c', [se('t')], [se('u')]),
				each('xs', 'x', 'x', [se('x')], [se('t')]),
				key('u', se('t')),
				then('t', 'w', se('w')),
				el('g', iff('c', [each('xs', 'x', null, [se('u')])])),
				el('a', se('t')),
				se('u', undefined, se('t'), iff('c', [se('t', undefined, se('u'))])),
				special('boundary', se('t')))
		],
		steps: [
			{ t: "'path'", u: "'g'", c: 'true', xs: "['g', 'rect']", h: "'b'" },
			{ t: "'circle'", u: "'g'", c: 'false', xs: "['rect', 'line', 'g']", h: "'i'" },
			{ t: "''", u: "'g'", c: 'false', xs: '[]', h: 'null' },
			{ t: "'linearGradient'", u: "'defs'", c: 'true', xs: "['g']", h: "'B'" }
		]
	},
	{
		name: 'svg-parent-static', spec: [PARENT, TAG], modes: CLIENT,
		what: 'the content of a svelte:element takes its static namespace: with the tag svg in HTML it is an SVG element whose svelte:element children are HTML elements, and with any tag in an svg its svelte:element children are SVG elements',
		main: [
			se('t', undefined, se('u'), iff('true', [se('u')])),
			el('svg', se('t', undefined, se('u'))),
			el('div', el('svg', se('u')), se('u'))
		],
		steps: [{ t: "'svg'", u: "'rect'" }, { t: "'p'", u: "'B'" }, { t: "'svg'", u: "'b'" }]
	},
	{
		name: 'component', spec: [PARENT, FOREIGN], modes: CLIENT,
		what: 'an svg does not count across a component or a snippet block: svelte:element in the template of a component in the svg, in the content of that component and in a snippet of the svg is an HTML element; an svg in them counts',
		main: [
			el('svg',
				snippet('s', 'y', se('y'), el('svg', se('y'))),
				comp('Child', [['t', { e: 't' }]], se('t'), el('svg', se('t'))),
				render('s(t)'),
				se('t')),
			snippet('r', 'n', se('n.t'), iff('n.next', [render('r(n.next)')])),
			el('svg', el('g', render("r({ t: t, next: { t: 'u', next: null } })")))
		],
		comps: { Child: { props: ['t', 'children'], template: [se('t'), render('children()'), el('svg', se('t'), render('children()'))] } },
		steps: [{ t: "'b'" }, { t: "'I'" }, { t: 'null' }, { t: "'path'" }]
	},
	{
		name: 'foreign-object', spec: [FOREIGN], modes: BOTH,
		what: 'a svelte:element in a foreignObject, directly, in blocks and in another svelte:element, is an HTML element with a lowercase name; next to the foreignObject it is an SVG element',
		main: [el('svg', se('g'), el('foreignObject', se('t'), iff('c', [se('t')], [se('u', undefined, se('t'))]), each('xs', 'x', 'x', [se('x')]), el('div', se('t'))), se('g'))],
		steps: [
			{ t: "'em'", u: "'div'", c: 'true', xs: "['i', 'div']", g: "'g'" },
			{ t: "'Section'", u: "'div'", c: 'false', xs: "['div', 'u', 'i']", g: "'linearGradient'" },
			{ t: "'span'", u: "'article'", c: 'true', xs: "['u']", g: "'g'" }
		]
	},
	{
		name: 'foreign-object-svg-names', spec: [FOREIGN, TAG], modes: CLIENT,
		what: 'in a foreignObject, a svelte:element with an SVG name other than svg is an HTML element; with the tag svg it is an SVG element, and its svelte:element content is not',
		main: [el('svg', el('foreignObject', se('t', undefined, se('u'))))],
		steps: [{ t: "'rect'", u: "'foreignObject'" }, { t: "'svg'", u: "'path'" }, { t: "'SVG'", u: "'svg'" }]
	},
	{
		name: 'svg-tag', spec: [TAG], modes: BOTH,
		what: 'the tag svg gives an SVG element at the top level, in HTML elements, in an svg and in a component, at first and when an update changes the tag to svg and back',
		main: [se('t'), el('div', iff('c', [se('t')]), each('xs', 'x', 'x', [se('x')])), el('svg', el('g', se('t'))), comp('Child', [['t', { e: 't' }]])],
		comps: { Child: { props: ['t'], template: [se('t')] } },
		steps: [
			{ t: "'svg'", c: 'true', xs: "['p', 'svg']" },
			{ t: "'desc'", c: 'true', xs: "['svg', 'p']" },
			{ t: "'svg'", c: 'false', xs: "['svg']" }
		]
	},
	{
		name: 'svg-tag-xmlns', spec: [TAG, OTHER, MATHML], modes: CLIENT,
		what: 'the tag svg gives an SVG element also with a text xmlns attribute of another namespace, and in math',
		main: [se('t', HTML), se('t', MATH), se('t', 'other'), el('math', se('t')), el('svg', se('t', HTML))],
		steps: [{ t: "'svg'" }]
	},
	{
		name: 'xmlns', spec: [XMLNS], modes: CLIENT,
		what: 'a text xmlns attribute equal to the SVG namespace gives an SVG element whatever the tag is, at the top level, in HTML elements, in a foreignObject, in math and in a component, and also for the svelte:elements in it',
		main: [
			se('t', SVG, se('u'), iff('c', [se('u')])),
			el('div', iff('c', [se('t', SVG)], [se('u', SVG)])),
			el('svg', el('foreignObject', se('t', SVG, se('u')))),
			el('math', se('t', SVG)),
			comp('Child', [['t', { e: 't' }]], se('t', SVG))
		],
		comps: { Child: { props: ['t', 'children'], template: [se('t', SVG), el('p', render('children()')), se('t')] } },
		steps: [{ t: "'g'", u: "'path'", c: 'true' }, { t: "'DIV'", u: "'P'", c: 'false' }, { t: "'svg'", u: "'path'", c: 'true' }]
	},
	{
		name: 'xmlns-other', spec: [OTHER, TAG], modes: CLIENT,
		what: 'a text xmlns attribute that is neither the SVG nor the MathML namespace gives an HTML element in an svg, also for the svelte:elements in it: the HTML namespace, an unknown one, the empty text, and the SVG and MathML namespaces with other spellings; the tag svg gives an SVG element',
		main: [
			el('svg',
				...[HTML, 'other', '', `${SVG}/`, SVG.toUpperCase(), ` ${MATH}`].map((x) => se('t', x)),
				el('g', se('t', HTML, se('t'), se('t', SVG)))),
			se('t', 'other')
		],
		steps: [{ t: "'b'" }, { t: "'Rect'" }, { t: "'svg'" }]
	},
	{
		name: 'mathml-parent', spec: [MATHML], modes: CLIENT,
		what: 'a svelte:element in a MathML element, directly, in blocks and in another svelte:element, is a MathML element',
		main: [el('math', se('t'), iff('c', [el('mrow', se('u'))], [se('u', undefined, se('t'))]), each('xs', 'x', 'x', [se('x')])), el('p', se('h'))],
		steps: [
			{ t: "'mi'", u: "'mrow'", c: 'true', xs: "['mn', 'mo']", h: "'b'" },
			{ t: "'mo'", u: "'mrow'", c: 'false', xs: "['mo', 'mi', 'mn']", h: "'i'" }
		]
	},
	{
		name: 'mathml-hydrate', spec: [MATHML], modes: ['hydrate'],
		what: 'hydration claims the svelte:elements that the HTML parser created in math and keeps their MathML namespace',
		main: [el('math', se('t'), el('mrow', se('u', undefined, se('t')), iff('c', [se('t')])))],
		steps: [{ t: "'mi'", u: "'mrow'", c: 'true' }, { t: "'mi'", u: "'mrow'", c: 'false' }]
	},
	{
		name: 'mathml-xmlns', spec: [MATHML], modes: CLIENT,
		what: 'a text xmlns attribute equal to the MathML namespace gives a MathML element, at the top level, in HTML elements, in an svg and in a component, and also for the svelte:elements in it',
		main: [se('t', MATH, se('u')), el('div', se('t', MATH)), el('svg', se('t', MATH), el('foreignObject', se('u', MATH))), comp('Child', [], se('t', MATH))],
		comps: { Child: { props: ['children'], template: [render('children()')] } },
		steps: [{ t: "'mrow'", u: "'mi'" }, { t: "'mi'", u: "'MO'" }]
	},
	{
		name: 'dynamic-xmlns-values', spec: [DYNAMIC], modes: CLIENT,
		what: 'the value of an xmlns expression is the namespace: the String of a String, a Number and a Boolean, HTML for null and undefined, also in an svg and for the tag svg; a quoted expression, several chunks, and an attribute without a value',
		main: [
			each('ns', 'n', null, [se("'Path'", { e: 'n' }), el('svg', se("'Path'", { e: 'n' }))]),
			se("'svg'", { e: 'none' }), se("'svg'", { e: 'other' }),
			se("'g'", [{ e: 'other' }]), se("'g'", ['http://www.w3.org/', { e: 'year' }, '/svg']), se("'g'", [{ e: 'none' }, { e: 'other' }]), se("'g'", true)
		],
		steps: [{ ns: `['${SVG}', '${HTML}', '${MATH}', 'urn:x', null, undefined, 5, 0, false]`, none: 'null', other: "'urn:y'", year: '2000' }]
	},
	{
		name: 'dynamic-xmlns-created', spec: [DYNAMIC], modes: CLIENT,
		what: 'the value when the element is created counts: a later value does not change the namespace of an element that is kept; an element that a change of the tag, a falsy tag, a key block or an if block creates anew has the namespace of the value at that time',
		main: [se('t', { e: 'n' }), key('k', se("'p'", { e: 'n' })), iff('c', [se("'p'", { e: 'n' })]), el('svg', se('t', { e: 'n' }, se("'g'")))],
		steps: [
			{ t: "'g'", n: `'${SVG}'`, k: '1', c: 'true' },
			{ t: "'g'", n: 'null', k: '1', c: 'false' },
			{ t: "'g'", n: "'urn:x'", k: '2', c: 'true' },
			{ t: "'P'", n: 'undefined', k: '2', c: 'true' },
			{ t: 'null', n: `'${SVG}'`, k: '2', c: 'true' },
			{ t: "'P'", n: `'${MATH}'`, k: '3', c: 'false' },
			{ t: "'svg'", n: `'${HTML}'`, k: '3', c: 'true' }
		]
	},
	{
		name: 'dynamic-xmlns-each', spec: [DYNAMIC], modes: CLIENT,
		what: 'items of a keyed each block that are kept and moved keep the namespace of their element when the value of their xmlns expression changes; a new item, also one whose key was there before, takes its value',
		main: [each('xs', '{ k, t, n }', 'k', [se('t', { e: 'n' })])],
		steps: [
			{ xs: `[{ k: 1, t: 'a', n: '${SVG}' }, { k: 2, t: 'b', n: null }, { k: 3, t: 'i', n: 'urn:x' }]` },
			{ xs: `[{ k: 3, t: 'i', n: null }, { k: 4, t: 'u', n: '${SVG}' }, { k: 1, t: 'a', n: 'urn:y' }]` },
			{ xs: `[{ k: 1, t: 'b', n: 'urn:y' }, { k: 2, t: 'b', n: '${SVG}' }, { k: 4, t: 'u', n: 'urn:z' }]` }
		]
	},
	{
		name: 'dynamic-xmlns-content', spec: [DYNAMIC, PARENT, FOREIGN, XMLNS], modes: CLIENT,
		what: 'an xmlns expression does not change the static namespace for the svelte:elements in the element: it is that of the place, or of the option namespace',
		options: { namespace: 'svg' },
		main: [se('t', { e: 'n' }, se('t')), se('t'), el('foreignObject', se('t', { e: 'n' }, se('t'))), se('t', HTML, se('t', { e: 'n' }, se('t'), se('t', SVG)))],
		steps: [{ t: "'g'", n: `'${HTML}'` }, { t: "'path'", n: "'urn:x'" }]
	}
];
cases.push({
	name: 'head', spec: [XMLNS, OTHER, DYNAMIC, TAG], modes: CLIENT,
	what: 'svelte:elements in svelte:head: the static namespace is that of the option namespace, unless a text xmlns attribute gives it; an xmlns expression counts when the element is created',
	options: { namespace: 'svg' },
	main: [special('head', se('t'), se('t', HTML), se('t', SVG, se('t')), se('t', { e: 'n' }), iff('c', [se('t', 'other'), se('t')])), se('t')],
	steps: [{ t: "'meta'", n: 'null', c: 'true' }, { t: "'meta'", n: "'urn:x'", c: 'false' }, { t: "'Meta'", n: "'urn:x'", c: 'true' }, { t: "'svg'", n: 'null', c: 'true' }]
});

// ---- random cases ----------------------------------------------------------------------------------------
/** @param {number} seed */
function rng(seed) {
	let s = seed >>> 0;
	return () => {
		s = (s + 0x6d2b79f5) >>> 0;
		let t = s;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
const RANDOM = Number(process.env.RANDOM_CASES ?? 12);
/**
 * A random page. The names of the regular elements fit their place (HTML names in HTML content, SVG names in SVG
 * content): for others, the reference takes the static namespace of a svelte:element in them from the name and
 * not from the namespace of the element. The static namespace MathML does not occur.
 * @param {number} seed @returns {Case}
 */
function randomCase(seed) {
	const r = rng(seed * 15485863);
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	const tag = () => pick(['t0', 't1', 't2']);
	const xmlns = () => pick([undefined, undefined, undefined, SVG, HTML, 'other', { e: 'n0' }, { e: 'n1' }]);
	/** @param {number} d @param {string} at `html`, `svg` or `inferred` @returns {N[]} */
	const list = (d, at) => Array.from({ length: 1 + int(d > 2 ? 3 : 2) }, () => node(d, at));
	/** @param {number} d @param {string} at @returns {N} */
	function node(d, at) {
		if (d === 0) return se(tag(), xmlns());
		const k = int(12);
		if (k < 4) return se(tag(), xmlns(), ...list(d - 1, 'inferred').filter(() => r() < 0.8));
		if (k < 6) {
			if (at === 'svg') return r() < 0.5 ? el('g', ...list(d - 1, 'svg')) : el('foreignObject', ...list(d - 1, 'html'));
			return at === 'html' && r() < 0.4 ? el('div', ...list(d - 1, 'html')) : el('svg', ...list(d - 1, 'svg'));
		}
		if (k === 6) return iff(pick(['c0', 'c1']), list(d - 1, at), r() < 0.5 ? list(d - 1, at) : undefined);
		if (k === 7) return each('xs', 'x', 'x.k', [se('x.t', r() < 0.5 ? { e: 'x.n' } : undefined), ...list(d - 1, at)]);
		if (k === 8) return key('t1', ...list(d - 1, at));
		if (k === 9) return special('boundary', ...list(d - 1, at));
		return comp('Child', [['t', { e: tag() }], ['n', { e: 'n0' }]], ...list(d - 1, 'inferred'));
	}
	const ns = () => pick([`'${SVG}'`, `'${HTML}'`, "'urn:x'", 'null', 'undefined']);
	const t = () => pick(["'svg'", "'g'", "'p'", "'Rect'", "'b'", 'null']);
	return {
		name: `random-${seed}`, spec: [PARENT, FOREIGN, TAG, XMLNS, OTHER, DYNAMIC], modes: CLIENT,
		what: 'a random page of svelte:elements, with and without xmlns attributes, in svg, g, foreignObject and div elements, blocks and components',
		main: list(4, 'html'),
		comps: { Child: { props: ['t', 'n', 'children'], template: [se('t'), el('svg', render('children()'), se('t', { e: 'n' })), render('children()')] } },
		steps: Array.from({ length: 4 }, () => ({
			t0: t(), t1: t(), t2: t(), n0: ns(), n1: ns(), c0: pick(['true', 'false']), c1: pick(['true', 'false']),
			xs: `[${[1, 2, 3].filter(() => r() < 0.6).sort(() => r() - 0.5).map((k) => `{ k: ${k}, t: ${t()}, n: ${ns()} }`).join(', ')}]`
		}))
	};
}

// ---- the model -------------------------------------------------------------------------------------------
/** The states of a case: for each the elements as [in document.head, identity, namespace, name]. @param {Case[]} xs */
function run(xs) {
	const input = xs.map((x) => ({
		main: 'Main',
		components: [
			{ name: 'Main', props: Object.keys(x.steps[0]).map((name) => ({ name, default: null })), fragment: asts(x.main) },
			...Object.entries(x.comps ?? {}).map(([name, c]) => ({ name, props: c.props.map((p) => ({ name: p, default: null })), fragment: asts(c.template) }))
		],
		compileOptions: x.options ?? null,
		steps: x.steps.map((s) => Object.entries(s))
	}));
	const out = JSON.parse(execFileSync(BIN, ['element-namespaces'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return out.map((/** @type {any} */ o, /** @type {number} */ i) => {
		if (o.error || o.states.length !== xs[i].steps.length) throw new Error(`${xs[i].name}: ${JSON.stringify(o.error)}`);
		return o.states;
	});
}

// ---- files -----------------------------------------------------------------------------------------------
/** @param {any} x */
const lit = (x) => `'${String(x).replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`;
const NAMES = new Map([[HTML, 'HTML'], [SVG, 'SVG'], [MATH, 'MATH']]);
/** @param {Case} x @param {any[][]} states */
function files(x, states) {
	/** @type {Map<string, string>} */
	const out = new Map();
	const vars = Object.keys(x.steps[0]);
	const markup = (/** @type {N[]} */ ns) => ns.map((n) => n.src + '\n').join('');
	const main = [
		...Object.keys(x.comps ?? {}).map((c) => `import ${c} from './${c}.svelte';`),
		`let { ${vars.map((v) => `${v}: ${v}_`).join(', ')} } = $props();`,
		...vars.map((v) => `let ${v} = $state.raw(${v}_);`),
		`export function set(s) {`, `\t({ ${vars.join(', ')} } = s);`, '}'
	];
	out.set('main.svelte', `<script>\n${main.map((l) => `\t${l}\n`).join('')}</script>\n\n${markup(x.main)}`);
	for (const [name, c] of Object.entries(x.comps ?? {})) out.set(`${name}.svelte`, `<script>\n\tlet { ${c.props.join(', ')} } = $props();\n</script>\n\n${markup(c.template)}`);
	const object = (/** @type {Record<string, string>} */ s) => `{ ${vars.map((v) => `${v}: ${s[v]}`).join(', ')} }`;
	const used = new Set(states.flat().map((e) => e[2]));
	const consts = [...NAMES].filter(([uri]) => used.has(uri)).map(([uri, n]) => `const ${n} = '${uri}';\n`).join('');
	const inHead = states.flat().some((e) => e[0]);
	const checks = states.map((unsorted, i) => {
		const st = [...unsorted.filter((e) => e[0]), ...unsorted.filter((e) => !e[0])];
		const els = st.map((e) => `[${e[1]}, ${NAMES.get(e[2]) ?? lit(e[2])}, ${lit(e[3])}]`);
		const list = els.length > 4 ? `[\n${els.map((e) => `\t\t\t${e}`).join(',\n')}\n\t\t]` : `[${els.join(', ')}]`;
		return `${i ? `\t\tinstance.set(${object(x.steps[i])});\n\t\tflushSync();\n` : ''}\t\tcheck(${lit(i ? `after update ${i}` : 'at first')}, ${list});\n`;
	});
	out.set('test.js', `// Generated by tools/lean-packages/16-special-elements-08.js from the Lean model of the namespaces of svelte:element
// (formal/lean/SvelteRender/Pkg16SpecialElements08*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

${consts}${consts ? '\n' : ''}export default defineTest({
	spec: [${x.spec.map(lit).join(', ')}],
	description: ${lit(`${x.what} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: [${x.modes.map(lit).join(', ')}],${x.modes.join() === 'client' ? ' // the HTML parser does not know the static namespace or xmlns of a svelte:element' : ''}
	compileOptions: { ${['runes: true', ...Object.entries(x.options ?? {}).map(([k, v]) => `${k}: ${lit(v)}`)].join(', ')} },
	props: ${object(x.steps[0])},

	test({ target, assert, ${inHead ? 'document, ' : ''}flushSync, instance }) {
		// the elements ${inHead ? 'of document.head and the target ' : ''}in document order: identity in the model, namespace, local name
		const nodes = new Map();
		const check = (when, expected) => {
			const elements = [${inHead ? "...document.head.querySelectorAll('*'), " : ''}...target.querySelectorAll('*')];
			assert.deepEqual(elements.map((e) => [e.namespaceURI, e.localName]), expected.map((e) => e.slice(1)), when);
			const before = new Set(nodes.values());
			for (const [i, [id]] of expected.entries()) {
				if (nodes.has(id)) assert.ok(nodes.get(id) === elements[i], \`\${when}: element \${i} is kept\`);
				else assert.ok(!before.has(elements[i]), \`\${when}: element \${i} is new\`);
				nodes.set(id, elements[i]);
			}
		};
${checks.join('')}	}
});
`);
	return out;
}

// ---- output ----------------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const expected = new Map();
const add = (/** @type {Case} */ x, /** @type {any[][]} */ states) => {
	for (const [f, text] of files(x, states)) expected.set(path.join(x.name, f), text);
};
for (const [i, states] of run(cases).entries()) {
	add(cases[i], states);
}
{
	const candidates = Array.from({ length: RANDOM * 8 }, (_, i) => randomCase(i + 1));
	const states = run(candidates);
	let n = 0;
	for (const [i, x] of candidates.entries()) {
		const st = states[i];
		if (n === RANDOM || st[0].length < 6 || st.some((/** @type {any[]} */ s) => s.length > 40)) continue;
		add({ ...x, name: `random-${++n}` }, st);
	}
	if (n < RANDOM) throw new Error('not enough random cases');
}

const actual = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
if (check) {
	const bad = [
		...[...expected].filter(([f, text]) => !actual.includes(f) || fs.readFileSync(path.join(OUT, f), 'utf8') !== text).map(([f]) => f),
		...actual.filter((f) => !expected.has(f))
	];
	if (bad.length) {
		console.error(`${KEY} is not up to date: ${bad.join(', ')}`);
		process.exit(1);
	}
} else {
	for (const f of actual) if (!expected.has(f)) fs.rmSync(path.join(OUT, f));
	if (fs.existsSync(OUT)) for (const d of fs.readdirSync(OUT)) if (fs.readdirSync(path.join(OUT, d)).length === 0) fs.rmdirSync(path.join(OUT, d));
	for (const [f, text] of expected) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${new Set([...expected.keys()].map((f) => path.dirname(f))).size} tests`);
}
