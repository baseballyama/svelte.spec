#!/usr/bin/env node
// Generates conformance tests from the lowering that the subcommand `render` of the Lean model of
// client rendering uses (formal/lean/SvelteRender/Unify*.lean, spec/93-annex-d-formal/06-render.md,
// sec-annex-d-render-unify): white space processed by CleanFragmentNodes, namespaces by
// InferFragmentNamespace, ChildNamespace, ElementNamespace and IsSvgElement with its `a` and
// `title` rules, `<svelte:options>` at run time, and render tags with a conditional callee.
//
//   node tools/gen-lean-render-unify-tests.js [--count 10] [--seed 1] [--out DIR] [--check]
//
// Families (each test mounts `main.svelte`, then clicks a button that assigns the state of the next
// step, and compares the canonical DOM of its `<output>` element with the model's, and the identity
// of its elements with the model's identities):
//
// * `ws-NNN`: text, comments, expression tags and elements in `p`, `pre`, `div`, an SVG `g` and an
//   SVG `text` element (CleanFragmentNodes steps 1 to 7, with the previous node of step 5 as step 5
//   left it, which the approximation of `Lower.lean` did not follow when a comment separates two
//   text nodes).
// * `wsgap-NNN`: text nodes separated by comments and white space, where step 5 of
//   CleanFragmentNodes reads the previous node with the value that step 5 gave it.
// * `ns-NNN`: `a` and `title` elements inside SVG content (through blocks), and in the root of a
//   child component with and without SVG children (IsSvgElement, ns.svg-a-title, ns.svg-a-children),
//   with blocks whose fragments are inferred (InferFragmentNamespace); client mode only.
// * `opts-NNN`: a child component with `<svelte:options namespace>` or `preserveWhitespace`: the
//   static namespace of a `svelte:element` that no element encloses (SvelteElementNamespace step 3,
//   ns.option) and white space (markup.whitespace.preserve-option).
// * `spread-NNN`: `<div data-a="s0" {...obj}>` where `obj` takes several objects whose properties
//   are Strings, integers, Booleans, null, undefined, functions, `$$` keys, `onclick` and `on`
//   handlers and `ONCLICK` keys; the attributes of the element after each step are those of
//   ApplySpreadAttributes (`svelte-model render-unify`, `Spread.apply`; attr.spread.merge,
//   attr.spread.removed, attr.spread.skipped, event.spread.handler, event.spread.other-case).
// * `rcall-NNN`: `{@render (c ? a : b)(x)}` and `{@render (c ? a : null)?.(x)}` with `c` taking
//   truthy and falsy values (render.callee-change, render.optional, render.args-reactive).

import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '10' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-render-unify') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});
const PER_FAMILY = Number(args.count);

function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}
function hash(s) {
	let h = 2166136261;
	for (let i = 0; i < s.length; i++) h = Math.imul(h ^ s.charCodeAt(i), 16777619);
	return h >>> 0;
}
const pick = (r, xs) => xs[Math.floor(r() * xs.length)];

// ---------------------------------------------------------------------------------------------
// Programs: an internal tree printed as Svelte source and as SvelteCore abstract syntax

const SP = { start: 0, stop: 0 };
const J = (text, kind = 'expression') => ({ kind, span: SP, text });

function attrAst(a) {
	const value =
		a.v === undefined
			? 'boolean'
			: a.e
				? { expression: { expr: J(a.v), shorthand: false, span: SP } }
				: { chunks: { quote: 'double', chunks: [{ text: { raw: a.v, data: a.v, span: SP } }] } };
	return { attribute: { a: { name: a.name, nameSpan: SP, value, span: SP } } };
}
function attrSrc(a) {
	if (a.v === undefined) return ` ${a.name}`;
	return a.e ? ` ${a.name}={${a.v}}` : ` ${a.name}="${a.v}"`;
}
function elAst(form, name, attrs, kids, ending = 'endTag') {
	return { element: { e: { form, name, nameSpan: SP, attributes: attrs.map(attrAst), children: ast(kids), ending, span: SP } } };
}
function ast(nodes) {
	return nodes.map(nodeAst);
}
function nodeAst(n) {
	switch (n.t) {
		case 'text':
			return { text: { t: { raw: n.s, data: n.s, span: SP } } };
		case 'comment':
			return { comment: { c: { data: 'c', span: SP } } };
		case 'expr':
			return { expressionTag: { t: { expr: J(n.e), span: SP } } };
		case 'el':
			return elAst('regular', n.name, n.attrs ?? [], n.kids ?? []);
		case 'comp':
			return elAst('component', n.name, n.attrs ?? [], []);
		case 'options':
			return elAst('options', 'svelte:options', n.attrs, [], 'selfClosing');
		case 'dyn':
			return elAst({ special: { kind: 'element' } }, 'svelte:element', [{ name: 'this', v: n.tag, e: true }, ...(n.attrs ?? [])], [], 'selfClosing');
		case 'if':
			return { ifBlock: { b: { branches: [{ test: J(n.test), body: ast(n.kids), span: SP }], alternate: n.alt ? ast(n.alt) : null, span: SP } } };
		case 'snippet':
			return { snippetBlock: { b: { name: { name: n.name, span: SP }, typeParameters: null, parameters: J(n.params, 'parameters'), body: ast(n.kids), span: SP } } };
		case 'render':
			return { renderTag: { t: { expr: J(n.call), span: SP } } };
	}
	throw new Error(n.t);
}
function src(nodes) {
	return nodes.map(nodeSrc).join('');
}
function nodeSrc(n) {
	switch (n.t) {
		case 'text':
			return n.s;
		case 'comment':
			return '<!--c-->';
		case 'expr':
			return `{${n.e}}`;
		case 'el':
			return n.kids?.length || !['rect', 'circle', 'br', 'path'].includes(n.name)
				? `<${n.name}${(n.attrs ?? []).map(attrSrc).join('')}>${src(n.kids ?? [])}</${n.name}>`
				: `<${n.name}${(n.attrs ?? []).map(attrSrc).join('')} />`;
		case 'comp':
			return `<${n.name}${(n.attrs ?? []).map(attrSrc).join('')} />`;
		case 'options':
			return `<svelte:options${n.attrs.map(attrSrc).join('')} />`;
		case 'dyn':
			return `<svelte:element this={${n.tag}}${(n.attrs ?? []).map(attrSrc).join('')} />`;
		case 'if':
			return `{#if ${n.test}}${src(n.kids)}${n.alt ? `{:else}${src(n.alt)}` : ''}{/if}`;
		case 'snippet':
			return `{#snippet ${n.name}(${n.params})}${src(n.kids)}{/snippet}`;
		case 'render':
			return `{@render ${n.call}}`;
	}
	throw new Error(n.t);
}

// ---------------------------------------------------------------------------------------------
// Families. A program has `nodes` (inside `<output>` of main.svelte), optionally `child` (the
// root of Child.svelte, which receives `x` and `c` as props), the values of `x` and `c` at each
// step, a requirement id and a description.

const X_VALUES = [1, 2, 3, 10];
function steps(r, cValues) {
	const out = [];
	let x = pick(r, X_VALUES);
	let c = pick(r, cValues);
	out.push({ x, c });
	for (let i = 0; i < 4; i++) {
		if (r() < 0.6) x = pick(r, X_VALUES);
		if (r() < 0.7) c = pick(r, cValues);
		out.push({ x, c });
	}
	return out;
}

const WS_TEXTS = [' ', '  ', '\n', '\n\t', 'a ', ' b', ' c ', '\nd', 'e\n '];
function wsKids(r, svg) {
	const n = 3 + Math.floor(r() * 4);
	const kids = [];
	for (let i = 0; i < n; i++) {
		const k = r();
		if (k < 0.4) kids.push({ t: 'text', s: pick(r, WS_TEXTS) });
		else if (k < 0.6) kids.push({ t: 'comment' });
		else if (k < 0.8) kids.push({ t: 'expr', e: 'x' });
		else kids.push(svg === 'g' ? { t: 'el', name: 'rect', attrs: [{ name: 'width', v: "'' + x", e: true }] } : { t: 'el', name: svg ? 'tspan' : 'i', kids: [{ t: 'expr', e: 'x' }] });
	}
	return mergeTexts(kids);
}

/**
 * The requirements of sec-whitespace that a `ws` program exercises: the content of `pre`, and its
 * leading line feed; otherwise the edges of the fragment, the white space between a text node and
 * an element, between a text node and an expression tag, and white-space-only text nodes between
 * nodes (removed in an SVG `g`, a single space in an SVG `text`). Comments are removed by step 1
 * of CleanFragmentNodes, so neighbours are taken without them.
 */
function wsReqs(parent, kids) {
	if (parent === 'pre') {
		const reqs = ['markup.whitespace.pre'];
		if (kids[0]?.t === 'text' && /^\r?\n/.test(kids[0].s)) reqs.push('markup.whitespace.pre-newline');
		return reqs;
	}
	const ns = kids.filter((k) => k.t !== 'comment');
	const ws = /^[ \t\r\n]*$/;
	const wsText = (k) => k.t === 'text' && ws.test(k.s);
	const isEl = (k) => k && k.t !== 'text' && k.t !== 'expr';
	const reqs = new Set();
	// step 3: white-space-only text nodes at the edges, then the white space of the first and last
	// node, are removed; the other steps see what remains
	let lo = 0;
	while (lo < ns.length && wsText(ns[lo])) lo++;
	let hi = ns.length;
	while (hi > lo && wsText(ns[hi - 1])) hi--;
	if (lo > 0 || hi < ns.length || (ns[lo]?.t === 'text' && /^[ \t\r\n]/.test(ns[lo].s)) || (ns[hi - 1]?.t === 'text' && /[ \t\r\n]$/.test(ns[hi - 1].s)))
		reqs.add('markup.whitespace.trim-edges');
	for (let i = lo; i < hi; i++) {
		const t = ns[i];
		if (t.t !== 'text') continue;
		const p = i > lo ? ns[i - 1] : undefined;
		const n = i < hi - 1 ? ns[i + 1] : undefined;
		const lead = /^[ \t\r\n]/.test(t.s);
		const trail = /[ \t\r\n]$/.test(t.s);
		if (ws.test(t.s) && p && n) {
			if (parent === 'g') reqs.add('markup.whitespace.removable');
			else if (parent === 'text') reqs.add('markup.whitespace.svg-text');
		}
		if ((lead && isEl(p)) || (trail && isEl(n))) reqs.add('markup.whitespace.collapse-between');
		if ((lead && p?.t === 'expr') || (trail && n?.t === 'expr') || /[^ \t\r\n][ \t\r\n]+[^ \t\r\n]/.test(t.s))
			reqs.add('markup.whitespace.interior');
	}
	return reqs.size ? [...reqs] : ['sec-cleanfragmentnodes'];
}

/** Adjacent text nodes are one text node of the parser (sec-tree-construction). */
function mergeTexts(kids) {
	const out = [];
	for (const k of kids) {
		const last = out.at(-1);
		if (k.t === 'text' && last?.t === 'text') out[out.length - 1] = { t: 'text', s: last.s + k.s };
		else out.push(k);
	}
	return out;
}

const families = {
	ws(r) {
		const parent = pick(r, ['p', 'pre', 'div', 'g', 'text']);
		let kids = wsKids(r, parent === 'g' ? 'g' : parent === 'text' ? 'text' : null);
		if (parent === 'pre' && r() < 0.6) kids = mergeTexts([{ t: 'text', s: pick(r, ['\n', '\nx ', '\r\n']) }, ...kids]);
		const el = { t: 'el', name: parent, kids };
		const nodes = parent === 'g' || parent === 'text' ? [{ t: 'el', name: 'svg', kids: [el] }] : [el];
		// the hydrate mode checks the white space of server rendering too
		const req = [...wsReqs(parent, kids), 'markup.whitespace.server'];
		return { nodes, req, desc: `White space in ${parent === 'g' || parent === 'text' ? 'an SVG ' : 'a '}${parent} element with comments, text, expression tags and elements`, cValues: [true] };
	},
	wsgap(r) {
		// text nodes separated by comments: step 5 reads the previous node as step 5 left it
		const parent = pick(r, ['p', 'div', 'text']);
		const kids = [{ t: 'text', s: pick(r, ['a ', 'a', 'a\n']) }];
		const gaps = 1 + Math.floor(r() * 3);
		for (let i = 0; i < gaps; i++) kids.push({ t: 'comment' }, { t: 'text', s: pick(r, [' ', '  ', '\n']) });
		kids.push({ t: 'comment' }, { t: 'text', s: pick(r, [' b', 'b', '\nb ']) }, { t: 'expr', e: 'x' });
		const el = { t: 'el', name: parent, kids };
		return {
			nodes: parent === 'text' ? [{ t: 'el', name: 'svg', kids: [el] }] : [el],
			// no requirement states how step 5 reads the previous node (as step 5 left it): the test
			// checks the clause itself, and in the hydrate mode the white space of server rendering
			req: ['sec-cleanfragmentnodes', 'markup.whitespace.server'],
			desc: `Text nodes separated by comments in ${parent === 'text' ? 'an SVG text' : 'a ' + parent} element (CleanFragmentNodes step 5 with the previous node as processed)`,
			cValues: [true]
		};
	},
	ns(r) {
		const kind = pick(r, ['in-svg', 'in-svg-block', 'root-a', 'root-a-html', 'title-block']);
		const leaf = { t: 'el', name: 'circle', attrs: [{ name: 'r', v: "'' + x", e: true }] };
		if (kind === 'in-svg' || kind === 'in-svg-block') {
			// an element in an SVG title is outside foreign content (sec-namespace-foreign-breakout,
			// implementation-defined): a title gets text only
			const name = pick(r, ['a', 'title']);
			const inner = [{ t: 'el', name, kids: [kind === 'in-svg' && name === 'a' ? leaf : { t: 'expr', e: 'x' }] }];
			const body = kind === 'in-svg-block' ? [{ t: 'if', test: 'c', kids: inner, alt: [{ t: 'el', name: 'g', kids: [] }] }] : inner;
			return { nodes: [{ t: 'el', name: 'svg', kids: [{ t: 'el', name: 'g', kids: body }] }], req: 'ns.svg-a-title', desc: `An ${inner[0].name} element in SVG content${kind === 'in-svg-block' ? ' through an if block' : ''} is an SVG element`, cValues: [true, false, 1] };
		}
		if (kind === 'title-block')
			return {
				nodes: [{ t: 'el', name: 'svg', kids: [{ t: 'if', test: 'c', kids: [{ t: 'el', name: 'title', kids: [{ t: 'expr', e: 'x' }] }] }] }],
				req: 'ns.svg-a-title',
				desc: 'A title element in an if block inside an svg element is an SVG element',
				cValues: [true, false]
			};
		const kids = kind === 'root-a' ? [leaf] : [{ t: 'el', name: 'span', kids: [{ t: 'expr', e: 'x' }] }];
		return {
			nodes: [{ t: 'el', name: 'svg', kids: [{ t: 'comp', name: 'Child', attrs: [{ name: 'x', v: 'x', e: true }, { name: 'c', v: 'c', e: true }] }] }],
			child: [{ t: 'el', name: 'a', attrs: [{ name: 'href', v: '#' }], kids }],
			req: kind === 'root-a' ? 'ns.svg-a-children' : 'ns.root-inferred',
			desc: kind === 'root-a' ? 'An a element at the root of a component with an SVG child is an SVG element' : 'An a element at the root of a component without SVG children is an HTML element',
			cValues: [true]
		};
	},
	opts(r) {
		const kind = pick(r, ['ns-svg', 'ns-uri', 'ns-none', 'pw']);
		if (kind === 'pw') {
			const kids = wsKids(r, null);
			return {
				nodes: [{ t: 'comp', name: 'Child', attrs: [{ name: 'x', v: 'x', e: true }, { name: 'c', v: 'c', e: true }] }],
				child: [{ t: 'options', attrs: [{ name: 'preserveWhitespace' }] }, { t: 'el', name: 'p', kids: mergeTexts([{ t: 'text', s: '  ' }, ...kids, { t: 'text', s: ' \n' }]) }],
				req: 'markup.whitespace.preserve-option',
				desc: 'svelte:options preserveWhitespace preserves the white space of every fragment of the component',
				cValues: [true]
			};
		}
		const opt = kind === 'ns-svg' ? [{ t: 'options', attrs: [{ name: 'namespace', v: 'svg' }] }] : kind === 'ns-uri' ? [{ t: 'options', attrs: [{ name: 'namespace', v: 'http://www.w3.org/2000/svg' }] }] : [];
		return {
			nodes: [{ t: 'el', name: 'svg', kids: [{ t: 'comp', name: 'Child', attrs: [{ name: 'x', v: 'x', e: true }, { name: 'c', v: 'c', e: true }] }] }],
			// the static namespace of a svelte:element that no element encloses is the namespace option
			// (SvelteElementNamespace step 3), and its root fragment is decided by no element
			child: [...opt, { t: 'text', s: 'n ' }, { t: 'expr', e: 'x' }, { t: 'if', test: 'c', kids: [{ t: 'dyn', tag: "'rect'", attrs: [{ name: 'width', v: "'' + x", e: true }] }] }],
			req: kind === 'ns-uri' ? 'options.element.namespace-uri' : 'ns.option',
			desc:
				kind === 'ns-none'
					? 'Without a namespace option, a svelte:element that no element encloses creates an HTML element'
					: `svelte:options namespace=${kind === 'ns-uri' ? 'the SVG namespace URI' : 'svg'} is the static namespace of a svelte:element that no element encloses`,
			cValues: [true, false, 1, 0]
		};
	},
	rcall(r) {
		const optional = r() < 0.4;
		const call = optional ? '(c ? a : null)?.(x)' : '(c ? a : b)(x)';
		return {
			nodes: [
				{ t: 'snippet', name: 'a', params: 'v', kids: [{ t: 'el', name: 'b', kids: [{ t: 'text', s: 'A' }, { t: 'expr', e: 'v' }] }] },
				{ t: 'snippet', name: 'b', params: 'v', kids: [{ t: 'el', name: 'i', kids: [{ t: 'text', s: 'B' }, { t: 'expr', e: 'v' }] }] },
				{ t: 'render', call }
			],
			req: optional ? 'render.optional' : 'render.callee-change',
			desc: `A render tag whose callee is ${optional ? '(c ? a : null) with an optional call' : 'the conditional expression (c ? a : b)'}`,
			cValues: [true, false, 1, 2, 0, '']
		};
	}
};

// ---------------------------------------------------------------------------------------------
// Spread attributes (a family of its own: the model is `svelte-model render-unify`)

const SPREAD_VALUES = [{ s: 'x' }, { s: '' }, { n: 0 }, { n: 7 }, { b: true }, { b: false }, null, 'undefined', { f: 1 }, { f: 2 }];
function spreadValueSrc(v) {
	if (v === null) return 'null';
	if (v === 'undefined') return 'undefined';
	if ('s' in v) return JSON.stringify(v.s);
	if ('n' in v) return String(v.n);
	if ('b' in v) return String(v.b);
	return `f${v.f}`;
}
// `on` is an event handler for the empty event type and `ONCLICK` is skipped (sec-event-spread,
// event.spread.handler, event.spread.other-case); neither is an attribute. Keys are their own
// normalization (the executable does not model step 6.i for an HTML element, nor the lowercasing
// of names by the DOM), so `On`, `ON` and `oN`, which are attributes named `on`, are not generated.
function spreadObj(r) {
	const o = [];
	for (const k of ['data-a', 'data-b', 'data-c', '$$x', 'onclick', 'on', 'ONCLICK']) {
		if (r() < 0.45) continue;
		if (k === 'onclick' || k === 'on') o.push([k, pick(r, [{ f: 1 }, { f: 2 }, null])]);
		else if (k === 'ONCLICK') o.push([k, pick(r, [{ f: 1 }, { s: 'x' }, null])]);
		else o.push([k, pick(r, SPREAD_VALUES)]);
	}
	return o;
}
function spreadProgs() {
	const progs = [];
	for (let i = 0; i < PER_FAMILY; i++) {
		const seed = `${args.seed}/spread/${i}`;
		const r = rng(hash(seed));
		const objs = [];
		for (let j = 0; j < 5; j++) objs.push(spreadObj(r));
		const keysOf = (o) => o.map((p) => p[0]);
		const dataKey = (k) => k.startsWith('data-');
		const removed = objs.some((o, j) => j > 0 && keysOf(objs[j - 1]).some((k) => dataKey(k) && !keysOf(o).includes(k)));
		const skipped = objs.some((o) => o.some(([k, v]) => k.startsWith('$$') || (dataKey(k) && v && typeof v === 'object' && 'f' in v)));
		const req = ['attr.spread.merge', 'attr.spread.update'];
		if (removed) req.push('attr.spread.removed');
		if (skipped) req.push('attr.spread.skipped');
		if (objs.some((o) => o.some(([k]) => k === 'onclick' || k === 'on'))) req.push('event.spread.handler');
		if (objs.some((o) => o.some(([k]) => k === 'ONCLICK'))) req.push('event.spread.other-case');
		progs.push({
			seed,
			name: `spread-${String(i).padStart(3, '0')}`,
			objs,
			req,
			desc: 'The attributes of an element with a static attribute and a spread attribute whose object changes'
		});
	}
	return progs;
}
function spreadMain(prog) {
	const lit = (o) => `{ ${o.map(([k, v]) => `${JSON.stringify(k)}: ${spreadValueSrc(v)}`).join(', ')} }`;
	const lines = ['<script>', '\tconst f1 = () => {};', '\tconst f2 = () => {};', `\tlet obj = $state.raw(${lit(prog.objs[0])});`, '\tconst steps = ['];
	for (let j = 1; j < prog.objs.length; j++) lines.push(`\t\t() => { obj = ${lit(prog.objs[j])}; },`);
	lines.push('\t];', '\tlet step = 0;', '</script>', '', '<output><div data-a="s0" {...obj}></div></output>', '<button onclick={() => steps[step++]()}>next</button>');
	return lines.join('\n') + '\n';
}
function spreadTest(prog, res) {
	const expected = res.steps.map((s) => s.attrs);
	return `// Generated by tools/gen-lean-render-unify-tests.js from the Lean model of ApplySpreadAttributes
// (formal/lean/SvelteRender/UnifySpread.lean, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The content attributes of the element after mounting and after each step, sorted by name, as
 *  the model computes them. */
const expected = ${JSON.stringify(expected)};

export default defineTest({
	spec: ${JSON.stringify(prog.req)},
	description: ${JSON.stringify(`${prog.desc} (generated from the Lean model, seed ${prog.seed}; the server output is not modelled, so only the client and hydrate modes run)`)},
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	async test({ target, assert, flushSync }) {
		const [div] = target.querySelectorAll('output div');
		const [button] = target.querySelectorAll('button');
		const attrs = () => [...div.attributes].map((a) => [a.name, a.value]).sort((x, y) => (x[0] < y[0] ? -1 : 1));
		flushSync();
		assert.deepEqual(attrs(), expected[0]);
		for (let i = 1; i < expected.length; i++) {
			button.click();
			flushSync();
			assert.deepEqual(attrs(), expected[i], 'step ' + i);
		}
	}
});
`;
}
function runSpreadModel(progs) {
	const input = progs.map((p) => ({
		family: 'spread',
		element: { input: false, option: false, custom: false },
		steps: p.objs.map((o) => [['data-a', { s: 's0' }], ...o])
	}));
	const out = execFileSync(args.model, ['render-unify'], { cwd: LEAN, input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString();
	return JSON.parse(out);
}

// ---------------------------------------------------------------------------------------------
// Tests

const lit = (v) => JSON.stringify(v);

const CANON = `function canon(nodes) {
	let out = '';
	let text = '';
	const esc = (s) => s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
	const escA = (s) => s.replace(/&/g, '&amp;').replace(/"/g, '&quot;');
	const ns = (el) => (el.namespaceURI === 'http://www.w3.org/2000/svg' ? 'svg:' : el.namespaceURI === 'http://www.w3.org/1998/Math/MathML' ? 'math:' : '');
	for (const n of nodes) {
		if (n.nodeType === 3) text += n.data;
		else if (n.nodeType === 1) {
			out += esc(text);
			text = '';
			const attrs = [...n.attributes].map((a) => [a.name, a.value]);
			attrs.sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			const tag = ns(n) + n.localName;
			out += '<' + tag + attrs.map(([k, v]) => ' ' + k + '="' + escA(v) + '"').join('') + '>' + canon(n.childNodes) + '</' + tag + '>';
		}
	}
	return out + esc(text);
}`;

function mainSvelte(prog) {
	const lines = ['<script>'];
	if (prog.child) lines.push(`\timport Child from './Child.svelte';`);
	lines.push(`\tlet x = $state(${lit(prog.steps[0].x)});`);
	lines.push(`\tlet c = $state(${lit(prog.steps[0].c)});`);
	lines.push('\tconst steps = [');
	for (let i = 1; i < prog.steps.length; i++) {
		const as = ['x', 'c'].filter((k) => prog.steps[i][k] !== prog.steps[i - 1][k]).map((k) => `${k} = ${lit(prog.steps[i][k])};`);
		lines.push(`\t\t() => {${as.length ? ' ' + as.join(' ') + ' ' : ''}},`);
	}
	lines.push('\t];');
	lines.push('\tlet step = 0;');
	lines.push('</script>');
	lines.push('');
	lines.push(`<output>${src(prog.nodes)}</output>`);
	lines.push('<button onclick={() => steps[step++]()}>next</button>');
	return lines.join('\n') + '\n';
}

function childSvelte(prog) {
	const opts = prog.child.filter((n) => n.t === 'options');
	const rest = prog.child.filter((n) => n.t !== 'options');
	// no white space between the options element, the script and the template, and none at the end:
	// the root fragment of the model is exactly the nodes of the program
	return `${src(opts)}<script>\n\tlet { x, c } = $props();\n</script>${src(rest)}`;
}

function testJs(prog, res) {
	const expected = res.steps.map((s) => s.html);
	const ids = res.steps.map((s) => s.elements);
	return `// Generated by tools/gen-lean-render-unify-tests.js from the Lean model of client rendering
// (formal/lean/SvelteRender/Unify*.lean, Annex D.6). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`): adjacent
 *  text nodes merged, attributes sorted, the tags of SVG and MathML elements prefixed. */
${CANON}

/** The DOM after mounting and after each step, as the model computes it. */
const expected = ${JSON.stringify(expected, null, '\t')};

/** The identity of each element, in document order, after each step (same identity: same node). */
const ids = ${JSON.stringify(ids)};

export default defineTest({
	spec: ${JSON.stringify([prog.req].flat())},
	description: ${JSON.stringify(`${prog.desc} (generated from the Lean model, seed ${prog.seed}; ${prog.modesReason})`)},
	kind: 'runtime',
	modes: ${JSON.stringify(prog.modes)},

	async test({ target, assert, flushSync, tick }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		flushSync();
		await tick();
		let els = [...output.querySelectorAll('*')];
		assert.equal(canon(output.childNodes), expected[0]);
		for (let i = 1; i < expected.length; i++) {
			button.click();
			flushSync();
			await tick();
			assert.equal(canon(output.childNodes), expected[i], 'step ' + i);
			const now = [...output.querySelectorAll('*')];
			assert.equal(now.length, ids[i].length, 'number of elements at step ' + i);
			for (let k = 0; k < now.length; k++) {
				const m = ids[i - 1].indexOf(ids[i][k]);
				if (m >= 0) assert.equal(now[k], els[m], 'element ' + k + ' kept at step ' + i);
				else assert.ok(!els.includes(now[k]), 'element ' + k + ' created at step ' + i);
			}
			els = now;
		}
	}
});
`;
}

function build() {
	const progs = [];
	for (const [fam, make] of Object.entries(families)) {
		for (let i = 0; i < PER_FAMILY; i++) {
			const seed = `${args.seed}/${fam}/${i}`;
			const r = rng(hash(seed));
			const prog = make(r);
			prog.seed = seed;
			prog.name = `${fam}-${String(i).padStart(3, '0')}`;
			prog.steps = steps(r, prog.cValues);
			const clientOnly =
				fam === 'ns' || fam === 'opts'
					? 'the namespace that hydration gives to an element whose namespace the HTML parser decides otherwise is implementation-defined, so only the client mode runs'
					: null;
			prog.modes = clientOnly ? ['client'] : ['client', 'hydrate'];
			prog.modesReason = clientOnly ?? 'the server output is not modelled, so only the client and hydrate modes run';
			progs.push(prog);
		}
	}
	return progs;
}

function runModel(progs) {
	const input = progs.map((p) => ({
		main: 'Main',
		components: [
			{ name: 'Main', props: [], fragment: ast(p.nodes) },
			...(p.child ? [{ name: 'Child', props: [{ name: 'x', default: null }, { name: 'c', default: null }], fragment: ast(p.child) }] : [])
		],
		steps: p.steps.map((st) => [
			['x', lit(st.x)],
			['c', lit(st.c)]
		])
	}));
	const out = execFileSync(args.model, ['render'], { cwd: LEAN, input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString();
	return JSON.parse(out);
}

function main() {
	const progs = build();
	const results = runModel(progs);
	const sprogs = spreadProgs();
	const sresults = runSpreadModel(sprogs);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-unify-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	let written = 0;
	const skipped = [];
	for (let i = 0; i < progs.length; i++) {
		const prog = progs[i];
		const res = results[i];
		if (res.error || res.steps.some((s) => s.error)) {
			skipped.push(`${prog.name}: ${JSON.stringify(res.error ?? res.steps.find((s) => s.error).error)}`);
			continue;
		}
		// update_view: the operational result is the denotational one
		for (const s of res.steps) if (s.html !== s.rendered) throw new Error(`${prog.name}: update and render disagree`);
		const dir = path.join(outDir, prog.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSvelte(prog));
		if (prog.child) fs.writeFileSync(path.join(dir, 'Child.svelte'), childSvelte(prog));
		fs.writeFileSync(path.join(dir, 'test.js'), testJs(prog, res));
		written++;
	}
	for (let i = 0; i < sprogs.length; i++) {
		const prog = sprogs[i];
		const res = sresults[i];
		if (res.error) {
			skipped.push(`${prog.name}: ${res.error}`);
			continue;
		}
		const dir = path.join(outDir, prog.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), spreadMain(prog));
		fs.writeFileSync(path.join(dir, 'test.js'), spreadTest(prog, res));
		written++;
	}
	console.log(`${written} tests written to ${path.relative(ROOT, outDir)}${skipped.length ? `, ${skipped.length} programs skipped:` : ''}`);
	for (const s of skipped) console.log('  ' + s);
	if (args.check) {
		let d = '';
		try {
			execFileSync('diff', ['-r', outDir, args.out], { stdio: 'pipe' });
		} catch (e) {
			d = e.stdout.toString();
		}
		fs.rmSync(outDir, { recursive: true, force: true });
		if (d) {
			console.log(d.slice(0, 4000));
			process.exit(1);
		}
		console.log('up to date');
	}
}

main();
