#!/usr/bin/env node
/**
 * Generator of conformance tests for server rendering and hydration from the Lean model of
 * Annex D.7 (spec/93-annex-d-formal/07-ssr.md, formal/lean/SvelteSSR).
 *
 *   node tools/gen-lean-ssr-tests.js [--count N] [--seed S] [--out DIR] [--model "CMD ..."] [--check]
 *
 * It enumerates small programs in the subset that the model formalizes, with expressions in the
 * tiny expression language of formal/lean/SvelteRender/Tiny.lean (the JavaScript oracle of the
 * executable model): text and expression tags, attributes with `class` and `style` attributes and
 * directives, SVG and MathML elements, custom elements, if/each (keyed and unkeyed)/key/await
 * blocks, snippets and render tags, `svelte:element`, `svelte:head`, HTML tags and
 * `svelte:boundary`. Each program has two steps (two sets of values of its state variables).
 *
 * For each program it asks the model (`svelte-model ssr`, one batch) for, in each step: the body
 * and head HTML of the server output, the DOM that parsing the body yields (comments removed),
 * the DOM of the client rendering (SvelteRender's `render`), and the hydration of the server
 * output of step 0 with the values of the step, and whether the hypotheses of the theorems hold
 * (`hyps`). Theorem `ssr_parse` says that the parsed DOM is the client DOM, and Theorem
 * `hydrate_ssr` that the hydration of step 0 with step 0 adopts every node, when their hypotheses
 * hold. The generator checks both conclusions on every program and leaves out (and reports) a
 * program for which they do not hold; it records in each test whether the hypotheses of
 * `ssr_parse` and `hydrate_ssr` hold for the program, or which of them fail (for example, the
 * content of `{@html}` is never serializable, so its programs are outside `ssr_parse`, and only
 * the model's computed conclusion is checked).
 *
 * The test (tests/suite/90-formal-ssr/<name>/) checks:
 *   - server: parsing the body as HTML gives the model's DOM, comments aside
 *     (ssr.output.markers), and the head gives the model's head content;
 *   - client and hydrate: the DOM is the model's; in hydrate mode the elements are the elements
 *     of the server output (api.hydrate.adopt) and the head content is not duplicated; after a
 *     click on a button that assigns the values of step 1, the DOM is the model's DOM of step 1
 *     (api.hydrate.interactive);
 *   - hydrate, when the program has no `svelte:head`, the model hydrates without recovery and the
 *     result is specified (not for a `svelte:element` whose tag differs from the server's): a
 *     second instance, with the values of step 1, hydrated over a copy of the server output of
 *     step 0, has the DOM of the model's hydration, and keeps every element when the model's
 *     hydration creates and removes no block (hydrate.text.repair, hydrate.attribute.repair, the
 *     block mismatch requirements).
 *
 * Each test is tagged with one requirement of its family that the program exercises (`reqs` of
 * the family, decided from the values of the steps and the model's output), with
 * ssr.output.markers and api.hydrate.adopt, which every test checks.
 *
 * Everything is deterministic for a given seed. `--model` defaults to
 * formal/lean/.lake/build/bin/svelte-model (run from formal/lean; build it with `lake build`).
 * `--check` generates into a temporary directory and compares with the existing tests.
 */
import fs from 'node:fs';
import path from 'node:path';
import os from 'node:os';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { parseArgs } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
const LEAN = path.join(ROOT, 'formal', 'lean');

const { values: args } = parseArgs({
	options: {
		count: { type: 'string', default: '8' },
		seed: { type: 'string', default: '1' },
		out: { type: 'string', default: path.join(ROOT, 'tests', 'suite', '90-formal-ssr') },
		model: { type: 'string', default: path.join(LEAN, '.lake', 'build', 'bin', 'svelte-model') },
		check: { type: 'boolean', default: false }
	}
});

const PER_FAMILY = Number(args.count);

// ---------------------------------------------------------------------------------------------
// Deterministic random numbers (mulberry32), as in tools/gen-lean-tests.js

function rng(seed) {
	let a = seed >>> 0;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	return {
		int: (lo, hi) => lo + Math.floor(next() * (hi - lo + 1)),
		pick: (xs) => xs[Math.floor(next() * xs.length)],
		bool: (p = 0.5) => next() < p,
		shuffle: (xs) => {
			const a = xs.slice();
			for (let i = a.length - 1; i > 0; i--) {
				const j = Math.floor(next() * (i + 1));
				[a[i], a[j]] = [a[j], a[i]];
			}
			return a;
		}
	};
}

function hash(s) {
	let h = 2166136261;
	for (const c of s) h = Math.imul(h ^ c.charCodeAt(0), 16777619);
	return h >>> 0;
}

// ---------------------------------------------------------------------------------------------
// Values of the state variables. Strings contain characters that server rendering escapes, but
// no quote or backslash (the tiny language has no escapes in string literals).

const WORDS = ['a', 'x y', 'a<b', 'p&q', '', 'b>c', 'k'];

function lit(v) {
	if (v === null) return 'null';
	if (typeof v === 'string') return `'${v}'`;
	if (Array.isArray(v)) return `[${v.map(lit).join(', ')}]`;
	if (typeof v === 'object') return `{ ${Object.entries(v).map(([k, x]) => `${k}: ${lit(x)}`).join(', ')} }`;
	return String(v);
}

function value(r, type) {
	switch (type) {
		case 'int':
			return r.int(0, 9);
		case 'str':
			return r.pick(WORDS);
		case 'str?':
			return r.bool(0.35) ? null : r.pick(WORDS);
		case 'bool':
			return r.bool();
		case 'ints':
			return r.shuffle([1, 2, 3, 4, 5]).slice(0, r.int(0, 4));
		case 'objs':
			return r.shuffle([1, 2, 3, 4, 5]).slice(0, r.int(0, 4)).map((id) => ({ id, t: r.pick(WORDS) }));
		case 'tag':
			return r.pick(['div', 'span', 'b', null]);
	}
	throw new Error(type);
}

/** The state variables of every program, with their types. */
const VARS = { a: 'int', b: 'int', s: 'str', u: 'str?', f: 'bool', xs: 'ints', os: 'objs', tag: 'tag' };

/** Two steps: the second one changes each variable with probability 1/2 (and a list may keep a
 *  prefix of its items, so that keyed items are retained). */
function steps(r) {
	const s0 = {};
	for (const [k, t] of Object.entries(VARS)) s0[k] = value(r, t);
	const s1 = { ...s0 };
	for (const [k, t] of Object.entries(VARS)) if (r.bool()) s1[k] = value(r, t);
	if (r.bool(0.4) && s0.xs.length) s1.xs = [...s0.xs.slice(0, r.int(0, s0.xs.length)), ...r.shuffle([6, 7, 8]).slice(0, r.int(0, 2))];
	return [s0, s1];
}

// ---------------------------------------------------------------------------------------------
// Expressions of the tiny language

// The client model renders an attribute other than `data-*` and `aria-*` only for a String value
// (formal/lean/SvelteRender/Attrs.lean, `attrStringV`), so attribute expressions are Strings.
const intExpr = (r) => r.pick(['a', 'b', 'a + 1', 'b * 2', 'a % 3', 'xs.length']);
const strExpr = (r) => r.pick(['s', "s + '!'", "a > 4 ? 'big' : 'small'", "'k'", 's']);
const boolExpr = (r) => r.pick(['f', '!f', 'a > 4', 'b % 2 === 0']);
const textExpr = (r) => r.pick([intExpr, strExpr, strExpr, boolExpr])(r);

// ---------------------------------------------------------------------------------------------
// Programs: an internal tree, printed both as Svelte source and as SvelteCore abstract syntax
// (the same forms as tools/gen-lean-tests.js)

const SP = { start: 0, stop: 0 };
const J = (text, kind = 'expression') => ({ kind, span: SP, text });

function avalAst(v) {
	switch (v.t) {
		case 'str':
			return { chunks: { quote: 'double', chunks: [{ text: { raw: v.s, data: v.s, span: SP } }] } };
		case 'expr':
			return { expression: { expr: J(v.e), shorthand: false, span: SP } };
		case 'concat':
			return {
				chunks: {
					quote: 'double',
					chunks: v.parts.map((p) =>
						'e' in p ? { expression: { expr: J(p.e), span: SP } } : { text: { raw: p.s, data: p.s, span: SP } }
					)
				}
			};
	}
	throw new Error(v.t);
}

function avalSrc(v) {
	switch (v.t) {
		case 'str':
			return `="${v.s}"`;
		case 'expr':
			return `={${v.e}}`;
		case 'concat':
			return `="${v.parts.map((p) => ('e' in p ? `{${p.e}}` : p.s)).join('')}"`;
	}
	throw new Error(v.t);
}

function attrAst(a) {
	if (a.t === 'attr') return { attribute: { a: { name: a.name, nameSpan: SP, value: avalAst(a.v), span: SP } } };
	const kind = a.t === 'class' ? 'class_' : 'style';
	return { directive: { d: { kind, name: a.name, modifiers: [], value: a.v ? avalAst(a.v) : null, nameSpan: SP, span: SP } } };
}

function attrSrc(a) {
	if (a.t === 'attr') return ` ${a.name}${avalSrc(a.v)}`;
	return ` ${a.t === 'class' ? 'class' : 'style'}:${a.name}${a.v ? avalSrc(a.v) : ''}`;
}

/** Void elements, written with `/>` (sec-void-elements). */
const VOID = ['meta', 'br', 'hr', 'img'];

const ast = (nodes) => nodes.map(nodeAst);

function elAst(form, name, attrs, kids) {
	const ending = VOID.includes(name) ? 'selfClosing' : 'endTag';
	return { element: { e: { form, name, nameSpan: SP, attributes: attrs, children: ast(kids), ending, span: SP } } };
}

function nodeAst(n) {
	switch (n.t) {
		case 'text':
			return { text: { t: { raw: n.s, data: n.s, span: SP } } };
		case 'expr':
			return { expressionTag: { t: { expr: J(n.e), span: SP } } };
		case 'html':
			return { htmlTag: { t: { expr: J(n.e), span: SP } } };
		case 'el':
			return elAst('regular', n.name, n.attrs.map(attrAst), n.kids);
		case 'dyn':
			return elAst({ special: { kind: 'element' } }, 'svelte:element', [attrAst({ t: 'attr', name: 'this', v: { t: 'expr', e: n.tag } }), ...n.attrs.map(attrAst)], n.kids);
		case 'head':
			return elAst({ special: { kind: 'head' } }, 'svelte:head', [], n.kids);
		case 'boundary':
			return elAst({ special: { kind: 'boundary' } }, 'svelte:boundary', [], n.kids);
		case 'if':
			return {
				ifBlock: {
					b: { branches: n.branches.map((b) => ({ test: J(b.test), body: ast(b.kids), span: SP })), alternate: n.alt ? ast(n.alt) : null, span: SP }
				}
			};
		case 'each':
			return {
				eachBlock: {
					b: {
						expression: J(n.coll),
						context: J(n.ctx, 'pattern'),
						index: n.idx ? { name: n.idx, span: SP } : null,
						key: n.key ? J(n.key) : null,
						body: ast(n.kids),
						fallback: n.fb ? ast(n.fb) : null,
						span: SP
					}
				}
			};
		case 'key':
			return { keyBlock: { b: { expression: J(n.e), body: ast(n.kids), span: SP } } };
		case 'await':
			return {
				awaitBlock: {
					b: {
						expression: J(n.e),
						pending: null,
						thenClause: { pattern: J(n.pat, 'pattern'), body: ast(n.kids), inOpeningTag: true, span: SP },
						catchClause: null,
						span: SP
					}
				}
			};
		case 'snippet':
			return { snippetBlock: { b: { name: { name: n.name, span: SP }, typeParameters: null, parameters: J(n.params, 'parameters'), body: ast(n.kids), span: SP } } };
		case 'render':
			return { renderTag: { t: { expr: J(n.call), span: SP } } };
	}
	throw new Error(n.t);
}

const src = (nodes) => nodes.map(nodeSrc).join('');

function nodeSrc(n) {
	const attrs = (n.attrs ?? []).map(attrSrc).join('');
	switch (n.t) {
		case 'text':
			return n.s;
		case 'expr':
			return `{${n.e}}`;
		case 'html':
			return `{@html ${n.e}}`;
		case 'el':
			return VOID.includes(n.name) ? `<${n.name}${attrs} />` : `<${n.name}${attrs}>${src(n.kids)}</${n.name}>`;
		case 'dyn':
			return `<svelte:element this={${n.tag}}${attrs}>${src(n.kids)}</svelte:element>`;
		case 'head':
			return `<svelte:head>${src(n.kids)}</svelte:head>`;
		case 'boundary':
			return `<svelte:boundary>${src(n.kids)}</svelte:boundary>`;
		case 'if':
			return n.branches.map((b, i) => `{${i === 0 ? '#if' : ':else if'} ${b.test}}${src(b.kids)}`).join('') + (n.alt ? `{:else}${src(n.alt)}` : '') + '{/if}';
		case 'each':
			return `{#each ${n.coll} as ${n.ctx}${n.idx ? `, ${n.idx}` : ''}${n.key ? ` (${n.key})` : ''}}${src(n.kids)}${n.fb ? `{:else}${src(n.fb)}` : ''}{/each}`;
		case 'key':
			return `{#key ${n.e}}${src(n.kids)}{/key}`;
		case 'await':
			return `{#await ${n.e} then ${n.pat}}${src(n.kids)}{/await}`;
		case 'snippet':
			return `{#snippet ${n.name}(${n.params})}${src(n.kids)}{/snippet}`;
		case 'render':
			return `{@render ${n.call}}`;
	}
	throw new Error(n.t);
}

const el = (name, attrs, kids) => ({ t: 'el', name, attrs, kids });
const text = (s) => ({ t: 'text', s });
const expr = (e) => ({ t: 'expr', e });
const attr = (name, v) => ({ t: 'attr', name, v });
const ex = (e) => ({ t: 'expr', e });

/** A small fragment: elements, text and expression tags. */
function leaf(r, depth = 0) {
	const k = r.int(0, depth > 1 ? 2 : 3);
	if (k === 0) return [expr(textExpr(r))];
	if (k === 1) return [text(r.pick(['x', 'y z', 'w: '])), expr(textExpr(r))];
	if (k === 2) return [el(r.pick(['span', 'b', 'i']), [], [expr(textExpr(r))])];
	return [el('div', r.bool() ? [attr('data-v', ex(textExpr(r)))] : [], leaf(r, depth + 1))];
}

// ---------------------------------------------------------------------------------------------
// What a program exercises

/** The value of a tiny-language expression (which is also JavaScript) in the values of a step. */
function ev(e, st) {
	return new Function(...Object.keys(st), `return (${e});`)(...Object.values(st));
}
const anyStep = (p, f) => p.steps.some((st) => f(st));
const hasEsc = (v) => typeof v === 'string' && /[&<>]/.test(v);
/** Whether the model's hydration of the server output of step 0 with step 1 has an action. */
const repairs = (res, kind) => res.steps[1].hydrated.outcome === 'hydrated' && res.steps[1].hydrated.actions.includes(kind);
/** Whether it creates or removes a block. */
const creates = (res) =>
	res.steps[1].hydrated.outcome === 'hydrated' && res.steps[1].hydrated.actions.some((a) => a === 'createBlock' || (a && a.remove !== undefined));

// ---------------------------------------------------------------------------------------------
// Program families. Each returns { reqs, desc, nodes, head?, specials?, adjust?, noRepair? }
// (`adjust` changes the steps so that the second one exercises a hydration mismatch more often;
// `noRepair` tells when the hydration of the server output of step 0 with step 1 is not checked) (`specials`: special
// elements at the top level of the component, outside the <output> element); `reqs` are candidate requirement
// ids with a predicate on the program and the model's result (or `true`); a candidate marked
// 'fallback' is chosen only when no other one holds.

const families = {
	text(r) {
		const nodes = [];
		const n = r.int(1, 3);
		for (let i = 0; i < n; i++)
			nodes.push(el(r.pick(['p', 'span']), [], [text(r.pick(['n: ', 'v ', ''])), expr(r.pick(['s', 'u', textExpr(r)])), ...(r.bool() ? [text(' / '), expr(textExpr(r))] : [])]));
		if (r.bool(0.4)) nodes.push(expr(r.pick(['u', 's'])));
		return {
			reqs: [
				['text.server.escape', (p) => anyStep(p, (st) => hasEsc(st.s) || hasEsc(st.u))],
				['markup.expression-tag.server', true],
				['hydrate.text.repair', (p, res) => repairs(res, 'setText')]
			],
			desc: 'Expression tags: the server output, the hydrated DOM and its text repairs are those of the model',
			nodes
		};
	},
	attrs(r) {
		const attrs = [];
		if (r.bool(0.7)) attrs.push(attr('title', ex(r.pick(['u', 's', 'f ? s : null']))));
		if (r.bool(0.6)) attrs.push(attr('data-x', r.bool() ? ex(strExpr(r)) : { t: 'concat', parts: [{ s: 'n' }, { e: 'a' }, { s: '-' }, { e: 's' }] }));
		if (r.bool(0.5)) attrs.push(attr('class', r.bool() ? ex(r.pick(['s', "f ? 'on x' : 'off'"])) : { t: 'concat', parts: [{ s: 'k ' }, { e: 's' }] }));
		if (r.bool(0.5)) attrs.push({ t: 'class', name: r.pick(['on', 'big']), v: ex(boolExpr(r)) });
		if (r.bool(0.4)) attrs.push(attr('style', { t: 'concat', parts: [{ s: 'width: ' }, { e: 'a' }, { s: 'px' }] }));
		if (r.bool(0.4)) attrs.push({ t: 'style', name: 'color', v: ex("f ? 'red' : null") });
		if (!attrs.length) attrs.push(attr('title', ex('s')));
		const names = new Set(attrs.map((a) => a.t + ':' + a.name));
		const title = attrs.find((a) => a.t === 'attr' && a.name === 'title');
		return {
			reqs: [
				['attr.server.nullish', (p) => !!title && anyStep(p, (st) => ev(title.v.e, st) == null)],
				['attr.server.escape', (p, res) => /&amp;|&quot;/.test(res.steps.map((s) => s.body).join(''))],
				['class.server', () => names.has('class:on') || names.has('class:big')],
				['style.server', () => names.has('style:color')],
				['hydrate.attribute.repair', (p, res) => repairs(res, 'setAttr') || repairs(res, 'removeAttr')],
				['attr.server.serialize', true, 'fallback']
			],
			desc: 'Attributes, class and style: the server output, the hydrated DOM and its attribute repairs are those of the model',
			nodes: [el('div', attrs, leaf(r, 1))]
		};
	},
	if(r) {
		const test = r.pick(['f', '!f', boolExpr(r)]);
		const elif = r.bool(0.4);
		return {
			reqs: [
				['if.hydrate.mismatch', (p, res) => creates(res)],
				['if.server', true]
			],
			desc: 'If blocks: the server output and the hydration of the server output of another branch are those of the model',
			adjust: (st, r) => {
				if (r.bool(0.6)) st[1].f = !st[0].f;
			},
			nodes: [el('div', [], [{ t: 'if', branches: [{ test, kids: leaf(r) }, ...(elif ? [{ test: 'a > 4', kids: [el('i', [], [expr('a')])] }] : [])], alt: r.bool(0.7) ? leaf(r) : null }])]
		};
	},
	each(r) {
		const objs = r.bool();
		const keyed = r.bool();
		const fb = r.bool() ? [el('p', [], [text('none')])] : null;
		const node = objs
			? { t: 'each', coll: 'os', ctx: 'o', idx: r.bool(0.3) ? 'i' : null, key: keyed ? 'o.id' : null, kids: [el('li', [attr('data-id', ex('o.id'))], [expr('o.t')])], fb }
			: { t: 'each', coll: 'xs', ctx: 'x', idx: null, key: keyed ? 'x' : null, kids: [el('li', [], [expr('x'), ...(r.bool() ? [text(':'), expr('a')] : [])])], fb };
		const coll = node.coll;
		return {
			reqs: [
				['each.hydrate.count', (p) => p.steps[0][coll].length > 0 && p.steps[1][coll].length > 0 && p.steps[0][coll].length !== p.steps[1][coll].length],
				['each.hydrate.mismatch', (p) => (p.steps[0][coll].length === 0) !== (p.steps[1][coll].length === 0)],
				['each.server.key', () => keyed],
				['each.server', true]
			],
			desc: 'Each blocks: the server output and the hydration of the server output of other items are those of the model',
			adjust: (st, r) => {
				if (r.bool(0.5)) st[1][coll] = coll === 'xs' ? value(r, 'ints') : value(r, 'objs');
			},
			nodes: [el('ul', [], [node])]
		};
	},
	keyAwait(r) {
		const isKey = r.bool();
		return {
			reqs: isKey ? [['key.server', true]] : [['await.server.value', true]],
			desc: isKey
				? 'Key blocks: the server output and its hydration are those of the model'
				: 'Await blocks with a value that is not a thenable: the server output and its hydration are those of the model',
			nodes: [
				el('div', [], [
					isKey
						? { t: 'key', e: r.pick(['a', 's', 'f']), kids: leaf(r) }
						: { t: 'await', e: r.pick(['s', 'a', 'xs']), pat: 'v', kids: [el('span', [], [expr(r.pick(['v', "v + ''"]))])] }
				])
			]
		};
	},
	ns(r) {
		const svg = el('svg', [attr('width', ex("a + 10 + ''"))], [
			el('g', [attr('fill', ex(r.pick(['s', "f ? 'red' : 'blue'"])))], [el('circle', [attr('r', ex("a + ''"))], [])]),
			...(r.bool(0.7) ? [el('foreignObject', [], [el('div', [], [expr(textExpr(r))])])] : []),
			...(r.bool() ? [el('text', [], [expr('s')])] : [])
		]);
		const math = el('math', [], [el('mi', [], [expr(r.pick(['a', 's']))]), ...(r.bool() ? [el('mn', [], [expr('b')])] : [])]);
		return {
			reqs: [['ns.server-case', true]],
			desc: 'SVG and MathML elements: the server output, parsed in the namespaces of the HTML parser, is the DOM of the model',
			nodes: r.bool(0.7) ? [svg, ...(r.bool() ? [math] : [])] : [math]
		};
	},
	custom(r) {
		return {
			reqs: [['markup.element.server', true]],
			desc: 'Custom elements (not defined) with data attributes: the server output and its hydration are those of the model',
			nodes: [el(r.pick(['my-el', 'x-box']), [attr('data-a', ex('s')), ...(r.bool() ? [attr('data-n', ex(intExpr(r)))] : [])], leaf(r, 1))]
		};
	},
	snippet(r) {
		const two = r.bool();
		return {
			reqs: [
				['render.server', true],
				['snippet.server', true]
			],
			desc: 'Snippets and render tags: the server output and its hydration are those of the model',
			nodes: [
				{ t: 'snippet', name: 'row', params: 'p', kids: [el('span', [], [expr('p')]), ...(r.bool() ? [text('-'), expr('s')] : [])] },
				el('div', [], [{ t: 'render', call: `row(${textExpr(r)})` }, ...(two ? [{ t: 'render', call: `row(${intExpr(r)})` }] : [])]),
				...(r.bool(0.4) ? [{ t: 'if', branches: [{ test: 'f', kids: [{ t: 'render', call: 'row(a)' }] }], alt: null }] : [])
			]
		};
	},
	element(r) {
		return {
			reqs: [
				['svelte-element.hydrate', (p) => p.steps[0].tag !== null],
				['svelte-element.server', true]
			],
			desc: 'svelte:element: the server output and its hydration are those of the model',
			adjust: (st, r) => {
				if (r.bool(0.5)) st[1].tag = r.pick(['div', 'span', 'b', null].filter((t) => t !== st[0].tag));
			},
			// hydrating the element of another tag is implementation-defined (Annex E, 16-special-elements)
			noRepair: (st) => st[0].tag !== st[1].tag,
			nodes: [el('div', [], [{ t: 'dyn', tag: 'tag', attrs: [attr('data-a', ex(strExpr(r)))], kids: leaf(r, 1) }])]
		};
	},
	head(r) {
		const metas = [el('meta', [attr('data-gen', { t: 'str', s: 'a' }), attr('content', ex(strExpr(r)))], [])];
		if (r.bool()) metas.push(el('meta', [attr('data-gen', { t: 'str', s: 'b' }), attr('name', ex('u'))], []));
		const inIf = r.bool(0.3);
		return {
			head: true,
			reqs: [
				['svelte-head.hydrate', true],
				['svelte-head.server', true]
			],
			desc: 'svelte:head: the head output, the head content after hydration (not duplicated) and its updates are those of the model',
			specials: [{ t: 'head', kids: inIf ? [{ t: 'if', branches: [{ test: 'f', kids: metas }], alt: [el('meta', [attr('data-gen', { t: 'str', s: 'c' })], [])] }] : metas }],
			nodes: leaf(r)
		};
	},
	html(r) {
		const v = r.pick(["'<i>k</i>'", "'a b'", "'<b>x</b>y'", "f ? '<i>k</i>' : 'p q'", "'<span>n</span>'"]);
		return {
			reqs: [
				['hydrate.html.kept', (p) => ev(v, p.steps[0]) !== ev(v, p.steps[1])],
				['html-tag.server', true]
			],
			desc: 'HTML tags: the server output is the value, and hydration keeps it',
			adjust: (st, r) => {
				if (r.bool(0.6)) st[1].f = !st[0].f;
			},
			nodes: [el('div', [], r.bool() ? [{ t: 'html', e: v }] : [text('['), { t: 'html', e: v }, text(']')])]
		};
	},
	boundary(r) {
		return {
			reqs: [['svelte-boundary.server.content', true]],
			desc: 'svelte:boundary without pending: the server output is its content',
			nodes: [{ t: 'boundary', kids: [el('section', [], leaf(r))] }]
		};
	}
};

function chooseReq(prog, res) {
	const holds = (p) => (typeof p === 'function' ? p(prog, res) : p);
	let ok = prog.reqs.filter(([, p, fb]) => !fb && holds(p)).map(([id]) => id);
	if (!ok.length) ok = prog.reqs.filter(([, p, fb]) => fb && holds(p)).map(([id]) => id);
	return ok.length ? rng(hash(`${prog.seed}/req`)).pick(ok) : null;
}

// ---------------------------------------------------------------------------------------------
// Test files

const CANON = `function canon(nodes, strictClass) {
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
			const attrs = [];
			for (const a of n.attributes) {
				if (a.name === 'class') {
					const t = [...new Set(a.value.split(/\\s+/).filter(Boolean))].sort();
					if (t.length || strictClass) attrs.push(['class', t.join(' ')]);
				} else if (a.name === 'style') {
					const d = [];
					for (let i = 0; i < n.style.length; i++) {
						const p = n.style[i];
						d.push(p + ':' + n.style.getPropertyValue(p) + (n.style.getPropertyPriority(p) ? '!important' : ''));
					}
					if (d.length) attrs.push(['style', d.sort().join(';')]);
				} else attrs.push([a.name, a.value]);
			}
			attrs.sort((x, y) => (x[0] < y[0] ? -1 : x[0] > y[0] ? 1 : 0));
			const tag = ns(n) + n.localName;
			out += '<' + tag + attrs.map(([k, v]) => ' ' + k + '="' + escA(v) + '"').join('') + '>' + canon(n.childNodes, strictClass) + '</' + tag + '>';
		}
	}
	return out + esc(text);
}`;

/** The hypotheses of the theorems that fail in a step (`hyps` of `svelte-model ssr`). */
function failedHyps(step, names) {
	const h = step.hyps ?? {};
	return names.filter((n) => h[n] !== true);
}

/** Which theorem covers the program, for the comments of the test. */
function theoremNote(res) {
	const parse = [...new Set(res.steps.flatMap((s) => failedHyps(s, ['adm', 'healthy', 'wf'])))];
	const hyd = failedHyps(res.steps[0], ['tsep']);
	const what = { adm: 'admissible attributes', healthy: 'no failed boundary', wf: 'serializable body', tsep: 'separated empty runs' };
	const p = parse.length ? `checked against the model only: the hypotheses of ssr_parse do not hold (${parse.map((n) => what[n]).join(', ')})` : 'Theorem ssr_parse: its hypotheses hold in every step';
	const h = hyd.length
		? 'checked against the model only: the hypotheses of hydrate_ssr do not hold (separated empty runs)'
		: parse.length
			? "Theorem hydrate_ssr for the server's nodes, whose hypotheses hold in step 0; the hydration of the parsed HTML is checked against the model"
			: 'Theorem ssr_hydrate: its hypotheses hold in step 0';
	return { parse: p, hydrate: h };
}

function testJs(prog, res, repair) {
	const note = theoremNote(res);
	const html = res.steps.map((s) => s.html);
	const head = prog.head ? res.steps.map((s) => s.headHtml) : null;
	return `// Generated by tools/gen-lean-ssr-tests.js from the Lean model of server rendering and
// hydration (formal/lean/SvelteSSR, Annex D.7). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The canonical DOM of the model (formal/lean/SvelteRender/Command.lean, \`canon\`; comments are
 *  left out). Without \`strictClass\` (the program has \`class:\` directives), a \`class\` attribute
 *  without classes is dropped (class.server). */
${CANON}

const strictClass = ${prog.strictClass};

/** The DOM of the model in each step: the client rendering, which is also the parsed server
 *  output without comments (${note.parse}). Hydration of the server output adopts it
 *  (${note.hydrate}). */
const expected = ${JSON.stringify(html, null, '\t')};

/** The content of svelte:head of the model in each step (null: the program has none). */
const head = ${JSON.stringify(head)};

/** The model's hydration of the server output of step 0 with the values of step 1: the DOM, and
 *  whether it keeps every element (no block is created or removed). Null: not checked. */
const repair = ${JSON.stringify(repair)};

export default defineTest({
	spec: ${JSON.stringify(prog.spec)},
	description: ${JSON.stringify(`${prog.desc} (generated from the Lean model, seed ${prog.seed})`)},
	kind: 'runtime',

	async test({ target, assert, flushSync, mode, instance, document }) {
		const [output] = target.querySelectorAll('output');
		const [button] = target.querySelectorAll('button');
		const { Self, hydrate, unmount, pre } = instance.api;
		assert.equal(canon(output.childNodes, strictClass), expected[0], 'the DOM');
		// api.hydrate.adopt: the elements are those of the server output
		if (mode === 'hydrate') assert.deepEqual([...output.querySelectorAll('*')], pre.elements, 'hydration adopts the elements');
		// svelte-head.server, svelte-head.hydrate: the head content, once
		if (head) assert.equal(canon(document.head.querySelectorAll('[data-gen]'), strictClass), head[0], 'the head');
		button.click();
		flushSync();
		// api.hydrate.interactive
		assert.equal(canon(output.childNodes, strictClass), expected[1], 'the DOM after the update');
		if (head) assert.equal(canon(document.head.querySelectorAll('[data-gen]'), strictClass), head[1], 'the head after the update');
		if (mode === 'hydrate' && repair) {
			// the server output of step 0, hydrated with the values of step 1
			const d = document.createElement('div');
			document.body.appendChild(d);
			d.innerHTML = pre.html;
			const elements = [...d.querySelectorAll('output *')];
			const app = hydrate(Self, { target: d, props: { start: 1 } });
			flushSync();
			const [out] = d.querySelectorAll('output');
			assert.equal(canon(out.childNodes, strictClass), repair.html, 'hydrating the server output of other values');
			if (repair.kept) assert.deepEqual([...out.querySelectorAll('*')], elements, 'the repairs keep the elements');
			await unmount(app);
			d.remove();
		}
	},

	testServer({ html, head: headHtml, assert }) {
		// ssr.output.markers: the body parsed as HTML, comments aside, is the DOM of the model
		const div = document.createElement('div');
		div.innerHTML = html;
		const [output] = div.querySelectorAll('output');
		assert.equal(canon(output.childNodes, strictClass), expected[0], 'the parsed server output');
		if (head) {
			const h = document.createElement('div');
			h.innerHTML = headHtml;
			assert.equal(canon(h.querySelectorAll('[data-gen]'), strictClass), head[0], 'the parsed head output');
		}
	}
});
`;
}

function mainSvelte(prog) {
	const [s0, s1] = prog.steps;
	const lines = ['<script>', "\timport { hydrate, unmount } from 'svelte';", "\timport Self from './main.svelte';", '', '\tlet { start = 0 } = $props();', ''];
	lines.push('\t/** The values of the state variables in the two steps. */');
	lines.push(`\tconst S = [${lit(s0)}, ${lit(s1)}];`);
	for (const k of Object.keys(VARS)) lines.push(`\tlet ${k} = $state(S[start].${k});`);
	const assigns = Object.keys(VARS)
		.filter((k) => JSON.stringify(s0[k]) !== JSON.stringify(s1[k]))
		.map((k) => `${k} = S[1].${k};`);
	lines.push(`\tconst next = () => {${assigns.length ? ' ' + assigns.join(' ') + ' ' : ''}};`);
	lines.push('');
	lines.push('\t// the server output around this instance, before hydration (the test reads it in hydrate mode)');
	lines.push("\tconst o = typeof document === 'undefined' ? null : document.querySelector('output');");
	lines.push("\tconst pre = { html: o ? o.parentNode.innerHTML : '', elements: o ? [...o.querySelectorAll('*')] : [] };");
	lines.push('\texport const api = { Self, hydrate, unmount, pre };');
	lines.push('</script>');
	lines.push('');
	if (prog.specials) lines.push(src(prog.specials));
	lines.push(`<output>${src(prog.nodes)}</output>`);
	lines.push('<button onclick={next}>next</button>');
	return lines.join('\n') + '\n';
}

// ---------------------------------------------------------------------------------------------
// Main

function build() {
	const progs = [];
	const seed = Number(args.seed);
	for (const [fam, make] of Object.entries(families)) {
		for (let i = 0; i < PER_FAMILY; i++) {
			const r = rng(hash(`${seed}/${fam}/${i}`));
			const prog = make(r);
			prog.seed = `${seed}/${fam}/${i}`;
			prog.name = `${fam.replace(/[A-Z]/g, (c) => '-' + c.toLowerCase())}-${String(i).padStart(3, '0')}`;
			prog.steps = steps(r);
			prog.adjust?.(prog.steps, r);
			prog.strictClass = !/"kind":"class_"/.test(JSON.stringify(ast(prog.nodes)));
			progs.push(prog);
		}
	}
	return progs;
}

function runModel(progs) {
	const input = progs.map((p) => ({
		main: 'Main',
		components: [{ name: 'Main', props: [], fragment: ast([...(p.specials ?? []), ...p.nodes]) }],
		steps: p.steps.map((st) => Object.entries(st).map(([k, v]) => [k, lit(v)]))
	}));
	const parts = args.model.split(' ');
	const out = execFileSync(parts[0], [...parts.slice(1), 'ssr'], { cwd: LEAN, input: JSON.stringify(input), maxBuffer: 1 << 28 }).toString();
	return JSON.parse(out);
}

function main() {
	const progs = build();
	const results = runModel(progs);
	const outDir = args.check ? fs.mkdtempSync(path.join(os.tmpdir(), 'lean-ssr-tests-')) : args.out;
	if (!args.check) fs.rmSync(outDir, { recursive: true, force: true });
	fs.mkdirSync(outDir, { recursive: true });
	let written = 0;
	const skipped = [];
	const covered = { parse: 0, hydrate: 0, ssrHydrate: 0 };
	for (let i = 0; i < progs.length; i++) {
		const prog = progs[i];
		const res = results[i];
		const bad = res.error ?? res.steps?.find((s) => s.error || typeof s.html !== 'string');
		if (bad || !res.steps) {
			skipped.push(`${prog.name}: model error ${JSON.stringify(bad ?? res)}`);
			continue;
		}
		// Theorem ssr_parse: the parsed server output is the client DOM (when it is well formed)
		const unparsed = res.steps.findIndex((s) => s.parsed !== s.html);
		if (unparsed >= 0) {
			const s = res.steps[unparsed];
			skipped.push(`${prog.name}: in step ${unparsed}, the parsed server output is not the client DOM (outside the hypotheses of ssr_parse): ${s.parsed} / ${s.html}`);
			continue;
		}
		// Theorem hydrate_ssr: hydrating the server output with the same values adopts every node
		const h0 = res.steps[0].hydrated;
		if (h0.outcome !== 'hydrated' || !h0.adopted || h0.html !== res.steps[0].html) {
			skipped.push(`${prog.name}: the hydration of the server output with the same values does not adopt it (outside the hypotheses of hydrate_ssr): ${JSON.stringify(h0)}`);
			continue;
		}
		if (!prog.strictClass && res.steps.some((s) => s.html.includes('class=""'))) throw new Error(`${prog.name}: an empty class attribute in a program with class: directives`);
		prog.req = chooseReq(prog, res);
		if (!prog.req) {
			skipped.push(`${prog.name}: the program exercises none of the requirements of its family`);
			continue;
		}
		prog.spec = [...new Set([prog.req, 'ssr.output.markers', 'api.hydrate.adopt'])];
		const h1 = res.steps[1].hydrated;
		const repair =
			!prog.head && !prog.noRepair?.(prog.steps) && h1.outcome === 'hydrated'
				? { html: h1.html, kept: h1.actions.every((a) => (typeof a === 'string' ? a !== 'createBlock' : a.remove === undefined)) }
				: null;
		const note = theoremNote(res);
		if (note.parse.startsWith('Theorem')) covered.parse++;
		if (note.hydrate.startsWith('Theorem')) covered.hydrate++;
		if (note.hydrate.startsWith('Theorem ssr_hydrate')) covered.ssrHydrate++;
		const dir = path.join(outDir, prog.name);
		fs.mkdirSync(dir, { recursive: true });
		fs.writeFileSync(path.join(dir, 'main.svelte'), mainSvelte(prog));
		fs.writeFileSync(path.join(dir, 'test.js'), testJs(prog, res, repair));
		written++;
	}
	console.log(`${written} tests written to ${path.relative(ROOT, outDir)} (hypotheses of ssr_parse hold for ${covered.parse}, of hydrate_ssr for ${covered.hydrate}, of ssr_hydrate for ${covered.ssrHydrate})${skipped.length ? `, ${skipped.length} programs skipped:` : ''}`);
	for (const s of skipped) console.log('  ' + s);
	if (args.check) {
		let d = '';
		if (!fs.existsSync(args.out)) d = `${args.out} does not exist`;
		else
			try {
				execFileSync('diff', ['-r', outDir, args.out], { stdio: 'pipe' });
			} catch (e) {
				// diff exits with 1 for differences and 2 for trouble
				d = e.stdout.toString() + e.stderr.toString() || `diff failed with status ${e.status}`;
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
