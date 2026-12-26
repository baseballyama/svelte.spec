#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-16-special-elements-09) for `<svelte:element>` from the
 * Lean model (formal/lean/SvelteRender/Pkg16SpecialElements09*.lean, `svelte-model svelte-element`): creation,
 * change of the tag, attributes and directives next to a regular element, `bind:this`, intros, properties of
 * custom elements, invalid names, and the checks of development mode on the client and the server.
 *
 * After the mount and after each step a test compares one list: the calls of actions and attachments and of their
 * cleanup functions, those of `update` functions and of transition functions (sorted), the variables of `bind:this`, and the document.
 * An element is `#n`, where n is its place in the order in which the elements first appear in the document (the
 * document is read before the calls are printed), so that the lists tell whether an element is the same one as before.
 *
 *   node tools/lean-packages/16-special-elements-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-16-special-elements-09';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

const [CREATE, CHANGE, NULL, INTRO, ATTRS, CUSTOM, NAME, THIS, VOID] = [
	'create', 'tag-change', 'bind-this-null', 'intro', 'attributes', 'custom-element-props', 'invalid-name-client', 'invalid-this-value', 'void-content-warning'
].map((x) => `svelte-element.${x}`);

/**
 * The value of an attribute: no value, a text, an expression, or a sequence of texts and expressions.
 * @typedef {{ e: string }} Expr
 * @typedef {true | string | Expr | (string | Expr)[]} AVal
 * @typedef {['attr' | 'styleDir', string, AVal] | ['class' | 'style', AVal] | ['classDir' | 'on', string, string] | ['use', string, string | null] | ['attach' | 'bind', string] | ['in', string, boolean]} Item
 */
/**
 * The nodes of a template; `blank` is a comment.
 * @typedef {['text', (string | Expr)[]] | ['blank'] | ['el', string, string, Item[], Node[]] | ['dyn', string, string, Item[], Node[]] | ['if', string, Node[]] | ['bound', Node[], [string, Node[]] | null]} Node
 * @typedef {{ fn: string } | string | number | boolean | null | undefined | any[]} Value
 * @typedef {['update', Record<string, Value>] | ['assign', string]} Step
 */
/**
 * `scope`: the variables that the template reads; `refs`: those of `bind:this`. `how`: `page` compares the list
 * after each step; `attempt` mounts the component in a detached element and compares the exceptions; `error` expects
 * that the mount and the server rendering throw a runtime error. `server`: the test also runs on the server.
 * @typedef {{ name: string, spec: string[], what: string, template: Node[], scope: Record<string, Value>, refs?: string[], steps?: Step[], dev?: boolean, customs?: Record<string, string[]>, how?: 'attempt' | 'error', server?: boolean }} Case
 */
/** @type {Case[]} */
const cases = [];
/** @param {Case} x */
const add = (x) => cases.push(x);

/** @param {string} e @returns {Expr} */
const e = (e) => ({ e });
/** A function that records its calls. @param {string} fn */
const f = (fn) => ({ fn });
/** @param {string} tag @param {Item[]} items @param {...Node} kids @returns {Node} */
const el = (tag, items, ...kids) => ['el', 'html', tag, items, kids];
/** @param {string} te @param {Item[]} items @param {...Node} kids @returns {Node} */
const dyn = (te, items, ...kids) => ['dyn', 'html', te, items, kids];
/** @param {...(string | Expr)} ps @returns {Node} */
const text = (...ps) => ['text', ps];
/** @param {string} name @param {...Value} values @returns {Step[]} */
const each = (name, ...values) => values.map((v) => ['update', { [name]: v }]);

// ---- creation and change of the tag -------------------------------------------------------------
add({
	name: 'names', spec: [CREATE, CHANGE],
	what: 'a String makes one element with that name, lowercased in the HTML namespace and as written in the SVG namespace, with the attributes and the content; another String makes a new element',
	template: [
		dyn('tag', [['attr', 'data-x', e('x')]], text('a', e('x')), el('i', [], text('b'))),
		['el', 'svg', 'svg', [], [['dyn', 'svg', 'tag', [['attr', 'data-x', e('x')]], [['el', 'svg', 'g', [], []]]]]]
	],
	scope: { tag: 'DIV', x: 'one' },
	steps: [...each('tag', 'div', 'Section', 'x-Tag'), ...each('x', 'two'), ...each('tag', 'linearGradient', 'h1')]
});
/** @type {Item[]} */
const ALL = [
	['attr', 'data-a', e('a')], ['use', 'act', 'p'], ['class', ['k ', e('c')]], ['attr', 'title', 'text'], ['classDir', 'on', 'c'], ['attach', 'att'],
	['attr', 'data-b', ['<', e('a'), '>']], ['style', e('s')], ['styleDir', 'color', e('c')], ['on', 'ping', 'h'], ['use', 'other', null], ['styleDir', '--v', ['v', e('a')]]
];
const VALUES = { a: 'a1', c: 'red', s: 'width: 1px', p: 'p1', act: f('act'), other: f('other'), att: f('att1'), h: f('h1') };
add({
	name: 'like-regular', spec: [ATTRS, CREATE, CHANGE],
	what: 'attributes, event attributes, class: and style: directives, actions, attachments and bind:this give the element of svelte:element what they give a regular element with the same start tag: at the mount, after changes of each value, and on the new element after a change of the tag',
	template: [dyn('tag', [...ALL, ['bind', 'one']], text(e('a'))), el('section', [...ALL, ['bind', 'two']], text(e('a')))],
	scope: { tag: 'section', ...VALUES }, refs: ['one', 'two'],
	steps: [
		...each('a', 'a2', 5, null), ...each('c', 'blue', '', null, 'green'), ...each('s', 'height: 2px', null), ...each('p', 'p2'), ...each('att', f('att2'), null, f('att3')), ...each('h', f('h2')),
		['update', { tag: 'p', a: 'a3' }], ['update', { a: 'a4', p: 'p3', c: null }]
	]
});
add({
	name: 'attribute-values', spec: [ATTRS],
	what: 'values of every type give an attribute of svelte:element what they give that attribute of a regular element, also when they replace each other; class values that are objects and arrays too',
	template: [
		dyn('tag', [['attr', 'data-v', e('v')], ['attr', 'foo', e('v')], ['class', e('c')]]),
		el('div', [['attr', 'data-v', e('v')], ['attr', 'foo', e('v')], ['class', e('c')]])
	],
	scope: { tag: 'div', v: undefined, c: null },
	steps: [...each('v', 'x', 0, '', false, undefined, true, null, 'y', undefined), ...each('c', ['a', null, 'b c'], 'd', 'e d', undefined)]
});
add({
	name: 'nested', spec: [CHANGE, NULL, CREATE],
	what: 'when the outer tag changes, the elements in it are made again, and every bind:this refers to the new element; when it becomes falsy, all of them are null; a change of the inner tag keeps the outer element',
	template: [dyn('outer', [['bind', 'a'], ['use', 'act', null]], text('t'), dyn('inner', [['bind', 'b'], ['attach', 'att']], el('b', [['bind', 'c'], ['use', 'act', null]]))), el('p', [['bind', 'd']])],
	scope: { outer: 'div', inner: 'span', act: f('act'), att: f('att') }, refs: ['a', 'b', 'c', 'd'],
	steps: [...each('inner', 'em'), ...each('outer', 'section'), ...each('inner', null), ...each('outer', 'div'), ...each('inner', 'em'), ...each('outer', undefined), ['update', { inner: 'i' }], ...each('outer', 'nav')]
});
add({
	name: 'bind-null', spec: [NULL, CHANGE],
	what: 'bind:this is null after each falsy value of the tag, and undefined while there has been no element; a value that user code assigned in the meantime stays',
	template: [dyn('tag', [['bind', 'x']]), ['if', 'show', [dyn('tag', [['bind', 'y']], text('y'))]]],
	scope: { tag: null, show: false }, refs: ['x', 'y'],
	steps: [
		...each('tag', 'a', null, 'a', undefined, 'b', '', 'b', 0, 'b', false), ['update', { show: true }], ...each('tag', 'i', null, 'i'), ['update', { show: false }], ['update', { show: true, tag: 'u' }],
		['assign', 'x'], ...each('tag', null, 'q'), ['assign', 'y'], ...each('tag', 's')
	]
});

// ---- intros ------------------------------------------------------------------------------------
add({
	name: 'intro', spec: [INTRO],
	what: 'an element that replaces another one plays no intro, local or global, nor does its content; an element that is made for a String after a falsy value plays those that it plays in an if block that shows it',
	template: [
		dyn('tag', [['in', 'local', false]], el('b', [['in', 'inLocal', false]]), ['if', 'yes', [el('i', [['in', 'inBlock', false]]), el('u', [['in', 'inGlobal', true]])]]),
		dyn('tag', [['in', 'global', true]]),
		['if', 'tag', [el('p', [['in', 'ifLocal', false]], el('b', [['in', 'ifInLocal', false]]), ['if', 'yes', [el('i', [['in', 'ifInBlock', false]]), el('u', [['in', 'ifInGlobal', true]])]])]]
	],
	scope: { tag: null, yes: true, ...Object.fromEntries(['local', 'global', 'inLocal', 'inBlock', 'inGlobal', 'ifLocal', 'ifInLocal', 'ifInBlock', 'ifInGlobal'].map((n) => [n, f(n)])) },
	steps: [...each('tag', 'div', 'p', 'div', '', 'div'), ['update', { yes: false }], ['update', { yes: true }], ...each('tag', 'p', null, 'p')]
});
add({
	name: 'intro-in-block', spec: [INTRO, CREATE],
	what: 'at the mount and in a block that is shown, a local intro on svelte:element plays as on a regular element: not when the block runs for the first time',
	template: [
		dyn('tag', [['in', 'top', false]]),
		['if', 'a', [dyn('tag', [['in', 'local', false], ['use', 'act', null]]), dyn('tag', [['in', 'global', true]]), ['if', 'b', [dyn('tag', [['in', 'deep', false]]), el('p', [['in', 'deepRegular', false]])]]]]
	],
	scope: { tag: 'div', a: true, b: true, act: f('act'), ...Object.fromEntries(['top', 'local', 'global', 'deep', 'deepRegular'].map((n) => [n, f(n)])) },
	steps: [...each('a', false, true), ...each('b', false, true), ...each('tag', 'p', null, 'i')]
});

// ---- custom elements ---------------------------------------------------------------------------
const PROPS = 'pkg-16-09-props';
const PLAIN = 'pkg-16-09-plain';
add({
	name: 'custom-element', spec: [CUSTOM, CHANGE],
	what: 'an attribute is set as a property exactly if the element that was created is a custom element with a property of that name; the decision is made again for each new element; the type of the value makes no difference',
	template: [dyn('tag', [['attr', 'foo', e('v')], ['attr', 'bar', 'text'], ['attr', 'count', ['n', e('v')]]], text('t'))],
	scope: { tag: PROPS, v: 'x' }, customs: { [PROPS]: ['foo', 'count'], [PLAIN]: [] },
	steps: [...each('v', 'y', null, 5), ...each('tag', 'div'), ...each('v', 6), ...each('tag', PLAIN), ...each('v', null, 'z'), ...each('tag', PROPS.toUpperCase(), 'p', null, PROPS)]
});

/** @type {Item[]} */
const ON_CUSTOM = [['attr', 'foo', e('v')], ['attr', 'bar', 'text'], ['attr', 'baz', e('v')], ['attr', 'count', ['n', e('v')]], ['class', e('c')], ['classDir', 'on', 'c'], ['on', 'ping', 'h'], ['use', 'act', 'v']];
add({
	name: 'custom-element-like-regular', spec: [ATTRS, CREATE, CUSTOM],
	what: 'a svelte:element whose tag is the name of a custom element gets the properties, content attributes, classes, event handlers and actions of a regular element with that name and start tag, at the mount and after changes of the values',
	template: [PROPS, PLAIN].flatMap((n, i) => [dyn(`t${i}`, [...ON_CUSTOM, ['bind', `one${i}`]], text(e('v'))), el(n, [...ON_CUSTOM, ['bind', `two${i}`]], text(e('v')))]),
	scope: { t0: PROPS, t1: PLAIN, v: 'x', c: 'red', h: f('h'), act: f('act') }, refs: ['one0', 'two0', 'one1', 'two1'], customs: { [PROPS]: ['foo', 'count'], [PLAIN]: [] },
	steps: [...each('v', 'y', 5, false, null, 'z'), ...each('c', 'blue', null, 'green'), ['update', { v: 1, c: 'red' }]]
});
add({
	name: 'property-attribute', spec: [ATTRS, CREATE, CHANGE],
	what: 'a boolean attribute whose value is no String is present on svelte:element, as on a regular element, exactly if the value is truthy: at the mount, after changes, and on the new element after a change of the tag',
	template: [dyn('tag', [['attr', 'title', e('v')], ['attr', 'disabled', e('v')]], text('a')), el('button', [['attr', 'title', e('v')], ['attr', 'disabled', e('v')]], text('b'))],
	scope: { tag: 'button', v: true },
	steps: [...each('v', false, 1, 0, true), ...each('tag', 'fieldset'), ...each('v', false), ...each('tag', 'button'), ...each('v', true)]
});

// ---- invalid names -----------------------------------------------------------------------------
/** @param {string} n @returns {[string, Node[]]} */
const failed = (n) => ['error', [text(`${n}: `, e('error.name'), '; ', e('x'))]];
add({
	name: 'invalid-name', spec: [NAME],
	what: 'a String that is no element name makes the DOM throw an InvalidCharacterError; the innermost boundary with a failed snippet handles it, at the mount and when the tag changes: its content is destroyed and its snippet gets the exception; the rest of the component goes on',
	template: [
		el('p', [['use', 'act', null], ['bind', 'p']], text(e('x'))),
		['bound', [
			el('b', [['use', 'act', 'x'], ['bind', 'b']], text('content')),
			['bound', [dyn('first', [['use', 'act', null], ['bind', 'one']], text('first')), el('i', [['bind', 'i']])], failed('inner')],
			dyn('second', [['attach', 'att'], ['bind', 'two']], text('second'))
		], failed('outer')],
		['bound', [['bound', [['if', 'show', [dyn('third', [['bind', 'three']])]]], null]], failed('rethrown')]
	],
	scope: { x: 'x1', first: '1a', second: 'div', third: 'a b', show: false, act: f('act'), att: f('att') }, refs: ['p', 'b', 'i', 'one', 'two', 'three'],
	steps: [...each('x', 'x2'), ...each('first', 'div'), ...each('show', true), ...each('second', 'span', null, 'a/b'), ...each('x', 'x3'), ...each('second', 'div')]
});
for (const [name, tag] of /** @type {const} */ ([['invalid-name-uncaught', 'a>'], ['invalid-name-uncaught-update', 'div']]))
	add({
		name, spec: [NAME], how: 'attempt',
		what: `without a boundary the DOM exception for an invalid name leaves ${tag === 'div' ? 'the flush' : '`mount`'}`,
		template: [el('p', [], ['if', 'show', [dyn('tag', [], text('t'))]])], scope: { tag, show: true },
		steps: tag === 'div' ? each('tag', 'p', null, '-') : []
	});

// ---- the checks of development mode ------------------------------------------------------------
add({
	name: 'invalid-this', spec: [THIS], dev: true,
	what: 'in development mode, an initial value of the tag that is truthy and no String is an error when the element is instantiated, at the mount and later in a block; falsy values and Strings are none',
	template: [5, -1, true, ['div']].map((_, i) => /** @type {Node} */ (['bound', [el('b', [], text('content')), dyn(`v${i}`, [], text('t'))], ['error', [text(`v${i} failed`)]]])).concat([
		dyn('ok0', []), dyn('ok1', []), dyn('ok2', []), dyn('ok3', [], text('ok')),
		['bound', [['if', 'show', [el('i', [], dyn('v0', []))]]], ['error', [text('later failed')]]]
	]),
	scope: { v0: 5, v1: -1, v2: true, v3: ['div'], ok0: 0, ok1: '', ok2: null, ok3: 'div', show: false, x: 'x' },
	steps: each('show', true)
});
add({
	name: 'invalid-this-uncaught', spec: [THIS], dev: true, how: 'error', server: true,
	what: 'in development mode, the mount and server rendering throw svelte_element_invalid_this_value for a tag that is truthy and no String',
	template: [el('p', [], text('before'), dyn('v', [], text('t')))], scope: { v: 5 }
});
/** @type {Node[]} */
const VOIDS = [
	dyn("'br'", [], text('x')), dyn('hr', [], ['blank']), dyn("'input'", [], el('b', [], dyn("'img'", [], text('y')))), dyn("'br'", []), dyn("'div'", [], text('z'), dyn("'wbr'", [], text('y'))),
	dyn('none', [], text('n')), ['if', 'show', [dyn("'embed'", [], text('e'))]]
];
for (const dev of [true, false])
	add({
		name: `void-content${dev ? '' : '-production'}`, spec: [VOID], dev, server: true,
		what: `in ${dev ? 'development' : 'production'} mode, ${dev ? 'each svelte:element that is instantiated with a void element name and has content, even a comment only, gives one warning, on the client and on the server; none without content, for another name or for no name' : 'svelte:element never warns about the content of a void element'}`,
		template: VOIDS, scope: { hr: 'hr', none: null, show: !dev }, steps: dev ? each('show', true) : []
	});

// ---- random components -------------------------------------------------------------------------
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
for (let seed = 1; seed <= 6; seed++) {
	const r = rng(seed * 7919);
	/** @template T @param {T[]} xs @returns {T} */
	const pick = (xs) => xs[Math.floor(r() * xs.length)];
	/** @type {string[]} */
	const refs = [];
	const items = () => {
		/** @type {Item[]} */
		const l = [];
		/** @param {number} p @param {Item} i */
		const maybe = (p, i) => void (r() < p && l.splice(Math.floor(r() * (l.length + 1)), 0, i));
		maybe(0.4, ['attr', 'data-a', e('v')]);
		maybe(0.3, ['attr', 'foo', e('w')]);
		maybe(0.3, ['class', e('v')]);
		maybe(0.3, ['classDir', 'on', 'w']);
		maybe(0.2, ['styleDir', 'color', e('v')]);
		maybe(0.4, ['use', 'act', pick([null, 'v', 'w'])]);
		maybe(0.3, ['attach', 'att']);
		maybe(0.2, ['on', 'ping', 'act']);
		maybe(0.3, ['in', 'fade', r() < 0.5]);
		if (r() < 0.6) maybe(1, ['bind', `r${refs.push(`r${refs.length}`) - 1}`]);
		return l;
	};
	/** @param {number} depth @returns {Node[]} */
	const nodes = (depth) => Array.from({ length: depth === 0 ? 3 : Math.floor(r() * 3) }, () => {
		const k = r();
		if (k < 0.5) return dyn(pick(['s', 't']), items(), ...(depth < 2 ? nodes(depth + 1) : []));
		if (k < 0.7) return ['if', pick(['v', 'w']), depth < 2 ? nodes(depth + 1) : []];
		if (k < 0.9) return el(pick(['p', 'b']), items(), ...(depth < 2 ? nodes(depth + 1) : []));
		return el('i', [], text(e('v')));
	}).map((n) => (n[0] === 'el' && n[2] === 'p' ? el('section', n[3], ...n[4]) : n));
	const VALUE = { s: ['div', 'section', PROPS, null, ''], t: ['span', 'EM', PROPS, undefined], v: ['red', 'blue', '', null], w: ['yes', 'no', false], att: [f('att1'), f('att2'), null] };
	const template = nodes(0);
	/** @type {Step[]} */
	const steps = Array.from({ length: 9 }, () => {
		const names = Object.keys(VALUE).filter(() => r() < 0.35);
		return ['update', Object.fromEntries((names.length ? names : ['s']).map((n) => [n, pick(/** @type {Record<string, Value[]>} */ (VALUE)[n])]))];
	});
	add({
		name: `random-${seed}`, spec: [CREATE, CHANGE, NULL, INTRO, ATTRS, CUSTOM], what: `a random component with svelte:element (seed ${seed})`,
		template, refs, steps, scope: { s: 'div', t: null, v: 'red', w: false, act: f('act'), att: f('att1'), fade: f('fade') }, customs: { [PROPS]: ['foo'] }
	});
}

// ---- the model ---------------------------------------------------------------------------------
/** @param {any} x */
const q = (x) => JSON.stringify(x);

/** @param {Case} x */
function run(x) {
	/** @type {string[]} */
	const fns = [];
	/** @param {Value} v @returns {any} */
	const value = (v) => {
		if (v === undefined) return { undefined: true };
		if (v === null || typeof v !== 'object' || Array.isArray(v)) return Array.isArray(v) ? v.map(value) : v;
		if (!fns.includes(v.fn)) fns.push(v.fn);
		return { fn: fns.indexOf(v.fn) };
	};
	const scope = (/** @type {Record<string, Value>} */ o) => Object.fromEntries(Object.entries(o).map(([k, v]) => [k, value(v)]));
	const input = {
		template: x.template, scope: scope(x.scope), dev: !!x.dev, customs: x.customs ?? {}, refs: x.refs ?? [],
		steps: (x.steps ?? []).map((s) => (s[0] === 'update' ? ['update', scope(s[1])] : s))
	};
	const [client, server] = JSON.parse(execFileSync(BIN, ['svelte-element'], { input: q([input, ...(x.server ? [{ ...input, server: true }] : [])]), encoding: 'utf8' }));
	for (const s of client.steps) if (s.error?.startsWith('model')) throw new Error(`${x.name}: ${s.error}`);

	/** @type {number[]} */
	const seen = [];
	const id = (/** @type {number} */ n) => `#${(seen.includes(n) || seen.push(n), seen.indexOf(n) + 1)}`;
	const show = (/** @type {any} */ v) => (typeof v === 'object' ? fns[v.fn] : v);
	/** @param {any[]} nodes @returns {string} */
	const dump = (nodes) => nodes.map((n) => {
		if (typeof n === 'string') return n;
		const attrs = [...n.attrs.map((/** @type {string[]} */ [k, v]) => ` ${k}="${v}"`), ...n.props.map((/** @type {string[]} */ [k, v]) => ` .${k}="${v}"`)];
		if (n.classes?.length) attrs.push(` class="${[...n.classes].sort().join(' ')}"`);
		if (n.style?.length) attrs.push(` style="${n.style.map((/** @type {string[]} */ [k, v]) => `${k}: ${v}`).sort().join('; ')}"`);
		const pings = n.listeners.map((/** @type {any[]} */ [t, h]) => ` @${t}=${show(h)}`);
		const name = `${n.ns === 'html' ? '' : `${n.ns}:`}${n.tag}`;
		return `<${name}${id(n.id)}${attrs.sort().join('')}${pings.join('')}>${n.ns === 'html' && VOID_NAMES.includes(n.tag) ? '' : `${dump(n.kids)}</${name}>`}`;
	}).join('');
	/** @param {any[]} act */
	const call = ([k, n, fn, ...args]) => `${show(fn)}${k === 'use' || k === 'attach' || k === 'intro' ? '' : k === 'update' ? ' update' : ' end'}(${[id(n), ...args.map(show)].join(', ')})`;
	const lists = client.steps.map((/** @type {any} */ s) => {
		const nodes = dump(s.dom);
		const acts = s.acts.filter((/** @type {any[]} */ [k]) => !['warn', 'bind', 'unbind'].includes(k));
		return [
			...acts.filter((/** @type {any[]} */ [k]) => k !== 'intro' && k !== 'update').map(call),
			...acts.filter((/** @type {any[]} */ [k]) => k === 'update').map(call).sort(),
			...acts.filter((/** @type {any[]} */ [k]) => k === 'intro').map(call).map((/** @type {string} */ s) => `intro ${s}`).sort(),
			...(x.refs ?? []).map((r) => `${r} = ${typeof s.refs[r] === 'number' ? id(s.refs[r]) : s.refs[r]}`),
			nodes
		];
	});
	const warnings = client.steps.flatMap((/** @type {any} */ s) => s.acts.filter((/** @type {any[]} */ [k]) => k === 'warn').map((/** @type {any[]} */ [, c]) => c));
	return { lists, warnings, errors: client.steps.map((/** @type {any} */ s) => s.error), server };
}
const VOID_NAMES = ['area', 'base', 'br', 'col', 'embed', 'hr', 'img', 'input', 'link', 'meta', 'source', 'track', 'wbr'];

// ---- the Svelte program ------------------------------------------------------------------------
/** A string literal. @param {string} s */
const str = (s) => `'${s.replaceAll('\\', '\\\\').replaceAll("'", "\\'")}'`;
/** @param {Value} v @param {string} [F] @returns {string} */
const made = (v, F = 'fn') => (typeof v === 'string' ? str(v) : v === null || typeof v !== 'object' ? String(v) : Array.isArray(v) ? `[${v.map((w) => made(w, F)).join(', ')}]` : `${F}(${str(v.fn)})`);

/** @param {string | Expr} p */
const part = (p) => (typeof p === 'string' ? p.replaceAll('<', '&lt;').replaceAll('>', '&gt;') : `{${p.e}}`);
/** @param {string} k @param {AVal} v */
const attribute = (k, v) => (v === true ? k : typeof v === 'string' ? `${k}="${part(v)}"` : Array.isArray(v) ? `${k}="${v.map(part).join('')}"` : `${k}=${part(v)}`);
/** @param {Item} i @returns {string} */
function item(i) {
	switch (i[0]) {
		case 'attr': return attribute(i[1], i[2]);
		case 'class': case 'style': return attribute(i[0], i[1]);
		case 'classDir': return `class:${i[1]}={${i[2]}}`;
		case 'styleDir': return attribute(`style:${i[1]}`, i[2]);
		case 'on': return `on${i[1]}={${i[2]}}`;
		case 'use': return `use:${i[1]}${i[2] === null ? '' : `={${i[2]}}`}`;
		case 'attach': return `{@attach ${i[1]}}`;
		case 'bind': return `bind:this={${i[1]}}`;
		case 'in': return `in:${i[1]}${i[2] ? '|global' : ''}`;
	}
}
/** @param {Node} n @returns {string} */
function markup(n) {
	const all = (/** @type {Node[]} */ ns) => ns.map(markup).join('');
	switch (n[0]) {
		case 'text': return n[1].map(part).join('');
		case 'blank': return '<!-- comment -->';
		case 'el': return `<${[n[2], ...n[3].map(item)].join(' ')}>${all(n[4])}</${n[2]}>`;
		case 'dyn': return `<${['svelte:element', `this={${n[2]}}`, ...n[3].map(item)].join(' ')}>${all(n[4])}</svelte:element>`;
		case 'if': return `{#if ${n[1]}}${all(n[2])}{/if}`;
		case 'bound': return `<svelte:boundary>${all(n[1])}${n[2] ? `{#snippet failed(${n[2][0]})}${all(n[2][1])}{/snippet}` : ''}</svelte:boundary>`;
	}
}

/** @param {Case} x */
function program(x) {
	const names = Object.keys(x.scope);
	const changed = names.filter((n) => x.steps?.some((s) => s[0] === 'update' && n in s[1]));
	const refs = x.refs ?? [];
	const lines = names.map((n) => `let ${n} = ${changed.includes(n) ? `$state.raw(${made(x.scope[n])})` : made(x.scope[n])};`);
	for (const n of refs) lines.push(`let ${n} = $state.raw();`);
	if (changed.length) lines.push('', 'export function set(values) {', ...changed.map((n) => `\tif ('${n}' in values) ${n} = values.${n};`), '}');
	const assigned = refs.filter((n) => x.steps?.some((s) => s[0] === 'assign' && s[1] === n));
	for (const n of assigned) lines.push('', `export const assign_${n} = () => (${n} = 'other');`);
	const uses = q(x.scope).includes('"fn"');
	if (x.steps?.some((s) => s[0] === 'update' && q(s[1]).includes('"fn"'))) lines.push('', 'export const make = fn;');
	if (!x.how && !(x.server && x.steps?.length === 0)) lines.push('', `export const list = (target) => take({ ${refs.join(', ')} }, target);`.replace('{  }', '{}'));
	const imports = [...(uses ? ['fn'] : []), ...(lines.some((l) => l.includes('take(')) ? ['take'] : [])];
	const head = imports.length ? [`import { ${imports.join(', ')} } from './page.js';`, ''] : [];
	return `<script>\n${[...head, ...lines].map((l) => (l ? `\t${l}\n` : '\n')).join('')}</script>\n\n${x.template.map(markup).join('')}\n`;
}

/** @param {Case} x */
const page = (x) => `// Generated by tools/lean-packages/16-special-elements-09.js. Do not edit: regenerate.
let calls = [];
let updates = [];
let intros = [];
let pinged = [];

const made = new Map();

/** The number of an element: its place in the order in which this function gets the elements. */
const ids = new Map();
function id(element) {
	if (!ids.has(element)) ids.set(element, ids.size + 1);
	return \`#\${ids.get(element)}\`;
}

/** A function that records its calls, as an action, attachment, event handler or transition function. */
export function fn(name) {
	if (made.has(name)) return made.get(name);
	const result = function (element, ...args) {
		if (element instanceof Event) return void pinged.push(\` @\${element.type}=\${name}\`);
		if (args[1]?.direction) return intros.push(() => \`intro \${name}(\${id(element)})\`), { duration: 0 };
		calls.push(() => \`\${name}(\${[id(element), ...args].join(', ')})\`);
		const end = () => void calls.push(() => \`\${name} end(\${id(element)})\`);
		return Object.assign(end, { destroy: end, update: (arg) => void updates.push(() => \`\${name} update(\${id(element)}, \${arg})\`) });
	};
	made.set(name, result);
	return result;
}

const VOID = ${q(VOID_NAMES)};
const NAMESPACE = { 'http://www.w3.org/2000/svg': 'svg:', 'http://www.w3.org/1998/Math/MathML': 'mathml:' };

/** The nodes in a node: the attributes, the properties that were set on a custom element, the event handlers, and the content. */
function dump(parent) {
	return [...parent.childNodes].map((n) => {
		if (n instanceof Text) return n.data;
		if (!(n instanceof Element)) return '';
		const attributes = [...n.attributes].map(({ name, value }) => {
			if (name === 'class') value = [...n.classList].sort().join(' ');
			if (name === 'style') value = [...n.style].map((k) => \`\${k}: \${n.style.getPropertyValue(k)}\`).sort().join('; ');
			// whether an attribute without tokens or properties remains is not compared
			return (name === 'style' || name === 'class') && !value ? '' : \` \${name}="\${value}"\`;
		});
		for (const k in n.received) attributes.push(\` .\${k}="\${n.received[k]}"\`);
		pinged = [];
		n.dispatchEvent(new Event('ping'));
		const name = \`\${NAMESPACE[n.namespaceURI] ?? ''}\${n.localName}\`;
		const start = \`<\${name}\${id(n)}\${attributes.sort().join('')}\${pinged.join('')}>\`;
		// the serialization of a void element has no content
		return VOID.includes(name) ? start : \`\${start}\${dump(n)}</\${name}>\`;
	}).join('');
}

/** The calls since the last time, the values of the variables, and the document. */
export function take(refs, target) {
	const nodes = dump(target); // numbers the new elements in document order
	// the order in which update functions and transition functions are called is not compared
	const result = [calls, updates, intros].flatMap((list) => (list === calls ? list.map((call) => call()) : list.map((call) => call()).sort()));
	calls = [];
	updates = [];
	intros = [];
	for (const [name, value] of Object.entries(refs)) result.push(\`\${name} = \${value instanceof Element ? id(value) : value}\`);
	return [...result, nodes];
}
${Object.entries(x.customs ?? {}).map(([tag, props]) => `
/** A custom element ${props.length ? `with the properties ${props.join(' and ')}` : 'without properties'}. */
if (!globalThis.customElements?.get('${tag}')) {
	globalThis.customElements?.define('${tag}', class extends HTMLElement {
		received = {};${props.map((p) => `\n\t\tset ${p}(value) {\n\t\t\tthis.received.${p} = value;\n\t\t}`).join('')}
	});
}
`).join('')}`;

const ATTEMPT = `<script>
	import { flushSync, mount } from 'svelte';
	import Component from './Component.svelte';

	/** Mounts the component, sets its variables in turn, and returns the name of the exception of each step. */
	export function attempt(steps) {
		let component;
		return [null, ...steps].map((values) => {
			try {
				if (values) component.set(values);
				else component = mount(Component, { target: document.createElement('div') });
				flushSync();
				return null;
			} catch (error) {
				return error.name;
			}
		});
	}
</script>
`;

/** @param {string} head @param {string[]} items @param {string} label */
function equal(head, items, label) {
	const one = `assert.deepEqual(${head}, [${items.map(str).join(', ')}], ${str(label)});`;
	return one.length < 150 ? [one] : [`assert.deepEqual(${head}, [`, ...items.map((s, j) => `\t${str(s)}${j < items.length - 1 ? ',' : ''}`), `], ${str(label)});`];
}

// ---- output ------------------------------------------------------------------------------------
/** @type {Map<string, string>} */
const files = new Map();
for (const x of cases) {
	const out = run(x);
	const steps = x.steps ?? [];
	const values = (/** @type {Record<string, Value>} */ o) => `{ ${Object.entries(o).map(([k, v]) => `${k}: ${made(v, 'instance.make')}`).join(', ')} }`;
	/** @type {string[]} */
	const fields = [];
	/** @type {string[]} */
	const body = [];
	if (x.how === 'attempt') {
		files.set(`${x.name}/Component.svelte`, program(x));
		files.set(`${x.name}/main.svelte`, ATTEMPT);
		body.push(`assert.deepEqual(instance.attempt([${steps.map((s) => values(/** @type {any} */ (s[1]))).join(', ')}]), ${q(out.errors).replaceAll('"', "'")});`);
	} else {
		files.set(`${x.name}/main.svelte`, program(x));
		if (x.how === 'error') {
			if (out.errors.length !== 1 || out.errors[0] !== out.server.error || !out.errors[0]) throw new Error(`${x.name}: ${q(out.errors)}, ${out.server.error}`);
			fields.push(`runtimeError: ${str(out.errors[0])}`);
		} else {
			if (out.errors.some((/** @type {any} */ e) => e)) throw new Error(`${x.name}: ${q(out.errors)}`);
			if (x.server) fields.push(`runtimeWarnings: { client: ${q(out.warnings)}, server: ${q(out.server.warnings)} }`, `ssrHtml: ${q(out.server.html)}`);
			else if (out.warnings.length) throw new Error(`${x.name}: ${out.warnings}`);
			const listed = program(x).includes('list =');
			if (listed) body.push(...equal('instance.list(target)', out.lists[0], 'at the mount'));
			steps.forEach((s, i) => {
				body.push(s[0] === 'update' ? `instance.set(${values(s[1])});` : `instance.assign_${s[1]}();`, 'flushSync();');
				if (listed) body.push(...equal('instance.list(target)', out.lists[i + 1], s[0] === 'update' ? `${i + 1}: ${Object.entries(s[1]).map(([k, v]) => `${k} is ${made(v)}`).join(', ')}` : `${i + 1}: user code assigns ${s[1]}`));
			});
		}
	}
	if (/\bfn\(|take\(/.test(files.get(`${x.name}/main.svelte`) ?? '')) files.set(`${x.name}/page.js`, page(x));
	const text = body.join('\n');
	const args = [...(text.includes('(target)') ? ['target'] : []), 'assert', ...(text.includes('flushSync()') ? ['flushSync'] : []), 'instance'];
	files.set(
		`${x.name}/test.js`,
		'// Generated by tools/lean-packages/16-special-elements-09.js from the Lean model of svelte:element\n' +
			'// (formal/lean/SvelteRender/Pkg16SpecialElements09*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			`export default defineTest({\n\tspec: ${q(x.spec)},\n` +
			`\tdescription: ${q(`${x.what} (generated from the Lean model)`)},\n` +
			`\tkind: 'runtime',\n\tmodes: ${x.server ? "['client', 'server']" : "['client']"},\n\tcompileOptions: { runes: true${x.dev ? ', dev: true' : ''} }${body.length || fields.length ? ',' : ''}\n` +
			fields.map((s, i) => `\t${s}${i < fields.length - 1 || body.length ? ',' : ''}\n`).join('') +
			(body.length ? `\n\ttest({ ${args.join(', ')} }) {\n${body.map((l) => `\t\t${l}\n`).join('')}\t}\n` : '') +
			'});\n'
	);
}
if (new Set(cases.map((x) => x.name)).size !== cases.length) throw new Error('two cases have the same name');

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const file of present) if (!files.has(file)) problems.push(`extra: ${file}`);
	for (const [file, text] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${file}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [file, text] of files) {
		const p = path.join(OUT, file);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(q({ tests: cases.length }));
}
