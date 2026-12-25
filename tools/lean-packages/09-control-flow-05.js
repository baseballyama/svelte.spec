#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-09-control-flow-05) for the collections and
 * the keys of each blocks and for the truthiness of the tests of if blocks, from the Lean model of
 * client rendering (formal/lean/SvelteRender/Pkg09ControlFlow05*.lean, `svelte-model each-values`):
 *
 * - array-*, nullish-*, iterable-*, arraylike-*, other-*: an each block over collections of one
 *   class, then of other classes (each.collection.*);
 * - truth-*: an if block with an `{:else if}` branch over all falsy values and many truthy ones
 *   (if.truthiness);
 * - duplicate-*: keyed each blocks whose keys become equal, at the mount or at an update, or stay
 *   different, in development and in production mode (each.key.duplicate);
 * - volatile-*: keyed each blocks in development mode whose key expression is not stable, or is NaN,
 *   for some element, also together with duplicate keys, and stable ones
 *   (each.key.volatile);
 * - keyed-*: each blocks whose key is the index, in several spellings, with and without a context,
 *   and blocks whose key only looks like it (each.keyed-determination). A key that is evaluated and
 *   is equal to the index gives the same content as no key, so the spellings with TypeScript
 *   wrappers and comments are tested without a context, where only an unkeyed block compiles.
 *
 * The model gives the DOM after the mount and after each step, the identity of the elements, and the
 * error at which the run ends. A test checks all of them: an element that the model keeps is the same
 * DOM node, and one that it creates is new. An error at an update is caught at the step at which the
 * model has it (reactivity.error.effect-no-boundary: it propagates out of `flushSync`), so an error at
 * the mount or at an earlier step makes the test fail, whatever its code.
 *
 * Not generated: a key that is not stable in production mode, which is unspecified. Tests whose first collection is a value that the server of the reference lists in
 * another way (it indexes every value that has a `length`; tests/suite/09-control-flow,
 * each-collection-length-and-iterator, each-collection-string-code-points) run in client mode only.
 *
 *   node tools/lean-packages/09-control-flow-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-09-control-flow-05');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- values: JavaScript text and the JSON form of the model -------------------------------------

/** @typedef {{ js: string, json: any, clientOnly?: boolean }} Val */

let nextId = 1;
/** Iterators of the case that is being built. @type {any[]} */
let iters = [];

/** @param {string} s @returns {Val} */
const quote = (s) => ({ js: JSON.stringify(s), json: ['str', s] });
const undef = { js: 'undefined', json: ['undef'] };
const nul = { js: 'null', json: ['null'] };
const nan = { js: 'NaN', json: ['nan'] };
const negZero = { js: '-0', json: ['-0'] };
const inf = { js: 'Infinity', json: ['inf', false] };
/** @param {boolean} b @returns {Val} */
const bool = (b) => ({ js: String(b), json: ['bool', b] });
/** @param {number} n @returns {Val} */
const big = (n) => ({ js: `${n}n`, json: ['big', n] });

/** A value of the model from a JavaScript value or a value. @param {any} x @returns {Val} */
function val(x) {
	if (x === undefined) return undef;
	if (x === null) return nul;
	if (typeof x === 'boolean') return bool(x);
	if (typeof x === 'string') return quote(x);
	if (typeof x === 'number') {
		if (Number.isNaN(x)) return nan;
		if (Object.is(x, -0)) return negZero;
		if (!Number.isFinite(x)) return { js: String(x), json: ['inf', x < 0] };
		let d = 1;
		while (!Number.isInteger(x * d)) d *= 2;
		return { js: String(x), json: ['num', x * d, d] };
	}
	if (Array.isArray(x)) return arr(x);
	return x;
}
/** @param {any[]} xs @returns {Val} */
function arr(xs) {
	const vs = xs.map(val);
	return { js: `[${vs.map((v) => v.js).join(', ')}]`, json: ['arr', nextId++, vs.map((v) => v.json)] };
}
/** An array with an own `@@iterator` property: a method that yields `yields`, or undefined.
 * @param {any[]} xs @param {any[]} [yields] @returns {Val} */
function arrOwn(xs, yields) {
	const vs = xs.map(val);
	let it = null;
	let method = '[Symbol.iterator]: undefined';
	if (yields) {
		const ys = yields.map(val);
		it = iters.length;
		iters.push({ yields: ys.map((v) => v.json) });
		method = `*[Symbol.iterator]() { ${ys.map((v) => `yield ${v.js};`).join(' ')} }`;
	}
	return { js: `Object.assign([${vs.map((v) => v.js).join(', ')}], { ${method} })`, json: ['arrOwn', nextId++, vs.map((v) => v.json), it] };
}
/** An object whose iterator yields `yields` and then throws the string `e`.
 * @param {any[]} yields @param {string} e @returns {Val} */
function throwing(yields, e) {
	const ys = yields.map(val);
	iters.push({ yields: ys.map((v) => v.json), throws: ['str', e] });
	return {
		js: `{ *[Symbol.iterator]() { ${ys.map((v) => `yield ${v.js};`).join(' ')} throw ${JSON.stringify(e)}; } }`,
		json: ['obj', nextId++, [], iters.length - 1]
	};
}
/** @param {any[]} xs @returns {Val} */
const proxied = (xs) => {
	const a = arr(xs);
	return { js: `proxied(${a.js})`, json: ['proxy', nextId++, a.json] };
};
/** @param {any[]} xs @returns {Val} */
const set = (xs) => {
	const vs = xs.map(val);
	return { js: `new Set([${vs.map((v) => v.js).join(', ')}])`, json: ['set', nextId++, vs.map((v) => v.json)] };
};
/** @param {[any, any][]} kvs @returns {Val} */
const map = (kvs) => {
	const vs = kvs.map((e) => e.map(val));
	return {
		js: `new Map([${vs.map((e) => `[${e[0].js}, ${e[1].js}]`).join(', ')}])`,
		json: ['map', nextId++, vs.map((e) => e.map((v) => v.json))]
	};
};
/** An object with properties and, with `yields`, an iterator.
 * @param {Record<string, any>} props @param {any[]} [yields] @returns {Val} */
function obj(props, yields) {
	const ps = Object.entries(props).map(([k, x]) => /** @type {const} */ ([k, val(x)]));
	const parts = ps.map(([k, v]) => `${k}: ${v.js}`);
	let it = null;
	if (yields) {
		const ys = yields.map(val);
		it = iters.length;
		iters.push({ yields: ys.map((v) => v.json) });
		parts.push(`*[Symbol.iterator]() { ${ys.map((v) => `yield ${v.js};`).join(' ')} }`);
	}
	return {
		js: parts.length ? `{ ${parts.join(', ')} }` : '{}',
		json: ['obj', nextId++, ps.map(([k, v]) => [k, v.json]), it],
		clientOnly: 'length' in props
	};
}
/** The generator object of a generator function. @param {any[]} yields @returns {Val} */
function gen(yields) {
	const ys = yields.map(val);
	iters.push({ yields: ys.map((v) => v.json) });
	return { js: `(function* () { ${ys.map((v) => `yield ${v.js};`).join(' ')} })()`, json: ['obj', nextId++, [], iters.length - 1] };
}
/** @param {string} s @returns {Val} */
const str = (s) => ({ ...quote(s), clientOnly: true });
/** A string given by its code units. @param {number[]} us @returns {Val} */
const unitsOf = (us) => ({
	js: `'${us.map((u) => '\\u' + u.toString(16).padStart(4, '0')).join('')}'`,
	json: ['units', us],
	clientOnly: true
});
/** A function with `n` parameters. @param {number} n @returns {Val} */
const fn = (n) => ({ js: `(${['a', 'b', 'c'].slice(0, n).join(', ')}) => {}`, json: ['fn', nextId++, 'f', n], clientOnly: true });
/** @returns {Val} */
const sym = () => ({ js: 'Symbol()', json: ['sym', nextId++] });

// ---- cases -------------------------------------------------------------------------------------

const SP = { start: 0, stop: 0 };
/** @param {string} text */
const J = (text, kind = 'expression') => ({ kind, span: SP, text });
/** @param {string} s */
const textAst = (s) => ({ text: { t: { raw: s, data: s, span: SP } } });
/** @param {string} e */
const exprAst = (e) => ({ expressionTag: { t: { expr: J(e), span: SP } } });
/** @param {string} name @param {any[]} children */
const elAst = (name, children) => ({
	element: { e: { form: 'regular', name, nameSpan: SP, attributes: [], children, ending: 'endTag', span: SP } }
});
/**
 * A key that is the identifier `name` in parentheses and TypeScript wrappers (outermost first): its
 * text is the one after TypeScript erasure, and the oracle gives the shapes.
 * @param {string} name @param {('paren' | 'tsWrapper')[]} wrappers
 */
function wrapped(name, wrappers) {
	/** @param {number} k @returns {any} */
	const node = (k) => ({ kind: 'expression', span: { start: k + 1, stop: k + 2 }, text: name });
	const shapes = [...wrappers.map((w, k) => ({ [w]: { expr: node(k + 1) } })), { identifier: { name } }].map((shape, k) => ({
		kind: 'expression', span: node(k).span, shape, declarations: [], references: [], topLevelAwait: false, topLevel: []
	}));
	return { node: node(0), shapes };
}

/** Text with expression tags, `a{b}c`, as nodes. @param {string} s */
const runAst = (s) => s.split(/\{([^}]*)\}/).flatMap((p, i) => (p === '' ? [] : [i % 2 ? exprAst(p) : textAst(p)]));

/**
 * An each block with one `p` per item and an else fragment.
 * @param {{ ctx?: string, idx?: string, key?: string, model?: { node: any, shapes: any[] }, body: string }} b
 *   `key` is the source text of the key; `model` is the key for the model when it is not that text
 */
function each({ ctx, idx, key, model, body }) {
	return {
		syntax: model ? { externals: [], fragments: model.shapes } : undefined,
		src:
			`{#each c${ctx ? ` as ${ctx}` : ''}${idx ? `, ${idx}` : ''}${key ? ` (${key})` : ''}}<p>${body}</p>{:else}<i>none</i>{/each}`,
		ast: {
			eachBlock: {
				b: {
					expression: J('c'),
					context: ctx ? J(ctx, 'pattern') : null,
					index: idx ? { name: idx, span: SP } : null,
					key: model ? model.node : key ? J(key) : null,
					body: [elAst('p', runAst(body))],
					fallback: [elAst('i', [textAst('none')])],
					span: SP
				}
			}
		}
	};
}

/** `{#if a}A{:else if b}B{:else}C{/if}` with an element per branch. */
const IF = {
	src: '{#if a}<b>first</b>{:else if b}<u>second</u>{:else}<i>neither</i>{/if}',
	ast: {
		ifBlock: {
			b: {
				branches: [
					{ test: J('a'), body: [elAst('b', [textAst('first')])], span: SP },
					{ test: J('b'), body: [elAst('u', [textAst('second')])], span: SP }
				],
				alternate: [elAst('i', [textAst('neither')])],
				span: SP
			}
		}
	}
};

/**
 * @typedef {{ name: string, spec: string[], description: string, node: { src: string, ast: any, syntax?: any },
 *   vars: string[], steps: Val[][], dev: boolean, ts: boolean, consts: string[], iters: any[] }} Case
 */
/** @type {Case[]} */
const cases = [];

/**
 * Add a case; `build` gives the values of the variables at each step.
 * @param {string} name @param {string[]} spec @param {string} description
 * @param {{ src: string, ast: any, syntax?: any }} node
 * @param {() => any[]} build one collection per step, or one list of values per step with `vars`
 * @param {{ dev?: boolean, ts?: boolean, vars?: string[], consts?: string[] }} [o]
 */
function add(name, spec, description, node, build, o = {}) {
	iters = [];
	const vars = o.vars ?? ['c'];
	const steps = build().map((s) => (o.vars ? s.map(val) : [val(s)]));
	cases.push({ name, spec, description, node, vars, steps, dev: o.dev ?? false, ts: o.ts ?? false, consts: o.consts ?? [], iters });
}

const ARRAY = 'each.collection.array';
const NULLISH = 'each.collection.nullish';
const ITERABLE = 'each.collection.iterable';
const ARRAYLIKE = 'each.collection.array-like';
const OTHER = 'each.collection.other';

const show = each({ ctx: 'x', idx: 'i', body: '{i}:{String(x)}' });
const showIndex = each({ idx: 'i', body: 'item {i}' });
const lengths = each({ ctx: 'x', idx: 'i', body: '{i}:{x.length}' });
const entries = each({ ctx: '[k, v]', idx: 'i', body: '{i}:{k}={v}' });

// arrays and state proxies of arrays
add('array-plain', [ARRAY], 'An each block over arrays of several lengths', show, () => [
	['a', 'b'], ['b', undefined, null, 'c'], [], [0, -0, NaN, 1.5, -2]
]);
add('array-proxy', [ARRAY], 'An each block over state proxies of arrays', show, () => [
	proxied(['a', 'b', 'c']), proxied([]), proxied([undefined, 'x']), ['x'], proxied(['y', 'x'])
]);
add('array-nested', [ARRAY], 'The elements of an array that are themselves collections are not flattened', show, () => [
	[[1, 2], [], [[3]]], [set([1]), map([[1, 2]]), obj({ length: 2 })]
]);
add('array-no-context', [ARRAY], 'An each block without a context has one item per element of the array', showIndex, () => [
	['a', 'b'], ['a'], proxied(['a', 'b', 'c']), []
]);
add('array-holes', [ARRAY], 'A hole of an array is an undefined element', show, () => [
	{ js: "['a', , 'b']", json: arr(['a', undefined, 'b']).json }, { js: '[, ,]', json: arr([undefined, undefined]).json }
]);
add('array-own-iterator', [ARRAY], 'The elements of an array are those at its indices, also when its iterator is replaced or missing', show, () => [
	arrOwn(['a', 'b'], ['z']), ['c'], arrOwn(['d', 'e'], []), arrOwn(['f']), arrOwn([], ['y', 'z'])
]);
// null and undefined
add('nullish-null', [NULLISH, ARRAY], 'null gives an empty list', show, () => [null, ['a'], null, ['b', 'c']]);
add('nullish-undefined', [NULLISH, ARRAY], 'undefined gives an empty list', show, () => [undefined, ['a'], undefined, null]);
add('nullish-after-iterable', [NULLISH, ITERABLE], 'null and undefined after iterables give an empty list', show, () => [
	set(['a', 'b']), undefined, gen(['c']), null
]);
// iterables
add('iterable-set', [ITERABLE], 'The elements of a Set in insertion order, without repetitions', show, () => [
	set(['b', 'a', 'b']), set([]), set([NaN, 0, -0, NaN, '0'])
]);
add('iterable-map', [ITERABLE], 'The entries of a Map in insertion order', entries, () => [
	map([['k', 1], ['j', 2]]), map([['j', 1], ['k', 2], ['j', 3]]), map([])
]);
add('iterable-generator', [ITERABLE], 'The values that a generator yields, in order', show, () => [
	gen(['a', 'b', 'a']), gen([]), gen([undefined, 'z'])
]);
add('iterable-object', [ITERABLE], 'The values of the iterator of an object', show, () => [
	obj({ a: 1 }, ['x', 'y']), obj({}, []), obj({}, ['y'])
]);
add('iterable-with-length', [ITERABLE], 'An object with an iterator and a length is iterated, not indexed', show, () => [
	['z'], obj({ length: 1, 0: 'indexed' }, ['x', 'y']), obj({ length: 3 }, [])
]);
add('iterable-string', [ITERABLE], 'A string is iterated by code points', show, () => [str('ab'), str('a😀b'), str(''), str('😀😁')]);
add('iterable-surrogates', [ITERABLE], 'A surrogate pair is one element of two code units, a lone surrogate is one element of one', lengths, () => [
	unitsOf([0xd83d, 0xde00]), unitsOf([0xd83d, 0x61]), unitsOf([0xde00, 0xd83d]), unitsOf([0xd83d, 0xd83d, 0xde00, 0xde00])
]);
add('iterable-throws', [ITERABLE], 'An exception of the iterator is the exception of the block', show, () => [['a'], set(['b']), throwing(['c'], 'boom')]);
// array-like objects
add('arraylike-holes', [ARRAYLIKE], 'A missing property of an array-like object is an undefined element', show, () => [
	obj({ length: 3, 0: 'a', 2: 'c' }), obj({ length: 0, 0: 'a' }), obj({ length: 1, 0: 'b', 1: 'ignored' })
]);
add('arraylike-lengths', [ARRAYLIKE], 'The length is converted with ToLength', show, () => [
	['z'], obj({ length: 1.5, 0: 'a' }), obj({ length: '2', 1: 'b' }), obj({ length: -1, 0: 'a' }), obj({ length: NaN, 0: 'a' }), obj({ length: true, 0: 'd' }), obj({ length: null, 0: 'a' })
]);
add('arraylike-function', [ARRAYLIKE], 'A function is an array-like object with the length of its parameter list', show, () => [
	fn(2), fn(0), fn(3)
]);
add('arraylike-infinite', [ARRAYLIKE], 'A length that is larger than that of an array is a RangeError', show, () => [['a'], obj({ length: Infinity })]);
add('arraylike-bigint-length', [ARRAYLIKE], 'A length that is a BigInt is a TypeError', show, () => [['a'], obj({ length: big(1), 0: 'b' })]);
// other values
add('other-numbers', [OTHER], 'A number gives an empty list', show, () => [3, ['a'], NaN, ['b'], inf, 0]);
add('other-booleans', [OTHER], 'A boolean gives an empty list', show, () => [true, ['a'], false]);
add('other-bigint-symbol', [OTHER], 'A BigInt and a Symbol give an empty list', show, () => [['a'], big(3), set(['a']), sym(), ['b'], big(0)]);
add('other-objects', [OTHER], 'An object without an iterator and without a length gives an empty list', show, () => [
	obj({}), ['a'], obj({ 0: 'a', 1: 'b' }), str('b'), obj({ size: 2 })
]);
add('other-undefined-length', [OTHER], 'An object whose length is undefined gives an empty list', show, () => [
	['a'], obj({ length: undefined, 0: 'a' })
]);

// truthiness
const TRUTH = 'if.truthiness';
const FALSY = /** @type {[string, any][]} */ ([
	['false', false], ['zero', 0], ['negative-zero', -0], ['bigint-zero', big(0)], ['nan', NaN], ['empty-string', ''], ['null', null], ['undefined', undefined]
]);
const truthy = () => /** @type {any[]} */ ([
	[], obj({}), 'false', '0', ' ', big(-1), inf, 0.5, -1, true, fn(0), sym(), proxied([]), set([]), obj({ length: 0 })
]);
FALSY.forEach(([name, v], k) => {
	add(`truth-${name}`, [TRUTH], `${val(v).js} is falsy, for the first test and for the test of {:else if}`, IF, () => {
		const t = truthy();
		const pick = (/** @type {number} */ i) => t[(k * 2 + i) % t.length];
		const other = FALSY[(k + 3) % FALSY.length][1];
		return [[v, v], [pick(0), v], [v, pick(1)], [other, v], [v, other]];
	}, { vars: ['a', 'b'] });
});
add('truth-objects', [TRUTH], 'Every object is truthy, also an empty array, an empty Set and a state proxy of an empty array', IF, () =>
	truthy().filter((v) => typeof val(v).json[1] === 'number').map((v) => [v, true]), { vars: ['a', 'b'] });
add('truth-primitives', [TRUTH], 'Every primitive value that is not one of the falsy values is truthy', IF, () =>
	truthy().filter((v) => typeof v !== 'object').map((v) => [false, v]), { vars: ['a', 'b'] });

// keys
const DUPLICATE = 'each.key.duplicate';
const VOLATILE = 'each.key.volatile';
const KEYED = 'each.keyed-determination';
const byValue = each({ ctx: 'x', idx: 'i', key: 'x', body: '{i}:{String(x)}' });
const byProp = each({ ctx: 'x', key: 'x.k', body: '{x.t}' });
/** @param {any} k @param {string} t */
const kt = (k, t) => obj({ k, t });
for (const dev of [false, true]) {
	const mode = dev ? 'dev' : 'prod';
	const where = dev ? 'in development mode' : 'in production mode';
	/** @param {string} name @param {string} d @param {any} node @param {() => any[]} build @param {any} [o] */
	const dup = (name, d, node, build, o) => add(`duplicate-${name}-${mode}`, [DUPLICATE], `${d}, ${where}`, node, build, { dev, ...o });
	dup('mount', 'Two equal keys at the mount', byValue, () => [['a', 'b', 'a']]);
	dup('update', 'Two elements get equal keys at an update', byValue, () => [['a', 'b', 'c'], ['c', 'a'], ['a', 'd', 'a']]);
	dup('update-from-empty', 'An empty list becomes one with equal keys', byProp, () => [[], [kt(1, 'x'), kt(1, 'y')]]);
	dup('zeros', '+0 and -0 are equal keys', byValue, () => [[0, 1], [-0, 1], [1, 0, -0]]);
	dup('object', 'The same object twice is a duplicate, two objects with the same contents are not', byValue, () => {
		const o = { ...obj({ k: 1 }), js: 'o' };
		const o2 = { ...obj({ k: 1 }), js: 'o2' };
		return [[o, o2], [o2, o], [o, 'x', o]];
	}, { consts: ['const o = { k: 1 };', 'const o2 = { k: 1 };'] });
	dup('bigint', 'Equal BigInts are equal keys, a BigInt and a number are not', byValue, () => [[big(1), 1, '1', true], [big(1), 2, big(1)]]);
	dup('iterable', 'Equal keys among the values of an iterator', byValue, () => [set(['a', 'b']), gen(['b', 'a', 'b'])]);
	dup('nullish-keys', 'undefined and null are different keys, two undefined keys are equal', byProp, () => [
		[kt(undefined, 'u'), kt(null, 'n')], [kt(undefined, 'u'), obj({ t: 'm' })]
	]);
	dup('none', 'Reordered lists with different keys', byProp, () => [
		[kt(1, 'a'), kt(2, 'b'), kt('1', 'c')], [kt('1', 'c2'), kt(3, 'd'), kt(1, 'a2')], [kt(2, 'b')], []
	]);
	dup('unkeyed', 'An each block without a key has no duplicate keys', show, () => [['a', 'a'], ['a', 'a', 'a'], [NaN, NaN]]);
}
add('duplicate-nan-prod', [DUPLICATE], 'NaN is a usable key, and equal to NaN, in production mode', byValue, () => [[NaN, 1], [1, NaN], [NaN, 1, NaN]]);

/** @param {string} name @param {string} d @param {any} node @param {() => any[]} build @param {any} [o] */
const vol = (name, d, node, build, o) => add(`volatile-${name}`, [VOLATILE], `${d}, in development mode`, node, build, { dev: true, ...o });
const TICK = { consts: ['let calls = 0;', 'const tick = () => calls++;'] };
vol('array-literal', 'A key expression that creates an array', each({ ctx: 'x', key: '[x]', body: '{x}' }), () => [['a']]);
vol('object-literal', 'A key expression that creates an object, for a list that was empty', each({ ctx: 'x', key: '({ id: x })', body: '{x}' }), () => [[], ['a', 'b']]);
vol('counter', 'A key expression that calls a function with a counter', each({ ctx: 'x', key: 'tick()', body: '{x}' }), () => [['a', 'b']], TICK);
vol('symbol', 'A key expression that creates a Symbol', each({ ctx: 'x', key: 'Symbol()', body: '{x}' }), () => [['a']]);
vol('nan', 'NaN is not strictly equal to NaN', byValue, () => [[1, 2], [NaN]]);
vol('nan-property', 'A key that is NaN for the last element only', byProp, () => [[kt(1, 'a'), kt(2, 'b')], [kt(2, 'b'), kt(1, 'a'), kt(NaN, 'c')]]);
const some = each({ ctx: 'x', key: 'x.f ? tick() : x.k', body: '{x.t}' });
/** @param {any} k @param {string} t */
const ft = (k, t) => obj({ f: true, k, t });
vol('one-element', 'A key that is not stable for one element of an update', some, () => [[kt(1, 'a'), kt(2, 'b')], [kt(2, 'b'), kt(1, 'a')], [kt(1, 'a'), ft(3, 'c'), kt(2, 'b')]], TICK);
vol('before-duplicate', 'each_key_volatile for a later element precedes each_key_duplicate', some, () => [[kt(1, 'a'), kt(1, 'b'), ft(2, 'c')]], TICK);
vol('before-duplicate-nan', 'Two NaN keys are volatile before they are duplicates', byValue, () => [[NaN, NaN]]);
vol('stable-zeros', '+0 and -0 are strictly equal, so a key that is -0 is stable', byValue, () => [[-0, 1], [1, 0], []]);
vol('stable-values', 'Keys whose two evaluations are strictly equal', each({ ctx: 'x', idx: 'i', key: "i + ':' + x", body: '{x}' }), () => [['a', 'b'], ['b', 'a'], ['a', 'a']]);

for (const [name, key, dev] of /** @type {[string, string, boolean][]} */ ([['plain', 'i', false], ['parentheses', '((i))', false], ['dev', 'i', true]])) {
	add(`keyed-index-${name}`, [KEYED], `An each block whose key is its index, written (${key}), is unkeyed: items stay at their positions, and equal elements are allowed${dev ? ', in development mode' : ''}`,
		each({ ctx: 'x', idx: 'i', key, body: '{i}:{String(x)}' }), () => [['a', 'b', 'c'], ['c', 'a', 'a', 'b'], ['b', 'b'], []], { dev });
}
add('keyed-index-no-context', [KEYED], 'An each block whose key is its index needs no context, since it is unkeyed', each({ idx: 'i', key: 'i', body: 'item {i}' }), () => [['a', 'b'], ['c'], ['c', 'a', 'b']]);
for (const [name, key, wrappers] of /** @type {[string, string, ('paren' | 'tsWrapper')[]][]} */ ([
	['as', 'i as number', ['tsWrapper']],
	['non-null', '(i!)', ['paren', 'tsWrapper']],
	['nested', '((i as any)!) satisfies number', ['tsWrapper', 'paren', 'tsWrapper', 'paren', 'tsWrapper']],
	['comment', '/* the index */ i', []]
])) {
	add(`keyed-index-ts-${name}`, [KEYED], `The key (${key}) is the index after TypeScript erasure, so the block is unkeyed and needs no context`,
		each({ idx: 'i', key, model: wrapped('i', wrappers), body: 'item {i}' }), () => [['a', 'b'], ['c'], ['c', 'a', 'b']], { ts: true });
}
add('keyed-ts-element', [KEYED], 'The key (x as string) is not the index: the block is keyed', each({ ctx: 'x', idx: 'i', key: 'x as string', model: wrapped('x', ['tsWrapper']), body: '{i}:{x}' }), () => [['a', 'b', 'c'], ['c', 'a', 'b'], ['b', 'd']], { ts: true });
add('keyed-no-key', [KEYED], 'An each block without a key is unkeyed', show, () => [['a', 'b', 'c'], ['c', 'a', 'b'], ['b', 'b']]);
add('keyed-element', [KEYED], 'An each block whose key is the element is keyed: items move with their keys', byValue, () => [['a', 'b', 'c'], ['c', 'a', 'b'], ['b', 'd']]);
add('keyed-context-named-like-index', [KEYED], 'The key (i) is a key when i is the context and the block has no index', each({ ctx: 'i', key: 'i', body: '{i}' }), () => [['a', 'b', 'c'], ['c', 'a', 'b'], ['b', 'd']]);
add('keyed-other-index', [KEYED], 'The key (i) is a key when i is the context and the index has another name', each({ ctx: 'i', idx: 'j', key: 'i', body: '{j}:{i}' }), () => [['a', 'b', 'c'], ['c', 'a', 'b'], ['b', 'd']]);
add('keyed-expression-of-index', [KEYED], 'A key expression that is not exactly the index is a key: it is evaluated, and its values are compared', each({ ctx: 'x', idx: 'i', key: 'x.k ?? i', body: '{x.t}' }), () => [
	[kt(7, 'a'), kt(8, 'b')], [kt(8, 'b'), kt(7, 'a')], [kt(null, 'c'), kt(0, 'd')]
]);
add('keyed-expression-volatile', [KEYED, VOLATILE], 'A key expression that contains the index, but is not exactly it, is evaluated as a key in development mode', each({ ctx: 'x', idx: 'i', key: '[i]', body: '{x}' }), () => [[], ['a']], { dev: true });

// ---- the model ---------------------------------------------------------------------------------

/** @param {Case} c */
const input = (c) => ({
	main: 'Main',
	components: [{ name: 'Main', props: [], fragment: [elAst('output', [c.node.ast])] }],
	dev: c.dev,
	iters: c.iters,
	...(c.node.syntax ? { syntax: c.node.syntax } : {}),
	steps: c.steps.map((vs) => vs.map((v, i) => [c.vars[i], v.json]))
});

const outs = JSON.parse(execFileSync(BIN, ['each-values'], { input: JSON.stringify(cases.map(input)), maxBuffer: 1 << 28 }).toString());

// ---- the files ---------------------------------------------------------------------------------

/** @param {Case} c */
function source(c) {
	const helpers = c.steps.some((vs) => vs.some((v) => v.js.includes('proxied('))) ? ['function proxied(value) {', '\tconst state = $state(value);', '\treturn state;', '}'] : [];
	const lines = [
		...c.consts,
		...helpers,
		...c.vars.map((n, i) => `let ${n}${c.ts ? ': any' : ''} = $state.raw(${c.steps[0][i].js});`),
		'const steps = [',
		...c.steps.slice(1).map((vs) => `\t() => { ${vs.map((v, i) => `${c.vars[i]} = ${v.js};`).join(' ')} },`),
		'];',
		'let step = 0;'
	];
	return `<script${c.ts ? ' lang="ts"' : ''}>\n${lines.map((l) => '\t' + l).join('\n')}\n</script>\n\n<output>${c.node.src}</output>\n<button onclick={() => steps[step++]()}>next</button>\n`;
}

/**
 * The last step of a test, which throws `code`: a code of Svelte (not read at the language level), the
 * thrown string, or the name of the error.
 * @param {string} code @param {boolean} svelteCode
 */
const lastStep = (code, svelteCode) => `
		// the last step throws ${code}
		button.click();
		let thrown;
		try {
			flushSync();
		} catch (e) {
			thrown = { error: e };
		}
		assert.ok(thrown, 'the last step throws');
		${svelteCode
			? `if (level !== 'language') assert.ok(String(thrown.error.message).includes('${code}'), String(thrown.error));`
			: code === 'boom' ? "assert.equal(thrown.error, 'boom');" : `assert.equal(thrown.error.name, '${code}');`}`;

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, number>} */
const stats = {};
cases.forEach((c, k) => {
	const steps = outs[k].steps;
	if (!steps) throw new Error(`${c.name}: ${JSON.stringify(outs[k])}`);
	const last = steps[steps.length - 1];
	const code = last.error?.js;
	const svelteCode = ['each_key_duplicate', 'each_key_volatile'].includes(code);
	if (last.error && !svelteCode && (steps.length === 1 || !['boom', 'RangeError', 'TypeError'].includes(code))) throw new Error(`${c.name}: ${JSON.stringify(last)}`);
	const good = code ? steps.slice(0, -1) : steps;
	if (steps.length !== c.steps.length) throw new Error(`${c.name}: the run ends before the last step`);
	for (const s of good) if (s.html !== s.rendered) throw new Error(`${c.name}: update and render differ: ${JSON.stringify(s)}`);
	stats[code ?? 'no error'] = (stats[code ?? 'no error'] ?? 0) + 1;

	const clientOnly = c.steps[0].some((v) => v.clientOnly) || (code && good.length > 0);
	const mountError = code && good.length === 0;
	const expected = good.map((/** @type {any} */ s) => s.html.replace(/^<output>|<\/output>$/g, ''));
	const ids = good.map((/** @type {any} */ s) => s.elements.slice(1));
	const why = !clientOnly ? '' : code ? '; client only: the error occurs after an update' : '; client only: the server lists the first collection in another way';
	const body = mountError
		? ''
		: `
	test({ target, assert, flushSync${svelteCode ? ', level' : ''} }) {
		const output = target.querySelector('output');
		const button = target.querySelector('button');
		const html = () => output.innerHTML.replace(/<!--.*?-->/g, '');
		const elements = () => [...output.querySelectorAll('*')];
		flushSync();
		assert.equal(html(), expected[0]);
		let before = elements();
		for (let i = 1; i < expected.length; i++) {
			button.click();
			flushSync();
			assert.equal(html(), expected[i], 'step ' + i);
			const now = elements();
			assert.equal(now.length, ids[i].length, 'number of elements at step ' + i);
			now.forEach((el, k) => {
				const m = ids[i - 1].indexOf(ids[i][k]);
				if (m >= 0) assert.equal(el, before[m], 'element ' + k + ' is kept at step ' + i);
				else assert.ok(!before.includes(el), 'element ' + k + ' is new at step ' + i);
			});
			before = now;
		}${code ? lastStep(code, svelteCode) : ''}
	}
`;
	files.set(`${c.name}/main.svelte`, source(c));
	files.set(
		`${c.name}/test.js`,
		'// Generated by tools/lean-packages/09-control-flow-05.js from the Lean model of client rendering\n' +
			'// (formal/lean/SvelteRender/Pkg09ControlFlow05*.lean, Annex D). Do not edit: regenerate.\n' +
			"import { defineTest } from '#harness';\n\n" +
			(mountError
				? ''
				: `/** The DOM after the mount and after each step, as the model computes it. */\nconst expected = ${JSON.stringify(expected, null, '\t')};\n\n` +
					`/** The identity of each element, in document order (same identity: same node). */\nconst ids = ${JSON.stringify(ids)};\n\n`) +
			`export default defineTest({\n\tspec: ${JSON.stringify(c.spec)},\n` +
			`\tdescription: ${JSON.stringify(`${c.description} (generated from the Lean model${why})`)},\n\tkind: 'runtime',\n` +
			`\tmodes: ${JSON.stringify(clientOnly ? ['client'] : ['client', 'hydrate'])},\n` +
			`\tcompileOptions: { dev: ${c.dev} }${code || body ? ',' : ''}\n` +
			(mountError ? `\truntimeError: '${code}'\n` : '') +
			body +
			'});\n'
	);
});
if (new Set(cases.map((c) => c.name)).size !== cases.length) throw new Error('two cases have the same name');

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`90-formal-pkg-09-control-flow-05: ${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify({ tests: cases.length, ...stats }, null, 1));
}
