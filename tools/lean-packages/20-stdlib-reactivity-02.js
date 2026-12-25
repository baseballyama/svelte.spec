#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-02) for the arguments of
 * the constructors of SvelteMap, SvelteSet, SvelteURLSearchParams and SvelteURL from the Lean model of
 * SvelteStdlib/Pkg20StdlibReactivity02*.lean: the command `svelte-model reactive-ctor`, which runs
 * `newMap`, `newSet` and `urun`, the functions that the theorems are about.
 *
 * - map-*, set-*: lists of arguments, each given to the constructor in the client and in the server
 *   variant, with the results of the reads of the new instance, the exception, and the calls that the
 *   constructor makes to the iterators of user code; the suffix is the mode;
 * - params-*, url-*: programs that construct objects with the classes of svelte/reactivity and with the
 *   built-in ones from the same arguments.
 *
 * The host is the oracle of the model: the generator describes the objects of a program (their
 * iterators, properties and Strings) next to the JavaScript that creates them, and computes with Node.js the lists of
 * application/x-www-form-urlencoded Strings and the results of the URL parser. It also runs every
 * case with the built-in constructors of Node.js and fails if one of them differs from the
 * built-in constructor of the model, or if a URL does not satisfy the hypothesis `Roundtrip`.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { isDeepStrictEqual } from 'node:util';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-20-stdlib-reactivity-02');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** The functions that the generator and the tests share. */
const HELPERS = `/** A value of a program from its JSON form; \`o\` are its objects, \`made\` those that its operations created. */
export function decode(v, o, made) {
	if (v === null || typeof v !== 'object') return v;
	if ('undef' in v) return undefined;
	if ('nan' in v) return NaN;
	if ('negZero' in v) return -0;
	if ('big' in v) return BigInt(v.big);
	if ('sym' in v) return Symbol.for('s' + v.sym);
	return 'heap' in v ? made[v.heap] : o[v.obj];
}

export function encode(v, o) {
	if (v === undefined) return { undef: true };
	if (Object.is(v, -0)) return { negZero: true };
	if (typeof v === 'number' && Number.isNaN(v)) return { nan: true };
	if (typeof v === 'bigint') return { big: Number(v) };
	if (typeof v === 'symbol') return { sym: Number(Symbol.keyFor(v).slice(1)) };
	if ((typeof v === 'object' && v !== null) || typeof v === 'function') return { obj: o.indexOf(v) };
	return v;
}

const error = (e, o) => (e instanceof TypeError ? 'TypeError' : e instanceof Error ? String(e) : { thrown: encode(e, o) });

/** An iterable that logs the calls of its methods. After the items, \`next\` throws \`fin\`, if it is given. */
export function iterable(log, tag, items, { fin, ret } = {}) {
	return {
		[Symbol.iterator]() {
			log.push(tag + '.iterator');
			let i = 0;
			let closed = false;
			const iterator = {
				next() {
					log.push(tag + '.next');
					if (!closed && i < items.length) return { done: false, value: items[i++] };
					if (!closed && fin !== undefined) {
						closed = true;
						throw fin;
					}
					return { done: true, value: undefined };
				}
			};
			if (ret !== undefined) {
				iterator.return = () => {
					log.push(tag + '.return');
					closed = true;
					if (ret !== 'finish') throw ret.err;
					return {};
				};
			}
			return iterator;
		}
	};
}

/** Constructs a map or a set and describes it, or the exception, with the calls of the iterators. */
export function collection(C, { objects, args }) {
	const o = [];
	const log = [];
	objects?.(o, log);
	try {
		const c = new C(...args.map((v) => decode(v, o)));
		const constructed = [...log];
		const isMap = c instanceof Map;
		return {
			log: constructed,
			keys: [...c.keys()].map((k) => encode(k, o)),
			// the values, by a read of each key and by the iteration, which must agree
			entries: isMap
				? [...c].map(([k, v]) => [encode(k, o), Object.is(c.get(k), v) && c.has(k) ? encode(v, o) : 'get and iteration differ'])
				: [...c].map((k) => [encode(k, o), c.has(k) ? null : 'has and iteration differ']),
			size: c.size
		};
	} catch (e) {
		return { log, throws: error(e, o) };
	}
}

const COMPONENTS = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'hash', 'search'];

/** Runs a program that constructs URLs and search params; the classes of the module are \`m\`. */
export function urls(m, { objects, ops }) {
	const o = [];
	const log = [];
	objects?.(o, log);
	const made = [];
	const results = ops.map((op) => {
		try {
			if (op.op === 'append') made[op.i].append(op.n, op.v);
			else if (op.op === 'params') {
				const C = op.side === 'svelte' ? m.SvelteURLSearchParams : URLSearchParams;
				made.push(new C(...('init' in op ? [decode(op.init, o, made)] : [])));
			} else {
				const C = op.side === 'svelte' ? m.SvelteURL : URL;
				const url = new C(decode(op.url, o, made), ...('base' in op ? [decode(op.base, o, made)] : []));
				made.push(url);
				if (op.side === 'svelte') made.push(url.searchParams);
			}
			return 'ok';
		} catch (e) {
			return error(e, o);
		}
	});
	return {
		results,
		log,
		objects: made.map((x) =>
			x instanceof URL
				? { get: COMPONENTS.map((c) => x[c]), host: x.host, origin: x.origin, href: x.href }
				: x.size === [...x].length && x.toString() === new URLSearchParams([...x]).toString()
					? [...x]
					: 'size, toString and iteration differ'
		)
	};
}
`;
const helpers = await import('data:text/javascript,' + encodeURIComponent(HELPERS));

/* ------------------------------------------------------------------ the objects of a program */

/** A value in its JSON form; an object of the program is `{ obj: i }`. @typedef {any} Val */
const undef = { undef: true };
const nan = { nan: true };
const negZero = { negZero: true };
const big = (/** @type {number} */ n) => ({ big: n });
const sym = (/** @type {number} */ n) => ({ sym: n });
const heap = (/** @type {number} */ i) => ({ heap: i });

/** The JavaScript of a value. @param {Val} v @returns {string} */
function js(v) {
	if (v === null || typeof v !== 'object') return JSON.stringify(v);
	if ('undef' in v) return 'undefined';
	if ('nan' in v) return 'NaN';
	if ('negZero' in v) return '-0';
	if ('big' in v) return `${v.big}n`;
	if ('sym' in v) return `Symbol.for('s${v.sym}')`;
	return `o[${v.obj}]`;
}

const props = (/** @type {any[]} */ items) => items.map((v, i) => [String(i), true, v]);

/** The objects of one program: the description for the model, and the JavaScript that creates them. */
class Objects {
	/** @type {any[]} */
	desc = [];
	/** @type {string[]} */
	source = [];
	/** @param {string} source @param {any} desc @returns {Val} */
	add(source, desc) {
		this.desc.push({ props: [], str: '[object Object]', ...desc });
		this.source.push(source);
		return { obj: this.desc.length - 1 };
	}
	/** An array. @param {Val[]} items */
	arr(...items) {
		return this.add(`[${items.map(js).join(', ')}]`, { iter: { items }, props: props(items), str: items.join(',') });
	}
	/** An object that is not iterable. @param {Record<string, Val>} members */
	plain(members, str = '[object Object]') {
		return this.add(`{ ${Object.entries(members).map(([k, v]) => `${JSON.stringify(k)}: ${js(v)}`).join(', ')} }`, {
			props: Object.entries(members).map(([k, v]) => [k, true, v]),
			str
		});
	}
	/** @param {Val[]} items */
	set(...items) {
		return this.add(`new Set([${items.map(js).join(', ')}])`, { iter: { items }, str: '[object Set]' });
	}
	/** A Map; its iterator gives an array for each entry. @param {[Val, Val][]} entries */
	map(...entries) {
		// the arrays that the model needs as values are objects that the program does not see
		const items = entries.map(([k, v]) => this.arr(k, v));
		return this.add(`new Map([${items.map(js).join(', ')}])`, { iter: { items }, str: '[object Map]' });
	}
	/** A generator object: every call of its @@iterator returns the same iterator. @param {Val[]} items */
	gen(...items) {
		return this.add(`(function* () { yield* [${items.map(js).join(', ')}]; })()`, {
			iter: { items, shared: true, ret: 'finish' },
			str: '[object Generator]'
		});
	}
	/** An array iterator: the same iterator each time, without a method \`return\`. @param {Val[]} items */
	iterator(...items) {
		return this.add(`[${items.map(js).join(', ')}].values()`, { iter: { items, shared: true }, str: '[object Array Iterator]' });
	}
	/** An iterable that logs. @param {string} log @param {Val[]} items @param {{ fin?: Val, ret?: 'finish' | { err: Val } }} [end] */
	logged(log, items, { fin, ret } = {}) {
		const options = [
			...(fin === undefined ? [] : [`fin: ${js(fin)}`]),
			...(ret === undefined ? [] : [`ret: ${ret === 'finish' ? "'finish'" : `{ err: ${js(ret.err)} }`}`])
		];
		return this.add(`iterable(log, '${log}', [${items.map(js).join(', ')}]${options.length ? `, { ${options.join(', ')} }` : ''})`, {
			iter: {
				items,
				log,
				...(fin === undefined ? {} : { fin: { thrown: fin } }),
				...(ret === undefined ? {} : { ret: ret === 'finish' ? ret : { err: { thrown: ret.err } } })
			}
		});
	}
}

/** A case: `build` creates the objects and returns the arguments. @param {string} name @param {(b: Objects) => Val[]} build */
function collectionCase(name, build) {
	const b = new Objects();
	const args = build(b);
	return { name, args, source: b.source, objs: b.desc };
}
const value = (/** @type {string} */ name, /** @type {Val} */ v) => collectionCase(name, () => [v]);

const FALSY = [value('0', 0), value('-0', negZero), value('false', false), value('NaN', nan), value('0n', big(0)), value('the empty String', '')];
const EMPTY = [collectionCase('no argument', () => []), value('undefined', undef), value('null', null)];
/** Arguments that are truthy and not iterable. */
const NOT_ITERABLE = [
	value('5', 5),
	value('true', true),
	value('1n', big(1)),
	value('a Symbol', sym(0)),
	collectionCase('an object', (b) => [b.plain({})]),
	collectionCase('an array-like object', (b) => {
		const pair = b.arr(1, 2);
		return [b.plain({ 0: pair, length: 1 })];
	}),
	collectionCase('a function', (b) => [b.add('() => 1', {})]),
	collectionCase('an object whose @@iterator is null', (b) => [b.add('{ [Symbol.iterator]: null }', {})]),
	collectionCase('an object whose @@iterator is not callable', (b) => [b.add('{ [Symbol.iterator]: 5 }', { iter: { err: 'TypeError' } })])
];

/** @type {Record<string, { cls: 'map' | 'set', spec: Record<string, string[]>, description: string, cases: ReturnType<typeof collectionCase>[], modes?: string[] }>} */
const COLLECTIONS = {
	'map-entries': {
		cls: 'map',
		spec: { prod: ['lib.reactivity.map.constructor'], dev: ['lib.reactivity.map.constructor'] },
		description: 'new SvelteMap(iterable) creates the entries of the iterable: distinct keys in order, each with its last value; the iterable is iterated once',
		cases: [
			...EMPTY,
			collectionCase('an empty array', (b) => [b.arr()]),
			collectionCase('arrays, with repeated keys', (b) => [b.arr(b.arr(1, 'one'), b.arr(2, 'two'), b.arr(1, 'uno'), b.arr('1', undef))]),
			collectionCase('keys that are the same value', (b) => [b.arr(b.arr(negZero, negZero), b.arr(nan, 1), b.arr(0, 2), b.arr(nan, 3), b.arr(null, 4), b.arr(undef, 5))]),
			collectionCase('objects as keys and values', (b) => {
				const k = b.plain({});
				const v = b.plain({});
				return [b.arr(b.arr(k, v), b.arr(v, k), b.arr(k, k))];
			}),
			collectionCase('arrays of other lengths', (b) => [b.arr(b.arr('a'), b.arr('b', 1, 2), b.arr())]),
			collectionCase('the same array twice', (b) => {
				const p = b.arr('a', 1);
				return [b.arr(p, p)];
			}),
			collectionCase('a Map', (b) => [b.map(['x', 1], ['y', 2])]),
			collectionCase('a generator', (b) => [b.gen(b.arr('x', 1), b.arr('y', 2), b.arr('x', 3))]),
			collectionCase('an iterable that logs', (b) => [b.logged('it', [b.arr('x', 1), b.arr('y', 2)], { ret: 'finish' })])
		]
	},
	'map-invalid': {
		cls: 'map',
		spec: { prod: ['lib.reactivity.map.constructor-invalid'], dev: ['lib.reactivity.map.constructor-invalid'] },
		description: 'new SvelteMap(iterable) throws a TypeError for a truthy argument that is not iterable and for an element that is neither iterable nor an Object, and closes the iterator',
		cases: [
			...NOT_ITERABLE,
			collectionCase('[5]', (b) => [b.arr(5)]),
			collectionCase('[pair, null]', (b) => [b.arr(b.arr(1, 2), null)]),
			collectionCase('[undefined]', (b) => [b.arr(undef)]),
			collectionCase('a bad element of an iterable that logs', (b) => [b.logged('it', [b.arr(1, 2), true, b.arr(3, 4)], { ret: 'finish' })]),
			collectionCase('a bad element, and return throws', (b) => [b.logged('it', [sym(0)], { ret: { err: 'return' } })]),
			collectionCase('an iterator that throws', (b) => [b.logged('it', [b.arr(1, 2)], { fin: 'next', ret: 'finish' })]),
			collectionCase('an @@iterator that throws', (b) => [b.add("{ [Symbol.iterator]() { throw 'iterator'; } }", { iter: { err: { thrown: 'iterator' } } })])
		]
	},
	'map-elements': {
		cls: 'map',
		spec: { prod: ['lib.reactivity.map.constructor-unvalidated'], dev: ['lib.reactivity.map.constructor-invalid'] },
		description: 'falsy arguments and elements that are no arrays: accepted by iteration in production mode, as by new Map in development mode and in the server variant',
		cases: [
			...FALSY,
			collectionCase("['ab']", (b) => [b.arr('ab')]),
			collectionCase("['a', '', 'xyz']", (b) => [b.arr('a', '', 'xyz')]),
			collectionCase('a String of code points outside the BMP', (b) => [b.arr('\u{1F600}\u{1F680}!')]),
			value("'ab' as the argument", 'ab'),
			collectionCase('an array-like element', (b) => [b.arr(b.plain({ 0: 'a', 1: 'b', length: 2 }))]),
			collectionCase('an element without properties', (b) => [b.logged('it', [b.plain({})], { ret: 'finish' })]),
			collectionCase('a Set as an element', (b) => [b.arr(b.set('a', 'b', 'c'))]),
			collectionCase('elements that log', (b) => {
				const one = b.logged('one', ['a'], { ret: 'finish' });
				const three = b.logged('three', ['b', 'c', 'd'], { ret: 'finish' });
				return [b.logged('it', [one, three], { ret: 'finish' })];
			}),
			collectionCase('one iterator as two elements', (b) => {
				const it = b.iterator(1, 2, 3, 4, 5);
				return [b.arr(it, it)];
			}),
			collectionCase('one generator as two elements', (b) => {
				const it = b.gen(1, 2, 3, 4, 5);
				return [b.arr(it, it)];
			}),
			collectionCase('an element whose iterator throws', (b) => [b.logged('it', [b.logged('e', ['a'], { fin: 'next', ret: 'finish' })], { ret: 'finish' })]),
			collectionCase('an element whose return throws', (b) => [b.logged('it', [b.logged('e', ['a', 'b'], { ret: { err: 'return' } })], { ret: 'finish' })]),
			collectionCase('an element with a getter that throws', (b) => [
				b.logged('it', [b.add("{ 0: 'a', get 1() { throw 'getter'; } }", { props: [['0', true, 'a'], ['1', true, { err: { thrown: 'getter' } }]] })], { ret: 'finish' })
			])
		]
	},
	'set-elements': {
		cls: 'set',
		spec: { prod: ['lib.reactivity.set.constructor'], dev: ['lib.reactivity.set.constructor'] },
		description: 'new SvelteSet(iterable) creates the distinct elements in order of first occurrence, and throws a TypeError for a truthy argument that is not iterable; the iterable is iterated once',
		cases: [
			...EMPTY,
			collectionCase('an empty array', (b) => [b.arr()]),
			collectionCase('an array with repeated elements', (b) => [b.arr(3, 1, 3, '3', 2, 1, nan, negZero, undef, nan, 0, null)]),
			value('a String', 'aba'),
			collectionCase('a Set', (b) => [b.set('x', 'y')]),
			collectionCase('a generator', (b) => {
				const v = b.plain({});
				return [b.gen(v, 1, v)];
			}),
			collectionCase('an iterable that logs', (b) => [b.logged('it', [2, 1, 2], { ret: 'finish' })]),
			...NOT_ITERABLE,
			collectionCase('an iterator that throws', (b) => [b.logged('it', [1], { fin: 'next', ret: 'finish' })])
		]
	},
	'set-falsy': {
		cls: 'set',
		spec: { prod: ['lib.reactivity.set.constructor-unvalidated'], dev: ['lib.reactivity.set.constructor'] },
		description: 'falsy arguments of new SvelteSet: the empty set in production mode, as for new Set in development mode and in the server variant',
		cases: FALSY
	}
};

/* ------------------------------------------------------------------ search params and URLs */

/** A program of two constructions with the same argument, one for each class. @param {string} name @param {(b: Objects) => Val[]} build */
function paramsCase(name, build) {
	const b = new Objects();
	const [init] = build(b);
	const op = init === undefined ? { op: 'params' } : { op: 'params', init };
	return { name, source: b.source, objs: b.desc, ops: [{ ...op, side: 'svelte' }, { ...op, side: 'builtin' }] };
}
const init = (/** @type {string} */ name, /** @type {Val} */ v) => paramsCase(name, () => [v]);

const PARAMS = [
	paramsCase('no argument', () => []),
	init('undefined', undef),
	init('the empty String', ''),
	init("'?'", '?'),
	init('a String without ?', 'a=1&b=2&a=3'),
	init('a String with ?', '?a=1&b=2&a=3'),
	init('a String with ??', '??a=1'),
	init('a String with escapes', 'a+b=%20c%26&d&&=e=f&%zz=%C3%A9'),
	init('null', null),
	init('5', 5),
	init('true', true),
	init('a Symbol', sym(0)),
	paramsCase('pairs', (b) => [b.arr(b.arr('x', 'y'), b.arr('x', 1), b.arr('', null))]),
	paramsCase('an empty array', (b) => [b.arr()]),
	paramsCase('a Map', (b) => [b.map(['b', 2], ['a', 1])]),
	paramsCase('a generator of iterable elements', (b) => [b.gen(b.arr('a', '1'), b.set('b', '2'), b.gen('c', '3'))]),
	paramsCase('an element of three items', (b) => [b.arr(b.arr('a', '1'), b.arr('b', '2', '3'))]),
	paramsCase('an element of one item', (b) => [b.arr(b.arr('a'))]),
	paramsCase('an element that is a String', (b) => [b.arr('ab')]),
	paramsCase('an element that is not iterable', (b) => [b.arr(b.plain({ 0: 'a', 1: 'b' }))]),
	paramsCase('an item that is a Symbol', (b) => [b.arr(b.arr('a', sym(0)))]),
	paramsCase('an item whose toString throws', (b) => [b.arr(b.arr('a', b.add("{ toString() { throw 'toString'; } }", { str: { err: { thrown: 'toString' } } })))]),
	paramsCase('a record', (b) => {
		const value = b.add("{ toString: () => 'o' }", { str: 'o' });
		return [b.add("{ b: 1, a: o[0], 2: null, 1: 'x' }", { props: [['1', true, 'x'], ['2', true, null], ['b', true, 1], ['a', true, value]] })];
	}),
	paramsCase('an empty record', (b) => [b.plain({})]),
	paramsCase('a record with properties that are not enumerable', (b) => [
		b.add("Object.defineProperties({ a: '1' }, { hidden: { value: '2' }, [Symbol.for('s0')]: { value: '3' } })", {
			props: [['a', true, '1'], ['hidden', false, '2'], [sym(0), false, '3']]
		})
	]),
	paramsCase('a record with a Symbol key', (b) => [
		b.add("{ a: '1', [Symbol.for('s0')]: '2' }", { props: [['a', true, '1'], [sym(0), true, '2']] })
	]),
	paramsCase('a record with a getter that throws', (b) => [
		b.add("{ get a() { throw 'getter'; } }", { props: [['a', true, { err: { thrown: 'getter' } }]] })
	]),
	{
		name: 'objects of the program',
		source: [],
		objs: [],
		ops: [
			{ op: 'url', side: 'svelte', url: 'https://a.test/p?x=1&y=2' }, // objects 0 and 1
			{ op: 'params', side: 'svelte', init: heap(1) }, // 2
			{ op: 'params', side: 'builtin', init: heap(1) }, // 3
			{ op: 'params', side: 'svelte', init: heap(2) }, // 4
			{ op: 'append', i: 4, n: 'z', v: '3' }, // changes 4 alone, and no URL
			{ op: 'params', side: 'svelte', init: heap(3) }, // 5
			{ op: 'params', side: 'svelte', init: heap(4) }, // 6
			{ op: 'params', side: 'svelte', init: heap(0) }, // 7: a SvelteURL is no iterable and has no own enumerable property
			{ op: 'params', side: 'builtin', init: heap(0) }, // 8
			{ op: 'url', side: 'svelte', url: 'nope' }, // throws, and leaves no URL that the next instance is linked to
			{ op: 'params', side: 'svelte', init: 'q=1' }, // 9
			{ op: 'append', i: 9, n: 'r', v: '2' }
		]
	}
];

/** The same arguments for both classes. @param {string} name @param {(b: Objects) => Val[]} build */
function urlCaseOf(name, build) {
	const b = new Objects();
	const [url, base] = build(b);
	const op = base === undefined ? { op: 'url', url } : { op: 'url', url, base };
	return { name, source: b.source, objs: b.desc, ops: [{ ...op, side: 'svelte' }, { ...op, side: 'builtin' }] };
}
const urlArgs = (/** @type {string} */ name, /** @type {Val[]} */ ...args) => urlCaseOf(name, () => args);

const URLS = [
	urlArgs('all components', 'https://u:p@A.test:8080/a/../b?x=1&y=%20#h'),
	urlArgs('a default port, an empty query and an empty fragment', 'http://a.test:80?#'),
	urlArgs('an opaque path', 'mailto:x@a.test?subject=s'),
	urlArgs('a blob: URL', 'blob:https://a.test/id'),
	urlArgs('a file: URL', 'file:///c|/x y'),
	urlArgs('an IPv6 host', 'ws://[::0:1]/'),
	urlArgs('a relative URL with a base', '../c?q#f', 'https://a.test/a/b/'),
	urlArgs('an absolute URL with a base', 'http://b.test/', 'https://a.test/'),
	urlArgs('the empty String with a base', '', 'https://a.test/p?q#f'),
	urlArgs('undefined as base', 'https://a.test/', undef),
	urlArgs('a number as url', 5, 'https://a.test/a/'),
	urlArgs('undefined and null as url', null, 'https://a.test/'),
	urlArgs('undefined as url with a base', undef, 'https://a.test/'),
	urlArgs('undefined as url', undef),
	urlArgs('a relative URL without a base', '/p'),
	urlArgs('the empty String', ''),
	urlArgs('a bad port', 'https://a.test:99999/'),
	urlArgs('a bad base', '/p', 'nope'),
	urlArgs('a good URL with a bad base', 'https://a.test/', 'nope'),
	urlArgs('null as base', '/p', null),
	urlArgs('a Symbol as url', sym(0)),
	urlArgs('a Symbol as base', 'https://a.test/', sym(0)),
	urlCaseOf('objects with toString', (b) => [
		b.add("{ toString: () => (log.push('url.toString'), 'p') }", { str: 'p', strLog: 'url' }),
		b.add("{ toString: () => (log.push('base.toString'), 'https://a.test/b/c') }", { str: 'https://a.test/b/c', strLog: 'base' })
	]),
	urlCaseOf('a url whose toString throws before that of base', (b) => [
		b.add("{ toString() { log.push('url.toString'); throw 'url'; } }", { str: { err: { thrown: 'url' } }, strLog: 'url' }),
		b.add("{ toString() { log.push('base.toString'); throw 'base'; } }", { str: { err: { thrown: 'base' } }, strLog: 'base' })
	]),
	{
		name: 'URL and SvelteURL objects as url and as base',
		source: [],
		objs: [],
		ops: [
			{ op: 'url', side: 'builtin', url: 'https://u@a.test/b/c?x=1&x=2#h' }, // object 0
			{ op: 'url', side: 'svelte', url: heap(0) }, // 1, 2
			{ op: 'url', side: 'svelte', url: heap(1) }, // 3, 4
			{ op: 'url', side: 'builtin', url: heap(1) }, // 5
			{ op: 'url', side: 'svelte', url: 'd?y', base: heap(0) }, // 6, 7
			{ op: 'url', side: 'svelte', url: 'd?y', base: heap(1) }, // 8, 9
			{ op: 'url', side: 'svelte', url: heap(1), base: heap(6) }, // 10, 11
			{ op: 'url', side: 'svelte', url: '//', base: heap(1) }, // throws
			{ op: 'url', side: 'builtin', url: 'e', base: heap(6) } // 12
		]
	}
];

const COMPONENTS = ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'hash', 'search'];

/** The objects of a program. @param {string[]} source @returns {(o: any[], log: string[]) => void} */
const objectsOf = (source) =>
	new Function('iterable', `return (o, log) => { ${source.map((s) => `o.push(${s});`).join('\n')} }`)(helpers.iterable);

/** The oracle of a program over URLs: what the host's parsers give for the Strings that it uses. @param {{ source: string[], ops: any[] }} c */
function oracle(c) {
	/** @type {any[]} */
	const recs = [];
	/** @type {Map<string, any[]>} */
	const parse = new Map();
	/** @type {(a: string, b: string | null) => URL | null} */
	const add = (a, b) => {
		let u = null;
		try {
			u = b === null ? new URL(a) : new URL(a, b);
		} catch {}
		const key = JSON.stringify([a, b]);
		if (!parse.has(key)) {
			if (u) recs.push({ get: COMPONENTS.map((k) => /** @type {any} */ (u)[k]), host: u.host, origin: u.origin, href: u.href, params: [...u.searchParams] });
			parse.set(key, [a, b, u ? recs.length - 1 : null]);
		}
		return u;
	};
	/** @type {[string, any][]} */
	const forms = [];
	const strip = (/** @type {string} */ s) => (s.startsWith('?') ? s.slice(1) : s);
	const form = (/** @type {string} */ s) => forms.push([s, [...new URLSearchParams('?' + s)]]);
	/** @type {any[]} */
	const o = [];
	objectsOf(c.source)(o, []);
	/** @type {any[]} */
	const made = [];
	for (const op of c.ops) {
		if (op.op === 'params') {
			const v = 'init' in op ? helpers.decode(op.init, o, made) : undefined;
			if (typeof v !== 'object' && typeof v !== 'symbol') form(strip(String(v ?? '')));
			if (v === null) form('null');
			try {
				made.push(new URLSearchParams(v));
			} catch {}
		} else if (op.op === 'append') made[op.i].append(op.n, op.v);
		else {
			let u = null;
			try {
				const a = `${helpers.decode(op.url, o, made)}`;
				const base = 'base' in op ? helpers.decode(op.base, o, made) : undefined;
				u = add(a, base === undefined ? null : `${base}`);
			} catch {}
			if (u) {
				add(u.href, null);
				made.push(u);
				if (op.side === 'svelte') made.push(u.searchParams);
			}
		}
	}
	return { recs, parse: [...parse.values()], forms };
}

/* ------------------------------------------------------------------ the model */

/** @param {any[]} cases @returns {any[]} */
function model(cases) {
	const out = JSON.parse(execFileSync(BIN, ['reactive-ctor'], { input: JSON.stringify({ cases }), encoding: 'utf8', maxBuffer: 1 << 26 }));
	if (out.error) throw new Error(out.error);
	return out;
}

const same = (/** @type {string} */ name, /** @type {any} */ host, /** @type {any} */ expected) => {
	if (!isDeepStrictEqual(host, expected)) {
		throw new Error(`${name}: the host gives ${JSON.stringify(host)}, the model ${JSON.stringify(expected)}`);
	}
};

/** @type {Map<string, string>} */
const files = new Map();

/** @param {string} dir @param {string[]} spec @param {string} description @param {boolean} dev @param {string} cases @param {string} run */
function writeTest(dir, spec, description, dev, cases, run) {
	files.set(`${dir}/main.svelte.js`, `// Generated by tools/lean-packages/20-stdlib-reactivity-02.js. Do not edit: regenerate.
export { SvelteMap, SvelteSet, SvelteURL, SvelteURLSearchParams } from 'svelte/reactivity';
`);
	files.set(`${dir}/helpers.js`, `// Generated by tools/lean-packages/20-stdlib-reactivity-02.js. Do not edit: regenerate.\n${HELPERS}`);
	const helper = dir.startsWith('map') || dir.startsWith('set') ? 'collection' : 'urls';
	files.set(`${dir}/test.js`, `// Generated by tools/lean-packages/20-stdlib-reactivity-02.js from the Lean model of the constructors of
// svelte/reactivity (formal/lean/SvelteStdlib/Pkg20StdlibReactivity02.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';
import { ${cases.includes('iterable(') ? `${helper}, iterable` : helper} } from './helpers.js';

/** The programs, with what the model gives for them. The symbol s0 is Symbol.for('s0'). */
const cases = {
${cases}
};

export default defineTest({
	spec: ${JSON.stringify(spec)},
	description: ${JSON.stringify(`${description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client', 'server'],
${dev ? '	compileOptions: { dev: true },\n' : ''}
	test({ module: m, assert }) {
${run.replaceAll('VARIANT', 'client')}
	},

	testServer({ module: m, assert }) {
${run.replaceAll('VARIANT', 'server')}
	}
});
`);
}

const objectsSource = (/** @type {string[]} */ source) =>
	source.length ? `\n\t\tobjects(o${source.some((s) => /\blog\b/.test(s)) ? ', log' : ''}) {\n${source.map((s) => `\t\t\to.push(${s});\n`).join('')}\t\t},` : '';

for (const [name, group] of Object.entries(COLLECTIONS)) {
	const results = model(group.cases.map((c) => ({ cls: group.cls, objs: c.objs, ...(c.args.length ? { arg: c.args[0] } : {}) })));
	group.cases.forEach((c, i) => {
		const host = helpers.collection(group.cls === 'map' ? Map : Set, { objects: objectsOf(c.source), args: c.args });
		same(`${name}, ${c.name}`, host, results[i].native);
	});
	for (const mode of ['prod', 'dev']) {
		const cases = group.cases.map((c, i) => {
			const { [mode]: client, server } = results[i];
			const expected = isDeepStrictEqual(client, server)
				? `client: ${JSON.stringify(client)}, server: 'as client'`
				: `client: ${JSON.stringify(client)},\n\t\tserver: ${JSON.stringify(server)}`;
			return `\t${JSON.stringify(c.name)}: {${objectsSource(c.source)}\n\t\targs: ${JSON.stringify(c.args)},\n\t\t${expected}\n\t}`;
		});
		const cls = group.cls === 'map' ? 'SvelteMap' : 'SvelteSet';
		writeTest(`${name}-${mode}`, group.spec[mode], `${mode === 'dev' ? 'development' : 'production'} mode: ${group.description}`, mode === 'dev', cases.join(',\n'),
			`\t\tfor (const [name, c] of Object.entries(cases)) {
			assert.deepEqual(collection(m.${cls}, c), ${'VARIANT_EXPECTED'}, name);
		}`);
	}
}
for (const [f, text] of files) {
	files.set(f, text.replace('client_EXPECTED', 'c.client').replace('server_EXPECTED', "c.server === 'as client' ? c.client : c.server"));
}

for (const [name, spec, description, group] of /** @type {[string, string, string, any[]][]} */ ([
	['params-init', 'lib.reactivity.params.constructor', 'new SvelteURLSearchParams(init) creates the list of new URLSearchParams(init), or throws as it does', PARAMS],
	['url-arguments', 'lib.reactivity.url.constructor', 'new SvelteURL(url, base) accepts the arguments of new URL(url, base) and throws a TypeError for a URL that cannot be parsed', URLS]
])) {
	const results = model(group.map((c) => ({ cls: 'url', objs: c.objs, ops: c.ops, ...oracle(c) })));
	const cases = group.map((c, i) => {
		const { roundtrip, ...expected } = results[i];
		if (!roundtrip) throw new Error(`${name}, ${c.name}: a URL does not satisfy Roundtrip`);
		same(`${name}, ${c.name}`, helpers.urls({ SvelteURL: URL, SvelteURLSearchParams: URLSearchParams }, { objects: objectsOf(c.source), ops: c.ops }), expected);
		return `\t${JSON.stringify(c.name)}: {${objectsSource(c.source)}\n\t\tops: [\n${c.ops.map((/** @type {any} */ op) => `\t\t\t${JSON.stringify(op)}`).join(',\n')}\n\t\t],\n\t\texpected: ${JSON.stringify(expected)}\n\t}`;
	});
	for (const mode of ['prod', 'dev']) {
		writeTest(`${name}-${mode}`, [spec], description, mode === 'dev', cases.join(',\n'), `\t\tfor (const [name, c] of Object.entries(cases)) {
			assert.deepEqual(urls(m, c), c.expected, name);
		}`);
	}
}

const count = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;
if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra file ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing file ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different file ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`90-formal-pkg-20-stdlib-reactivity-02: ${count} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`90-formal-pkg-20-stdlib-reactivity-02: ${count} tests written`);
}
