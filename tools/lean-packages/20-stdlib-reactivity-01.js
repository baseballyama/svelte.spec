#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-01) for the objects,
 * prototypes and exports of svelte/reactivity (sec-svelte-reactivity) from the Lean model of
 * SvelteStdlib/Pkg20StdlibReactivity01*.lean: the command `svelte-model reactive-objects`, which
 * runs `run`, the function that the theorems are about.
 *
 * - exports: the export names of the three modules, in both variants
 *   (lib.reactivity.exports, lib.window.exports, lib.store.exports);
 * - subclass-*: `instanceof`, and programs that mix the built-in methods, called with
 *   Function.prototype.call, with the overriding ones, among them programs in which a built-in
 *   method writes and an overriding one then returns the old result (lib.reactivity.builtins.subclass);
 * - iterators-* (lib.reactivity.builtins.iterators);
 * - brand-*: every own method and accessor of the five classes with a this value that is a plain
 *   instance of the built-in class (lib.reactivity.builtins.brand);
 * - server-*: programs in the server variant (lib.reactivity.variants.server-builtins);
 * - installed-*, date-properties: the own properties of the prototypes, also on a host that lacks
 *   set methods or has more methods of Date (lib.reactivity.set.methods-installed,
 *   lib.reactivity.date.methods-installed, lib.reactivity.date.other-properties);
 * - random-NNN, random-server-NNN: random programs of all these operations.
 *
 * The host's Date is an oracle of the model: the generator computes, with the Date of Node.js, the
 * tables for the time values that a program can reach. Only methods whose results do not depend on
 * the time zone are used. The URLs are http and https URLs that need no normalization (`urlOracle` of the
 * command). The own properties of the built-in prototypes are fixed lists (ECMA-262
 * with Annex B, the URL Standard), so that the output does not depend on the version of Node.js.
 *
 *   node tools/lean-packages/20-stdlib-reactivity-01.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-20-stdlib-reactivity-01';
const SCRIPT = 'tools/lean-packages/20-stdlib-reactivity-01.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const RANDOM = 30;
const RANDOM_SERVER = 10;

/**
 * @typedef {'map' | 'set' | 'date' | 'url' | 'params'} Cls
 * @typedef {'client' | 'server'} Variant
 * @typedef {{ op: string, [k: string]: any }} Op an operation of the command
 * @typedef {{ lacks?: string[], extra?: string[] }} HostChange methods that `Set.prototype` lacks, and names of
 *   additional methods of `Date.prototype`, which return their name
 * @typedef {{ name: string, spec: string[], description: string, client?: Op[], server?: Op[], host?: HostChange, modules?: boolean }} Case
 */

// ---- the host -----------------------------------------------------------------------------------

const DATE_NAMES = [
	...['Date', 'Day', 'FullYear', 'Hours', 'Milliseconds', 'Minutes', 'Month', 'Seconds'].flatMap((n) => [`get${n}`, `getUTC${n}`]),
	'getTime', 'getTimezoneOffset', 'getYear',
	...['Date', 'FullYear', 'Hours', 'Milliseconds', 'Minutes', 'Month', 'Seconds'].flatMap((n) => [`set${n}`, `setUTC${n}`]),
	'setTime', 'setYear',
	'toDateString', 'toISOString', 'toJSON', 'toLocaleDateString', 'toLocaleString', 'toLocaleTimeString', 'toString', 'toTimeString', 'toUTCString',
	'valueOf'
];
const LAZY = ['forEach', 'isDisjointFrom', 'isSubsetOf', 'isSupersetOf', 'difference', 'intersection', 'symmetricDifference', 'union'];
const METHODS = {
	map: ['get', 'has', 'keys', 'values', 'entries', '@@iterator', 'forEach', 'size', 'set', 'delete', 'clear', 'getOrInsert', 'getOrInsertComputed'],
	set: ['has', 'keys', 'values', 'entries', '@@iterator', 'size', 'add', 'delete', 'clear', ...LAZY],
	url: ['protocol', 'username', 'password', 'hostname', 'port', 'pathname', 'hash', 'search', 'host', 'origin', 'href', 'searchParams', 'toString', 'toJSON'],
	params: ['get', 'getAll', 'has', 'keys', 'values', 'entries', '@@iterator', 'forEach', 'toString', 'size', 'append', 'delete', 'set', 'sort']
};
const READ_ONLY = new Set(['origin', 'searchParams']);

const method = (/** @type {string} */ k, name = k) => [k, { method: name }];

/** The own properties of the built-in prototypes. */
const own = (/** @type {HostChange} */ host) => ({
	map: [
		['constructor', 'constructor'],
		['@@toStringTag', { tag: 'Map' }],
		// getOrInsert and getOrInsertComputed depend on the host, and no program calls them on Map.prototype
		...METHODS.map
			.filter((k) => !k.startsWith('getOrInsert'))
			.map((k) => (k === 'size' ? [k, { accessor: k, setter: false }] : method(k, k === '@@iterator' ? 'entries' : k)))
	],
	set: [
		['constructor', 'constructor'],
		['@@toStringTag', { tag: 'Set' }],
		...METHODS.set
			.filter((k) => !host.lacks?.includes(k))
			.map((k) => (k === 'size' ? [k, { accessor: k, setter: false }] : method(k, k === '@@iterator' || k === 'keys' ? 'values' : k)))
	],
	date: [
		['constructor', 'constructor'],
		method('@@toPrimitive'),
		...DATE_NAMES.map((k) => method(k)),
		method('toGMTString', 'toUTCString'),
		...(host.extra ?? []).map((k) => method(k))
	],
	url: [
		['constructor', 'constructor'],
		['@@toStringTag', { tag: 'URL' }],
		...METHODS.url.map((k) => (k.startsWith('to') ? method(k) : [k, { accessor: k, setter: !READ_ONLY.has(k) }]))
	],
	params: [
		['constructor', 'constructor'],
		['@@toStringTag', { tag: 'URLSearchParams' }],
		...METHODS.params.map((k) => (k === 'size' ? [k, { accessor: k, setter: false }] : method(k, k === '@@iterator' ? 'entries' : k)))
	]
});

/** The value of an argument that is no reference to an object. */
const plain = (/** @type {any} */ v) => (v !== null && typeof v === 'object' ? (v.undefined ? undefined : NaN) : v);
const time = (/** @type {number} */ t) => (Number.isNaN(t) ? null : t);
const encode = (/** @type {any} */ v) => (v === undefined ? { undefined: true } : typeof v === 'number' && Number.isNaN(v) ? { nan: true } : v);

/** The input of the command: the program and the tables of the host that it needs. */
function input(/** @type {Variant} */ variant, /** @type {Op[]} */ ops, /** @type {HostChange} */ host) {
	/** @type {Map<string, any>} */
	const ctor = new Map();
	const times = new Set();
	for (const o of ops)
		if (o.op === 'new' && o.cls === 'date') {
			const t = new Date(.../** @type {[any]} */ (o.init.map(plain))).getTime();
			ctor.set(JSON.stringify(o.init), [o.init, time(t)]);
			times.add(t);
		}
	/** @type {Map<string, any>} */
	const res = new Map();
	/** @type {Map<string, any>} */
	const write = new Map();
	if (times.size) {
		/** @type {Array<{ k: string, args: any[] }>} */
		const calls = ['valueOf', 'getTime'].map((k) => ({ k, args: [] }));
		for (const o of ops)
			if ((o.op === 'method' || o.op === 'call') && typeof (/** @type {any} */ (Date.prototype)[o.k]) === 'function' && !o.args.some((/** @type {any} */ a) => a?.ref !== undefined))
				calls.push({ k: o.k === 'toGMTString' ? 'toUTCString' : o.k, args: o.args });
		// the time values that the writes can produce from those known so far, in the order of the program
		for (const { k, args } of calls)
			if (k.startsWith('set'))
				for (const t of [...times]) times.add(/** @type {any} */ (new Date(t))[k](...args.map(plain)));
		for (const { k, args } of calls)
			for (const t of times) {
				const d = /** @type {any} */ (new Date(t));
				if (k === 'toISOString' && Number.isNaN(t)) continue; // throws
				if (k.startsWith('set')) {
					const r = d[k](...args.map(plain));
					write.set(JSON.stringify([k, args, time(t)]), [k, args, time(t), time(d.getTime()), encode(r)]);
				} else res.set(JSON.stringify([k, args, time(t)]), [k, args, time(t), encode(d[k](...args.map(plain)))]);
			}
		for (const k of host.extra ?? []) for (const t of times) res.set(k + t, [k, [], time(t), k]);
	}
	return { variant, own: own(host), ctor: [...ctor.values()], res: [...res.values()], write: [...write.values()], ops };
}

// ---- the model ----------------------------------------------------------------------------------

function run(/** @type {string} */ name, /** @type {Variant} */ variant, /** @type {Op[]} */ ops, /** @type {HostChange} */ host = {}) {
	const o = JSON.parse(execFileSync(BIN, ['reactive-objects'], { input: JSON.stringify(input(variant, ops, host)), encoding: 'utf8', maxBuffer: 1 << 26 }));
	if (o.error) throw new Error(`${name}: ${o.error}`);
	const text = JSON.stringify(o.log);
	if (text.includes('"unmodelled"') || text.includes('"missing"')) throw new Error(`${name}: outside the model: ${text}`);
	if (!o.std) throw new Error(`${name}: the host does not satisfy the hypothesis Std of subclass_program`);
	return /** @type {any[]} */ (o.log);
}

// ---- operations ---------------------------------------------------------------------------------

const create = (/** @type {'svelte' | 'builtin'} */ side, /** @type {Cls} */ cls, /** @type {any} */ init) => ({ op: 'new', side, cls, init });
const call = (/** @type {number} */ i, /** @type {string} */ k, /** @type {any[]} */ ...args) => ({ op: 'method', i, k, args });
const get = (/** @type {number} */ i, /** @type {string} */ k) => ({ op: 'get', i, k });
const put = (/** @type {number} */ i, /** @type {string} */ k, /** @type {any} */ v) => ({ op: 'set', i, k, v });
const native = (/** @type {Cls} */ cls, /** @type {string} */ k, /** @type {number} */ i, /** @type {any[]} */ ...args) => ({ op: 'call', side: 'builtin', cls, k, i, args });
const over = (/** @type {Cls} */ cls, /** @type {string} */ k, /** @type {number} */ i, /** @type {any[]} */ ...args) => ({ op: 'call', side: 'svelte', cls, k, i, args });
const nativePut = (/** @type {string} */ k, /** @type {number} */ i, /** @type {any} */ v) => ({ op: 'callSet', side: 'builtin', cls: 'url', k, i, v });
const overPut = (/** @type {string} */ k, /** @type {number} */ i, /** @type {any} */ v) => ({ op: 'callSet', side: 'svelte', cls: 'url', k, i, v });
/** A method or accessor of the object that the getter of `URL.prototype.searchParams` returns for the object i. */
const query = (/** @type {number} */ i, /** @type {string} */ k, /** @type {any[]} */ ...args) => ({ op: 'query', i, k, args });
const next = (/** @type {number} */ i) => ({ op: 'next', i });
const tag = (/** @type {number} */ i) => ({ op: 'tag', i });
const protoOf = (/** @type {number} */ i) => ({ op: 'protoOf', i });
const isOwn = (/** @type {Cls} */ cls, /** @type {string} */ k) => ({ op: 'own', cls, k });
const ref = (/** @type {number} */ i) => ({ ref: i });
const undef = { undefined: true };

/** @type {Cls[]} */
const CLASSES = ['map', 'set', 'date', 'url', 'params'];
const BASE = 1700000000000;
const INIT = { map: [[1, 'a'], ['k', 2]], set: [1, 'k'], date: [BASE], url: 'https://a.test/?a=1&b=2', params: [['a', '1'], ['b', '2']] };
/** `instanceof` with each of the ten constructors. */
const instance = (/** @type {number} */ i) =>
	['builtin', 'svelte'].flatMap((side) => CLASSES.map((cls) => ({ op: 'instanceof', i, side, cls })));

const LIB = (/** @type {string} */ s) => `lib.reactivity.${s}`;

/** @type {Case[]} */
const cases = [];

// ---- exports ------------------------------------------------------------------------------------
{
	const EXPORTS = {
		reactivity: ['SvelteDate', 'SvelteSet', 'SvelteMap', 'SvelteURL', 'SvelteURLSearchParams', 'MediaQuery', 'createSubscriber'],
		window: ['scrollX', 'scrollY', 'innerWidth', 'innerHeight', 'outerWidth', 'outerHeight', 'screenLeft', 'screenTop', 'online', 'devicePixelRatio', 'onLine', 'default'],
		store: ['derived', 'get', 'readable', 'readonly', 'writable', 'toStore', 'fromStore']
	};
	const ops = Object.entries(EXPORTS).flatMap(([mod, names]) => [
		// only the clause of svelte/reactivity/window says that there is no other export
		...(mod === 'window' ? [{ op: 'names', mod }] : []),
		...names.flatMap((name) => [{ op: 'typeof', mod, name }, ...(mod === 'window' ? [{ op: 'current', mod, name }] : [])])
	]);
	cases.push({
		name: 'exports',
		modules: true,
		client: ops,
		server: ops,
		spec: [LIB('exports'), 'lib.window.exports', 'lib.store.exports'],
		description: 'The export names of svelte/reactivity, svelte/reactivity/window and svelte/store, and what they denote'
	});
}

// ---- instances of the built-in classes ----------------------------------------------------------

for (const cls of CLASSES)
	cases.push({
		name: `subclass-instanceof-${cls}`,
		client: [create('svelte', cls, INIT[cls]), ...instance(0), protoOf(0), tag(0), create('builtin', cls, INIT[cls]), ...instance(cls === 'url' ? 2 : 1)],
		spec: [LIB('builtins.subclass')],
		description: `An instance of the class for ${cls} is instanceof the class and the built-in constructor, and of no other one`
	});
cases.push({
	name: 'subclass-instanceof-search-params',
	client: [create('svelte', 'url', INIT.url), get(0, 'searchParams'), ...instance(1), native('params', 'getAll', 1, 'a'), native('params', 'size', 1)],
	spec: [LIB('builtins.subclass'), LIB('url.search-params-identity')],
	description: 'The searchParams of a SvelteURL is an instance of SvelteURLSearchParams and of URLSearchParams'
});

cases.push(
	{
		name: 'subclass-map',
		client: [
			create('svelte', 'map', [[1, 'a']]), native('map', 'get', 0, 1), native('map', 'has', 0, 2), native('map', 'size', 0), call(0, 'set', 2, 'b'),
			native('map', 'get', 0, 2), native('map', 'forEach', 0), native('map', 'entries', 0), next(1), next(1), next(1), native('map', 'set', 0, 3, 'c'), native('map', 'delete', 0, 1),
			native('map', 'keys', 0), next(2), next(2), next(2), native('map', 'values', 0), next(3), native('map', 'clear', 0), native('map', 'size', 0), native('map', '@@iterator', 0), next(4),
			call(0, 'set', 5, 'e'), call(0, 'set', 6, 'f'), call(0, 'set', 5, 'g'), native('map', 'forEach', 0), call(0, 'delete', 5), native('map', 'forEach', 0), call(0, 'getOrInsert', 7, 'h'), call(0, 'getOrInsert', 6, 'i'),
			call(0, 'getOrInsertComputed', 8, 'j'), call(0, 'getOrInsertComputed', 7, 'k'), native('map', 'forEach', 0), call(0, 'clear'), native('map', 'forEach', 0)
		],
		spec: [LIB('builtins.subclass')],
		description: 'Every method of Map.prototype, called on a SvelteMap, operates on its entries'
	},
	{
		name: 'subclass-map-stale',
		client: [
			create('svelte', 'map', [[1, 'a']]), call(0, 'has', 1), call(0, 'get', 1), native('map', 'delete', 0, 1), call(0, 'has', 1), call(0, 'get', 1), native('map', 'has', 0, 1),
			get(0, 'size'), native('map', 'set', 0, 2, 'b'), get(0, 'size'), call(0, 'has', 2), call(0, 'get', 2), call(0, 'set', 2, 'c'), native('map', 'get', 0, 2), call(0, 'forEach'),
			call(0, 'set', 1, 'z'), call(0, 'has', 1), native('map', 'forEach', 0), call(0, 'clear'), native('map', 'size', 0)
		],
		spec: [LIB('builtins.subclass'), 'sec-sveltemap-has'],
		description: 'After writes by built-in methods, the built-in methods see the entries and has can return the old result'
	},
	{
		name: 'subclass-set',
		client: [
			create('svelte', 'set', [1, 2]), create('builtin', 'set', [2, 3]), native('set', 'has', 0, 1), native('set', 'size', 0), call(0, 'add', 4), native('set', 'has', 0, 4),
			...LAZY.filter((k) => k !== 'forEach').map((k) => native('set', k, 0, ref(1))), ...[2, 3, 4, 5].map((i) => native('set', 'forEach', i)), native('set', 'forEach', 0), native('set', 'add', 0, 5), native('set', 'delete', 0, 1),
			native('set', 'forEach', 0), native('set', 'clear', 0), native('set', 'size', 0),
			call(0, 'add', 6), call(0, 'add', 7), native('set', 'forEach', 0), call(0, 'delete', 6), native('set', 'forEach', 0), call(0, 'clear'), native('set', 'forEach', 0)
		],
		spec: [LIB('builtins.subclass')],
		description: 'Every method of Set.prototype, called on a SvelteSet, operates on its elements'
	},
	{
		name: 'subclass-set-stale',
		client: [
			create('svelte', 'set', [1]), get(0, 'size'), native('set', 'add', 0, 2), get(0, 'size'), native('set', 'size', 0), call(0, 'has', 2), call(0, 'has', 1), native('set', 'delete', 0, 1),
			call(0, 'has', 1), call(0, 'forEach'), create('svelte', 'set', [2, 3]), call(0, 'union', ref(1)), call(0, 'isSubsetOf', ref(1)), call(1, 'isSupersetOf', ref(0)),
			call(1, 'intersection', ref(0)), call(0, 'add', 9), get(0, 'size'), native('set', 'size', 0)
		],
		spec: [LIB('builtins.subclass'), 'sec-svelteset-size'],
		description: 'After writes by built-in methods, size is the value of [[SizeSource]] and the built-in methods see the elements'
	},
	{
		name: 'subclass-date',
		client: [
			create('svelte', 'date', [BASE]), native('date', 'getTime', 0), native('date', 'getUTCHours', 0), call(0, 'setUTCHours', 5), native('date', 'getUTCHours', 0), native('date', 'getTime', 0),
			native('date', 'setUTCMinutes', 0, 7), native('date', 'getUTCMinutes', 0), native('date', 'toJSON', 0), native('date', 'toUTCString', 0), call(0, 'setTime', { nan: true }),
			native('date', 'getTime', 0), native('date', 'valueOf', 0)
		],
		spec: [LIB('builtins.subclass')],
		description: 'Methods of Date.prototype, called on a SvelteDate, operate on its time value'
	},
	{
		name: 'subclass-date-stale',
		client: [
			create('svelte', 'date', [BASE]), call(0, 'getUTCHours'), native('date', 'setUTCHours', 0, 3), call(0, 'getUTCHours'), native('date', 'getUTCHours', 0), call(0, 'getUTCMinutes'),
			call(0, 'getTime'), call(0, 'setUTCMinutes', 1), call(0, 'getUTCHours'), call(0, 'getTime'), native('date', 'getTime', 0)
		],
		spec: [LIB('builtins.subclass'), 'sec-sveltedate-reading'],
		description: 'After a write by a built-in method, a reading method that was called before returns its old result'
	},
	{
		name: 'subclass-url',
		client: [
			create('svelte', 'url', INIT.url), native('url', 'href', 0), native('url', 'search', 0), put(0, 'search', '?c=3'), native('url', 'search', 0), native('url', 'toString', 0), native('url', 'toJSON', 0),
			native('url', 'host', 0), native('url', 'origin', 0), native('url', 'protocol', 0), native('url', 'pathname', 0), call(1, 'append', 'd', '4'), native('url', 'href', 0),
			query(0, 'get', 'c'), query(0, 'size'), query(0, 'append', 'c', '8'), query(0, 'getAll', 'c'), native('url', 'search', 0), query(0, 'delete', 'c', '8'), query(0, '@@iterator'),
			nativePut('search', 0, '?e=5'), native('url', 'href', 0), get(0, 'href'), get(0, 'search'), put(0, 'href', 'https://a.test/?f=6'), native('url', 'href', 0), get(0, 'href'), native('params', 'toString', 1)
		],
		spec: [LIB('builtins.subclass')],
		description: 'The accessors and methods of URL.prototype, called on a SvelteURL, operate on its URL'
	},
	{
		name: 'subclass-params',
		client: [
			create('svelte', 'params', INIT.params), ...METHODS.params.slice(0, 10).map((k) => native('params', k, 0, ...(/^(get|has)/.test(k) ? ['a'] : []))), call(0, 'append', 'a', '3'), native('params', 'getAll', 0, 'a'),
			native('params', 'append', 0, 'c', '0'), native('params', 'delete', 0, 'b'), native('params', 'set', 0, 'a', '9'), native('params', 'sort', 0), native('params', 'toString', 0), call(0, 'toString'),
			call(0, 'append', 'b', '8'), call(0, 'append', 'a', '7'), call(0, 'sort'), native('params', 'toString', 0), call(0, 'set', 'c', '6'), native('params', 'toString', 0), call(0, 'delete', 'a', '9'), native('params', 'entries', 0),
			native('params', 'append', 0, 'a', '5'), native('params', 'sort', 0), native('params', 'toString', 0)
		],
		spec: [LIB('builtins.subclass')],
		description: 'The methods of URLSearchParams.prototype, called on a SvelteURLSearchParams, operate on its list'
	}
);

/** A value for each setter of `URL.prototype`. */
const URL_PUTS = { protocol: 'http:', username: 'u', password: 'p', hostname: 'b.test', port: '81', pathname: '/x/y', hash: '#h', search: '?s=1', host: 'c.test:82', href: 'https://v:w@d.test:83/z?t=2#i' };
const URL_GETS = METHODS.url.filter((k) => !k.startsWith('to') && k !== 'searchParams');
cases.push(
	{
		name: 'subclass-url-setters',
		client: [
			create('svelte', 'url', INIT.url),
			...Object.entries(URL_PUTS).flatMap(([k, v]) => [put(0, k, v), native('url', k, 0), native('url', 'href', 0)]),
			...URL_GETS.map((k) => native('url', k, 0))
		],
		spec: [LIB('builtins.subclass')],
		description: 'After each setter of a SvelteURL, the accessors of URL.prototype see the new URL'
	},
	{
		name: 'subclass-url-native-setters',
		client: [
			create('svelte', 'url', 'http://a:b@a.test:8080/p?q=1#r'), ...URL_GETS.map((k) => native('url', k, 0)),
			...Object.entries(URL_PUTS).flatMap(([k, v]) => [nativePut(k, 0, v), native('url', k, 0), native('url', 'href', 0)])
		],
		spec: [LIB('builtins.subclass')],
		description: 'Each setter of URL.prototype, called on a SvelteURL, writes its URL'
	}
);

// ---- iterators ----------------------------------------------------------------------------------

for (const cls of /** @type {const} */ (['map', 'set']))
	for (const side of /** @type {const} */ (['svelte', 'builtin'])) {
		/** @type {Op[]} */
		const ops = [create(side, cls, INIT[cls])];
		let n = 1;
		for (const k of ['keys', 'values', 'entries', '@@iterator']) {
			ops.push(call(0, k), tag(n), protoOf(n), next(n), native(cls, k, 0), tag(n + 1), protoOf(n + 1), next(n + 1));
			// an iterator is live: it sees the entries that are added while it is not done
			ops.push(cls === 'map' ? call(0, 'set', `after ${k}`, 1) : call(0, 'add', `after ${k}`), next(n), next(n));
			n += 2;
		}
		cases.push({
			name: `iterators-${cls}${side === 'builtin' ? '-builtin' : ''}`,
			client: ops,
			server: ops,
			spec: [LIB('builtins.iterators')],
			description: `keys, values, entries and @@iterator of a ${side === 'svelte' ? 'Svelte' : 'built-in '}${cls === 'map' ? 'Map' : 'Set'} return an iterator of the built-in prototype`
		});
	}

// ---- brand checks -------------------------------------------------------------------------------

for (const cls of CLASSES) {
	const ks = cls === 'date' ? DATE_NAMES : METHODS[cls];
	/** @type {Op[]} */
	const ops = [create('svelte', cls, INIT[cls]), create('builtin', cls, INIT[cls])];
	const i = cls === 'url' ? 2 : 1;
	for (const k of ks) {
		// These only invoke other methods of the this value and are tested below.
		if ((k === '@@iterator' && cls !== 'date') || (cls === 'set' && k === 'keys') || (cls === 'url' && k.startsWith('to')) || k.startsWith('getOrInsert')) continue;
		const args = LAZY.slice(1).includes(k) ? [ref(1)] : cls === 'params' ? ['a', '1'] : cls === 'url' ? [] : cls === 'date' ? (k.startsWith('set') ? [1] : []) : [1, 2];
		ops.push(over(cls, k, i, ...args));
		if (cls === 'url' && !READ_ONLY.has(k)) ops.push(overPut(k, i, 'x'));
	}
	// other this values: an instance of another class of svelte/reactivity
	ops.push(create('svelte', cls === 'map' ? 'set' : 'map', []), over(cls, cls === 'url' ? 'href' : cls === 'date' ? 'getTime' : cls === 'params' ? 'get' : 'has', i + 1, 1));
	// the calls changed nothing
	if (cls === 'date') ops.push(native('date', 'getTime', i));
	else if (cls === 'url') ops.push(native('url', 'href', i));
	else ops.push(native(cls, 'forEach', i));
	cases.push({
		name: `brand-${cls}`,
		client: ops,
		spec: [LIB('builtins.brand')],
		description: `Every overriding method for ${cls} that refers to an internal slot of its class throws a TypeError on a plain instance of the built-in class`
	});
}
cases.push({
	name: 'brand-none',
	client: [
		create('svelte', 'map', []), create('svelte', 'set', []), create('builtin', 'map', [[1, 2]]), create('builtin', 'set', [1]), over('map', '@@iterator', 2), next(4), over('set', '@@iterator', 3), next(5),
		over('set', 'keys', 3), next(6), over('map', 'getOrInsert', 2, 1, 9), over('map', 'getOrInsert', 2, 3, 4), native('map', 'forEach', 2), over('map', 'getOrInsertComputed', 2, 1, 9), over('map', 'getOrInsertComputed', 2, 5, 6),
		native('map', 'forEach', 2), create('svelte', 'url', INIT.url), create('builtin', 'url', INIT.url), over('url', 'toString', 9), over('url', 'toJSON', 9), create('builtin', 'params', INIT.params), over('params', '@@iterator', 10)
	],
	spec: [LIB('builtins.brand'), 'sec-reactive-builtins-brand', 'sec-sveltemap-getorinsertcomputed'],
	description: 'The overriding methods that only invoke other methods of the this value work on a plain instance of the built-in class; getOrInsertComputed throws when the key is absent'
});

// ---- the server variant -------------------------------------------------------------------------

for (const cls of CLASSES) {
	/** @type {Op[]} */
	const ops = [create('svelte', cls, INIT[cls]), ...instance(0), tag(0)];
	if (cls === 'map') ops.push(call(0, 'get', 1), call(0, 'set', 5, 6), native('map', 'delete', 0, 1), call(0, 'has', 1), get(0, 'size'), call(0, 'forEach'), over('map', 'get', 0, 5), create('builtin', 'map', [[1, 2]]), over('map', 'get', 1, 1), call(0, 'clear'), get(0, 'size'));
	if (cls === 'set') ops.push(call(0, 'has', 1), native('set', 'add', 0, 7), get(0, 'size'), create('builtin', 'set', [7, 8]), ...LAZY.slice(1).flatMap((k) => [call(0, k, ref(1))]), ...[2, 3, 4, 5].map((i) => call(i, 'forEach')), call(0, 'forEach'), over('set', 'has', 1, 7), call(0, 'delete', 1), call(0, 'clear'), get(0, 'size'));
	if (cls === 'date') ops.push(call(0, 'getUTCHours'), native('date', 'setUTCHours', 0, 3), call(0, 'getUTCHours'), call(0, 'setTime', 0), call(0, 'toISOString'), call(0, 'toUTCString'), create('builtin', 'date', [0]), over('date', 'getTime', 1), get(0, '@@toPrimitive'));
	if (cls === 'url') ops.push(...URL_GETS.map((k) => get(0, k)), ...Object.entries(URL_PUTS).flatMap(([k, v]) => [put(0, k, v), get(0, k), get(0, 'href')]), put(0, 'search', '?c=3'), get(0, 'href'), nativePut('href', 0, 'https://a.test/?d=4'), get(0, 'search'), call(0, 'toString'), call(0, 'toJSON'), ...METHODS.params.slice(0, 10).map((k) => query(0, k, ...(/^(get|has)/.test(k) ? ['d'] : []))), query(0, 'append', 'e', '5'), get(0, 'search'), query(0, 'sort'), query(0, 'set', 'd', '6'), get(0, 'href'), query(0, 'delete', 'e'), get(0, 'href'), create('svelte', 'url', 'nope'));
	if (cls === 'params') ops.push(call(0, 'get', 'a'), call(0, 'get', 'z'), call(0, 'append', 'a', '3'), call(0, 'getAll', 'a'), call(0, 'has', 'a', '9'), native('params', 'delete', 0, 'b'), call(0, 'set', 'a', '7'), get(0, 'size'), call(0, 'keys'), call(0, 'values'), call(0, 'entries'), call(0, '@@iterator'), call(0, 'forEach'), call(0, 'sort'), call(0, 'toString'));
	cases.push({
		name: `server-${cls}`,
		server: ops,
		spec: [LIB('variants.server-builtins')],
		description: `In the server variant, the class for ${cls} creates objects with the methods of the built-in class`
	});
}

// ---- installed methods --------------------------------------------------------------------------

cases.push(
	{
		name: 'installed-set',
		client: [create('svelte', 'set', []), ...LAZY.map((k) => isOwn('set', k)), ...LAZY.map((k) => get(0, k)), create('svelte', 'set', [1]), ...LAZY.map((k) => isOwn('set', k))],
		spec: [LIB('set.methods-installed')],
		description: 'After the construction of a SvelteSet, its prototype has the methods of sec-svelteset-read-methods, which are not those of Set.prototype'
	},
	{
		name: 'installed-set-host-lacks',
		host: { lacks: ['union', 'isSubsetOf'] },
		client: [create('svelte', 'set', [1]), ...LAZY.map((k) => isOwn('set', k)), create('builtin', 'set', [2]), call(0, 'union', ref(1)), call(0, 'isSubsetOf', ref(1)), call(0, 'difference', ref(1)), native('set', 'union', 0, ref(1)), call(1, 'union', ref(0))],
		spec: [LIB('set.methods-installed'), 'sec-svelteset-read-methods'],
		description: 'On a host whose Set.prototype has no union and no isSubsetOf, SvelteSet.prototype has both, and a call throws a TypeError'
	},
	{
		name: 'installed-date',
		client: [create('svelte', 'date', [BASE]), ...[...DATE_NAMES, 'toGMTString'].flatMap((k) => [isOwn('date', k), get(0, k)]), create('svelte', 'date', [0]), ...DATE_NAMES.map((k) => isOwn('date', k))],
		spec: [LIB('date.methods-installed')],
		description: 'After the construction of a SvelteDate, its prototype has an own method for each reading and writing method of Date.prototype'
	},
	{
		name: 'installed-date-host-extra',
		host: { extra: ['getFoo', 'tomorrow', 'setBar', 'other', 'valueOfX'] },
		client: [create('svelte', 'date', [BASE]), ...['getFoo', 'tomorrow', 'getTime'].flatMap((k) => [isOwn('date', k), get(0, k)]), call(0, 'getFoo'), call(0, 'tomorrow')],
		spec: [LIB('date.methods-installed'), 'sec-sveltedate-lazy-methods'],
		description: 'On a host with more methods of Date, SvelteDate.prototype has an own method for those whose name starts with "get" or "to"'
	},
	{
		name: 'date-properties',
		client: [create('svelte', 'date', [BASE]), isOwn('date', 'constructor'), get(0, 'constructor'), get(0, '@@toPrimitive'), native('date', '@@toPrimitive', 0, 'number'), call(0, '@@toPrimitive', 'number'), create('builtin', 'date', [BASE]), get(1, 'constructor'), get(1, '@@toPrimitive')],
		server: [create('svelte', 'date', [BASE]), get(0, 'constructor'), get(0, '@@toPrimitive'), call(0, '@@toPrimitive', 'number')],
		spec: [LIB('date.other-properties')],
		description: 'The constructor of a SvelteDate is SvelteDate, and its @@toPrimitive is the method of Date.prototype'
	}
);

// ---- random programs ----------------------------------------------------------------------------
{
	let a = 0x20010;
	const random = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const int = (/** @type {number} */ n) => Math.floor(random() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	const value = () => pick([1, 2, 3, 'x', '', true, null, undef]);
	const key = () => pick([1, 2, 3, 'x', null, undef]);
	const name = () => pick(['a', 'b', 'c']);
	/** A query with its `?`, or nothing: the URL oracle of the command does not tell an empty query from none. */
	const search = () => {
		const q = Array.from({ length: int(3) }, () => `${name()}=${pick(['1', '2', 'x'])}`).join('&');
		return q && `?${q}`;
	};
	const href = () => `${pick(['https', 'http'])}://${pick(['', 'u@', 'u:p@'])}${pick(['a.test', 'b.test:81'])}/${pick(['', 'x'])}${search()}${pick(['', '#h'])}`;
	const init = (/** @type {Cls} */ cls) =>
		cls === 'map' ? Array.from({ length: int(3) }, () => [key(), value()])
			: cls === 'set' ? Array.from({ length: int(4) }, key)
				: cls === 'date' ? [pick([BASE, 0, { nan: true }])]
					: cls === 'url' ? href()
						: Array.from({ length: int(3) }, () => [name(), pick(['1', '2'])]);
	for (const [variant, count] of /** @type {const} */ ([['client', RANDOM], ['server', RANDOM_SERVER]]))
		for (let n = 0; n < count; n++) {
			const id = `random-${variant === 'server' ? 'server-' : ''}${String(n).padStart(3, '0')}`;
			/** @type {Op[]} */
			const ops = [];
			/** the class of each object, and whether it is an instance of svelte/reactivity */
			/** @type {Array<{ cls: Cls | 'iter', svelte: boolean }>} */
			const objs = [];
			/** @type {any[]} */
			let log = [];
			const add = (/** @type {Op} */ o) => {
				ops.push(o);
				log = run(id, variant, ops);
				const r = log[log.length - 1].val?.ref;
				if (r === undefined || r < objs.length) return;
				if (o.op === 'new') {
					objs.push({ cls: o.cls, svelte: o.side === 'svelte' });
					if (o.cls === 'url' && o.side === 'svelte' && variant === 'client') objs.push({ cls: 'params', svelte: true });
				} else objs.push(LAZY.includes(o.k) ? { cls: 'set', svelte: o.op === 'method' ? objs[o.i].svelte : o.side === 'svelte' } : { cls: 'iter', svelte: false });
			};
			const fresh = (/** @type {Cls} */ cls) => add(create(int(4) ? 'svelte' : 'builtin', cls, init(cls)));
			fresh(pick(CLASSES));
			fresh(pick(['map', 'set']));
			fresh('set');
			const length = 14 + int(10);
			for (let k = 0; k < length; k++) {
				const i = int(objs.length);
				const { cls, svelte } = objs[i];
				if (cls === 'iter') {
					add(int(4) ? next(i) : pick([tag(i), protoOf(i)]));
					continue;
				}
				const r = int(12);
				if (r === 0) fresh(pick(CLASSES));
				else if (r === 1) {
					// whether an instance of the built-in class is one of the exported class of the server variant is not specified
					add({ op: 'instanceof', i, side: variant === 'server' && !svelte ? 'builtin' : pick(['svelte', 'builtin']), cls: pick([cls, pick(CLASSES)]) });
				} else if (r === 2) add(variant === 'client' ? pick([tag(i), protoOf(i)]) : tag(i));
				else if (cls === 'url' && r < 7) {
					const m = pick(METHODS.params);
					add(query(i, m, ...(/^(append|set)$/.test(m) ? [name(), pick(['1', '2'])] : /^(get|getAll|has|delete)$/.test(m) ? [name()] : [])));
				}
				else {
					const sets = objs.flatMap((o, j) => (o.cls === 'set' ? [j] : []));
					/** @type {string} */
					let m;
					/** @type {any[]} */
					let args = [];
					if (cls === 'date') {
						m = pick(['getTime', 'getUTCHours', 'getUTCMinutes', 'valueOf', 'toUTCString', 'toGMTString', 'toJSON', 'setTime', 'setUTCHours', 'setUTCMinutes']);
						if (m.startsWith('set')) args = [m === 'setTime' ? pick([BASE, 0]) : pick([0, 5])];
					} else {
						m = pick(METHODS[cls].filter((x) => !(x.startsWith('getOrInsert') && !(svelte && variant === 'client')) && x !== 'searchParams'));
						if (cls === 'map') args = /^(set|getOr)/.test(m) ? [key(), value()] : /^(get|has|delete)$/.test(m) ? [key()] : [];
						if (cls === 'set') args = LAZY.slice(1).includes(m) ? [ref(pick(sets))] : /^(has|add|delete)$/.test(m) ? [key()] : [];
						if (cls === 'params') args = /^(append|set)$/.test(m) ? [name(), pick(['1', '2'])] : /^(get|getAll|has|delete)$/.test(m) ? [name(), ...(/^(has|delete)$/.test(m) && int(2) ? ['1'] : [])] : [];
					}
					// `how`: through the prototype chain, or the built-in one, or the one of the exported class
					const how = m.startsWith('getOrInsert') ? 0 : int(5);
					if (cls === 'url' && !m.startsWith('to') && !READ_ONLY.has(m) && int(2)) {
						const v = m === 'search' ? search() : m === 'href' ? href() : URL_PUTS[/** @type {keyof typeof URL_PUTS} */ (m)];
						add(how < 2 ? put(i, m, v) : how < 4 ? nativePut(m, i, v) : overPut(m, i, v));
					} else if (how >= 2 && how < 4) add(native(cls, m, i, ...args));
					else if (how === 4) add(over(cls, m, i, ...args));
					else if (m === 'size' || (cls === 'url' && !m.startsWith('to'))) add(get(i, m));
					else add(call(i, m, ...args));
					// what the call left in the object, and in the set that it returned, for the built-in methods
					if (how < 2 && int(2)) add(cls === 'date' ? native('date', 'getTime', i) : cls === 'url' ? native('url', 'href', i) : cls === 'params' ? native('params', 'toString', i) : native(cls, 'forEach', i));
					if (cls === 'set' && ['difference', 'intersection', 'symmetricDifference', 'union'].includes(m) && log[log.length - 1].val) add(native('set', 'forEach', objs.length - 1));
				}
			}
			const used = new Set(objs.map((o) => o.cls));
			const spec = variant === 'server' ? [LIB('variants.server-builtins')] : [LIB('builtins.subclass')];
			if (used.has('iter')) spec.push(LIB('builtins.iterators'));
			if (variant === 'client' && ops.some((o, j) => o.op === 'call' && o.side === 'svelte' && log[j].throws)) spec.push(LIB('builtins.brand'));
			cases.push({
				name: id,
				[variant]: ops,
				spec,
				description: `A random program over ${[...used].filter((c) => c !== 'iter').join(', ')} objects in the ${variant} variant`
			});
		}
}

// ---- the tests ----------------------------------------------------------------------------------

const HEAD = `// Generated by ${SCRIPT}. Do not edit: regenerate.`;

const MAIN = `${HEAD}
import * as reactivity from 'svelte/reactivity';
export { reactivity };
export { execute } from './execute.js';
`;
const MAIN_MODULES = `${HEAD}
import './media.js';
import * as reactivity from 'svelte/reactivity';
import * as window from 'svelte/reactivity/window';
import * as store from 'svelte/store';
export { reactivity, window, store };
export { execute } from './execute.js';
`;
const MEDIA = `${HEAD}
// jsdom does not implement window.matchMedia, which svelte/reactivity/window needs in a browser.
if (typeof window !== 'undefined' && typeof window.matchMedia !== 'function') {
	window.matchMedia = (media) => Object.assign(new window.EventTarget(), { media, matches: false });
}
`;
/** The interpreter of programs: the operations of the command \`reactive-objects\`, with its results. */
const EXECUTE = `${HEAD}
const BUILTIN = { map: Map, set: Set, date: Date, url: URL, params: URLSearchParams };
const EXPORT = { map: 'SvelteMap', set: 'SvelteSet', date: 'SvelteDate', url: 'SvelteURL', params: 'SvelteURLSearchParams' };
const SYMBOLS = { '@@iterator': Symbol.iterator, '@@toPrimitive': Symbol.toPrimitive, '@@toStringTag': Symbol.toStringTag };
const NAMES = { '[Symbol.toPrimitive]': '@@toPrimitive' };
const keyOf = (k) => (Object.hasOwn(SYMBOLS, k) ? SYMBOLS[k] : k);

/**
 * Runs a program over the exports of svelte/reactivity and returns the result of each operation.
 * \`ref: i\` is the object that the program obtained as number i.
 * @param {Record<string, any>} modules the namespaces of the modules
 * @param {any[]} program
 * @param {boolean} [server] whether the modules are those of the server variant, whose classes can be the
 *   built-in ones or subclasses that define nothing: the two are not distinguished
 */
export function execute(modules, program, server = false) {
	const m = modules.reactivity;
	const objs = [];
	const classOf = (side, cls) => (side === 'svelte' ? m[EXPORT[cls]] : BUILTIN[cls]);
	const decode = (v) =>
		v !== null && typeof v === 'object' ? ('ref' in v ? objs[v.ref] : v.undefined ? undefined : NaN) : v;

	/** The prototype object: ["builtin" | "svelte", class] or ["iterator", class]. */
	const describeProto = (p) => {
		for (const cls in BUILTIN) {
			if (p === BUILTIN[cls].prototype) return ['builtin', cls];
			if (p === m[EXPORT[cls]].prototype) return ['svelte', cls];
		}
		if (p === Object.getPrototypeOf(new Map().keys())) return ['iterator', 'map'];
		if (p === Object.getPrototypeOf(new Set().keys())) return ['iterator', 'set'];
		return 'unknown';
	};
	/** The function: a constructor, a method of a built-in prototype (by its name), or one of a class of the module. */
	const describeFunction = (f) => {
		for (const cls in BUILTIN) {
			if (f === BUILTIN[cls]) return ['ctor', cls, 'builtin'];
			if (f === m[EXPORT[cls]]) return ['ctor', cls, server ? 'builtin' : 'svelte'];
		}
		for (const cls in BUILTIN) {
			for (const [kind, p] of [['host', BUILTIN[cls].prototype], ['ovr', m[EXPORT[cls]].prototype]]) {
				for (const k of Reflect.ownKeys(p)) {
					if (Object.getOwnPropertyDescriptor(p, k).value !== f) continue;
					return [kind, cls, kind === 'host' ? (Object.hasOwn(NAMES, f.name) ? NAMES[f.name] : f.name) : (Object.keys(SYMBOLS).find((s) => SYMBOLS[s] === k) ?? k)];
				}
			}
		}
		return 'unknown';
	};
	const value = (v) => {
		if (v === undefined) return { undefined: true };
		if (typeof v === 'number' && Number.isNaN(v)) return { nan: true };
		if (v === null || typeof v !== 'object') return v;
		if (!objs.includes(v)) objs.push(v);
		return { ref: objs.indexOf(v) };
	};
	const result = (v) => (typeof v === 'function' ? { func: describeFunction(v) } : { val: value(v) });

	/** Calls a method with the arguments of the program; \`call\` receives the arguments of JavaScript. */
	const invoke = (o, k, args, call) => {
		if (k === 'forEach') {
			const seen = [];
			call((v, key) => seen.push([value(key), value(v)]));
			return { seen };
		}
		const values = args.map(decode);
		if (k === 'getOrInsertComputed' && values.length > 1) {
			const v = values[1];
			values[1] = () => v;
		}
		const r = call(...values);
		if (o instanceof URLSearchParams) {
			if (k === 'getAll') return { list: r };
			if (k === 'keys' || k === 'values') return { list: [...r] };
			if (k === 'entries' || k === '@@iterator') return { seen: [...r] };
		}
		return result(r);
	};
	const property = (o) => {
		const p = classOf(o.side, o.cls).prototype;
		const own = Object.getOwnPropertyDescriptor(p, keyOf(o.k));
		return own ?? (server ? Object.getOwnPropertyDescriptor(BUILTIN[o.cls].prototype, keyOf(o.k)) : undefined);
	};

	const step = (o) => {
		const it = objs[o.i];
		switch (o.op) {
			case 'new': {
				const init = o.cls === 'map' || o.cls === 'set' || o.cls === 'date' ? o.init.map((v) => (Array.isArray(v) ? v.map(decode) : decode(v))) : o.init;
				const C = classOf(o.side, o.cls);
				const made = o.cls === 'date' ? new C(...init) : new C(init);
				const n = objs.push(made) - 1;
				// a SvelteURL of the client variant creates its searchParams
				if (o.cls === 'url' && C !== URL && !server) objs.push(made.searchParams);
				return { val: { ref: n } };
			}
			case 'method':
				return invoke(it, o.k, o.args, (...args) => it[keyOf(o.k)](...args));
			case 'get':
				return result(it[keyOf(o.k)]);
			case 'set':
				it[keyOf(o.k)] = decode(o.v);
				return { val: { undefined: true } };
			case 'call': {
				const p = property(o);
				return invoke(it, o.k, o.args, (...args) => (p?.get ?? p?.value).call(it, ...args));
			}
			case 'callSet':
				property(o).set.call(it, decode(o.v));
				return { val: { undefined: true } };
			case 'query': {
				const q = Object.getOwnPropertyDescriptor(URL.prototype, 'searchParams').get.call(it);
				return invoke(q, o.k, o.args, (...args) => (o.k === 'size' ? q.size : q[keyOf(o.k)](...args)));
			}
			case 'next': {
				const r = it.next();
				return r.done ? 'done' : Array.isArray(r.value) ? { pair: r.value.map(value) } : { val: value(r.value) };
			}
			case 'instanceof':
				return { val: it instanceof classOf(o.side, o.cls) };
			case 'tag':
				return { val: Object.prototype.toString.call(it) };
			case 'protoOf':
				return { proto: describeProto(Object.getPrototypeOf(it)) };
			case 'own': {
				const a = Object.getOwnPropertyDescriptor(m[EXPORT[o.cls]].prototype, keyOf(o.k));
				const b = Object.getOwnPropertyDescriptor(BUILTIN[o.cls].prototype, keyOf(o.k));
				return { own: [a !== undefined, a?.value === b?.value && a?.get === b?.get && a?.set === b?.set] };
			}
			case 'names':
				return { names: Object.keys(modules[o.mod]).sort() };
			case 'typeof':
				return { val: typeof modules[o.mod][o.name] };
			case 'current': {
				const v = modules[o.mod][o.name];
				return { val: typeof v === 'object' && 'current' in v };
			}
		}
	};
	return program.map((o) => {
		try {
			return step(o);
		} catch (e) {
			return { throws: e.name };
		}
	});
}
`;

function testFile(/** @type {Case} */ c) {
	const parts = [];
	const uses = c.modules ? '{ reactivity: m.reactivity, window: m.window, store: m.store }' : '{ reactivity: m.reactivity }';
	const same = c.client && c.server && JSON.stringify(c.client) === JSON.stringify(c.server);
	for (const variant of /** @type {const} */ (['client', 'server'])) {
		const ops = c[variant];
		if (!ops) continue;
		const log = run(c.name, variant, ops, c.host).map((r) => (r.names ? { names: r.names.toSorted() } : r));
		const suffix = c.client && c.server ? `_${variant}` : '';
		parts.push(`/** The program${suffix && !same ? ` of the ${variant} variant` : ''} and, for each operation, the result that the model gives${suffix && ` in the ${variant} variant`}. */
const cases${suffix} = [
${ops.map((o, i) => `	[${JSON.stringify(o)}, ${JSON.stringify(log[i])}]`).join(',\n')}
];
`);
	}
	const body = (/** @type {string} */ suffix, server = false) => {
		const line = `assert.deepEqual(m.execute(${uses}, cases${suffix}.map((c) => c[0])${server ? ', true' : ''}), cases${suffix}.map((c) => c[1]));`;
		if (!c.host) return `		${line}`;
		return `		// the host, before the first construction
${(c.host.lacks ?? []).map((k) => `		const ${k} = Object.getOwnPropertyDescriptor(Set.prototype, '${k}');\n		delete Set.prototype.${k};\n`).join('')}${(c.host.extra ?? []).map((k) => `		Date.prototype.${k} = function ${k}() {\n			return '${k}';\n		};\n`).join('')}		try {
			${line}
		} finally {
${(c.host.lacks ?? []).map((k) => `			if (${k}) Object.defineProperty(Set.prototype, '${k}', ${k});\n`).join('')}${(c.host.extra ?? []).map((k) => `			delete Date.prototype.${k};\n`).join('')}		}`;
	};
	const both = c.client && c.server;
	const tests = [];
	if (c.client) tests.push(`	test({ module: m, assert }) {\n${body(both ? '_client' : '')}\n	}`);
	if (c.server) tests.push(`	testServer({ module: m, assert }) {\n${body(both ? '_server' : '', true)}\n	}`);
	return `// Generated by ${SCRIPT} from the Lean model of the objects of
// svelte/reactivity (formal/lean/SvelteStdlib/Pkg20StdlibReactivity01.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

${parts.join('\n')}
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
${both ? '' : `	modes: ['${c.client ? 'client' : 'server'}'],\n`}${c.host ? '	isolate: true,\n' : ''}
${tests.join(',\n\n')}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c));
	files.set(`${c.name}/main.svelte.js`, c.modules ? MAIN_MODULES : MAIN);
	files.set(`${c.name}/execute.js`, EXECUTE);
	if (c.modules) files.set(`${c.name}/media.js`, MEDIA);
}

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
	console.log(`${NAME}: ${cases.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${NAME}: ${cases.length} tests written`);
}
