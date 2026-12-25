#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-03) for the results of the
 * writing methods of SvelteMap and SvelteSet, getOrInsert, the set methods with an argument and the
 * values that a map or a set stores, from the Lean model of
 * SvelteStdlib/Pkg20StdlibReactivity03*.lean: the command `svelte-model reactive-collections`, which
 * runs `run`, the function that the theorems are about.
 *
 * Every test is a program over numbered objects (maps, sets, set-like objects, ordinary objects, $state
 * proxies) and reactions. After each statement the test compares the results of its calls, and the
 * reactions that ran again with their results.
 *
 * - map-*: set, delete, getOrInsert and getOrInsertComputed;
 * - set-*: add, delete and clear;
 * - algebra-*: the seven set methods, by the kind of the argument, and the sets that a reaction creates;
 * - shallow-*: ordinary objects as values, next to $state proxies;
 * - random-NN: random programs of all these operations.
 *
 * The script fails if a program depends on a choice that sec-sveltemap-set leaves to the
 * implementation, or if a statement leaves a reaction to run (the model runs each at most once).
 *
 *   node tools/lean-packages/20-stdlib-reactivity-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const NAME = '90-formal-pkg-20-stdlib-reactivity-03';
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const RANDOM = 12;

const REQ = (/** @type {string} */ s) => `lib.reactivity.${s}`;

/**
 * A call is [target, method, ...args]; a target is the number of an object, or `res(n)` for the result of
 * the call n of the same list.
 * @typedef {any[]} Call
 * @typedef {{ new: any } | { react: Call[], kind: 'eff' | 'der' } | { act: Call[] }} Stmt
 * @typedef {{ name: string, spec: string[], description: string, program: Stmt[] }} Case
 */
/** @type {Case[]} */
const cases = [];

const ref = (/** @type {number} */ n) => ({ ref: n });
const res = (/** @type {number} */ n) => ({ res: n });
const undef = { undef: true };
const nan = { nan: true };
const make = (/** @type {any} */ init) => /** @type {Stmt} */ ({ new: init });
const eff = (/** @type {Call[]} */ ...react) => /** @type {Stmt} */ ({ react, kind: 'eff' });
const der = (/** @type {Call[]} */ ...react) => /** @type {Stmt} */ ({ react, kind: 'der' });
const act = (/** @type {Call[]} */ ...calls) => /** @type {Stmt} */ ({ act: calls });

// ---- maps ---------------------------------------------------------------------------------------
const map = make({ map: [['a', 1], ['b', nan]] });
const mapReaders = [eff([0, 'get', 'a']), eff([0, 'get', 'x']), eff([0, 'keys']), eff([0, 'values']), eff([0, 'size'])];

cases.push(
	{
		name: 'map-set-returns',
		spec: [REQ('map.set-returns')],
		description: 'set returns the map for a new key, a changed value and an equal value, so that calls can be chained',
		program: [
			map,
			eff([0, 'values']),
			act([0, 'set', 'c', 3]),
			act([0, 'set', 'a', 1]),
			act([0, 'set', 'a', 2]),
			act([0, 'set', 'd', undef], [res(0), 'set', 'a', 5], [res(1), 'set', 'a', 5], [res(2), 'set', nan, 0], [res(3), 'size']),
			act([0, 'values'])
		]
	},
	{
		name: 'map-delete-absent',
		spec: [REQ('map.delete-absent')],
		description: 'delete of a key that is not there returns false and runs no reaction; delete of a key returns true',
		program: [map, ...mapReaders, act([0, 'delete', 'x']), act([0, 'delete', 'b'], [0, 'delete', 'x']), act([0, 'delete', 'b']), act([0, 'set', 'x', 1]), act([0, 'delete', 'x'], [0, 'delete', 'x'])]
	},
	{
		name: 'map-delete-absent-in-effect',
		spec: [REQ('map.delete-absent')],
		description: 'delete of a key that is not there, called by an effect or on the result of set, returns false and adds no dependency to the effect',
		program: [
			map,
			eff([0, 'values']),
			eff([0, 'size']),
			eff([0, 'delete', 'x']),
			eff([0, 'delete', 'x'], [0, 'get', 'a'], [0, 'delete', 'y']),
			act([0, 'set', 'b', 1]),
			act([0, 'set', 'a', 2]),
			act([0, 'set', 'c', 1], [res(0), 'delete', 'x']),
			act([0, 'delete', 'x'], [0, 'get', 'a'], [0, 'delete', 'x'])
		]
	},
	{
		name: 'map-getorinsert',
		spec: [REQ('map.getorinsert')],
		description: 'getOrInsert of a new key runs the reactions that set runs and returns the value; of a key that is there, also with the value undefined, it returns the old value and runs none',
		program: [
			map,
			...mapReaders,
			act([0, 'getOrInsert', 'a', 9]),
			act([0, 'getOrInsert', 'b', 9]),
			act([0, 'getOrInsert', 'x', undef]),
			act([0, 'getOrInsert', 'x', 9]),
			act([0, 'getOrInsert', nan, 7], [0, 'getOrInsert', nan, 8]),
			act([0, 'values'])
		]
	},
	{
		name: 'map-getorinsert-like-set',
		spec: [REQ('map.getorinsert')],
		description: 'The insertions of map-getorinsert, made with set: the same reactions run',
		program: [map, ...mapReaders, act([0, 'set', 'x', undef]), act([0, 'set', nan, 7]), act([0, 'values'])]
	},
	{
		name: 'map-getorinsert-tracks',
		spec: [REQ('map.getorinsert-tracks')],
		description: 'Effects that called getOrInsert or getOrInsertComputed run again when the value of the key changes, is deleted or cleared, and not for another key',
		program: [
			map,
			eff([0, 'getOrInsert', 'a', 7]),
			eff([0, 'getOrInsert', 'x', 7]),
			eff([0, 'getOrInsertComputed', 'a', 8]),
			eff([0, 'getOrInsertComputed', 'y', 8]),
			act([0, 'set', 'a', 1]),
			act([0, 'set', 'a', 2]),
			act([0, 'set', 'x', 3]),
			act([0, 'set', 'y', 4]),
			act([0, 'set', 'b', 4], [0, 'delete', 'b']),
			act([0, 'delete', 'x']),
			act([0, 'delete', 'y']),
			act([0, 'clear'])
		]
	},
	{
		name: 'map-getorinsert-tracks-derived',
		spec: [REQ('map.getorinsert-tracks'), REQ('map.getorinsert')],
		description: 'Deriveds that called getOrInsert or getOrInsertComputed with a key that is there are evaluated again when its value changes',
		program: [
			map,
			der([0, 'getOrInsert', 'a', 7]),
			der([0, 'getOrInsertComputed', 'b', 8]),
			act([0, 'set', 'a', 2]),
			act([0, 'set', 'b', 2]),
			act([0, 'set', 'b', 2]),
			act([0, 'set', 'c', 2])
		]
	}
);

// ---- sets ---------------------------------------------------------------------------------------
const set = make({ set: [1, 2, nan] });
const setReaders = [eff([0, 'has', 1]), eff([0, 'has', 5]), eff([0, 'values']), eff([0, 'size'])];

cases.push(
	{
		name: 'set-add-present',
		spec: [REQ('set.add-present')],
		description: 'add of an element, NaN included, returns the set and runs no reaction; add of a new element returns the set too, so that calls can be chained',
		program: [set, ...setReaders, act([0, 'add', 1]), act([0, 'add', nan]), act([0, 'add', 2], [res(0), 'add', 7], [res(1), 'add', 1], [res(2), 'size']), act([0, 'add', 7]), act([0, 'values'])]
	},
	{
		name: 'set-no-change-in-effect',
		spec: [REQ('set.add-present'), REQ('set.delete-absent')],
		description: 'add of an element, delete of a value that is not one and clear() of an empty set, called by effects, run no reaction and add no dependency to the effects',
		program: [
			set,
			make({ set: [] }),
			...setReaders,
			eff([1, 'has', 1]),
			eff([1, 'size']),
			eff([0, 'add', 1], [0, 'delete', 5], [1, 'clear']),
			eff([0, 'add', nan], [res(0), 'delete', 5], [0, 'has', 2], [0, 'add', 2]),
			act([0, 'add', 7], [res(0), 'add', 1], [res(1), 'delete', 5]),
			act([0, 'delete', 7]),
			act([1, 'add', 3]),
			act([0, 'add', 1], [1, 'has', 3], [0, 'delete', 5])
		]
	},
	{
		name: 'set-delete-absent',
		spec: [REQ('set.delete-absent')],
		description: 'delete of a value that is not an element returns false and runs no reaction, as clear() of an empty set; delete of an element returns true',
		program: [set, ...setReaders, act([0, 'delete', 5]), act([0, 'delete', 1], [0, 'delete', 5]), act([0, 'delete', 1]), act([0, 'clear']), act([0, 'clear']), act([0, 'delete', 2])]
	}
);

// ---- set methods --------------------------------------------------------------------------------
const PREDICATES = ['isDisjointFrom', 'isSubsetOf', 'isSupersetOf'];
const SET_LIKE = ['difference', 'intersection', 'symmetricDifference', 'union'];
const OPS = [...PREDICATES, ...SET_LIKE];
const algebra = [REQ('set.set-methods'), REQ('set.set-like-result')];

/** One reaction for each method on the object 0 with the argument `a`; it iterates a set that it gets. */
const readers = (/** @type {any} */ a, /** @type {typeof eff} */ kind = eff) =>
	OPS.map((m) => (PREDICATES.includes(m) ? kind([0, m, a]) : kind([0, m, a], [res(0), 'values'])));
/** Writes to the receiver that make it larger than the argument, then smaller. */
const writes = [act([0, 'add', 3]), act([0, 'add', 4]), act([0, 'add', 5]), act([0, 'delete', 2]), act([0, 'delete', 4], [0, 'delete', 5]), act([0, 'clear'])];
const setLike = (/** @type {any} */ size, /** @type {any[]} */ has, /** @type {any[]} */ keys = has) => make({ alike: { size, has, keys } });

/** @type {Array<[string, string, Stmt, Stmt[]]>} */
const args = [
	['svelte-set', 'a SvelteSet, whose own changes also run them', make({ set: [2, 3, 4] }), [act([1, 'delete', 3]), act([1, 'add', 9]), act([1, 'delete', 9], [1, 'delete', 2])]],
	['svelte-map', 'a SvelteMap, whose keys are the elements', make({ map: [[2, 0], [3, 0], [4, 0]] }), [act([1, 'set', 9, 1]), act([1, 'delete', 3])]],
	['built-in', 'a built-in Set', make({ alike: { size: 3, has: [2, 3, 4], keys: [2, 3, 4], set: true } }), []],
	['set-like', 'an object with has and keys that repeat and contradict each other', setLike(3, [2, 3, 7], [4, 2, 4, 9, 9]), []],
	['infinite', 'an object of size Infinity', setLike('inf', [2, 3], [8, 2, 8]), []]
];
for (const [key, what, arg, more] of args)
	cases.push({
		name: `algebra-${key}`,
		spec: algebra,
		description: `Effects that called a set method run again when an element of the receiver is added or deleted, and get the built-in result, as a new SvelteSet for the last four; the argument is ${what}`,
		program: [make({ set: [1, 2] }), arg, ...readers(ref(1)), ...more, ...writes]
	});
cases.push(
	{
		name: 'algebra-derived',
		spec: algebra,
		description: 'Deriveds that called a set method are evaluated again when an element of the receiver is added or deleted',
		program: [make({ set: [1, 2] }), make({ set: [2, 3, 4] }), ...readers(ref(1), der), act([0, 'add', 3]), act([0, 'add', 3]), act([0, 'delete', 2]), act([1, 'clear'])]
	},
	{
		name: 'algebra-self',
		spec: algebra,
		description: 'A set as the argument of its own methods',
		program: [make({ set: [1, 2] }), ...readers(ref(0)), act([0, 'add', 3]), act([0, 'clear'])]
	},
	{
		name: 'algebra-new-set',
		spec: [REQ('set.set-like-result')],
		description: 'Each call returns another SvelteSet, which is reactive and shares nothing with the receiver and the argument',
		program: [
			make({ set: [1, 2] }),
			make({ set: [2, 3] }),
			act(...SET_LIKE.map((m) => [0, m, ref(1)]), [0, 'union', ref(1)]), // the objects 2 to 6
			eff([0, 'values']),
			eff([5, 'values']),
			eff([6, 'has', 1]),
			act([5, 'add', 8], [res(0), 'add', 9]),
			act([0, 'add', 7]),
			act([6, 'delete', 1]),
			act([2, 'values'], [3, 'values'], [4, 'values'], [5, 'values'], [6, 'values'])
		]
	},
	{
		name: 'algebra-throws',
		spec: algebra,
		description: 'The exceptions of the built-in methods for an argument that is not set-like; an effect that caught one runs again all the same',
		program: [
			make({ set: [1, 2] }),
			make({ plain: [] }),
			setLike('nan', []),
			setLike(-1, []),
			...[ref(1), ref(2), ref(3), 5].map((a) => eff([0, 'isSubsetOf', a], [0, 'union', a])),
			act(...OPS.map((m) => [0, m, ref(3)]), ...OPS.map((m) => [0, m, undef])),
			act([0, 'add', 1]),
			act([0, 'add', 3])
		]
	}
);

for (const [key, kind, what] of /** @type {Array<[string, typeof eff, string]>} */ ([['effect', eff, 'An effect'], ['derived', der, 'A derived']]))
	cases.push({
		name: `algebra-own-result-${key}`,
		spec: algebra,
		description: `${what} that reads, tests, combines or changes the SvelteSet that its own call returned does not depend on that set (it owns its sources), but on the receiver; an effect that reads that set from outside depends on it`,
		program: [
			make({ set: [1, 2] }),
			make({ set: [2, 3] }),
			kind([0, 'union', ref(1)], [res(0), 'values'], [res(0), 'isSupersetOf', ref(1)]), // the object 2
			kind([0, 'intersection', ref(1)], [res(0), 'symmetricDifference', ref(1)], [res(0), 'add', 6], [res(0), 'size']), // 3 and 4
			eff([2, 'values']),
			eff([3, 'isDisjointFrom', ref(4)]),
			act([2, 'add', 9]),
			act([3, 'delete', 6]),
			act([4, 'clear']),
			act([0, 'add', 7]), // the reactions make the objects 5 to 7
			act([2, 'delete', 9], [5, 'add', 9], [6, 'add', 9]),
			act([0, 'delete', 1])
		]
	});

// ---- stored values ------------------------------------------------------------------------------
for (const [key, kind, what] of /** @type {Array<[string, typeof eff, string]>} */ ([['effect', eff, 'effects'], ['derived', der, 'deriveds']]))
	cases.push(
		{
			name: `shallow-map-${key}`,
			spec: [REQ('builtins.shallow')],
			description: `Objects stored in a SvelteMap by the constructor, set, getOrInsert and getOrInsertComputed are returned as they are and not made reactive; a $state proxy stays one (read by ${what})`,
			program: [
				make({ plain: [['n', 0]] }),
				make({ plain: [['n', 0]] }),
				make({ plain: [['n', 0]] }),
				make({ state: [['n', 0]] }),
				make({ map: [['a', ref(0)], ['p', ref(3)]] }),
				act([4, 'set', 'b', ref(1)], [4, 'getOrInsert', 'c', ref(2)]),
				act([4, 'getOrInsertComputed', 'd', ref(2)]),
				...['a', 'b', 'c', 'd', 'p'].map((k) => kind([4, 'get', k], [res(0), 'prop', 'n'])),
				kind([4, 'values'], [0, 'prop', 'n'], [2, 'prop', 'm']),
				act([4, 'get', 'a'], [res(0), 'setProp', 'n', 1]),
				act([1, 'setProp', 'n', 1]),
				act([2, 'setProp', 'm', 1]),
				act([4, 'get', 'p'], [res(0), 'setProp', 'n', 1]),
				act([4, 'set', 'a', ref(0)]),
				act([4, 'set', 'a', ref(1)])
			]
		},
		{
			name: `shallow-set-${key}`,
			spec: [REQ('builtins.shallow')],
			description: `Objects stored in a SvelteSet by the constructor and add are given back as they are and not made reactive; a $state proxy stays one (read by ${what})`,
			program: [
				make({ plain: [['n', 0]] }),
				make({ plain: [] }),
				make({ state: [['n', 0]] }),
				make({ set: [ref(0), ref(2)] }),
				act([3, 'add', ref(1)]),
				kind([3, 'values'], [0, 'prop', 'n'], [1, 'prop', 'n']),
				kind([3, 'has', ref(0)], [0, 'prop', 'n']),
				kind([3, 'has', ref(2)], [2, 'prop', 'n']),
				act([0, 'setProp', 'n', 1]),
				act([1, 'setProp', 'n', 1]),
				act([2, 'setProp', 'n', 1]),
				act([3, 'delete', ref(0)])
			]
		}
	);

// ---- the model ----------------------------------------------------------------------------------

const encodeCall = (/** @type {Call} */ [on, m, ...a]) => ({ on, m, args: a });
const encodeStmt = (/** @type {any} */ s) => ('new' in s ? s : 'react' in s ? { react: s.react.map(encodeCall) } : { act: s.act.map(encodeCall) });

/** What the model gives, or null if the program depends on `bump` or is not stable. */
function observe(/** @type {Stmt[]} */ program) {
	const [a, b] = [false, true].map((bump) => {
		const input = JSON.stringify({ bump, program: program.map(encodeStmt) });
		return JSON.parse(execFileSync(BIN, ['reactive-collections'], { input, encoding: 'utf8', maxBuffer: 1 << 26 }));
	});
	if (a.error) throw new Error(a.error);
	return a.stable && b.stable && JSON.stringify(a) === JSON.stringify(b) ? a.logs : null;
}

// ---- random programs ----------------------------------------------------------------------------
{
	let a = 0x20030;
	const next = () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
	const int = (/** @type {number} */ n) => Math.floor(next() * n);
	const pick = (/** @type {any[]} */ xs) => xs[int(xs.length)];
	const key = () => pick([0, 1, 2, 3, 4, nan]);
	const value = () => pick([0, 1, nan, ref(4)]);
	const some = (/** @type {number} */ n) => Array.from({ length: int(n) }, key);
	const read = () => {
		const i = pick([0, 1, 1, 2]);
		const reads = i === 0 ? [[i, 'get', key()], [i, 'has', key()], [i, 'keys'], [i, 'values'], [i, 'size'], [i, 'getOrInsert', key(), value()]] : [[i, 'has', key()], [i, 'values'], [i, 'size'], [i, pick(OPS), ref(pick([0, 1, 2, 3]))], [i, pick(OPS), ref(pick([0, 1, 2, 3]))], [i, pick(OPS), ref(pick([0, 1, 2, 3]))]];
		return pick(reads);
	};
	const write = () => {
		const i = pick([0, 1, 1, 2]);
		return i === 0
			? pick([[0, 'set', key(), value()], [0, 'set', key(), value()], [0, 'delete', key()], [0, 'getOrInsert', key(), value()], [0, 'getOrInsertComputed', key(), value()], [4, 'setProp', 'n', int(3)]])
			: pick([[i, 'add', key()], [i, 'add', key()], [i, 'delete', key()], [i, 'delete', key()], [i, 'delete', key()], [i, 'clear']]);
	};
	for (let n = 0; n < RANDOM; ) {
		const keys = some(5);
		const program = [
			make({ map: some(4).map((k) => [k, pick([0, 1, nan])]) }), // the object 4 does not exist yet
			make({ set: some(5) }),
			make({ set: some(5) }),
			setLike(int(5), some(5), keys),
			make({ plain: [['n', 0]] }),
			...Array.from({ length: 5 }, () => eff(...Array.from({ length: 1 + int(2) }, read))),
			...Array.from({ length: 14 }, () => act(...Array.from({ length: 1 + int(2) }, () => (int(5) ? write() : read()))))
		];
		const logs = observe(program);
		if (!logs || logs.filter((/** @type {any} */ l) => l.runs.length).length < 8) continue;
		const calls = program.flatMap((/** @type {any} */ s) => s.react ?? s.act ?? []);
		const has = (/** @type {string[]} */ ...ms) => calls.some((c) => ms.includes(c[1]));
		cases.push({
			name: `random-${String(n++).padStart(2, '0')}`,
			spec: [
				...(has('set') ? [REQ('map.set-returns')] : []),
				...(has('add') ? [REQ('set.add-present')] : []),
				...(has('getOrInsert') ? [REQ('map.getorinsert')] : []),
				...(has(...PREDICATES) ? [REQ('set.set-methods')] : []),
				...(has(...SET_LIKE) ? [REQ('set.set-like-result')] : []),
				...(has('setProp') ? [REQ('builtins.shallow')] : [])
			],
			description: 'A random program over a SvelteMap, two SvelteSets and a set-like object with five effects',
			program
		});
	}
}

// ---- the tests ----------------------------------------------------------------------------------

const MODULE = `// Generated by tools/lean-packages/20-stdlib-reactivity-03.js. Do not edit: regenerate.
import { SvelteMap, SvelteSet } from 'svelte/reactivity';

function state(props) {
	const s = $state(Object.fromEntries(props));
	return s;
}

/** Starts an effect, or a derived that an effect reads. */
function start(kind, run) {
	return $effect.root(() => {
		if (kind === 'eff') {
			$effect(() => {
				run();
			});
		} else {
			const d = $derived.by(() => {
				run();
				return {};
			});
			$effect(() => {
				d;
			});
		}
	});
}

/**
 * Runs a program. A call is [target, method, ...args]: the target is the number of an object, or
 * { res: n } for the result of the call n of the same list. A new SvelteSet that a call returns gets the
 * next number. Gives, for each statement, the results of its calls (for a new reaction, of its first
 * run) and the reactions that ran after it, by number: [number, results].
 */
export function execute(program, flushSync) {
	const objects = [];
	const stops = [];
	const log = [];
	let runs = [];

	const decode = (v) => {
		if (typeof v !== 'object' || v === null) return v;
		return 'ref' in v ? objects[v.ref] : 'nan' in v ? NaN : undefined;
	};
	const encode = (v) => {
		if (v === undefined) return { undef: true };
		if (Number.isNaN(v)) return { nan: true };
		if (typeof v !== 'object' || v === null) return v;
		if (!objects.includes(v)) {
			if (!(v instanceof SvelteSet)) return { unknown: String(v) };
			objects.push(v);
		}
		return { ref: objects.indexOf(v) };
	};
	const create = (init) => {
		if (init.map) return new SvelteMap(init.map.map((entry) => entry.map(decode)));
		if (init.set) return new SvelteSet(init.set.map(decode));
		if (init.plain) return Object.fromEntries(init.plain);
		if (init.state) return state(init.state);
		const { size, has, keys, set } = init.alike;
		if (set) return new Set(keys.map(decode));
		const elements = new Set(has.map(decode));
		return {
			size: size === 'nan' ? NaN : size === 'inf' ? Infinity : size,
			has: (v) => elements.has(v),
			keys: () => keys.map(decode)[Symbol.iterator]()
		};
	};
	const encodeAll = (results) =>
		results.map((r) =>
			'val' in r
				? { val: encode(r.val) }
				: r.keys
					? { keys: r.keys.map(encode) }
					: r.entries
						? { entries: r.entries.map((entry) => entry.map(encode)) }
						: r
		);
	const perform = (calls) => {
		const results = [];
		return calls.map(([target, method, ...args]) => {
			try {
				const o = typeof target === 'number' ? objects[target] : results[target.res];
				const n = results.push(undefined) - 1;
				args = args.map(decode);
				if (method === 'keys') return { keys: [...o.keys()] };
				if (method === 'values') {
					return o instanceof Map
						? { entries: [...o.entries()] }
						: { keys: [...o.values()] };
				}
				if (method === 'size') results[n] = o.size;
				else if (method === 'prop') results[n] = o[args[0]];
				else if (method === 'setProp') results[n] = o[args[0]] = args[1];
				else if (method === 'getOrInsertComputed') results[n] = o.getOrInsertComputed(args[0], () => args[1]);
				else results[n] = o[method](...args);
				return { val: results[n] };
			} catch (e) {
				return { throws: e.name };
			}
		});
	};

	for (const s of program) {
		let outs = [];
		runs = [];
		if (s.new) {
			objects.push(create(s.new));
			flushSync();
		} else if (s.react) {
			const i = stops.length;
			stops.push(start(s.kind, () => runs.push([i, perform(s.react)])));
			flushSync();
			outs = runs.shift()[1];
		} else {
			outs = perform(s.act);
			flushSync();
		}
		// the order in which the effects of different roots run is not observed here
		runs.sort(([i], [j]) => i - j);
		log.push({ outs: encodeAll(outs), runs: runs.map(([i, results]) => [i, encodeAll(results)]) });
	}
	stops.forEach((stop) => stop());
	return log;
}
`;

function testFile(/** @type {Case} */ c, /** @type {any[]} */ logs) {
	const lines = (/** @type {any[]} */ xs) => xs.map((x) => `	${JSON.stringify(x)}`).join(',\n');
	return `// Generated by tools/lean-packages/20-stdlib-reactivity-03.js from the Lean model of SvelteMap and SvelteSet
// (formal/lean/SvelteStdlib/Pkg20StdlibReactivity03.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

/** The statements, one a line; see execute in main.svelte.js. */
const program = [
${lines(c.program)}
];

/** For each statement, the results of its calls and the reactions that run after it. */
const expected = [
${lines(logs.map((l) => ({ outs: l.outs, runs: l.runs })))}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client only, since no reaction runs on the server)`)},
	kind: 'runtime',
	modes: ['client'],

	test({ module: m, assert, flushSync }) {
		const log = m.execute(program, flushSync);
		program.forEach((s, i) => assert.deepEqual(log[i], expected[i], \`statement \${i}: \${JSON.stringify(s)}\`));
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const logs = observe(c.program);
	if (!logs) throw new Error(`${c.name}: depends on the implementation, or is not stable`);
	if (files.has(`${c.name}/test.js`)) throw new Error(`duplicate name ${c.name}`);
	files.set(`${c.name}/test.js`, testFile(c, logs));
	files.set(`${c.name}/main.svelte.js`, MODULE);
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
