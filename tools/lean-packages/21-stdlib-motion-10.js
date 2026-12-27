#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-10) for GetInterpolator (sec-getinterpolator) from the Lean model
 * of SvelteStdlib/Pkg21StdlibMotion10*.lean: the command `svelte-model tween-interpolate`, which runs `getInterpolator` and `call`, the
 * functions that the theorems are about, inside the movement of a `Tween`.
 *
 * GetInterpolator is not exported, so each test has programs over one Tween: calls of `set` and animation frames. After every operation the
 * test compares `current` and `target` with the model: an object of the program has to be that same object, and one that an
 * interpolator made has to be a new one, different from those of all earlier frames. A frame in which GetInterpolator throws ends its
 * program. Numbers may differ by the tolerance of sec-stdlib-motion-conventions.
 *
 * The values are written here as source text (`setup`), which the generator evaluates to give them to the model: what `Object.keys` lists
 * are the own properties, and what else Get finds for a key of the test, such as an inherited property, is in "rest".
 *
 * Left out, because svelte 5.59.2 differs from the specification there: positions at which the first value is `undefined` or `null` and the
 * second is not the same (sec-annex-f-tween-new-entries, sec-annex-f-tween-nullish). The generator fails if a program has one.
 *
 *   node tools/lean-packages/21-stdlib-motion-10.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import vm from 'node:vm';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-21-stdlib-motion-10';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-10.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/**
 * @typedef {['set', string, { duration?: number, delay?: number, easing?: string }?] | ['frame', number]} Op `set` has the source text of the value
 * @typedef {{ value: string, ops: Op[] }} Program
 * @typedef {{ name: string, spec: string[], description: string, setup?: string, programs: Program[] }} Case
 */

// ---- cases ----------------------------------------------------------------------------------------

const REQ = (/** @type {string[]} */ ...names) => names.map((s) => `lib.motion.interpolate.${s}`);
/** Frames at the given times. */
const frames = (/** @type {number[]} */ ...ts) => ts.map((t) => /** @type {Op} */ (['frame', t]));
/** One movement of 100 ms from a value to another. @returns {Program} */
const move = (/** @type {string} */ from, /** @type {string} */ to, /** @type {number[]} */ times = [0, 25, 101], options = {}) => ({
	value: from,
	ops: [['set', to, { duration: 100, ...options }], ...frames(...times)]
});
/** A movement with a delay that throws in the frame at its start time, and not before. */
const refused = (/** @type {string} */ from, /** @type {string} */ to) => move(from, to, [10, 20], { delay: 20 });

/** @type {Case[]} */
const cases = [
	{
		name: 'number',
		spec: REQ('number'),
		description: 'Two Numbers are interpolated linearly, also outside of the range of the fraction, and with infinities and NaN as the arithmetic gives them',
		programs: [
			move('10', '-20', [0, 25, 50, 99.5, 100, 101]),
			move('0', '10', [0, 25, 75, 100], { easing: 'twice' }),
			move('0.1', '0.7', [0, 30, 100, 100], { easing: 'invert' }),
			move('1e308', '-1e308', [10, 101]),
			move('5', 'Infinity'),
			move('-Infinity', '5'),
			move('-Infinity', 'Infinity'),
			move('5', 'NaN')
		]
	},
	{
		name: 'same',
		spec: REQ('same'),
		description: 'The same value on both sides, or NaN first, stays the first value for every t: no error for different types, no NaN for equal infinities, and no copy of an object',
		setup: `const list = [1, 2];
const date = new Date(5);
const s = Symbol('s');
const from = { n: 0, list, date, s, f: NaN, g: NaN, i: Infinity, z: null, u: undefined };
const to = { n: 10, list, date, s, f: 'text', g: null, i: Infinity, z: null, u: undefined };
const other = { a: 1 };`,
		programs: [
			move('from', 'to', [0, 25, 100, 101]),
			move('list', 'list', [0, 50, 101]),
			move('NaN', 'other'),
			move('NaN', '7'),
			move('NaN', 'null'),
			move('NaN', '"text"'),
			move('Infinity', 'Infinity'),
			move('-Infinity', '-Infinity'),
			move('[NaN, Infinity]', '[[1], Infinity]')
		]
	},
	{
		name: 'date',
		spec: REQ('date'),
		description: 'Two Date objects are interpolated by time value, with a new Date object in every frame, also in a second frame at the same time',
		programs: [
			move('new Date(1000)', 'new Date(3000)', [0, 25, 25, 60, 100, 101]),
			move('new Date(0)', 'new Date(-1001)', [50, 51]),
			move('new Date(7)', 'new Date(7)', [50, 50]),
			move('new Date(NaN)', 'new Date(5)', [50, 101]),
			move('[new Date(0), { d: new Date(100) }]', '[new Date(1e12), { d: new Date(200) }]', [30, 30])
		]
	},
	{
		name: 'array',
		spec: REQ('array', 'number'),
		description: 'Arrays are interpolated over the indices of the second one, with a new Array in every frame',
		setup: `const named = Object.assign([4, 6], { extra: 1 });`,
		programs: [
			move('[0, 10, "a"]', '[100, 20, "b"]', [0, 25, 25, 100, 101]),
			// the second is shorter, empty, or has a hole
			move('[0, 1, 2]', '[10]'),
			move('[0, 1]', '[]'),
			move('[1, 2, 3]', '[3, , 5]'),
			// an array in an array, and a property that is not an element
			move('[[1, 2], [3, 4]]', '[[5, 6], [7]]'),
			move('[0, 0]', 'named', [50])
		]
	},
	{
		name: 'object',
		spec: REQ('object', 'number', 'array'),
		description: 'Objects are interpolated over the own enumerable String keys of the second one, in their order, with a new ordinary object in every frame',
		setup: `class Point {
	x = 1;
	get y() {
		return 10;
	}
}
const point = new Point();
const plain = { y: 20, x: 3 };
const hidden = Object.defineProperty(Object.assign(Object.create({ inherited: 1 }), { a: 5, [Symbol('k')]: 6 }), 'secret', { value: 2 });`,
		programs: [
			// keys of the first only, and another order
			move('({ a: 0, b: 1, gone: 2 })', '({ b: 3, a: 10 })', [0, 25, 25, 100, 101]),
			move('({ a: { b: { c: 0 } }, l: [{ d: 0 }] })', '({ a: { b: { c: 100 } }, l: [{ d: 8 }] })'),
			move('({ 2: 0, 1: 0, k: 0 })', '({ k: 1, 2: 2, 1: 3 })'),
			// Get finds an inherited property of the first
			move('point', 'plain'),
			move('plain', 'point'),
			// inherited, not enumerable and Symbol keys of the second are left out
			move('({ a: 0, secret: 0, inherited: 0 })', 'hidden'),
			// a Date object and another object
			move('new Date(5)', '({})'),
			move('({ a: 1 })', 'new Date(5)'),
			move('({ a: 1 })', '({})')
		]
	},
	{
		name: 'snap',
		spec: REQ('snap'),
		description: 'Two different values of another type are not interpolated: current is unchanged during the delay and the target from the first frame of the movement on, whatever the eased fraction is',
		setup: `const [s, t] = [Symbol('s'), Symbol('s')];
const f = () => 1;
const g = () => 1;`,
		programs: [
			move('"a"', '"b"', [0, 19, 20, 50, 121], { delay: 20 }),
			move('"1"', '"2"', [0, 60], { easing: 'invert' }),
			move('true', 'false', [0, 101]),
			move('10n', '20n', [0, 50, 101]),
			move('s', 't', [0, 101]),
			move('f', 'g', [0, 101]),
			move('({ s: "a", b: false, l: [1n, s, f], n: 0 })', '({ s: "b", b: true, l: [2n, t, g], n: 10 })', [10, 20, 30, 121], { delay: 20 })
		]
	},
	{
		name: 'type-mismatch',
		spec: REQ('type-mismatch'),
		description: 'Values of different types, at any depth, throw an Error in the first frame at the start time, and neither in set nor in the frames before',
		setup: `const f = () => 1;
const s = Symbol('s');`,
		programs: [
			refused('0', '"1"'),
			refused('"1"', '0'),
			refused('true', '1'),
			refused('1n', '1'),
			refused('s', '"s"'),
			refused('f', '({})'),
			refused('({})', 'f'),
			refused('0', '[0]'),
			refused('0', 'null'),
			refused('0', 'undefined'),
			refused('({})', 'undefined'),
			// only one is an Array
			refused('[1]', '({ 0: 1 })'),
			refused('({ 0: 1 })', '[1]'),
			refused('[1]', 'new Date(1)'),
			// inside
			refused('({ a: 0, b: { c: [1, 2] } })', '({ a: 1, b: { c: [3, "4"] } })'),
			refused('[[0], [1]]', '[[1], 1]'),
			// an inherited property is a function
			refused('({})', '({ toString: 1 })'),
			// a value that the walk does not reach is not refused
			move('({ a: "x", b: 0 })', '({ b: 10 })')
		]
	},
	{
		name: 'null',
		spec: REQ('null'),
		description: 'An object and null, at any depth, throw an Error in the first frame at the start time',
		programs: [
			refused('({ x: 1 })', 'null'),
			refused('new Date(1)', 'null'),
			refused('[1]', 'null'),
			refused('({ a: { b: 1 } })', '({ a: null })'),
			refused('[0, [new Date(1)]]', '[1, [null]]')
		]
	},
	{
		name: 'movements',
		spec: REQ('number', 'object', 'array', 'date', 'snap', 'type-mismatch'),
		description: 'A movement starts from the object that the interpolator of the one before it made, and a value of another type is refused in the movement that has it',
		programs: [
			{
				value: '({ x: 0, l: [new Date(0), "a"] })',
				ops: [
					['set', '({ x: 100, l: [new Date(1000), "b"] })', { duration: 100 }],
					...frames(30, 60),
					['set', '({ x: 0, l: [new Date(0), "b"] })', { duration: 40, easing: 'twice' }],
					...frames(60, 70, 100, 101),
					['set', '({ x: 5 })', { duration: 10 }],
					...frames(106)
				]
			},
			// what snaps does so when its movement starts, and not while the one before it still runs
			{
				value: '({ s: "a", n: 0 })',
				ops: [
					['set', '({ s: "b", n: 100 })', { duration: 100 }],
					...frames(30),
					['set', '({ s: "c", n: 0 })', { duration: 100, delay: 20 }],
					...frames(40, 49, 50, 60, 151)
				]
			},
			// the first movement has ended, so that no task is left behind: what follows an error is implementation-defined
			{ value: '0', ops: [['set', '10', { duration: 100 }], ...frames(50, 101), ['set', '"text"', { duration: 100 }], ...frames(110)] },
			// the first movement runs during the delay of the second, and ends in the frame that throws, so that no task is left behind either
			{ value: '0', ops: [['set', '10', { duration: 60 }], ...frames(50), ['set', '"text"', { duration: 100, delay: 20 }], ...frames(60, 70)] }
		]
	}
];

// ---- random programs ------------------------------------------------------------------------------

/** A deterministic generator (mulberry32). */
function rng(/** @type {number} */ seed) {
	return () => {
		seed = (seed + 0x6d2b79f5) | 0;
		let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** Two nested values, of the same shape except for some entries that the second does not have, and rarely one of another type. */
function pair(/** @type {() => number} */ r, depth = 0) {
	const pick = (/** @type {any[]} */ xs) => xs[Math.floor(r() * xs.length)];
	const n = () => Math.round((r() * 200 - 100) * 100) / 100;
	const leaf = [
		() => String(n()),
		() => `new Date(${Math.round(n() * 1000)})`,
		() => pick(['"x"', '"y"', '"z"']),
		() => pick(['true', 'false']),
		() => `${Math.round(n())}n`,
		() => pick(['Infinity', '-Infinity', '1'])
	];
	const x = depth === 0 ? 0.9 : r();
	if (x < 0.02) return [String(n()), pick(['"x"', 'null', '[1]'])];
	if (x < 0.08) return pick([['NaN', '"x"'], ['null', 'null'], ['NaN', '{ a: 1 }'], ['undefined', 'undefined']]);
	if (x < 0.6 || depth > 2) {
		const make = pick(leaf);
		return [make(), make()];
	}
	const parts = Array.from({ length: 2 + Math.floor(r() * 3) }, () => pair(r, depth + 1));
	if (x < 0.8) {
		const len = Math.ceil(r() * parts.length);
		return [`[${parts.map((p) => p[0]).join(', ')}]`, `[${parts.slice(0, len).map((p) => p[1]).join(', ')}]`];
	}
	const entries = parts.map((p, i) => ['abcde'[i], p]);
	const kept = entries.filter(() => r() < 0.8).reverse();
	const text = (/** @type {any[]} */ es, /** @type {number} */ side) => (es.length ? `{ ${es.map(([k, p]) => `${k}: ${p[side]}`).join(', ')} }` : '{}');
	return [text(entries, 0), text(kept, 1)];
}

{
	const r = rng(2110);
	cases.push({
		name: 'random',
		spec: REQ('number', 'same', 'date', 'array', 'object', 'snap', 'type-mismatch'),
		description: 'Random nested values',
		programs: Array.from({ length: 24 }, () => {
			const [a, b] = pair(r).map((s) => (s.startsWith('{') ? `(${s})` : s));
			return move(a, b, [0, 12.5, 66, 101]);
		})
	});
}

// ---- values ---------------------------------------------------------------------------------------

/** A Number as in the command: a special value, or [m, e] for m * 2 ** e with an integer m. */
function num(/** @type {number} */ x) {
	if (Object.is(x, -0)) return '-0';
	if (x === 0 || !Number.isFinite(x)) return String(x);
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	while (!Number.isSafeInteger(x)) (x /= 2), e++;
	return [x, e];
}
const unnum = (/** @type {any} */ t) => (typeof t === 'string' ? Number(t) : Number(t[0]) * 2 ** t[1]);

const isIndex = (/** @type {string} */ k) => /^(0|[1-9]\d{0,8})$/.test(k);
const key = (/** @type {string} */ k) => (isIndex(k) ? Number(k) : k);
const isDate = (/** @type {any} */ v) => Object.prototype.toString.call(v) === '[object Date]';

/** All keys of the objects in some values. */
function keysOf(/** @type {any[]} */ values) {
	/** @type {Set<string>} */
	const keys = new Set();
	const walk = (/** @type {any} */ v) => {
		if (v === null || typeof v !== 'object') return;
		for (const k of Object.keys(v)) keys.add(k), walk(v[k]);
	};
	values.forEach(walk);
	return [...keys];
}

/** The JSON forms of values, for one program; `given` has the objects, functions and Symbols by identity. */
function encoder(/** @type {string[]} */ keys, /** @type {any[]} */ given) {
	const id = (/** @type {any} */ v) => (given.includes(v) ? given.indexOf(v) : given.push(v) - 1);
	/** @returns {any} */
	const enc = (/** @type {any} */ v, shallow = false) => {
		if (v === undefined) return { undef: true };
		if (typeof v === 'number') return { n: num(v) };
		if (typeof v === 'bigint') return { big: String(v) };
		if (typeof v === 'symbol') return { sym: id(v) };
		if (typeof v === 'function') return { fn: id(v) };
		if (v === null || typeof v !== 'object') return v;
		const own = Object.keys(v);
		/** @type {any} */
		const out = { id: id(v), obj: own.map((k) => [key(k), enc(v[k])]) };
		// the other properties, without their own ones
		if (!shallow) out.rest = keys.filter((k) => k in v && !own.includes(k)).map((k) => [key(k), enc(v[k], true)]);
		if (Array.isArray(v)) out.len = v.length;
		if (isDate(v)) out.date = num(v.getTime());
		return out;
	};
	return enc;
}

/** The source text of a value of the model: a name for an object of the program, and a literal for one that an interpolator made. */
function text(/** @type {any} */ v, /** @type {(id: number) => string} */ name) {
	const go = (/** @type {any} */ x) => text(x, name);
	if (v === null || typeof v !== 'object') return JSON.stringify(v);
	if ('undef' in v) return 'undefined';
	if ('n' in v) return Object.is(unnum(v.n), -0) ? '-0' : String(unnum(v.n));
	if ('big' in v) return `${v.big}n`;
	for (const k of ['id', 'sym', 'fn']) if (k in v) return name(v[k]);
	if ('date' in v) return `new Date(${unnum(v.date)})`;
	if ('len' in v) {
		const at = new Map(v.obj);
		const items = Array.from({ length: v.len }, (_, i) => (at.has(i) ? go(at.get(i)) : ''));
		return `[${items.join(', ')}${items.at(-1) === '' ? ',' : ''}]`;
	}
	return v.obj.length ? `{ ${v.obj.map((/** @type {any[]} */ [k, x]) => `${k}: ${go(x)}`).join(', ')} }` : '{}';
}

// ---- the tests ------------------------------------------------------------------------------------

const EASINGS = { linear: '(t) => t', twice: '(t) => 2 * t', invert: '(t) => 1 - t' };

/** Whether GetInterpolator comes to a position with undefined or null first and another value second. */
function defect(/** @type {any} */ a, /** @type {any} */ b) {
	if (a === b || a !== a) return false;
	if (a == null) return true;
	if (typeof a !== 'object' || b === null || typeof b !== 'object' || Array.isArray(a) !== Array.isArray(b) || (isDate(a) && isDate(b))) return false;
	return Object.keys(b).some((k) => (!Array.isArray(b) || isIndex(k)) && defect(a[k], b[k]));
}

/** Evaluates the values of a case, and prepares the input of the model. */
function prepare(/** @type {Case} */ c) {
	const names = [...(c.setup ?? '').matchAll(/^(?:const|class) (?:\[(.*?)\]|(\w+))/gm)].flatMap((m) => (m[1] ?? m[2]).split(', '));
	const context = vm.createContext({});
	vm.runInContext(`${c.setup ?? ''}\nthis.named = { ${names.join(', ')} };`, context);
	const named = new Map(Object.entries(context.named).map(([k, v]) => [v, k]));
	return c.programs.map((p) => {
		const all = [p.value, ...p.ops.flatMap((o) => (o[0] === 'set' ? [o[1]] : []))].map((s) => vm.runInContext(s, context));
		/** @type {any[]} */
		const given = [];
		const enc = encoder(keysOf(all), given);
		let i = 0;
		let now = 0;
		let from = all[0];
		const value = enc(all[0]);
		const ops = p.ops.map((o) => {
			if (o[0] === 'frame') return ['frame', num((now = o[1]))];
			const { delay = 0, duration = 400, easing = 'linear' } = o[2] ?? {};
			const v = all[++i];
			if (defect(from, v)) throw new Error(`${c.name}: ${p.ops.join('; ')}: a value that svelte 5.59.2 refuses`);
			from = v;
			return ['set', num(now), enc(v), num(delay), num(duration), easing];
		});
		/** An object of the program: a name of the setup, or the value or target of the program itself. */
		const name = (/** @type {number} */ id) => {
			const v = given[id];
			if (named.has(v)) return /** @type {string} */ (named.get(v));
			const j = all.indexOf(v);
			if (j < 0) throw new Error(`${c.name}: ${p.value}: an object of the program without a name is in current`);
			return `o[${j}]`;
		};
		return { input: { value, ops }, name };
	});
}

/** The source text of the programs of a case with the results of the model. */
function programs(/** @type {Case} */ c) {
	const prepared = prepare(c);
	const out = JSON.parse(execFileSync(BIN, ['tween-interpolate'], { input: JSON.stringify(prepared.map((p) => p.input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${c.name}: ${out.error}`);
	return c.programs.map((p, i) => {
		const { name } = prepared[i];
		const values = [p.value, ...p.ops.flatMap((o) => (o[0] === 'set' ? [o[1]] : []))];
		let sets = 0;
		const log = out[i].log;
		if (log.length !== p.ops.length && c.name !== 'random') throw new Error(`${c.name}: ${p.value}: the program ends after ${log.length} of ${p.ops.length} operations`);
		const lines = log.map((/** @type {any} */ l, /** @type {number} */ j) => {
			const op = p.ops[j];
			const { easing, ...rest } = op[0] === 'set' ? (op[2] ?? {}) : {};
			const options = [...Object.entries(rest).map(([k, v]) => `${k}: ${v}`), ...(easing ? [`easing: ${EASINGS[/** @type {'linear'} */ (easing)]}`] : [])];
			const what = op[0] === 'set' ? `['set', o[${++sets}], { ${options.join(', ')} }]` : `['frame', ${op[1]}]`;
			return `\t\t\t[${what}, ${l === 'throws' ? 'THROWS' : text(l.current, name)}]`;
		});
		return `\t((o) => ({\n\t\tvalues: o,\n\t\tlog: [\n${lines.join(',\n')}\n\t\t]\n\t}))([${values.join(', ')}])`;
	});
}

const HEADER = `// Generated by ${SCRIPT}. Do not edit: regenerate.\n`;

const MAIN = `${HEADER}import './match-media.js';
import { Tween } from 'svelte/motion';

/** In a log: the frame throws an Error. */
export const THROWS = Symbol('throws');

/** All objects in a value: itself and what is inside of it. */
function objects(value, found = new Set()) {
	if (value === null || typeof value !== 'object' || found.has(value)) return found;
	found.add(value);
	for (const key of Object.keys(value)) objects(value[key], found);
	return found;
}

/**
 * What is wrong with a value, if anything: an object of the program (\`given\`) has to be that object, and any other one a new object, not one of
 * \`earlier\`, with the same keys in the same order. Numbers may differ by the tolerance of the specification.
 */
function problem(actual, expected, given, earlier, at = 'current') {
	if (typeof expected === 'number' && typeof actual === 'number') {
		const close = Object.is(actual, expected) || actual === expected || (Number.isFinite(expected) && Math.abs(actual - expected) <= 1e-9 * Math.max(1, Math.abs(expected)));
		return close ? undefined : \`\${at} is \${actual}, not \${expected}\`;
	}
	if (expected === null || typeof expected !== 'object' || given.has(expected)) {
		return Object.is(actual, expected) ? undefined : \`\${at} is not \${typeof expected === 'object' ? 'the object of the program' : String(expected)}\`;
	}
	if (actual === null || typeof actual !== 'object') return \`\${at} is \${String(actual)}, not an object\`;
	if (given.has(actual)) return \`\${at} is an object of the program, not a new one\`;
	if (earlier.has(actual)) return \`\${at} is not a new object\`;
	earlier.add(actual);
	if (Object.getPrototypeOf(actual) !== Object.getPrototypeOf(expected)) return \`\${at} has another prototype\`;
	if (expected instanceof Date) return problem(actual.getTime(), expected.getTime(), given, earlier, \`\${at}.getTime()\`);
	if (Array.isArray(expected) && actual.length !== expected.length) return \`\${at}.length is \${actual.length}, not \${expected.length}\`;
	const keys = Object.keys(expected);
	if (Object.keys(actual).join() !== keys.join()) return \`\${at} has the keys \${Object.keys(actual)}, not \${keys}\`;
	for (const key of keys) {
		const p = problem(actual[key], expected[key], given, earlier, \`\${at}[\${JSON.stringify(key)}]\`);
		if (p) return p;
	}
}

/** Runs programs over one Tween each. An entry of a log is an operation and \`current\` after it. */
export function run(programs, { assert, raf }) {
	for (const [i, { values, log }] of programs.entries()) {
		const given = new Set();
		for (const v of values) objects(v, given);
		const earlier = new Set();
		raf.tick(0);
		const tween = new Tween(values[0]);
		let target = values[0];
		for (const [j, [[op, x, options], expected]] of log.entries()) {
			const where = \`program \${i}, operation \${j} (\${op}\${op === 'frame' ? \` \${x}\` : ''})\`;
			if (expected === THROWS) {
				// an Error of the algorithm, not an accident such as the TypeError of a property of null
				assert.throws(() => raf.tick(x), (e) => e instanceof Error && !(e instanceof TypeError), where);
			} else {
				if (op === 'set') {
					const before = tween.current;
					tween.set((target = x), options);
					assert.ok(Object.is(tween.current, before), \`\${where}: current\`);
				} else {
					raf.tick(x);
					const p = problem(tween.current, expected, given, earlier);
					assert.ok(p === undefined, \`\${where}: \${p}\`);
				}
			}
			assert.ok(Object.is(tween.target, target), \`\${where}: target\`);
		}
		// stop the movement
		tween.set(0, { duration: 0 });
	}
}
`;

/** jsdom has no `window.matchMedia`, which svelte/motion calls when it is evaluated: the stub of the hand-written tests, since tests share a window. */
const MATCH_MEDIA = HEADER + fs.readFileSync(path.join(ROOT, 'tests/suite/21-stdlib-motion/spring-accessors/match-media.js'), 'utf8');

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const text = programs(c);
	files.set(`${c.name}/main.svelte.js`, MAIN);
	files.set(`${c.name}/match-media.js`, MATCH_MEDIA);
	files.set(
		`${c.name}/test.js`,
		`${HEADER}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion10.lean, Annex D.10).
import { defineTest } from '#harness';
${c.setup ? `\n${c.setup}\n` : ''}
/** Programs over one Tween: \`o\` is its first value and the targets, and an entry of a log is [operation, current]. */
const programs = (THROWS) => [
${text.join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (client only: animation frames) (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	test: ({ module, assert, raf }) => module.run(programs(module.THROWS), { assert, raf })
});
`
	);
}

// ---- write or compare -----------------------------------------------------------------------------

/** The files below a directory. @returns {string[]} */
const list = (/** @type {string} */ dir) =>
	fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(dir, path.join(e.parentPath, e.name))) : [];

if (check) {
	const problems = [];
	for (const [file, content] of files) {
		const p = path.join(OUT, file);
		if (!fs.existsSync(p)) problems.push(`missing: ${file}`);
		else if (fs.readFileSync(p, 'utf8') !== content) problems.push(`different: ${file}`);
	}
	for (const file of list(OUT)) if (!files.has(file)) problems.push(`extra: ${file}`);
	if (problems.length) {
		console.error(`${NAME} is not up to date (node ${SCRIPT}):\n${problems.map((p) => `  ${p}`).join('\n')}`);
		process.exit(1);
	}
	console.log(`${NAME}: ${cases.length} tests are up to date`);
} else {
	for (const file of list(OUT)) if (!files.has(file)) fs.rmSync(path.join(OUT, file));
	for (const [file, content] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, file)), { recursive: true });
		fs.writeFileSync(path.join(OUT, file), content);
	}
	console.log(`${NAME}: ${cases.length} tests, ${cases.reduce((n, c) => n + c.programs.length, 0)} programs`);
}
