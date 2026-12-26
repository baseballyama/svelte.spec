#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-09) for the class `Tween` (sec-tween) and its frame tasks
 * (sec-frame-tasks) from the Lean model of SvelteStdlib/Pkg21StdlibMotion09*.lean: the command `svelte-model tween-class`, which runs
 * `construct` and `step`, the functions that the theorems are about.
 *
 * Each test has one or more programs: a constructor call, and then calls of `set`, reads and assignments of the accessors, changes of the
 * constructor's options object, and animation frames. After every operation the test compares with the model: the result, `current` and
 * `target` (an object that the program gave has to be that same object, and an interpolated one a new one), the calls of the functions
 * that the options give, with their arguments, and the state of every promise that `set` returned. Numbers may differ by the
 * tolerance of sec-stdlib-motion-conventions.
 *
 * The order of the callbacks in a frame is implementation-defined (Annex E). The model runs each program with the creation order and with
 * the reverse one; where the results differ, a test accepts both. How often the function for the easing or the interpolator is called with the
 * same argument in one frame is not compared, because RunFrameTasks may run twice in a frame (Annex E).
 *
 * Before it writes, the generator runs these programs and 60 further random ones on the reference in a plain process and compares every
 * Number bit for bit, since the model computes in IEEE 754 double arithmetic.
 *
 * Left out, because svelte 5.59.2 differs from the specification there (notes of sec-tween-set): a `set` while two movements are active, of
 * which the reference stops only the last (tests 21-stdlib-motion/tween-supersede-all and tween-duration-zero-all), and a nullish `current`
 * without an `interpolate` option (lib.motion.tween.nullish-current).
 *
 *   node tools/lean-packages/21-stdlib-motion-09.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model; PROBES (60) is the number of random programs that are only compared.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-21-stdlib-motion-09';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-09.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const PROBES = Number(process.env.PROBES ?? 60);
const check = process.argv.includes('--check');

/**
 * @typedef {any[]} Op ['set', value, options?], ['assign', property, value], ['read', property], ['defaults', options], ['frame', time],
 *   ['at', time, ...op] (the clock has moved to this time since the last frame). A String in an options object names a function.
 * @typedef {{ value: any, options?: Record<string, any>, ops: Op[] }} Program
 * @typedef {{ name: string, spec: string[], description: string, modes?: string[], programs: Program[] }} Case
 */

// ---- values in the JSON form of the model ---------------------------------------------------------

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

/** The objects of the programs; the identity of an object is its index + 1. @type {object[]} */
const given = [];
function identity(/** @type {object} */ v) {
	const i = given.indexOf(v);
	return i < 0 ? given.push(v) : i + 1;
}

/** @returns {any} */
function enc(/** @type {any} */ v) {
	if (v === undefined) return { undef: true };
	if (typeof v === 'number') return { n: num(v) };
	if (v instanceof Date) return { date: num(v.getTime()), id: identity(v) };
	// inner objects come first, so that the source text can refer to them
	if (Array.isArray(v)) return { arr: v.map(enc), id: identity(v) };
	if (v !== null && typeof v === 'object') return { obj: Object.entries(v).map(([k, x]) => [k, enc(x)]), id: identity(v) };
	return v;
}
/** @returns {any} */
function dec(/** @type {any} */ v) {
	if (v === null || typeof v !== 'object') return v;
	if (v.id) return given[v.id - 1];
	if ('n' in v) return unnum(v.n);
	if ('date' in v) return new Date(unnum(v.date));
	if ('arr' in v) return v.arr.map(dec);
	if ('obj' in v) return Object.fromEntries(v.obj.map((/** @type {[string, any]} */ [k, x]) => [k, dec(x)]));
	return undefined;
}

/** The source text of a value; an object of the program has a name in `names`. @returns {string} */
function js(/** @type {any} */ v, /** @type {Map<any, string>} */ names = new Map()) {
	const go = (/** @type {any} */ x) => js(x, names);
	if (Object.is(v, -0)) return '-0';
	if (v === undefined || v === null || typeof v === 'number' || typeof v === 'boolean') return String(v);
	if (typeof v === 'string') return JSON.stringify(v);
	return names.get(v) ?? body(v, go);
}
function body(/** @type {any} */ v, /** @type {(x: any) => string} */ go) {
	if (v instanceof Date) return `new Date(${v.getTime()})`;
	if (Array.isArray(v)) return `[${v.map(go).join(', ')}]`;
	return Object.keys(v).length ? `{ ${Object.entries(v).map(([k, x]) => `${k}: ${go(x)}`).join(', ')} }` : '{}';
}

// ---- the model ------------------------------------------------------------------------------------

const props = (/** @type {Record<string, any>} */ o = {}) => Object.entries(o).map(([k, x]) => [k, typeof x === 'string' ? { fn: x } : enc(x)]);

/** The input of a program: without `at`, `set` and the assignments happen at the time of the last frame. */
function input(/** @type {Program} */ p, reverse = false) {
	let now = 0;
	const ops = p.ops.map((o) => {
		if (o[0] === 'at') now = o[1];
		const [op, ...args] = o[0] === 'at' ? o.slice(2) : o;
		if (op === 'set') return ['set', num(now), enc(args[0]), props(args[1])];
		if (op === 'assign') return ['assign', args[0], num(now), enc(args[1])];
		if (op === 'defaults') return ['defaults', props(args[0])];
		if (op === 'frame') return ['frame', num((now = args[0]))];
		return [op, ...args];
	});
	return { value: enc(p.value), options: props(p.options), ops, reverse };
}

const run = (/** @type {any} */ x) => JSON.parse(execFileSync(BIN, ['tween-class'], { input: JSON.stringify(x), encoding: 'utf8', maxBuffer: 1 << 28 }));

/** Without the calls of easing and interpolator functions that repeat an earlier one of the same operation. */
function once(/** @type {any[][]} */ calls) {
	const seen = new Set();
	return calls.filter((c) => {
		const key = JSON.stringify(c);
		if ((c[0] === 'easing' || c[0] === 'interpolator') && seen.has(key)) return false;
		return seen.add(key);
	});
}

const isSet = (/** @type {Op} */ o) => {
	const [op, a] = o[0] === 'at' ? o.slice(2) : o;
	return op === 'set' || (op === 'assign' && a === 'target');
};

/**
 * Runs programs in the model; for each of them one or two logs (the orders of the callbacks in a frame) with an entry
 * [operation, result, current, target, states of the promises, calls] for each operation.
 */
function model(/** @type {Program[]} */ programs) {
	const both = [false, true].map((reverse) => {
		const out = run(programs.map((p) => input(p, reverse)));
		if (out.error) throw new Error(out.error);
		return programs.map((p, i) => {
			/** @type {number[]} */
			let active = [];
			return out[i].log.map((/** @type {any} */ l, /** @type {number} */ j) => {
				const where = `program ${JSON.stringify(p)}, operation ${j}`;
				if (l === 'throws') throw new Error(`${where}: a callback throws`);
				if (active.length > 1 && isSet(p.ops[j])) throw new Error(`${where}: a set while two movements are active`);
				active = l.active;
				const result = l.out && typeof l.out === 'object' ? ('value' in l.out ? dec(l.out.value) : 'promise') : (l.out ?? undefined);
				const calls = l.calls
					.filter((/** @type {any[]} */ c) => c[1] !== 'linear' && c[1] !== 'GetInterpolator')
					.map((/** @type {any[]} */ [role, name, , ...args]) => [role, name, ...args.map((x) => (role === 'easing' || role === 'interpolator' ? unnum(x) : dec(x)))]);
				return [p.ops[j], result, dec(l.current), dec(l.target), l.proms, once(calls)];
			});
		});
	});
	return programs.map((_, i) => (js(both[0][i]) === js(both[1][i]) ? [both[0][i]] : [both[0][i], both[1][i]]));
}

/** The accessors of the specification: [property, whether it has a setter]. */
const ACCESSORS = run('accessors');

// ---- cases ----------------------------------------------------------------------------------------

const TWEEN = (/** @type {string} */ s) => `lib.motion.tween.${s}`;
const NEXT = 'lib.motion.frame.next-frame';
const ABORT = 'lib.motion.frame.abort';
/** Frames at the given times. */
const frames = (/** @type {number[]} */ ...ts) => ts.map((t) => ['frame', t]);
const both = [['read', 'current'], ['read', 'target']];

/** @type {Case[]} */
const cases = [
	{
		name: 'defaults',
		spec: [TWEEN('defaults'), TWEEN('frames'), TWEEN('end')],
		description: 'A new Tween has its value as current and target; without options it moves for 400 ms, at once, linearly and with GetInterpolator',
		programs: [
			{ value: 5, ops: [...both, ['set', 105], ...frames(0, 100, 399.5, 400, 401, 500)] },
			{ value: { a: 1, b: ['x', 4] }, options: {}, ops: [...both, ['set', { a: 3, b: ['y', 0] }], ...frames(100, 300, 401)] },
			{ value: null, ops: both },
			{ value: 'text', options: { duration: undefined, delay: undefined, easing: undefined, interpolate: undefined }, ops: [...both, ['set', 'other'], ...frames(1, 400, 400.5)] }
		]
	},
	{
		name: 'options-merge',
		spec: [TWEEN('options-merge'), TWEEN('defaults')],
		description: 'Each option of set replaces that of the constructor, also when it is undefined and the default applies; the object of the constructor is read at each set',
		programs: [
			// option by option
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square', interpolate: 'half' }, ops: [['set', 100], ...frames(5, 60, 90, 111)] },
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square' }, ops: [['set', 100, { duration: 200 }], ...frames(9, 60, 110, 211)] },
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square' }, ops: [['set', 100, { delay: 0 }], ...frames(9, 60, 101)] },
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square' }, ops: [['set', 100, { easing: 'invert' }], ...frames(9, 60, 111)] },
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square' }, ops: [['set', 100, { interpolate: 'triple' }], ...frames(9, 60, 111)] },
			// undefined, null and no property
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square' }, ops: [['set', 100, { duration: undefined }], ...frames(110, 410, 411)] },
			{ value: 0, options: { duration: 100, delay: 10, easing: 'square', interpolate: 'triple' }, ops: [['set', 100, { delay: undefined, easing: undefined, interpolate: undefined }], ...frames(5, 60, 101)] },
			{ value: 0, options: { duration: 100, delay: 10 }, ops: [['set', 100, { delay: null }], ...frames(5, 60, 101)] },
			{ value: 0, options: { duration: 0 }, ops: [['set', 100, { duration: undefined }], ...frames(100, 401)] },
			// the constructor's object changes: not for a movement that exists, but for the next one
			{
				value: 0,
				options: { duration: 100 },
				ops: [['defaults', { duration: 50, easing: 'square' }], ['set', 100], ['defaults', { duration: 1000, easing: 'invert' }], ...frames(25, 51), ['defaults', { duration: 10, delay: 5 }], ['assign', 'target', 0], ...frames(55, 61, 67), ['defaults', {}], ['set', 100], ...frames(267, 468)]
			}
		]
	},
	{
		name: 'accessors',
		spec: [TWEEN('current-readonly'), TWEEN('target-setter'), TWEEN('defaults'), TWEEN('duration-zero'), TWEEN('set-target')],
		modes: ['client', 'server'],
		description: 'current has no setter and target has one, which acts as set without options; a duration of 0 takes effect synchronously',
		programs: [
			{ value: 1, ops: [...both, ['assign', 'current', 2], ...both] },
			{ value: 1, options: { duration: 0, delay: 100 }, ops: [['assign', 'target', 2], ...both, ['set', 3], ['assign', 'current', 4], ...both] },
			{ value: 1, options: { duration: 100 }, ops: [['set', { a: 1 }, { duration: 0 }], ['set', [2], { duration: -0, delay: 50, interpolate: 'triple' }], ...both] },
			{ value: 1, options: { duration: 100 }, ops: [['assign', 'target', 2], ...both] }
		]
	},
	{
		name: 'current-readonly',
		spec: [TWEEN('current-readonly')],
		description: 'An assignment of current throws a TypeError and changes neither the value nor the movement',
		programs: [{ value: 0, options: { duration: 100 }, ops: [['set', 50], ...frames(20), ['assign', 'current', 7], ['read', 'current'], ...frames(60), ['assign', 'current', 50], ...frames(101), ['assign', 'current', 0], ...frames(110)] }]
	},
	{
		name: 'target-setter',
		spec: [TWEEN('target-setter'), TWEEN('supersede')],
		description: 'An assignment of target starts a movement with the options of the constructor, and stops the one before it',
		programs: [
			{ value: 0, options: { duration: 100, delay: 20, easing: 'square' }, ops: [['assign', 'target', 100], ...both, ...frames(10, 70, 100), ['assign', 'target', 0], ...both, ...frames(110, 125, 170, 221, 230)] },
			{ value: 0, options: { duration: 100 }, ops: [['set', 100, { duration: 1000 }], ...frames(500), ['assign', 'target', 0], ...frames(550, 601, 700, 1001)] }
		]
	},
	{
		name: 'set-target',
		spec: [TWEEN('set-target'), NEXT],
		description: 'set changes target at once, and neither changes current nor calls a function of the options before the next frame',
		programs: [
			{ value: 0, options: { duration: 'distance', easing: 'square', interpolate: 'half' }, ops: [['set', 100], ...both, ['at', 30, 'set', 40], ...both, ...frames(35, 65, 71)] },
			// the first call has the time of the frame, not that of the set
			{ value: 0, options: { duration: 100, easing: 'square' }, ops: [...frames(10), ['at', 40, 'set', 100], ['read', 'current'], ...frames(50, 140, 141)] },
			{ value: [1, 2], options: { duration: 10 }, ops: [['at', 5, 'assign', 'target', [3, 4]], ...both, ...frames(5, 10, 16)] }
		]
	},
	{
		name: 'frames',
		spec: [TWEEN('frames')],
		description: 'In each frame current is the interpolator of the value at the first frame, at the eased fraction of the duration, for irregular and repeated times',
		programs: [
			{ value: 10, options: { duration: 100, easing: 'square' }, ops: [['set', -20], ...frames(0, 1, 16.7, 16.7, 33.3, 90, 100, 100, 100.5)] },
			{ value: 0, options: { duration: 100, easing: 'twice' }, ops: [['set', 10], ...frames(25, 50, 75, 100, 101)] },
			{ value: 0, options: { duration: 30, easing: 'invert' }, ops: [['set', 10], ...frames(0, 10, 30, 31)] },
			{
				value: { x: 1, y: [2, new Date(1000)], z: 'a' },
				options: { duration: 100, easing: 'square' },
				ops: [['set', { x: 4, y: [-20, new Date(3000)], z: 'b' }], ...frames(50, 80), ['set', { x: 0, y: [0, new Date(0)], z: 'c' }], ...frames(90, 130, 181)]
			}
		]
	},
	{
		name: 'end',
		spec: [TWEEN('end'), TWEEN('frames')],
		description: 'At exactly the duration the movement goes on; in the first later frame current is the target object itself, and only then the promise is resolved',
		programs: [
			{ value: { a: 0 }, options: { duration: 100 }, ops: [['set', { a: 10 }], ...frames(99, 100, 100.25, 200)] },
			{ value: [new Date(5)], options: { duration: 100, easing: 'invert' }, ops: [['set', [new Date(10)]], ...frames(100, 101)] },
			// the first frame is after the end
			{ value: 0, options: { duration: 100, delay: 50, easing: 'square' }, ops: [['set', 9], ...frames(1000), ['set', 3], ...frames(1040, 5000)] },
			{ value: true, options: { duration: 100 }, ops: [['set', false], ...frames(0, 101)] }
		]
	},
	{
		name: 'duration-zero',
		spec: [TWEEN('duration-zero'), ABORT],
		description: 'A set with duration 0 changes current synchronously, whatever its other options are, returns a resolved promise, and stops the movement before it, whose promise is never settled',
		programs: [
			// a movement that runs
			{ value: 0, options: { duration: 100, easing: 'square' }, ops: [['set', 100], ...frames(50), ['set', { a: 7 }, { duration: 0 }], ['read', 'current'], ...frames(60, 101, 500)] },
			// a movement in its delay, and one that has had no frame
			{ value: 0, options: { duration: 100, delay: 50, easing: 'square' }, ops: [['set', 100], ...frames(20), ['set', 7, { duration: 0 }], ...frames(60, 200), ['set', 100], ['set', 8, { duration: -0 }], ...frames(260, 400)] },
			// the object of the constructor has the duration, and a movement starts from the new value
			{ value: 0, options: { duration: 0, delay: 1000 }, ops: [['set', 100], ...frames(10), ['set', 50, { duration: 40, delay: 0 }], ...frames(20, 30), ['assign', 'target', 1], ...frames(40, 60), ['set', 2, { duration: 10, delay: 0 }], ...frames(65, 71)] },
			// only the Number 0 is meant (IsStrictlyEqual): with null the movement ends in the first frame after the start time
			{ value: 0, options: { duration: 100 }, ops: [['set', 4, { duration: null }], ...both, ...frames(1, 2)] }
		]
	},
	{
		name: 'duration-fn',
		spec: [TWEEN('duration-fn')],
		description: 'A duration function is called once, when the movement starts, with the value of current at that time and the target, and its result is the duration',
		programs: [
			{ value: 0, options: { duration: 'distance' }, ops: [['set', 100], ...frames(10, 50, 100, 101, 120), ['set', 90], ...frames(121, 125, 130, 131)] },
			// current changes during the delay
			{ value: 0, options: { duration: 100 }, ops: [['set', 100], ...frames(10), ['set', 0, { duration: 'distance', delay: 40 }], ...frames(30, 49, 60, 90, 200)] },
			{ value: 0, ops: [['set', { a: 1 }, { duration: 'fifty', interpolate: 'half' }], ...frames(24, 25, 50, 51)] },
			// a result of 0 is not the option 0
			{ value: 3, ops: [['set', 4, { duration: 'zero' }], ['read', 'current'], ...frames(1, 2)] }
		]
	},
	{
		name: 'delay',
		spec: [TWEEN('delay'), TWEEN('frames')],
		description: 'During its delay a movement changes nothing, the one before it goes on or ends, and the start time is that of the set plus the delay',
		programs: [
			{ value: 0, options: { duration: 100, easing: 'square' }, ops: [['set', 100], ...frames(20), ['set', 0, { delay: 50, duration: 400, easing: 'invert' }], ['read', 'target'], ...frames(40, 60, 69.5, 170, 471)] },
			// the movement before it ends during the delay
			{ value: 0, options: { duration: 30 }, ops: [['set', 100], ...frames(20), ['at', 25, 'set', 50, { delay: 100 }], ...frames(30, 31, 100, 124, 125, 140, 156)] },
			{ value: 0, options: { delay: 30, duration: 10 }, ops: [['set', 100], ...frames(0, 29, 30, 35, 41)] }
		]
	},
	{
		name: 'supersede',
		spec: [TWEEN('supersede'), ABORT, NEXT],
		description: 'A movement that starts stops the one before it, which runs or is in its delay: its functions are not called again and its promise is never settled',
		programs: [
			{ value: 0, options: { duration: 100, easing: 'square' }, ops: [['set', 100], ...frames(50), ['set', 0, { duration: 40, easing: 'invert' }], ...frames(60, 80, 91, 101, 200)] },
			// the earlier movement is in its delay, which would end after the later movement
			{ value: 0, options: { duration: 20, easing: 'square' }, ops: [['set', 100, { delay: 50 }], ...frames(10), ['set', 10], ...frames(20, 31, 55, 60, 100)] },
			{ value: 0, options: { duration: 100, easing: 'square' }, ops: [['set', 100], ['set', 50, { duration: 60, interpolate: 'half' }], ...frames(10, 40, 61, 80, 101)] },
			// one after the other
			{ value: 0, options: { duration: 100 }, ops: [['set', 100], ...frames(20), ['set', 0], ...frames(40), ['set', 60], ...frames(60), ['set', 5], ...frames(80, 161, 300)] }
		]
	},
	{
		name: 'interpolate-option',
		spec: [TWEEN('interpolate-option'), TWEEN('frames')],
		description: 'The interpolate function is called once, at the start, with the value of current and the target, and its result in each frame with the eased fraction',
		programs: [
			{ value: { from: 1 }, options: { duration: 100, interpolate: 'triple' }, ops: [['set', 'to'], ...frames(0, 40, 100, 101)] },
			{ value: { from: 1 }, options: { duration: 100, easing: 'square', delay: 10 }, ops: [['set', [2], { interpolate: 'triple' }], ...frames(9, 10, 60, 110, 111)] },
			// the options are called in this order: interpolate, duration, easing
			{ value: 0, ops: [['set', 80, { duration: 'distance', easing: 'invert', interpolate: 'half' }], ...frames(20, 40, 60, 81)] },
			// no type is refused, and a nullish current is passed on
			{ value: undefined, options: { duration: 100, interpolate: 'half' }, ops: [['set', 'x'], ...frames(20, 60, 101), ['set', null], ...frames(120, 202), ['set', 5], ...frames(220, 303)] }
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

/** @returns {Program} */
function random(/** @type {number} */ seed) {
	const r = rng(seed);
	const pick = (/** @type {any[]} */ xs) => xs[Math.floor(r() * xs.length)];
	const n = () => Math.round((r() * 200 - 100) * 100) / 100;
	const numbers = r() < 0.7;
	/** All values of a program have the same shape. */
	const value = () => (numbers ? n() : { a: n(), b: [new Date(Math.round(n() * 100)), pick(['x', 'y'])] });
	const options = () => {
		/** @type {Record<string, any>} */
		const o = {};
		if (r() < 0.6) o.duration = pick([0, 40, 100, 33.3, undefined, 'fifty', ...(numbers ? ['distance'] : [])]);
		if (r() < 0.4) o.delay = pick([0, 15, 40, 7.7, undefined]);
		if (r() < 0.4) o.easing = pick(['square', 'invert', 'twice', undefined]);
		if (r() < 0.3) o.interpolate = pick(['half', undefined]);
		return o;
	};
	let defaults = options();
	const constructor = defaults;
	/** @type {Op[]} */
	const ops = [];
	let now = 0;
	/** The start time of the last movement: a further set comes only after a frame at that time, so that one movement is active at most. */
	let start = -1;
	const frame = () => {
		ops.push(['frame', (now += pick([0, 1, 8, 16, 16.7, 25, 60]))]);
		if (now >= start) start = -1;
	};
	const at = (/** @type {any[]} */ ...o) => ops.push(r() < 0.4 ? ['at', (now += pick([1, 5, 12.5])), ...o] : o);
	const delay = (/** @type {any} */ o) => ({ ...defaults, ...o }).delay ?? 0;
	while (ops.length < 36) {
		const x = r();
		if (x < 0.65 || start >= 0) frame();
		else if (x < 0.85) {
			const o = options();
			at('set', value(), o);
			start = now + delay(o);
		} else if (x < 0.95) {
			at('assign', 'target', value());
			start = now + delay({});
		} else ops.push(['defaults', (defaults = options())]);
	}
	return { value: value(), options: constructor, ops };
}

cases.push({
	name: 'random',
	spec: ['frames', 'end', 'delay', 'supersede', 'duration-zero', 'duration-fn', 'options-merge', 'interpolate-option', 'target-setter'].map(TWEEN),
	description: 'Random programs over one Tween',
	programs: [1, 2, 3, 4, 5, 6].map((i) => random(9000 + i))
});

// ---- the program that runs them -------------------------------------------------------------------

/** Used by the tests and by the comparison with the reference; `exact` compares the Numbers bit for bit. */
const RUNNER = `/** The functions that the options of a program name (the function \`userFn\` of the Lean model). */
const FUNCTIONS = {
	distance: (a, b) => Math.abs(b - a),
	fifty: () => 50,
	zero: () => 0,
	square: (t) => t * t,
	invert: (t) => 1 - t,
	twice: (t) => 2 * t,
	triple: (a, b) => (t) => [a, b, t],
	half: (a, b) => (t) => (t < 0.5 ? a : b)
};

/**
 * Whether two values are equal: an object of the program (\`given\`) only to itself, any other object to a new one with equal contents. Numbers
 * may differ by the tolerance of the specification unless \`exact\` is true.
 */
function same(actual, expected, given, exact) {
	if (typeof expected === 'number' && typeof actual === 'number') {
		if (Object.is(actual, expected) || (!exact && actual === expected)) return true;
		return !exact && Number.isFinite(expected) && Math.abs(actual - expected) <= 1e-9 * Math.max(1, Math.abs(expected));
	}
	if (expected === null || typeof expected !== 'object' || given.includes(expected)) return actual === expected;
	if (actual === null || typeof actual !== 'object' || given.includes(actual)) return false;
	if (expected instanceof Date) return actual instanceof Date && Object.is(actual.getTime(), expected.getTime());
	const keys = Object.keys(expected);
	return (
		Array.isArray(actual) === Array.isArray(expected) &&
		keys.length === Object.keys(actual).length &&
		keys.every((k) => k in actual && same(actual[k], expected[k], given, exact))
	);
}

/** The accessor properties of Tween.prototype, and whether they have a setter. */
const accessors = ${JSON.stringify(ACCESSORS)};

/**
 * Runs the programs: after each operation, its result, current, target, the states of the promises, and the calls of the functions of the options.
 * A program with two logs may do as either of them, throughout.
 */
export async function run(programs, given, { assert, raf, exact = false }) {
	for (const [name, setter] of accessors) {
		const property = Object.getOwnPropertyDescriptor(Tween.prototype, name);
		assert.equal(typeof property?.get, 'function', \`the getter of \${name}\`);
		assert.equal(typeof property?.set, setter ? 'function' : 'undefined', \`the setter of \${name}\`);
	}
	for (const [i, { value, options, logs }] of programs.entries()) {
		raf?.tick(0);
		let calls = [];
		/** The options with functions that log their calls. */
		const logging = (o) =>
			Object.fromEntries(
				Object.entries(o).map(([role, name]) => {
					if (typeof name !== 'string') return [role, name];
					return [
						role,
						(...args) => {
							calls.push([role, name, ...args]);
							const result = FUNCTIONS[name](...args);
							if (typeof result !== 'function') return result;
							return (...args) => {
								calls.push(['interpolator', name, ...args]);
								return result(...args);
							};
						}
					];
				})
			);
		const own = options && logging(options);
		const tween = own ? new Tween(value, own) : new Tween(value);
		/** the states of the promises; null for that of a set by the target setter, which is not accessible */
		const states = [];
		/** the promises that were resolved when set returned */
		const immediate = new Set();

		const operations = {
			set(value, options) {
				const d = states.push('pending') - 1;
				let late = false;
				tween.set(value, ...(options ? [logging(options)] : [])).then(
					() => {
						states[d] = 'fulfilled';
						if (!late) immediate.add(d);
					},
					() => (states[d] = 'rejected')
				);
				queueMicrotask(() => (late = true));
				return 'promise';
			},
			assign(property, v) {
				if (property === 'target') states.push(null);
				try {
					tween[property] = v;
				} catch (e) {
					if (e instanceof TypeError) return 'TypeError';
					throw e;
				}
			},
			read: (property) => tween[property],
			// changes the object that the constructor got
			defaults(options) {
				for (const key of Object.keys(own)) delete own[key];
				Object.assign(own, logging(options));
			},
			frame(time) {
				raf.tick(time);
			},
			// an operation between two frames
			at(time, op, ...args) {
				raf.time = time;
				return operations[op](...args);
			}
		};

		let alive = logs;
		for (const j of logs[0].keys()) {
			const [op, ...args] = alive[0][j][0];
			calls = [];
			const result = operations[op](...args);
			const actual = { result, current: tween.current, target: tween.target };
			for (let n = 0; n < 5; n++) await null;
			const set = op === 'set' || (op === 'at' && args[1] === 'set');
			actual.promises = states.slice();
			// a function may be called again with the same argument when the host runs the frame tasks twice in a frame
			actual.calls = calls.filter(
				(c, m) => !['easing', 'interpolator'].includes(c[0]) || !calls.slice(0, m).some((d) => same(c, d, [], true))
			);
			const problem = (log) => {
				const [, result, current, target, promises, calls] = log[j];
				const expected = { result, current, target, promises: promises.map((s, d) => (states[d] === null ? null : s)), calls };
				for (const what in expected) {
					// the target itself, and the results of reads, are not computed
					if (!same(actual[what], expected[what], given, exact || what === 'target' || what === 'promises')) {
						return \`\${what} is \${JSON.stringify(actual[what])}, not \${JSON.stringify(expected[what])}\`;
					}
				}
				if (set && promises.at(-1) === 'fulfilled' && !immediate.has(states.length - 1)) return 'the promise is not resolved when set returns';
			};
			const problems = alive.map(problem);
			assert.ok(problems.includes(undefined), \`program \${i}, operation \${j} (\${op} \${JSON.stringify(args)}): \${problems.join('; or ')}\`);
			alive = alive.filter((_, n) => problems[n] === undefined);
		}

		// let every movement end
		if (raf) for (let n = 0; n < 2; n++) raf.tick(raf.time + 100_000);
	}
}
`;

/** The source text of the programs, and of the objects in them. */
function source(/** @type {Program[]} */ programs) {
	const logs = model(programs);
	/** @type {Set<any>} */
	const used = new Set();
	const visit = (/** @type {any} */ v) => {
		if (v === null || typeof v !== 'object' || used.has(v)) return;
		if (!(v instanceof Date)) Object.values(v).forEach(visit);
		if (given.includes(v)) used.add(v);
	};
	visit(logs);
	for (const p of programs) visit(p.value);
	/** @type {Map<any, string>} */
	const names = new Map();
	const consts = [...used].map((v) => {
		const text = body(v, (x) => js(x, names));
		names.set(v, `v${names.size + 1}`);
		return `const ${names.get(v)} = ${text};\n`;
	});
	const text = programs.map((p, i) => {
		const log = logs[i].map((l) => `[\n${l.map((/** @type {any[]} */ e) => `\t\t\t\t${js(e, names)}`).join(',\n')}\n\t\t\t]`);
		return `\t{\n\t\tvalue: ${js(p.value, names)},\n\t\toptions: ${js(p.options)},\n\t\tlogs: [\n\t\t\t${log.join(',\n\t\t\t// or, with another order of the callbacks in a frame\n\t\t\t')}\n\t\t]\n\t}`;
	});
	return { consts: consts.join(''), given: `[${[...names.values()].join(', ')}]`, programs: `[\n${text.join(',\n')}\n]` };
}

// ---- comparison with the reference, bit for bit ---------------------------------------------------

const probes = source([...cases.flatMap((c) => c.programs), ...Array.from({ length: PROBES }, (_, i) => random(100 + i))]);
const PROBE = `import assert from 'node:assert/strict';
let callbacks = [];
const raf = {
	time: 0,
	tick(ms) {
		raf.time = ms;
		const list = callbacks;
		callbacks = [];
		for (const fn of list) fn(ms);
	}
};
globalThis.window = globalThis;
globalThis.matchMedia = () => Object.assign(new EventTarget(), { matches: false });
globalThis.requestAnimationFrame = (fn) => callbacks.push(fn);
Object.defineProperty(globalThis, 'performance', { value: { now: () => raf.time } });
const { Tween } = await import('svelte/motion');
${RUNNER.replace('export async', 'async')}
${probes.consts}
await run(${probes.programs}, ${probes.given}, { assert, raf, exact: true });
console.log('ok');`;
const probe = execFileSync(process.execPath, ['--conditions', 'browser', '--input-type=module', '-'], { cwd: ROOT, input: PROBE, encoding: 'utf8' }).trim();
if (probe !== 'ok') throw new Error('the comparison with the reference did not finish');

// ---- output ---------------------------------------------------------------------------------------

const HEAD = `// Generated by ${SCRIPT}. Do not edit: regenerate.\n`;

/** jsdom has no `window.matchMedia`, which svelte/motion calls when it is evaluated: the stub of the hand-written tests, since tests share a window. */
const MATCH_MEDIA = HEAD + fs.readFileSync(path.join(ROOT, 'tests/suite/21-stdlib-motion/spring-accessors/match-media.js'), 'utf8');

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const modes = c.modes ?? ['client'];
	const { consts, given, programs } = source(c.programs);
	files.set(`${c.name}/main.svelte.js`, `${HEAD}import './match-media.js';\nimport { Tween } from 'svelte/motion';\n\n${RUNNER}`);
	files.set(`${c.name}/match-media.js`, MATCH_MEDIA);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion09.lean, Annex D.10).
import { defineTest } from '#harness';

${consts}const given = ${given};

/**
 * Programs over one Tween; a String in the options names a function of main.svelte.js. An entry of a log is [operation, result, current, target, states of
 * the promises, calls of the functions of the options].
 */
const programs = ${programs};

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description}${modes.includes('server') ? '' : ' (client only: animation frames)'} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},
	test: ({ module, assert, raf }) => module.run(programs, given, { assert, raf })${modes.includes('server') ? ',\n\ttestServer: ({ module, assert }) => module.run(programs, given, { assert })' : ''}
});
`
	);
}

const existing = fs.existsSync(OUT) ? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name))) : [];
if (check) {
	const problems = existing.filter((f) => !files.has(f)).map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		if (!existing.includes(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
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
