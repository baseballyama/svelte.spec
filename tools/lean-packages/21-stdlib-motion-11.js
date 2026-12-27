#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-11) for the stores of `spring` and `tweened`
 * (sec-motion-legacy-stores) from the Lean models of SvelteStdlib/Pkg21StdlibMotion11*.lean: the commands `svelte-model spring-store`
 * and `svelte-model tweened-store`, which run `construct` and `step`, the functions that the theorems are about.
 *
 * Each test has one or more programs: a call of `spring` or `tweened`, and then calls of `set`, `update` and `subscribe`, assignments of the
 * properties, and animation frames. After every operation the test compares with the model: the result, the value of the store, the
 * values that each subscriber got, the calls of the functions given to `update` and in the options, and the state of every promise that
 * `set` and `update` returned. Numbers may differ by the tolerance of sec-stdlib-motion-conventions.
 *
 * The order of the callbacks in a frame is implementation-defined (Annex E). The model runs the programs of `tweened` with the creation
 * order and with the reverse one; where the results differ, a test accepts both. How often an easing or an interpolator is called with the same
 * argument in one frame, and how often a frame of `tweened` gives the subscribers an equal object, is not compared, because RunFrameTasks may run
 * twice in a frame (Annex E).
 *
 * Before it writes, the generator runs these programs and further random ones on the reference in a plain process and compares every
 * Number bit for bit, since the model computes in IEEE 754 double arithmetic.
 *
 * Left out: for `spring`, a `set` after an immediate one that has stopped a movement, before the next frame, whose outcome is
 * implementation-defined (Annex E); for `tweened`, a `set` while two movements are active, of which svelte 5.59.2 stops only the last (tests
 * 21-stdlib-motion/legacy-tweened-supersede-all and legacy-tweened-duration-zero-all). The generator fails if a case has one.
 *
 *   node tools/lean-packages/21-stdlib-motion-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model; PROBES (60) is the number of random programs per store that are only compared.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-21-stdlib-motion-11';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-11.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const PROBES = Number(process.env.PROBES ?? 60);
const check = process.argv.includes('--check');

/**
 * @typedef {any[]} Op ['set', value, options?], ['update', function, options?], ['read', property], ['assign', property, value],
 *   ['defaults', options], ['subscribe'], ['unsubscribe', subscriber], ['frame', time], ['at', time, ...op] (the clock has moved to this time
 *   since the last frame), ['together', op, ...] (no microtask runs between these)
 * @typedef {{ kind: 'spring' | 'tweened', value: any, options?: Record<string, any>, ops: Op[] }} Program
 *   (a String in the options of `tweened` names a function)
 * @typedef {{ name: string, spec: string[], description: string, modes?: string[], programs: Program[] }} Case
 */

// ---- values in the JSON form of the model ---------------------------------------------------------

/** A Number as in the commands: a special value, or [m, e] for m * 2 ** e with an integer m. */
function num(/** @type {number} */ x) {
	if (Object.is(x, -0)) return '-0';
	if (x === 0 || !Number.isFinite(x)) return String(x);
	let e = 0;
	while (!Number.isInteger(x)) (x *= 2), e--;
	while (!Number.isSafeInteger(x)) (x /= 2), e++;
	return [x, e];
}
const unnum = (/** @type {any} */ t) => (typeof t === 'string' ? Number(t) : Number(t[0]) * 2 ** t[1]);

/** The objects of the programs of `tweened`; the identity of an object is its index + 1. @type {object[]} */
const given = [];
function identity(/** @type {object} */ v) {
	const i = given.indexOf(v);
	return i < 0 ? given.push(v) : i + 1;
}

/** The model of `spring` has no identities, and its Arrays are JSON arrays. @returns {any} */
function enc(/** @type {any} */ v, /** @type {boolean} */ ids) {
	const id = () => (ids ? { id: identity(v) } : {});
	const go = (/** @type {any} */ x) => enc(x, ids);
	if (v === undefined) return { undef: true };
	if (typeof v === 'number') return { n: num(v) };
	if (v instanceof Date) return { date: num(v.getTime()), ...id() };
	// inner objects come first, so that the source text can refer to them
	if (Array.isArray(v)) return ids ? { arr: v.map(go), ...id() } : v.map(go);
	if (v !== null && typeof v === 'object') return { obj: Object.entries(v).map(([k, x]) => [k, go(x)]), ...id() };
	return v;
}
/** @returns {any} */
function dec(/** @type {any} */ v) {
	if (v === null || typeof v !== 'object') return v;
	if (Array.isArray(v)) return v.map(dec);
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

// ---- the models -----------------------------------------------------------------------------------

/** A program that a test cannot have: the operation with this index is excluded (see above). */
class Excluded extends Error {
	constructor(/** @type {Program} */ program, /** @type {number} */ index, /** @type {string} */ why) {
		super(`operation ${index} of ${JSON.stringify(program)}: ${why}`);
		this.index = index;
	}
}

/**
 * The input of a program, with the number of operations of the model for each operation: without `at`, `set` and `update` happen at the time of the
 * last frame. The microtasks of `spring` run after each operation.
 */
function input(/** @type {Program} */ p, reverse = false) {
	const ids = p.kind === 'tweened';
	const props = (/** @type {Record<string, any>} */ o = {}) =>
		Object.entries(o).map(([k, x]) => [k, ids && typeof x === 'string' ? { fn: x } : enc(x, ids)]);
	let now = 0;
	const one = (/** @type {Op} */ o) => {
		if (o[0] === 'at') now = o[1];
		const [op, ...args] = o[0] === 'at' ? o.slice(2) : o;
		if (op === 'set') return ['set', num(now), enc(args[0], ids), props(args[1])];
		if (op === 'update') return ['update', num(now), args[0], props(args[1])];
		if (op === 'assign') return ['assign', args[0], enc(args[1], ids)];
		if (op === 'defaults') return ['defaults', props(args[0])];
		if (op === 'frame') return ['frame', num((now = args[0]))];
		return [op, ...args];
	};
	const groups = p.ops.map((o) => [...(o[0] === 'together' ? o.slice(1) : [o]).map(one), ...(ids ? [] : [['micro']])]);
	return { sizes: groups.map((g) => g.length), json: { value: enc(p.value, ids), options: props(p.options), ops: groups.flat(), reverse } };
}

/** Without the calls of easing and interpolator functions that repeat an earlier one of the same operation. */
function once(/** @type {any[][]} */ calls) {
	const seen = new Set();
	return calls.filter((c) => {
		const key = JSON.stringify(c);
		if ((c[0] === 'easing' || c[0] === 'interpolator') && seen.has(key)) return false;
		return seen.add(key);
	});
}

/** The log of a program: [operation, result, value, values that the subscribers got, states of the promises, calls] for each operation. */
function logOf(/** @type {Program} */ p, /** @type {any} */ i, /** @type {any} */ out) {
	const entries = out.log.slice();
	const spring = p.kind === 'spring';
	/** @type {any} */
	let before = { active: [], stopping: false };
	return p.ops.map((op, j) => {
		/** @type {any[]} */
		const part = entries.splice(0, i.sizes[j]);
		for (const [n, l] of part.entries()) {
			const [name] = i.json.ops[i.sizes.slice(0, j).reduce((/** @type {number} */ a, /** @type {number} */ b) => a + b, 0) + n];
			if (l === 'throws') throw new Excluded(p, j, 'a callback throws');
			if (name === 'set' || name === 'update') {
				if (spring && before.stopping) throw new Excluded(p, j, 'a set after an immediate one that has stopped a movement');
				if (!spring && before.active.length > 1) throw new Excluded(p, j, 'a set while two movements are active');
			}
			before = l;
		}
		if (part.length !== i.sizes[j]) throw new Excluded(p, j, 'after a frame that throws');
		// the result of the last operation of a group
		const { out: result } = part[part.length - (spring ? 2 : 1)];
		const value = !result || typeof result !== 'object' ? (result ?? undefined) : 'value' in result ? dec(result.value) : 'promise' in result ? 'promise' : result.subscriber;
		const last = part[part.length - 1];
		const got = last.got.map((/** @type {any} */ _, /** @type {number} */ h) => part.flatMap((l) => (l.got[h] ?? []).map(dec)));
		const calls = part.flatMap((l) => [
			...l.asked.map((/** @type {any[]} */ [a, b]) => ['update', dec(a), dec(b)]),
			...(l.calls ?? [])
				.filter((/** @type {any[]} */ c) => c[1] !== 'linear' && c[1] !== 'GetInterpolator')
				.map((/** @type {any[]} */ [role, name, , ...args]) => [role, name, ...args.map((x) => (role === 'easing' || role === 'interpolator' ? unnum(x) : dec(x)))])
		]);
		return [op, value, dec(last.store), got, last.proms, once(calls)];
	});
}

/** Runs programs in the models; for each of them one or two logs (the orders of the callbacks in a frame). */
function model(/** @type {Program[]} */ programs) {
	/** @type {any[][]} */
	const result = programs.map(() => []);
	for (const kind of ['spring', 'tweened']) {
		for (const reverse of kind === 'spring' ? [false] : [false, true]) {
			const index = programs.flatMap((p, n) => (p.kind === kind ? [n] : []));
			const inputs = index.map((n) => input(programs[n], reverse));
			const text = execFileSync(BIN, [`${kind}-store`], { input: JSON.stringify(inputs.map((i) => i.json)), encoding: 'utf8', maxBuffer: 1 << 28 });
			const out = JSON.parse(text);
			if (out.error) throw new Error(out.error);
			index.forEach((n, m) => {
				const log = logOf(programs[n], inputs[m], out[m]);
				if (!result[n].some((l) => js(l) === js(log))) result[n].push(log);
			});
		}
	}
	return result;
}

// ---- cases ----------------------------------------------------------------------------------------

const SPRING = (/** @type {string[]} */ ...s) => s.map((s) => `lib.motion.legacy.spring.${s}`);
const TWEENED = (/** @type {string[]} */ ...s) => s.map((s) => `lib.motion.legacy.tweened.${s}`);
/** Frames at the given times. */
const frames = (/** @type {number[]} */ ...ts) => ts.map((t) => ['frame', t]);
/** `n` frames, 16 ms apart, the first at `t`. */
const many = (/** @type {number} */ n, /** @type {number} */ t) => frames(...Array.from({ length: n }, (_, i) => t + 16 * i));
const spring = (/** @type {any} */ value, /** @type {any} */ options, /** @type {any[]} */ ...ops) => /** @type {Program} */ ({ kind: 'spring', value, options, ops });
const tweened = (/** @type {any} */ value, /** @type {any} */ options, /** @type {any[]} */ ...ops) => /** @type {Program} */ ({ kind: 'tweened', value, options, ops });
const SUB = ['subscribe'];
/** Settles in a few frames. */
const quick = { stiffness: 0.5, damping: 0.9, precision: 1 };

/** @type {Case[]} */
const cases = [
	{
		name: 'spring-store',
		spec: SPRING('store'),
		description: 'subscribe calls the subscriber with the value before it returns, and then for each change until it is unsubscribed; a value that is the same is not a change, an object always is',
		programs: [
			spring(0, quick, SUB, ['set', 10], ...frames(16, 32), SUB, ...frames(48), ['unsubscribe', 0], ...frames(64), SUB, ['unsubscribe', 1], ['unsubscribe', 1], ...many(4, 80), ['unsubscribe', 2], ['set', 0], ...frames(200), SUB),
			// the same value again, in a frame and with an immediate set; NaN, the two zeros, a text, objects
			spring(5, undefined, SUB, ['set', 5], ...frames(16), ['set', 5, { hard: true }], ['set', NaN, { hard: true }], ['set', NaN, { hard: true }], ['set', 0, { hard: true }], ['set', -0, { hard: true }], SUB, ['set', 'a', { hard: true }], ['set', 'a', { hard: true }], ['set', null, { hard: true }], ['set', undefined]),
			spring([1, 2], quick, SUB, ['set', [1, 2]], ...frames(16, 32), ['set', { a: 1 }, { hard: true }], ['set', { a: 1 }, { hard: true }]),
			spring(undefined, undefined, SUB, ['set', undefined], ['set', 1])
		]
	},
	{
		name: 'spring-params',
		spec: SPRING('params'),
		description: 'stiffness, damping and precision have defaults, are used as given without clamping, and a change applies from the next frame',
		programs: [
			spring(0, undefined, SUB, ['read', 'stiffness'], ['read', 'damping'], ['read', 'precision'], ['set', 10], ...frames(16, 32)),
			spring(0, { stiffness: undefined, damping: -0.5, precision: -3 }, ['read', 'stiffness'], ['read', 'damping'], ['read', 'precision']),
			spring(0, { stiffness: 1.75, damping: 0.5 }, SUB, ['read', 'stiffness'], ['set', 10], ...frames(16, 32), ['assign', 'stiffness', -0.25], ['read', 'stiffness'], ...frames(48, 64)),
			spring(0, undefined, SUB, ['set', 10], ...frames(16), ['assign', 'stiffness', 0.5], ...frames(32), ['assign', 'damping', 0.1], ...frames(48, 64), ['assign', 'precision', 1000], ...frames(80, 96)),
			spring(0, undefined, SUB, ['assign', 'stiffness', 1], ['assign', 'damping', 3], ['set', 10])
		]
	},
	{
		name: 'spring-step',
		spec: SPRING('step'),
		description: 'Each frame computes the next value from the last two, the target and the time since the last frame, which is at most 1000 / 30 ms, until the store settles',
		programs: [
			spring(0, { stiffness: 0.2, damping: 0.4 }, SUB, ['at', 5, 'set', 100], ...frames(5, 21, 24.5, 200, 216), ['set', -50], ...frames(232, 248)),
			spring(0, quick, SUB, ['set', 10], ...many(4, 16), ['at', 500, 'set', 20], ...frames(510, 520)),
			spring({ a: 0, b: [10, new Date(1000)] }, { stiffness: 0.3, damping: 0.5 }, SUB, ['set', { a: 1, b: [0, new Date(2000)] }], ...frames(16, 32, 48))
		]
	},
	{
		name: 'spring-set-options',
		spec: SPRING('set-options'),
		description: 'set ignores the options instant and preserveMomentum of the class Spring',
		programs: [
			spring(0, undefined, SUB, ['set', 10, { instant: true }], ...frames(16, 32), ['set', 20, { preserveMomentum: 1000 }], ...frames(48, 64)),
			spring(0, { stiffness: 1, damping: 0.5 }, SUB, ['set', 10, { instant: true, preserveMomentum: 100 }], ...frames(16)),
			spring(0, { stiffness: 0.5, damping: 1 }, SUB, ['set', 10, { instant: true, hard: false, soft: 0 }], ...frames(16))
		]
	},
	{
		name: 'spring-immediate',
		spec: SPRING('immediate'),
		modes: ['client', 'server'],
		description: 'set changes the value at once and returns a resolved promise if the value is undefined or null, with the option hard, or if stiffness and damping are at least 1',
		programs: [
			spring(null, undefined, SUB, ['set', undefined], ['set', 7]),
			spring(0, undefined, SUB, ['set', 7, { hard: true }], ['set', 8, { hard: 'yes', soft: true }]),
			spring(0, { stiffness: 1, damping: 2 }, SUB, ['set', 7], ['set', 8, { hard: false }])
		]
	},
	{
		name: 'spring-immediate-stops',
		spec: SPRING('immediate', 'promise'),
		description: 'An immediate set while the store is moving stops the movement, whose promise is never settled; the next movement starts at rest',
		programs: [
			spring(0, undefined, SUB, ['set', 10], ...frames(16, 32), ['set', 3, { hard: true }], ...frames(48, 64), ['at', 70, 'set', 10], ...frames(80, 96)),
			spring(0, quick, SUB, ['set', 10], ...frames(16), ['assign', 'stiffness', 1], ['assign', 'damping', 1], ['set', 0], ...frames(32), ['set', 5], ...frames(48))
		]
	},
	{
		name: 'spring-soft',
		spec: SPRING('soft'),
		description: 'With the option soft, the inverse mass is 0 and recovers by 1 / (rate * 60) per frame, with the rate 0.5 for true and else its numeric value',
		programs: [
			...[true, 0.05, '0.1', 1e-3].map((soft) => spring(0, { stiffness: 0.4, damping: 0.3 }, SUB, ['set', 10, { soft }], ...frames(16, 32, 48, 64))),
			// during a movement, and what a further set without the option keeps
			spring(0, { stiffness: 0.4, damping: 0.3 }, SUB, ['set', 10], ...frames(16, 32), ['set', 0, { soft: 0.1 }], ...frames(48, 64), ['set', 10], ...frames(80, 96), ['set', 0, { soft: false }], ...frames(112), ['set', 5, { soft: true }], ...frames(128)),
			// an immediate set ignores the option: the next movement has the inverse mass 1, or goes on with the recovery that has begun
			spring(0, { stiffness: 0.4, damping: 0.3 }, SUB, ['set', 10, { hard: true, soft: true }], ['set', 0], ...frames(16, 32)),
			spring(null, { stiffness: 0.4, damping: 0.3 }, SUB, ['set', 10, { soft: true }], ['set', 0], ...frames(16, 32)),
			spring(0, { stiffness: 0.4, damping: 0.3 }, SUB, ['set', 10, { soft: 0.2 }], ...frames(16, 32), ['set', 5, { hard: true, soft: true }], ...frames(48), ['set', 0], ...frames(64, 80))
		]
	},
	{
		name: 'spring-update',
		spec: SPRING('update'),
		description: 'update calls its function with the target value and the current value and sets the result with the options; if the function throws, nothing changes',
		programs: [
			spring(1, quick, SUB, ['update', 'sum'], ...frames(16), ['update', 'past'], ...frames(32), ['update', 'throw'], ...frames(48), ['update', 'sum', { hard: true }], ...frames(64), ['update', 'sum', { soft: 0.1 }], ...frames(80, 96)),
			spring(2, undefined, SUB, ['set', 9, { hard: true }], ['update', 'past', { hard: true }])
		]
	},
	{
		name: 'spring-promise',
		spec: SPRING('promise'),
		description: 'The promise of set is resolved when the store has settled if no other set was called in the meantime, and else never settled',
		programs: [
			spring(0, quick, ['set', 10], ...many(5, 16), ['set', 0], ...many(5, 200)),
			spring(0, quick, ['set', 10], ...frames(16), ['set', 5], ['update', 'past'], ...many(3, 32)),
			// a set after the frame in which the store settles, before the microtasks run
			spring(0, { ...quick, precision: 1000 }, ['set', 10], ['together', ['frame', 16], ['set', 11]], ...frames(32, 48)),
			// only an immediate set follows, after the store has settled
			spring(0, quick, ['set', 10], ...many(5, 16), ['set', 0, { hard: true }])
		]
	},
	{
		name: 'tweened-store',
		spec: TWEENED('store'),
		description: 'subscribe calls the subscriber with the value before it returns, and then for each change until it is unsubscribed; a value that is the same is not a change, an object always is',
		programs: [
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(0, 20, 40), SUB, ...frames(60), ['unsubscribe', 0], ...frames(80), SUB, ['unsubscribe', 1], ['unsubscribe', 1], ...frames(101, 120), ['unsubscribe', 2], ['set', 0, { duration: 0 }], SUB),
			tweened(5, { duration: 0 }, SUB, ['set', 5], ['set', NaN], ['set', NaN], ['set', 0], ['set', -0], SUB, ['set', 'a'], ['set', 'a'], ['set', { a: 1 }], ['set', { a: 1 }], ['set', null], ['set', undefined]),
			tweened(undefined, undefined, SUB, ['set', undefined], ['set', 1])
		]
	},
	{
		name: 'tweened-frames',
		spec: TWEENED('frames'),
		description: 'A movement starts from the value in the first frame after the delay and gives the interpolated value for the eased time, with the options of set before the defaults',
		programs: [
			tweened(0, undefined, SUB, ['set', 100], ...frames(0, 100, 400, 401, 500)),
			tweened({ a: 1, b: ['x', 4] }, { duration: 100 }, SUB, ['set', { a: 3, b: ['y', 0] }], ...frames(50, 101)),
			tweened(0, { duration: 100, delay: 10, easing: 'square', interpolate: 'half' }, SUB, ['at', 5, 'set', 100], ...frames(14, 15, 65, 100, 115, 116)),
			tweened(0, { duration: 100, delay: 10, easing: 'square', interpolate: 'half' }, SUB, ['set', 100, { duration: 'distance', delay: 0, easing: 'invert', interpolate: 'triple' }], ...frames(9, 50, 101)),
			tweened(0, { duration: 50, easing: 'square' }, SUB, ['set', 100, { easing: undefined, duration: undefined }], ...frames(100, 400, 401)),
			// the object of the defaults is read at each set
			tweened(0, { duration: 100 }, SUB, ['defaults', { duration: 'fifty', easing: 'square' }], ['set', 100], ['defaults', { duration: 1000 }], ...frames(25, 51))
		]
	},
	{
		name: 'tweened-immediate',
		spec: TWEENED('immediate'),
		modes: ['client', 'server'],
		description: 'set changes the value at once and returns a resolved promise if the value is undefined or null, or if the duration is 0',
		programs: [
			tweened(null, { duration: 100 }, SUB, ['set', undefined], ['set', 7]),
			tweened(0, { duration: 0, delay: 50 }, SUB, ['set', 7], ['set', 8, { easing: 'square', interpolate: 'half' }]),
			tweened(0, undefined, SUB, ['set', 7, { duration: 0 }], ['set', 8, { duration: -0 }])
		]
	},
	{
		name: 'tweened-immediate-stops',
		spec: TWEENED('immediate'),
		description: 'A set with the duration 0 stops a movement that runs or waits for its delay, whose promise is never settled',
		programs: [
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(20), ['set', 3, { duration: 0 }], ...frames(40, 101, 120), ['set', 5], ...frames(150, 221)),
			tweened(0, { duration: 100, delay: 50 }, SUB, ['set', 10], ...frames(20), ['set', 3, { duration: 0 }], ...frames(60, 151, 170))
		]
	},
	{
		name: 'tweened-immediate-nullish',
		spec: TWEENED('immediate', 'promise'),
		description: 'A set while a movement has made the value null returns before the duration is read: also with the duration 0 it stops no movement, and the promise of the movement is resolved after its last frame',
		programs: [
			tweened(0, { duration: 100, interpolate: 'half' }, SUB, ['set', null], ...frames(20, 60), ['set', 5, { duration: 0 }], ...frames(80, 101, 120)),
			tweened(0, { duration: 100, interpolate: 'half' }, SUB, ['set', undefined], ...frames(60), ['set', 5], ...frames(80, 101))
		]
	},
	{
		name: 'tweened-update',
		spec: TWEENED('update'),
		description: 'update calls its function with the target value and the current value and sets the result with the options; if the function throws, nothing changes',
		programs: [
			tweened(1, { duration: 100 }, SUB, ['update', 'sum'], ...frames(20), ['update', 'past'], ...frames(40, 60), ['update', 'throw'], ...frames(80), ['update', 'sum', { duration: 0 }], ...frames(121), ['update', 'sum', { easing: 'square' }], ...frames(171, 222)),
			tweened(2, { duration: 0 }, SUB, ['set', 9], ['update', 'past'])
		]
	},
	{
		name: 'tweened-promise',
		spec: TWEENED('promise'),
		description: 'The promise of set is resolved after the last frame of its movement; a movement stops the one before it when it starts, after its delay, and the promise of a stopped one is never settled',
		programs: [
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(50, 100, 101), ['set', 0, { delay: 20 }], ...frames(120, 221, 222)),
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(50), ['set', 0, { duration: 30 }], ...frames(60, 81, 101, 120)),
			// during the delay the older movement goes on; it is stopped, or has ended, when the new one starts
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(20), ['set', 0, { delay: 40 }], ...frames(40, 59, 60, 110, 161)),
			tweened(0, { duration: 100 }, SUB, ['set', 10], ...frames(20), ['set', 0, { delay: 200 }], ...frames(90, 101, 219, 220, 321))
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
function random(/** @type {'spring' | 'tweened'} */ kind, /** @type {number} */ seed) {
	const r = rng(seed);
	const pick = (/** @type {any[]} */ xs) => xs[Math.floor(r() * xs.length)];
	const n = () => Math.round((r() * 200 - 100) * 100) / 100;
	const numbers = r() < 0.75;
	/** All values of a program have the same shape. */
	const value = () => (numbers ? n() : { a: n(), b: [new Date(Math.round(n() * 100)), n()] });
	const parameter = () => pick([0.15, 0.5, 0.8, 0.95, 1, 1.2, Math.round(r() * 1000) / 1000]);
	const springOptions = () => (r() < 0.6 ? undefined : pick([{ soft: true }, { soft: 0.1 }, { soft: r() }, { hard: true }, { instant: true }, { preserveMomentum: 100 }]));
	const tweenedOptions = () => {
		/** @type {Record<string, any>} */
		const o = {};
		if (r() < 0.6) o.duration = pick([0, 40, 100, 33.3, undefined, 'fifty', ...(numbers ? ['distance'] : [])]);
		if (r() < 0.4) o.delay = pick([0, 15, 40, 7.7, undefined]);
		if (r() < 0.4) o.easing = pick(['square', 'invert', 'twice', undefined]);
		if (r() < 0.3) o.interpolate = pick(['half', undefined]);
		return o;
	};
	const options = kind === 'spring' ? springOptions : tweenedOptions;
	/** @type {Op[]} */
	const ops = [SUB];
	let now = 0;
	const at = (/** @type {any[]} */ ...o) => ops.push(r() < 0.4 ? ['at', (now += pick([1, 5, 12.5])), ...o] : o);
	while (ops.length < 30) {
		const x = r();
		if (x < 0.75) ops.push(['frame', (now += pick([0, 1, 8, 16, 16.7, 25, 60]))]);
		else if (x < 0.87) at('set', value(), options());
		else if (x < 0.92 && numbers) at('update', pick(['sum', 'past']), options());
		else if (kind === 'spring') ops.push(['assign', pick(['stiffness', 'damping']), parameter()]);
		else ops.push(['defaults', tweenedOptions()]);
	}
	/** @type {Program} */
	const p = { kind, value: value(), options: kind === 'spring' ? { stiffness: parameter(), damping: parameter(), precision: pick([0.01, 1, 5]) } : tweenedOptions(), ops };
	// an excluded operation is left out
	for (;;) {
		try {
			model([p]);
			return p;
		} catch (e) {
			if (!(e instanceof Excluded)) throw e;
			p.ops.splice(e.index, 1);
		}
	}
}

for (const [kind, spec] of /** @type {const} */ ([
	['spring', SPRING('step', 'soft', 'params', 'immediate', 'promise')],
	['tweened', TWEENED('frames', 'immediate', 'update', 'promise')]
])) {
	cases.push({ name: `${kind}-random`, spec, description: `Random programs over one store of ${kind}`, programs: [1, 2, 3, 4].map((n) => random(kind, 1100 + n)) });
}

// ---- the program that runs them -------------------------------------------------------------------

const RUNNER = `/** The functions that the options of a program of \`tweened\` name (the function \`userFn\` of the Lean model). */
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

/** The functions that a program gives to \`update\` (the function \`updates\` of the Lean model). */
const UPDATES = {
	sum: (target, value) => target + value,
	past: (target, value) => 2 * target - value,
	throw: () => {
		throw 'threw';
	}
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

/**
 * Runs the programs: after each operation, its result, the value of the store, what the subscribers got, the states of the promises, and the calls
 * of the functions of the options and of \`update\`. A program with two logs may do as either of them, throughout.
 */
export async function run(programs, given, { assert, raf, exact = false }) {
	for (const [i, { kind, value, options, logs }] of programs.entries()) {
		raf?.tick(0);
		let calls = [];
		/** The options of tweened with functions that log their calls. */
		const logging = (o) =>
			Object.fromEntries(
				Object.entries(o).map(([role, name]) => {
					if (kind === 'spring' || typeof name !== 'string') return [role, name];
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
		const create = kind === 'spring' ? spring : tweened;
		const store = own ? create(value, own) : create(value);
		const states = [];
		/** the promises that were resolved when set returned */
		const immediate = new Set();
		/** what each subscriber got in the operation */
		let got = [];
		const unsubscribers = [];
		const track = (promise) => {
			const d = states.push('pending') - 1;
			let late = false;
			promise.then(
				() => {
					states[d] = 'fulfilled';
					if (!late) immediate.add(d);
				},
				() => (states[d] = 'rejected')
			);
			queueMicrotask(() => (late = true));
			return 'promise';
		};

		const operations = {
			set: (value, options) => track(store.set(value, ...(options ? [logging(options)] : []))),
			update(name, options) {
				const fn = (...args) => {
					calls.push(['update', ...args]);
					return UPDATES[name](...args);
				};
				try {
					return track(store.update(fn, ...(options ? [logging(options)] : [])));
				} catch (e) {
					if (e === 'threw') return e;
					throw e;
				}
			},
			read: (property) => store[property],
			assign(property, value) {
				store[property] = value;
			},
			// changes the object that tweened got
			defaults(options) {
				for (const key of Object.keys(own)) delete own[key];
				Object.assign(own, logging(options));
			},
			subscribe() {
				const h = got.push([]) - 1;
				unsubscribers.push(store.subscribe((value) => got[h].push(value)));
				return h;
			},
			unsubscribe: (h) => unsubscribers[h](),
			frame(time) {
				raf.tick(time);
			},
			// an operation between two frames
			at(time, op, ...args) {
				raf.time = time;
				return operations[op](...args);
			},
			// operations without microtasks between them
			together: (...ops) => ops.map(([op, ...args]) => operations[op](...args)).at(-1)
		};

		let alive = logs;
		for (const j of logs[0].keys()) {
			const [op, ...args] = alive[0][j][0];
			calls = [];
			got = got.map(() => []);
			const count = states.length;
			const result = operations[op](...args);
			const actual = { result, value: get(store) };
			for (let n = 0; n < 5; n++) await null;
			actual.promises = states.slice();
			// a function may be called again with the same argument when the host runs the frame tasks twice in a frame
			actual.calls = calls.filter(
				(c, m) => !['easing', 'interpolator'].includes(c[0]) || !calls.slice(0, m).some((d) => same(c, d, [], true))
			);
			// for the same reason a frame of \`tweened\` may write an equal object again, which subscribers get since an object is always a change
			const written = (lists) =>
				kind === 'spring' || op !== 'frame'
					? lists
					: lists.map((list) => list.filter((v, m) => m === 0 || v === null || typeof v !== 'object' || !same(v, list[m - 1], [], true)));
			actual.got = written(got);
			const problem = (log) => {
				const [, result, value, got, promises, calls] = log[j];
				const expected = { result, value, got: written(got), promises, calls };
				for (const what in expected) {
					if (!same(actual[what], expected[what], given, exact)) {
						return \`\${what} is \${JSON.stringify(actual[what])}, not \${JSON.stringify(expected[what])}\`;
					}
				}
				if (states.length > count && promises.at(-1) === 'fulfilled' && !immediate.has(states.length - 1)) return 'the promise is not resolved when set returns';
			};
			const problems = alive.map(problem);
			assert.ok(problems.includes(undefined), \`program \${i}, operation \${j} (\${op} \${JSON.stringify(args)}): \${problems.join('; or ')}\`);
			alive = alive.filter((_, n) => problems[n] === undefined);
		}

		// let every movement end
		if (raf) {
			raf.tick(raf.time + 100_000);
			if (kind === 'spring') store.set(0, { hard: true });
			raf.tick(raf.time + 100_000);
		}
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
		return `\t{\n\t\tkind: '${p.kind}',\n\t\tvalue: ${js(p.value, names)},\n\t\toptions: ${js(p.options)},\n\t\tlogs: [\n\t\t\t${log.join(',\n\t\t\t// or, with another order of the callbacks in a frame\n\t\t\t')}\n\t\t]\n\t}`;
	});
	return { consts: consts.join(''), given: `[${[...names.values()].join(', ')}]`, programs: `[\n${text.join(',\n')}\n]` };
}

// ---- comparison with the reference, bit for bit ---------------------------------------------------

const seeds = Array.from({ length: PROBES }, (_, i) => 100 + i);
const probes = source([...cases.flatMap((c) => c.programs), ...seeds.map((s) => random('spring', s)), ...seeds.map((s) => random('tweened', s))]);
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
const { spring, tweened } = await import('svelte/motion');
const { get } = await import('svelte/store');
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
	files.set(`${c.name}/main.svelte.js`, `${HEAD}import './match-media.js';\nimport { spring, tweened } from 'svelte/motion';\nimport { get } from 'svelte/store';\n\n${RUNNER}`);
	files.set(`${c.name}/match-media.js`, MATCH_MEDIA);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion11${c.name.startsWith('tweened') ? 'Tweened' : ''}.lean, Annex D.10).
import { defineTest } from '#harness';

${consts}const given = ${given};

/**
 * Programs over one store; a String in the options of \`tweened\` and in \`update\` names a function of main.svelte.js. An entry of a log is [operation, result,
 * value of the store, values that each subscriber got, states of the promises, calls of the functions of the options and of \`update\`].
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
