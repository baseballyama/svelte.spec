#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-07) for the class `Spring` (sec-spring) from the
 * Lean model of SvelteStdlib/Pkg21StdlibMotion07*.lean: the command `svelte-model spring-class`, which runs `construct` and
 * `step`, the functions that the theorems are about.
 *
 * Each test has one or more programs: a constructor call, and then calls of `set`, reads and assignments of the accessors,
 * animation frames and microtasks. After every operation the test compares its result, `current` and `target` with the
 * model, after a `set` the properties that it read from its options, and after the microtasks the state of every promise that `set`
 * returned. It also compares the accessor properties of `Spring.prototype` with the table of the model. Numbers may differ by the tolerance of
 * sec-stdlib-motion-conventions while the spring moves; a spring that does not move has exactly the expected value.
 *
 * Before it writes, the generator runs these programs and 60 further random ones on the reference in a plain process and
 * compares every Number bit for bit, since the model computes in IEEE 754 double arithmetic.
 *
 * Two things are left out, because svelte 5.59.2 differs from the specification or the specification leaves them open:
 * a `preserveMomentum` that changes the momentum while the spring moves (sec-annex-f-spring-momentum), and a `set` that
 * starts an animation after an instant one without a frame between them (Annex E, sec-frame-tasks).
 *
 *   node tools/lean-packages/21-stdlib-motion-07.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model; PROBES (60) is the number of random programs that are only compared.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-21-stdlib-motion-07';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-07.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const PROBES = Number(process.env.PROBES ?? 60);
const check = process.argv.includes('--check');

/**
 * @typedef {any[]} Op ['set', value, options?], ['assign', property, value], ['read', property], ['frame', time], ['micro'],
 *   ['at', time, ...op] (the clock has moved to this time since the last frame)
 * @typedef {{ value: any, options?: any, ops: Op[] }} Program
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

/** @returns {any} */
function enc(/** @type {any} */ v) {
	if (v === undefined) return { undef: true };
	if (typeof v === 'number') return { n: num(v) };
	if (typeof v === 'function') return { fn: 'fn' };
	if (v instanceof Date) return { date: num(v.getTime()) };
	if (Array.isArray(v)) return v.map(enc);
	if (v !== null && typeof v === 'object') return { obj: Object.entries(v).map(([k, x]) => [k, enc(x)]) };
	return v;
}
/** @returns {any} */
function dec(/** @type {any} */ v) {
	if (Array.isArray(v)) return v.map(dec);
	if (v === null || typeof v !== 'object') return v;
	if ('n' in v) return unnum(v.n);
	if ('date' in v) return new Date(unnum(v.date));
	if ('obj' in v) return Object.fromEntries(v.obj.map((/** @type {[string, any]} */ [k, x]) => [k, dec(x)]));
	return undefined;
}

/** The source text of a value. @returns {string} */
function js(/** @type {any} */ v) {
	if (Object.is(v, -0)) return '-0';
	if (v === undefined || v === null || typeof v === 'number' || typeof v === 'boolean') return String(v);
	if (typeof v === 'function') return '() => 1';
	if (v instanceof Date) return `new Date(${v.getTime()})`;
	if (Array.isArray(v)) return `[${v.map(js).join(', ')}]`;
	if (typeof v === 'object') return Object.keys(v).length ? `{ ${Object.entries(v).map(([k, x]) => `${k}: ${js(x)}`).join(', ')} }` : '{}';
	return JSON.stringify(v);
}

// ---- the model ------------------------------------------------------------------------------------

const props = (/** @type {any} */ o) => (o === null ? null : enc(o).obj);

/** The input of a program: without `at`, `set` and the assignments happen at the time of the last frame. */
function input(/** @type {Program} */ p) {
	let now = 0;
	const ops = p.ops.map((o) => {
		if (o[0] === 'at') now = o[1];
		const [op, ...args] = o[0] === 'at' ? o.slice(2) : o;
		if (op === 'set') return ['set', num(now), enc(args[0]), ...(args.length > 1 && args[1] !== undefined ? [props(args[1])] : [])];
		if (op === 'assign') return ['assign', args[0], num(now), enc(args[1])];
		if (op === 'frame') return ['frame', num((now = args[0]))];
		return [op, ...args];
	});
	return { value: enc(p.value), ...(p.options === undefined ? {} : { options: props(p.options) }), ops };
}

/** Runs programs in the model; for each operation: [operation, result, current, target, moving, promises?]. */
function model(/** @type {Program[]} */ programs) {
	const out = JSON.parse(execFileSync(BIN, ['spring-class'], { input: JSON.stringify(programs.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return programs.map((p, i) => {
		if (out[i] === 'TypeError') return 'TypeError';
		return out[i].log.map((/** @type {any} */ l, /** @type {number} */ j) => {
			if (l.out === 'shape') throw new Error('a program whose target has another shape than the current value');
			const result = l.out && typeof l.out === 'object' ? ('value' in l.out ? dec(l.out.value) : 'promise') : (l.out ?? undefined);
			const op = p.ops[j][0] === 'at' ? p.ops[j][2] : p.ops[j][0];
			return [p.ops[j], result, dec(l.current), dec(l.target), l.moving, ...(op === 'micro' ? [l.proms] : op === 'set' ? [l.reads] : [])];
		});
	});
}

/** The accessors of the specification: [property, whether it has a setter]. */
const ACCESSORS = JSON.parse(execFileSync(BIN, ['spring-class'], { input: '"accessors"', encoding: 'utf8' }));

// ---- cases ----------------------------------------------------------------------------------------

const LIB = (/** @type {string} */ s) => `lib.motion.spring.${s}`;
const PROPERTIES = ['current', 'target', 'stiffness', 'damping', 'precision'];
const reads = PROPERTIES.map((p) => ['read', p]);
const params = reads.slice(2);
/** Frames at the given times. */
const frames = (/** @type {number[]} */ ...ts) => ts.map((t) => ['frame', t]);
/** Frames every `dt` ms, from the time after `from`. */
const every = (/** @type {number} */ from, /** @type {number} */ n, dt = 16) => Array.from({ length: n }, (_, i) => ['frame', from + (i + 1) * dt]);
const both = ['client', 'server'];
/** Settles soon. */
const soft = { stiffness: 0.3, damping: 0.7, precision: 0.5 };

/** @type {Case[]} */
const cases = [
	{
		name: 'defaults',
		spec: [LIB('defaults'), LIB('options')],
		modes: both,
		description: 'A new Spring without options, or with options that are no Numbers, has the value as current and target and the default parameters',
		programs: [
			{ value: 5, ops: reads },
			{ value: { a: [1, 'x'] }, ops: reads },
			{ value: undefined, options: {}, ops: reads },
			{ value: null, options: { stiffness: '0.5', damping: null, precision: true }, ops: reads },
			{ value: 'text', options: { stiffness: undefined, damping: new Date(1), precision: () => 1, hard: true }, ops: reads },
			{ value: new Date(7), options: { stiffness: false, damping: [0.5], precision: {} }, ops: reads }
		]
	},
	{
		name: 'options',
		spec: [LIB('options')],
		modes: both,
		description: 'Number options are used, stiffness and damping clamped to the interval from 0 to 1 and precision as it is; null options throw',
		programs: [
			{ value: 0, options: { stiffness: 2, damping: -1, precision: 5 }, ops: reads },
			{ value: 0, options: { stiffness: -0.5, damping: 1.5, precision: -2 }, ops: reads },
			{ value: 0, options: { stiffness: 0.3, damping: 1, precision: 0 }, ops: reads },
			{ value: 0, options: { stiffness: 0, damping: 0.4, precision: Infinity }, ops: reads },
			{ value: 0, options: { stiffness: Infinity, damping: -Infinity, precision: NaN }, ops: reads },
			{ value: 0, options: { stiffness: NaN, damping: 5e-324, precision: '1' }, ops: reads },
			{ value: 0, options: null, ops: [] }
		]
	},
	{
		name: 'accessors',
		spec: [LIB('accessors')],
		modes: both,
		description: 'Assignments of stiffness and damping store the value converted to a Number and clamped, assignments of precision the value as given',
		programs: [
			{
				value: 0,
				ops: [
					...[3, -2, 0.25, '0.5', '7', null, true, 'x'].flatMap((v) => [['assign', 'stiffness', v], ['read', 'stiffness'], ['read', 'damping']]),
					...[-0.1, 1.0001, 0, 0.75, false, undefined, '0.125'].flatMap((v) => [['assign', 'damping', v], ['read', 'damping'], ['read', 'stiffness']]),
					...[100, -1, NaN, '0.5', null, undefined].flatMap((v) => [['assign', 'precision', v], ...params])
				]
			}
		]
	},
	{
		name: 'current-readonly',
		spec: [LIB('current-readonly')],
		description: 'An assignment of current throws a TypeError and changes neither the value nor the animation (client only: animation frames)',
		programs: [{ value: 1, ops: [['assign', 'current', 2], ['read', 'current'], ['set', 50], ...every(0, 2), ['assign', 'current', 7], ['read', 'current'], ...every(32, 2), ['micro']] }]
	},
	{
		name: 'target-setter',
		spec: [LIB('target-setter'), LIB('promise-reject')],
		description: 'An assignment of target acts as set without options: at rest, while the spring moves, and on the promise of the previous set (client only: animation frames)',
		programs: [
			{ value: 0, options: soft, ops: [['assign', 'target', 10], ['read', 'target'], ...every(0, 3), ['set', -5], ['assign', 'target', 3], ['micro'], ...every(48, 30), ['micro']] },
			{ value: undefined, ops: [['assign', 'target', 4], ...every(0, 1), ['assign', 'target', 9], ...every(16, 2)] }
		]
	},
	{
		name: 'set-options',
		spec: [LIB('set-options'), LIB('set-target')],
		description: 'set reads only instant and preserveMomentum: hard, soft, null, and stiffness and damping 1 do not change current before the next frame (client only: animation frames)',
		programs: [
			...[null, { hard: true }, { soft: true, hard: 1 }, { soft: 0.1 }, { instant: 0, preserveMomentum: '' }].map((o) => ({ value: 2, ops: [['set', 10, o], ['read', 'current'], ...every(0, 3), ['set', -4, o], ...every(48, 2)] })),
			{ value: 2, options: { stiffness: 1, damping: 1 }, ops: [['set', 10], ['read', 'current'], ...every(0, 3), ['micro']] }
		]
	},
	{
		name: 'instant',
		spec: [LIB('instant'), LIB('set-target'), LIB('promise-reject')],
		description: 'An instant set changes target and current synchronously, stops the animation and returns a fulfilled promise, whatever else the options are (client only: animation frames)',
		programs: [
			{ value: 0, ops: [['set', 30, { instant: true }], ['micro'], ...every(0, 2), ['set', 100], ...every(32, 3), ['set', 7, { instant: 1, hard: false }], ['micro'], ...every(80, 3), ['set', 8], ...every(128, 2), ['micro']] },
			{ value: [1, 2], ops: [['set', [5, 6], { instant: 'yes', preserveMomentum: 500 }], ...every(0, 1), ['set', [9, 9]], ...every(16, 3)] }
		]
	},
	{
		name: 'step',
		spec: [LIB('step'), LIB('dt-clamp'), LIB('options'), LIB('settle')],
		description: 'Frames at irregular times: the time step comes from the previous frame, or from the set that started the animation, and is at most 1000 / 30 ms (client only: animation frames)',
		programs: [
			{ value: 0, ops: [...frames(100), ['set', 100], ...frames(107, 130.5, 131, 164.25, 198, 1198, 1214, 1247.3, 1300), ['micro']] },
			{ value: 0, ops: [...frames(100), ['at', 110, 'set', 100], ...frames(116, 132), ['at', 140, 'set', 5, { instant: true }], ...frames(148), ['at', 1000, 'assign', 'target', 60], ...frames(1002, 1016)] },
			{ value: 0, options: { stiffness: 0.9, damping: 0.05, precision: 0.001 }, ops: [['set', -3], ...frames(500, 501, 502, 535.3, 568.6, 5000)] },
			{ value: { x: 1, y: [2, new Date(1000)] }, options: { stiffness: 0.4, precision: 2 }, ops: [['set', { x: 4, y: [-20, new Date(2000)] }], ...frames(16, 20, 80, 96)] },
			{ value: 3, options: { stiffness: 0.5, damping: 1, precision: 0.1 }, ops: [['set', 4], ...every(0, 12), ...frames(400), ['set', 5], ...frames(410, 426), ['micro']] }
		]
	},
	{
		name: 'dt-zero',
		spec: [LIB('dt-zero'), LIB('step')],
		description: 'A frame at the time of the previous frame, or of the set that started the animation, does not move the value unless it settles, and ends the velocity (client only: animation frames)',
		programs: [
			{ value: 1, ops: [['set', 10], ...frames(0, 16, 16, 16, 32, 32, 48)] },
			{ value: [0, 5], ops: [['set', [10, 5]], ...frames(16, 32, 32, 48)] },
			{ value: 0, options: { precision: 2 }, ops: [['set', 1.5], ...frames(0), ['micro'], ...frames(16)] },
			{ value: 0, options: { precision: 0 }, ops: [['set', 1], ...frames(0, 16, 16)] }
		]
	},
	{
		name: 'continue',
		spec: [LIB('continue'), LIB('set-target')],
		description: 'A set while the spring moves keeps the velocity and the time of the previous frame (client only: animation frames)',
		programs: [
			{ value: 0, ops: [['set', 100], ...frames(16, 32, 40), ['set', -100], ['read', 'target'], ...frames(61), ['set', 20], ['set', 0, { soft: 1 }], ...frames(70, 90, 110), ['at', 119, 'set', 60], ...frames(122), ['at', 137, 'assign', 'target', 10], ...frames(138, 154)] },
			{ value: 0, ops: [['set', 100], ['set', 50], ...frames(16, 33), ['assign', 'target', 0], ...frames(50, 66)] }
		]
	},
	{
		name: 'live-params',
		spec: [LIB('live-params'), LIB('accessors')],
		description: 'Assignments of stiffness, damping and precision while the spring moves apply from the next frame (client only: animation frames)',
		programs: [
			{
				value: 0,
				ops: [['set', 100], ...every(0, 3), ['assign', 'stiffness', 0.9], ...every(48, 2), ['assign', 'damping', 0.1], ...every(80, 2), ['assign', 'damping', 5], ['assign', 'damping', 0.5], ['assign', 'stiffness', -1], ...every(112, 2)]
			},
			{ value: 0, ops: [['set', 10], ...every(0, 3), ['assign', 'precision', 50], ...every(48, 1), ['micro'], ['assign', 'precision', '0.5'], ['set', 11], ...every(64, 20), ['micro']] }
		]
	},
	{
		name: 'promise',
		spec: [LIB('promise'), LIB('promise-reject')],
		description: 'The promise of the last set is fulfilled after the frame that settles, those of the sets before it are rejected, and a settled promise stays (client only: animation frames)',
		programs: [
			{ value: 0, options: soft, ops: [['set', 1], ['micro'], ...every(0, 4), ['micro'], ['set', 2], ['micro'], ...every(64, 20), ['micro'], ['set', 3, { instant: true }], ['micro'], ...every(384, 1), ['set', 4], ['micro']] },
			// the set comes after the frame that settles, but before the microtasks
			{ value: 0, options: { precision: 1000 }, ops: [['set', 1], ...frames(16), ['set', 2], ['micro'], ...frames(32), ['set', 3, { instant: true }], ['micro']] },
			{ value: 0, options: { precision: 1000 }, ops: [['set', 1], ...frames(16), ['assign', 'stiffness', 1], ['micro'], ['set', 2], ['micro'], ...frames(32), ['micro']] }
		]
	},
	{
		name: 'momentum',
		spec: [LIB('momentum')],
		description: 'preserveMomentum makes the inverse mass 0, which recovers by 1000 / (m * 60) in each frame, on a spring at rest after a movement and, with the same momentum, on a moving one (client only: animation frames)',
		programs: [
			{ value: 0, options: { precision: 40 }, ops: [['set', 100], ...every(0, 12), ['assign', 'precision', 0.01], ['set', 0, { preserveMomentum: 200 }], ...every(192, 16)] },
			{ value: 0, ops: [['set', 100, { preserveMomentum: 150 }], ...every(0, 6), ['set', -100, { preserveMomentum: 150 }], ...every(96, 14)] },
			{ value: 0, ops: [['set', 10, { preserveMomentum: true }], ...every(0, 2)] },
			{ value: 0, ops: [['set', 10, { preserveMomentum: '100', instant: null }], ...every(0, 9)] }
		]
	},
	{
		name: 'momentum-persist',
		spec: [LIB('momentum-persist'), LIB('momentum')],
		description: 'The momentum and the inverse mass are kept by an instant set and by later sets without preserveMomentum (client only: animation frames)',
		programs: [
			{ value: 0, ops: [['set', 100, { preserveMomentum: 200 }], ...every(0, 3), ['set', 0, { instant: true, preserveMomentum: 5 }], ...every(48, 1), ['set', 100], ...every(64, 14)] },
			{ value: 0, ops: [['set', 100, { preserveMomentum: 300 }], ...every(0, 3), ['set', 50], ...every(48, 3), ['set', 1, { instant: true }], ...every(96, 5), ['set', 100, null], ...every(176, 14)] }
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
	const kind = r();
	/** All values of a program have the same shape. */
	const value = () => (kind < 0.7 ? n() : kind < 0.85 ? [n(), n()] : { a: n(), b: [new Date(Math.round(n() * 100)), n()] });
	const unit = () => Math.round(r() * 100) / 100;
	// a later `preserveMomentum` has the momentum of the first set, so that the reference recovers at the rate of the specification
	const momentum = r() < 0.4 ? pick([50, 120, 400]) : 0;
	/** @type {Op[]} */
	const ops = [['set', value(), ...(momentum ? [{ preserveMomentum: momentum }] : [])]];
	let now = 0;
	const frame = () => ops.push(['frame', (now += pick([0, 1, 8, 16, 16, 16.7, 16, 33, 40, 300]))]);
	/** An operation, sometimes at a time between two frames. */
	const op = (/** @type {any[]} */ ...o) => ops.push(r() < 0.4 ? ['at', (now += pick([1, 5, 12])), ...o] : o);
	while (ops.length < 40) {
		const x = r();
		if (x < 0.62) frame();
		else if (x < 0.7) op('set', value(), ...(momentum && r() < 0.5 ? [{ preserveMomentum: momentum }] : []));
		else if (x < 0.74) ops.push(['set', value(), { instant: true }]), frame();
		else if (x < 0.78) op('assign', 'target', value());
		else if (x < 0.82) ops.push(['assign', 'stiffness', pick([unit(), 2])]);
		else if (x < 0.86) ops.push(['assign', 'damping', pick([unit(), -1])]);
		else if (x < 0.9) ops.push(['assign', 'precision', pick([0.01, 1, 30, 300])]);
		else ops.push(['micro']);
	}
	ops.push(['micro']);
	return { value: value(), options: pick([undefined, { stiffness: unit(), damping: unit(), precision: pick([0.01, 5, 60]) }]), ops };
}

cases.push({
	name: 'random',
	spec: ['step', 'continue', 'live-params', 'promise', 'promise-reject', 'momentum-persist', 'instant', 'dt-zero', 'dt-clamp'].map(LIB),
	description: 'Random programs over one Spring (client only: animation frames)',
	programs: [1, 2, 3, 4, 5, 6].map((i) => random(7000 + i))
});

// ---- the program that runs them -------------------------------------------------------------------

/** Used by the tests and by the comparison with the reference; `exact` compares the Numbers bit for bit. */
const RUNNER = `/** Whether two values are equal; Numbers may differ by the tolerance of the specification unless \`exact\` is true. */
function same(actual, expected, exact) {
	if (typeof expected === 'number' && typeof actual === 'number') {
		if (Object.is(actual, expected) || (!exact && actual === expected)) return true;
		return !exact && Number.isFinite(expected) && Math.abs(actual - expected) <= 1e-9 * Math.max(1, Math.abs(expected));
	}
	if (expected instanceof Date) return actual instanceof Date && Object.is(actual.getTime(), expected.getTime());
	if (typeof expected === 'function') return typeof actual === 'function';
	if (expected === null || typeof expected !== 'object') return actual === expected;
	if (actual === null || typeof actual !== 'object' || Array.isArray(actual) !== Array.isArray(expected)) return false;
	const keys = Object.keys(expected);
	return keys.length === Object.keys(actual).length && keys.every((k) => k in actual && same(actual[k], expected[k], exact));
}

/** The accessor properties of Spring.prototype, and whether they have a setter. */
const accessors = ${JSON.stringify(ACCESSORS)};

/**
 * Runs the programs: after each operation, its result, current, target, the options that a set reads, and (after microtasks) the
 * states of the promises. The promise of a set that leaves the spring at rest has to be fulfilled when set returns.
 */
export async function run(programs, { assert, raf, exact = false }) {
	for (const [name, setter] of accessors) {
		const property = Object.getOwnPropertyDescriptor(Spring.prototype, name);
		assert.equal(typeof property?.get, 'function', \`the getter of \${name}\`);
		assert.equal(typeof property?.set, setter ? 'function' : 'undefined', \`the setter of \${name}\`);
	}
	for (const [i, { value, options, log }] of programs.entries()) {
		if (log === 'TypeError') {
			assert.throws(() => new Spring(value, options), TypeError, \`program \${i}\`);
			continue;
		}
		raf?.tick(0);
		const spring = options === undefined ? new Spring(value) : new Spring(value, options);
		const states = [];
		/** the options that the last set read */
		let reads = new Set();
		/** the promises that have to be fulfilled already */
		const immediate = new Set();

		const operations = {
			set(value, ...rest) {
				const d = states.push('pending') - 1;
				let late = false;
				reads = new Set();
				const read = (o, key) => (reads.add(key), o[key]);
				const options = rest.map((o) => (o === null || typeof o !== 'object' ? o : new Proxy(o, { get: read })));
				spring.set(value, ...options).then(
					() => (states[d] = late && immediate.has(d) ? 'fulfilled too late' : 'fulfilled'),
					(e) => (states[d] = e instanceof Error ? 'rejected' : 'rejected without an Error')
				);
				queueMicrotask(() => (late = true));
				return 'promise';
			},
			assign(property, v) {
				// the promise of a set by the target setter is not accessible
				if (property === 'target') states.push(null);
				try {
					spring[property] = v;
				} catch (e) {
					if (e instanceof TypeError) return 'TypeError';
					throw e;
				}
			},
			read: (property) => spring[property],
			frame(time) {
				raf.tick(time);
			},
			// an operation between two frames
			at(time, op, ...args) {
				raf.time = time;
				return operations[op](...args);
			},
			micro: () => new Promise((fulfil) => setTimeout(fulfil, 0))
		};

		for (const [j, [[op, ...args], result, current, target, moving, extra]] of log.entries()) {
			const at = \`program \${i}, operation \${j} (\${op} \${JSON.stringify(args)})\`;
			const actual = op === 'micro' ? await operations.micro() : operations[op](...args);
			const check = (what, a, b, e) => assert.ok(same(a, b, e), \`\${at}: \${what} is \${JSON.stringify(a)}, not \${JSON.stringify(b)}\`);
			check('the result', actual, result, true);
			check('current', spring.current, current, exact || !moving);
			check('target', spring.target, target, true);
			if (op === 'micro') assert.deepEqual(states.map((s, d) => s ?? extra[d]), extra, at);
			else if (extra) {
				assert.deepEqual([...reads], extra, \`\${at}: the options that are read\`);
				if (!moving) immediate.add(states.length - 1);
			}
		}

		// stop the animation, and let the pending frame pass
		if (raf) {
			spring.set(0, { instant: true });
			raf.tick(raf.time);
		}
	}
}
`;

const source = (/** @type {Program[]} */ programs) => {
	const logs = model(programs);
	return `[\n${programs
		.map((p, i) => {
			const log = typeof logs[i] === 'string' ? js(logs[i]) : `[\n${logs[i].map((/** @type {any[]} */ l) => `\t\t\t${js(l)}`).join(',\n')}\n\t\t]`;
			return `\t{\n\t\tvalue: ${js(p.value)},\n\t\toptions: ${js(p.options)},\n\t\tlog: ${log}\n\t}`;
		})
		.join(',\n')}\n]`;
};

// ---- comparison with the reference, bit for bit ---------------------------------------------------

/** The velocity overflows, and a frame at the time of the previous one gives NaN (sec-springstep). */
const overflow = { value: 0, options: { stiffness: 1, damping: 0 }, ops: [['set', 1e308], ['frame', 16], ['frame', 16]] };
const probes = [overflow, ...cases.flatMap((c) => c.programs), ...Array.from({ length: PROBES }, (_, i) => random(100 + i))];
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
const { Spring } = await import('svelte/motion');
${RUNNER.replace('export async', 'async')}
await run(${source(probes)}, { assert, raf, exact: true });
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
	files.set(`${c.name}/main.svelte.js`, `${HEAD}import './match-media.js';\nimport { Spring } from 'svelte/motion';\n\n${RUNNER}`);
	files.set(`${c.name}/match-media.js`, MATCH_MEDIA);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion07.lean, Annex D.10).
import { defineTest } from '#harness';

/** Programs over one Spring; an entry of a log is [operation, result, current, target, whether the spring moves, states of the promises or the options that are read]. */
const programs = ${source(c.programs)};

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(modes)},
	test: ({ module, assert, raf }) => module.run(programs, { assert, raf })${modes.includes('server') ? ',\n\ttestServer: ({ module, assert }) => module.run(programs, { assert })' : ''}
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
