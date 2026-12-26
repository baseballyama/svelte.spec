#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-08) for the values that the class `Spring` animates
 * (sec-springstep, sec-spring-requirements) from the Lean model of SvelteStdlib/Pkg21StdlibMotion08*.lean: the command
 * `svelte-model spring-objects`, which runs `construct` and `stepW`, the functions that the theorems are about.
 *
 * Each test has several programs over one Spring whose values are Numbers, Date objects, Arrays, objects and values that cannot be
 * animated. After every operation the test compares its result, `current` and `target` with the model, and after the microtasks the
 * states of the promises. The model names every object, so the test also checks its identity: an object that a program passed has to
 * be that very object, and one that a frame created has to be different from every object seen before. Numbers may
 * differ by the tolerance of sec-stdlib-motion-conventions while the spring moves; a spring at rest has exactly the expected value.
 *
 * Before it writes, the generator runs these programs and random ones on the reference in a plain process and compares every Number
 * bit for bit, since the model computes in IEEE 754 double arithmetic.
 *
 * Left out, because svelte 5.59.2 differs from the specification or the specification leaves them open: targets of another shape than
 * the current value (sec-annex-f-spring-shape), frames after one that throws, before an instant set (Annex E), and a `set` that starts an
 * animation after an instant one without a frame between them (Annex E, sec-frame-tasks).
 *
 *   node tools/lean-packages/21-stdlib-motion-08.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model; PROBES (80) is the number of random programs that are only compared.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const NAME = '90-formal-pkg-21-stdlib-motion-08';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-08.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const PROBES = Number(process.env.PROBES ?? 80);
const check = process.argv.includes('--check');

/**
 * @typedef {any[]} Op ['set', value, options?], ['assign', property, value], ['frame', time], ['micro']
 * @typedef {{ value: any, options?: any, ops: Op[] }} Program
 * @typedef {{ name: string, spec: string[], description: string, programs: Program[] }} Case
 */

// ---- values ---------------------------------------------------------------------------------------
//
// The values of the programs are ECMAScript values. In the tests they are written in the notation that RUNNER explains:
// ['date', id, time value], ['arr', id, elements], ['obj', id, properties], ['other', type], and a primitive value as itself.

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

/** An ECMAScript value in the notation of the tests; `id` numbers its objects. @returns {any} */
function note(/** @type {any} */ v, /** @type {(o: object) => string} */ id) {
	if (typeof v === 'function' || typeof v === 'symbol' || typeof v === 'bigint') return ['other', typeof v];
	if (v === null || typeof v !== 'object') return v;
	if (v instanceof Date) return ['date', id(v), v.getTime()];
	if (Array.isArray(v)) return ['arr', id(v), v.map((x) => note(x, id))];
	return ['obj', id(v), Object.fromEntries(Object.entries(v).map(([k, x]) => [k, note(x, id)]))];
}
/** From the notation of the tests to the JSON form of the model. @returns {any} */
function enc(/** @type {any} */ v) {
	if (v === undefined) return { undef: true };
	if (typeof v === 'number') return { n: num(v) };
	if (!Array.isArray(v)) return v;
	const [kind, id, x] = v;
	if (kind === 'other') return { other: [id, 'x'] };
	if (kind === 'date') return { date: num(x), id: Number(id.slice(1)) };
	if (kind === 'arr') return { arr: x.map(enc), id: Number(id.slice(1)) };
	return { obj: Object.entries(x).map(([k, y]) => [k, enc(y)]), id: Number(id.slice(1)) };
}
/** From the JSON form of the model to the notation of the tests. @returns {any} */
function dec(/** @type {any} */ v) {
	if (v === null || typeof v !== 'object') return v;
	if ('n' in v) return unnum(v.n);
	if ('other' in v) return ['other', v.other[0]];
	if ('date' in v) return ['date', v.id, unnum(v.date)];
	if ('arr' in v) return ['arr', v.id, v.arr.map(dec)];
	if ('obj' in v) return ['obj', v.id, Object.fromEntries(v.obj.map((/** @type {[string, any]} */ [k, x]) => [k, dec(x)]))];
	return undefined;
}
/** The source text of a value of the notation, or of options. @returns {string} */
function js(/** @type {any} */ v) {
	if (Object.is(v, -0)) return '-0';
	if (v === undefined || v === null || typeof v === 'number' || typeof v === 'boolean') return String(v);
	if (typeof v === 'string') return `'${v}'`;
	if (Array.isArray(v)) return `[${v.map(js).join(', ')}]`;
	const props = Object.entries(v).map(([k, x]) => `${k}: ${js(x)}`);
	return props.length ? `{ ${props.join(', ')} }` : '{}';
}

// ---- the model ------------------------------------------------------------------------------------

/** The program with its values in the notation of the tests. */
function noted(/** @type {Program} */ p) {
	const ids = new Map();
	const id = (/** @type {object} */ o) => (ids.has(o) || ids.set(o, `u${ids.size}`), ids.get(o));
	const at = (/** @type {Op} */ o) => (o[0] === 'set' ? 1 : o[0] === 'assign' ? 2 : -1);
	return { ...p, value: note(p.value, id), ops: p.ops.map((o) => o.map((x, i) => (i === at(o) ? note(x, id) : x))) };
}

const props = (/** @type {any} */ o) => (o === null ? null : Object.entries(o).map(([k, x]) => [k, enc(x)]));

/** The input of a program: `set` and the assignments happen at the time of the last frame. */
function input(/** @type {Program} */ p) {
	let now = 0;
	const ops = p.ops.map(([op, ...args]) => {
		if (op === 'set') return ['set', num(now), enc(args[0]), ...(args.length > 1 ? [props(args[1])] : [])];
		if (op === 'assign') return ['assign', args[0], num(now), enc(args[1])];
		if (op === 'frame') return ['frame', num((now = args[0]))];
		return [op];
	});
	return { value: enc(p.value), ...(p.options === undefined ? {} : { options: props(p.options) }), ops };
}

/** Runs programs in the model; for each operation: [operation, whether it throws, current, target, whether the spring moves, states of the promises?]. */
function model(/** @type {Program[]} */ programs) {
	const out = JSON.parse(execFileSync(BIN, ['spring-objects'], { input: JSON.stringify(programs.map(input)), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(out.error);
	return programs.map((p, i) =>
		out[i].map((/** @type {any} */ [result, current, target, moving, proms], /** @type {number} */ j) => {
			if (result === 'shape' || result === 'TypeError') throw new Error(`a program whose result is ${result}`);
			return [p.ops[j], result === 'Error', dec(current), dec(target), moving, ...(p.ops[j][0] === 'micro' ? [proms] : [])];
		})
	);
}

// ---- cases ----------------------------------------------------------------------------------------

const LIB = (/** @type {string} */ s) => `lib.motion.spring.${s}`;
/** Frames every 16 ms, from the time after `from`. */
const every = (/** @type {number} */ from, /** @type {number} */ n) => Array.from({ length: n }, (_, i) => ['frame', from + (i + 1) * 16]);
const date = (/** @type {number} */ t) => new Date(t);
const shared = { a: 1, b: [2, date(5000)] };

/** @type {Case[]} */
const cases = [
	{
		name: 'undefined-current',
		spec: [LIB('undefined-current')],
		description: 'A set on a Spring whose current value is undefined acts as an instant one, whatever its options are: the value is set at once, the promise is fulfilled, the momentum is not changed, and a running animation does not go on',
		programs: [
			...[[], [null], [{ instant: false }], [{ preserveMomentum: 1000 }], [{ instant: true }]].map((o) => ({
				value: undefined,
				ops: [['set', 40, ...o], ['micro'], ...every(0, 2), ['set', 100], ...every(32, 3)]
			})),
			{ value: undefined, ops: [['assign', 'target', [1, date(9)]], ['micro'], ...every(0, 1)] },
			{ value: undefined, ops: [['set', undefined], ['micro'], ['set', shared], ['micro'], ...every(0, 1), ['set', 'text', { instant: 1 }]] },
			// current becomes undefined while the spring moves
			{ value: 1, ops: [['set', 50], ...every(0, 2), ['set', undefined, { instant: true }], ...every(32, 1), ['set', 7], ['micro'], ...every(48, 2)] }
		]
	},
	{
		name: 'settle',
		spec: [LIB('settle')],
		description: 'A spring settles in the frame in which both the movement and the distance are below the precision: a Number and a Date object become the target itself, an Array and an object a new one, and later frames change nothing',
		programs: [
			// the distance is below the precision and the movement is not, and the other way round
			{ value: 0, options: { stiffness: 1, damping: 0, precision: 3 }, ops: [['set', 10], ...every(0, 4), ['micro']] },
			{ value: 0, options: { stiffness: 0.01, precision: 5 }, ops: [['set', 100], ...every(0, 3), ['micro']] },
			// a movement equal to the precision is not below it (a time step of 1.5: 2 * 1.5 = 3)
			{ value: 0, options: { stiffness: 1, damping: 0, precision: 3 }, ops: [['set', 2], ['frame', 25], ['frame', 50], ['micro']] },
			// a distance equal to the precision is not below it
			{ value: 0, options: { stiffness: 0, precision: 4 }, ops: [['set', 4], ...every(0, 2), ['micro'], ['set', 3.5], ...every(32, 3), ['micro']] },
			{ value: 1, options: { stiffness: 0.4, damping: 0.8, precision: 0.5 }, ops: [['set', 9], ...every(0, 14), ['micro'], ...every(224, 2)] },
			{ value: date(1000), options: { precision: 3 }, ops: [['set', date(1002)], ...every(0, 1), ['micro'], ...every(16, 2)] },
			{ value: [1, [date(1), {}], { x: 2 }], options: { precision: 4 }, ops: [['set', [2, [date(3), {}], { x: 3 }]], ...every(0, 1), ['micro'], ...every(16, 2)] },
			{ value: [], ops: [['set', []], ...every(0, 1), ['micro'], ...every(16, 1)] },
			{ value: shared, options: { precision: 0 }, ops: [['set', shared], ...every(0, 3), ['micro']] },
			{ value: shared, ops: [['set', shared], ...every(0, 1), ['micro'], ['set', shared, { instant: true }], ['micro'], ...every(16, 1)] }
		]
	},
	{
		name: 'compound',
		spec: [LIB('compound'), LIB('settle')],
		description: 'Arrays and objects are animated component by component with one time step; a component that has settled has the value of the target while the others move',
		programs: [
			{ value: { x: 0, y: 100, z: [5, -5] }, options: { stiffness: 0.3, damping: 0.6, precision: 0.5 }, ops: [['set', { x: 100, y: 0, z: [5, 5] }], ['frame', 16], ['frame', 25], ['frame', 200], ...every(200, 24), ['micro']] },
			{ value: { near: date(10), far: 0 }, options: { precision: 5 }, ops: [['set', { near: date(12), far: 200 }], ...every(0, 3), ['set', { near: date(12), far: 0 }], ...every(48, 2)] },
			{ value: [[[1]], { a: { b: { c: 1 } } }], ops: [['set', [[[50]], { a: { b: { c: -50 } } }]], ...every(0, 3), ['assign', 'stiffness', 0.9], ...every(48, 2)] },
			{ value: { none: null, n: 1 }, ops: [['set', { none: {}, n: 2 }], ...every(0, 2)] }
		]
	},
	{
		name: 'date',
		spec: [LIB('date')],
		description: 'A Date object is animated by its time value, truncated towards zero, and every frame that does not settle gives a new Date object, also inside of Arrays and objects',
		programs: [
			// it stops at 998, past the target, and does not settle (the example of the specification); each frame still gives a new object
			{ value: date(1003), ops: [['set', date(1000)], ...every(0, 8), ['micro']] },
			{ value: date(1000), ops: [['set', date(1003)], ...every(0, 3), ['set', date(2000)], ...every(48, 4)] },
			{ value: date(-1003), ops: [['set', date(-1000)], ...every(0, 3), ['set', date(1)], ...every(48, 3)] },
			{ value: { at: [date(0)] }, options: { stiffness: 0.5, damping: 0.5, precision: 2 }, ops: [['set', { at: [date(90)] }], ...every(0, 20), ['micro']] },
			{ value: date(NaN), ops: [['set', date(5)], ...every(0, 2)] },
			// TimeClip: the spring overshoots the largest time value
			{ value: date(8.6e15), options: { stiffness: 1, damping: 0 }, ops: [['set', date(8.64e15)], ...every(0, 3)] },
			// a Number that arrives at a Date object, and a Date object that moves to a Number
			{ value: 0, options: { precision: 1000 }, ops: [['set', date(5)], ...every(0, 1), ['micro']] },
			{ value: date(0), options: { stiffness: 0.5, precision: 3 }, ops: [['set', 50], ...every(0, 12), ['micro']] }
		]
	},
	{
		name: 'invalid-type',
		spec: [LIB('invalid-type')],
		description: 'The first frame throws an Error if the current value or a component of it is a String, a Boolean, undefined, a function, a Symbol or a BigInt; current and target stay',
		programs: [
			.../** @type {any[]} */ (['a', '1', '', true, false, () => 1, Symbol('x'), 1n]).flatMap((v) => [
				{ value: v, ops: [['set', 5], ['frame', 16], ['micro'], ['set', 1, { instant: true }], ['frame', 32], ['set', 2], ['frame', 48]] },
				{ value: [1, { a: v }], ops: [['set', [2, { a: 5 }]], ['frame', 16], ['set', 1, { instant: true }]] }
			]),
			{ value: { a: undefined }, ops: [['set', { a: 5 }], ['frame', 16], ['set', 1, { instant: true }]] },
			// the target can be of any type
			{ value: 1, ops: [['set', true], ...every(0, 2), ['set', undefined], ...every(32, 1)] },
			// a value that becomes one that cannot be animated
			{ value: 1, ops: [['set', 9], ['frame', 16], ['set', 'b', { instant: true }], ['frame', 32], ['set', 'b'], ['frame', 48], ['set', 1, { instant: true }]] }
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
	/** A function that makes values of one shape. @returns {() => any} */
	const shape = (/** @type {number} */ depth) => {
		const x = r();
		if (depth === 0 || x < 0.25) return x < 0.12 || (depth === 0 && x < 0.5) ? () => date(Math.round(n())) : n;
		const parts = Array.from({ length: 1 + Math.floor(r() * 3) }, () => shape(depth - 1));
		return x < 0.6 ? () => parts.map((f) => f()) : () => Object.fromEntries(parts.map((f, i) => [`k${i}`, f()]));
	};
	const value = shape(2);
	/** @type {Op[]} */
	const ops = [['set', value()]];
	let now = 0;
	const frame = () => ops.push(['frame', (now += pick([0, 1, 8, 16, 16, 16.7, 16, 33, 40, 300]))]);
	while (ops.length < 24) {
		const x = r();
		if (x < 0.75) frame();
		else if (x < 0.83) ops.push(['set', value()]);
		else if (x < 0.88) ops.push(['set', value(), { instant: true }]), frame();
		else if (x < 0.93) ops.push(['assign', 'precision', pick([0.01, 3, 40])]);
		else ops.push(['micro']);
	}
	ops.push(['micro']);
	return { value: value(), options: { stiffness: Math.round(r() * 100) / 100, damping: Math.round(r() * 100) / 100, precision: pick([0.01, 5, 60]) }, ops };
}

cases.push({
	name: 'random',
	spec: ['compound', 'settle', 'date'].map(LIB),
	description: 'Random programs over one Spring with nested Arrays, objects and Date objects',
	programs: [1, 2, 3, 5].map((i) => random(8000 + i))
});

// ---- the program that runs them -------------------------------------------------------------------

/** Used by the tests and by the comparison with the reference; `exact` compares the Numbers bit for bit. */
const RUNNER = `/**
 * Runs programs over one Spring and compares the result of each operation, current, target and the promises with the log of the model.
 *
 * A primitive value is written as itself, and the others as
 *   ['date', id, time value], ['arr', id, elements], ['obj', id, properties], ['other', type] (a function, a Symbol or a BigInt).
 * The same id means the same object: the ids u0, u1, ... are the objects that the program creates, and m0, m0/x, m1, ... those that the
 * spring creates in a frame, which have to be new ones.
 */
export async function run(programs, { assert, raf, exact = false }) {
	for (const [i, { value, options, log }] of programs.entries()) {
		const objects = new Map();

		/** The value of a program. */
		const make = (v) => {
			if (!Array.isArray(v)) return v;
			const [kind, id, x] = v;
			if (!objects.has(id)) {
				let o;
				if (kind === 'other') o = id === 'function' ? Object.assign(() => 1, { x: 1 }) : id === 'symbol' ? Symbol('x') : 1n;
				else if (kind === 'date') o = new Date(x);
				else if (kind === 'arr') o = x.map(make);
				else o = Object.fromEntries(Object.entries(x).map(([k, y]) => [k, make(y)]));
				objects.set(id, o);
			}
			return objects.get(id);
		};

		/** What is wrong with a value, or undefined; Numbers may differ by the tolerance of the specification unless \`strict\` is true. */
		const wrong = (actual, expected, strict, at) => {
			if (typeof expected === 'number' && typeof actual === 'number') {
				if (Object.is(actual, expected) || (!exact && actual === expected)) return;
				if (!strict && Number.isFinite(expected) && Math.abs(actual - expected) <= 1e-9 * Math.max(1, Math.abs(expected))) return;
				return \`\${at} is \${actual}, not \${expected}\`;
			}
			if (!Array.isArray(expected)) return actual === expected ? undefined : \`\${at} is \${String(actual)}, not \${String(expected)}\`;
			const [kind, id, x] = expected;
			if (objects.has(id)) {
				if (objects.get(id) !== actual) return \`\${at} is not the object \${id}\`;
				if (id[0] !== 'm') return;
			} else {
				if (actual === null || typeof actual !== 'object') return \`\${at} is \${String(actual)}, not an object\`;
				for (const [other, o] of objects) if (o === actual) return \`\${at} is the object \${other}, not a new one\`;
				objects.set(id, actual);
			}
			if (kind === 'date') {
				if (!(actual instanceof Date)) return \`\${at} is not a Date object\`;
				return Object.is(actual.getTime(), x) ? undefined : \`the time value of \${at} is \${actual.getTime()}, not \${x}\`;
			}
			if (Array.isArray(actual) !== (kind === 'arr')) return \`\${at} is \${kind === 'arr' ? 'not ' : ''}an Array\`;
			const keys = Object.keys(x);
			if (Object.keys(actual).join() !== keys.join()) return \`the keys of \${at} are \${Object.keys(actual)}, not \${keys}\`;
			for (const k of keys) {
				const w = wrong(actual[k], x[k], strict, \`\${at}.\${k}\`);
				if (w) return w;
			}
		};

		raf.tick(0);
		const spring = new Spring(make(value), options);
		const states = [];
		const operations = {
			set(value, ...rest) {
				const d = states.push('pending') - 1;
				spring.set(make(value), ...rest).then(
					() => (states[d] = 'fulfilled'),
					(e) => (states[d] = e instanceof Error ? 'rejected' : 'rejected without an Error')
				);
			},
			assign(property, v) {
				// the promise of a set by the target setter is not accessible
				if (property === 'target') states.push(null);
				spring[property] = make(v);
			},
			frame: (time) => raf.tick(time),
			micro: () => new Promise((fulfil) => setTimeout(fulfil, 0))
		};

		for (const [j, [[op, ...args], throws, current, target, moving, promises]] of log.entries()) {
			const at = \`program \${i}, operation \${j} (\${op})\`;
			if (throws) assert.throws(() => operations[op](...args), Error, at);
			else if (op === 'micro') await operations.micro();
			else operations[op](...args);
			assert.equal(wrong(spring.target, target, true, 'target'), undefined, at);
			assert.equal(wrong(spring.current, current, exact || !moving, 'current'), undefined, at);
			if (promises) assert.deepEqual(states.map((s, d) => s ?? promises[d]), promises, at);
		}

		// stop the animation, and let the pending frame pass
		spring.set(0, { instant: true });
		raf.tick(raf.time);
	}
}
`;

const source = (/** @type {Program[]} */ list) => {
	const programs = list.map(noted);
	const logs = model(programs);
	return `[\n${programs
		.map((p, i) => `\t{\n\t\tvalue: ${js(p.value)},\n\t\toptions: ${js(p.options)},\n\t\tlog: [\n${logs[i].map((/** @type {any[]} */ l) => `\t\t\t${js(l)}`).join(',\n')}\n\t\t]\n\t}`)
		.join(',\n')}\n]`;
};

// ---- comparison with the reference, bit for bit ---------------------------------------------------

const probes = [...cases.flatMap((c) => c.programs), ...Array.from({ length: PROBES }, (_, i) => random(100 + i))];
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
	files.set(`${c.name}/main.svelte.js`, `${HEAD}import './match-media.js';\nimport { Spring } from 'svelte/motion';\n\n${RUNNER}`);
	files.set(`${c.name}/match-media.js`, MATCH_MEDIA);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion08.lean, Annex D.10).
import { defineTest } from '#harness';

/** Programs over one Spring; an entry of a log is [operation, whether it throws, current, target, whether the spring moves, states of the promises]. The values are written as \`run\` explains. */
const programs = ${source(c.programs)};

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client only: frame tasks run in animation frames)`)},
	kind: 'runtime',
	modes: ['client'],
	test: ({ module, assert, raf }) => module.run(programs, { assert, raf })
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
