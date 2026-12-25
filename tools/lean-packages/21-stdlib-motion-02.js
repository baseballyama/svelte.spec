#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-02) for the exports of the
 * modules of sec-stdlib-motion and for `prefersReducedMotion` (sec-prefers-reduced-motion) from the
 * Lean model of SvelteStdlib/Pkg21StdlibMotion02*.lean: the command `svelte-model motion-library`,
 * which runs `run`, the function that the theorems are about.
 *
 * - exports: `typeof` of each export of the six modules, and the exact names of svelte/easing, in both
 *   variants (lib.easing.exports, lib.transition.exports, lib.animate.exports, lib.motion.exports,
 *   lib.events.exports, lib.attachments.exports);
 * - current: `current` outside reactions follows the media query list of prefersReducedMotion, and
 *   not that of another MediaQuery for the same query (lib.motion.reduced.instance, .current);
 * - reactive, derived: effects and deriveds that read `current`, `change` events, listeners
 *   (lib.motion.reduced.reactive, .current);
 * - server: a host whose media queries match (lib.motion.reduced.server);
 * - random-N: random programs of all these operations.
 *
 * Every test runs in a process of its own (`isolate`), because the object is created once, when
 * svelte/motion is evaluated, with the stub of `matchMedia` that the test installs before.
 *
 * Before it writes, the generator compares the module graph of the model with the export
 * declarations of the reference (lib/module-graph.js), and the module of each specifier with the
 * `exports` of the package, so the transcription cannot drift. It also evaluates the real modules
 * once per variant and compares `prefersReducedMotion instanceof MediaQuery` with the model.
 *
 *   node tools/lean-packages/21-stdlib-motion-02.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model. For longer runs by hand: RANDOM_OPS (60) is the length
 * of the random programs, RANDOM_TESTS (5) their number, RANDOM_SEED the first seed, and FIFO=1 keeps the
 * programs whose result depends on the order of the queued tasks of the reference.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { entries } from './lib/module-graph.js';

const NAME = '90-formal-pkg-21-stdlib-motion-02';
const SCRIPT = 'tools/lean-packages/21-stdlib-motion-02.js';
const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const OUT = path.join(ROOT, 'tests/suite', NAME);
const SRC = path.join(ROOT, 'node_modules/svelte/src');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OPS = Number(process.env.RANDOM_OPS ?? 60);
const RANDOM = Number(process.env.RANDOM_TESTS ?? 5);
const SEED = Number(process.env.RANDOM_SEED ?? 9100);
const check = process.argv.includes('--check');

const model = (/** @type {any} */ input) => {
	const o = JSON.parse(execFileSync(BIN, ['motion-library'], { input: JSON.stringify(input), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (o.error) throw new Error(o.error);
	return o;
};

// ---- the module graph of the model is that of the reference ---------------------------------------

for (const [file, decls] of model({ graph: true })) {
	const real = JSON.stringify(entries(SRC, file));
	if (JSON.stringify(decls) !== real) throw new Error(`the exports of ${file} differ from the model:\n${real}\n${JSON.stringify(decls)}`);
}

// ---- the specifiers resolve as in the package, and `instanceof` in both variants ----------------------

const VARIANTS = /** @type {const} */ (['client', 'server']);
const packageExports = JSON.parse(fs.readFileSync(path.join(SRC, '../package.json'), 'utf8')).exports;
for (const [spec, ...modules] of model({ entries: true })) {
	const e = packageExports[spec.replace('svelte', '.')];
	const real = [e.browser ?? e.default, e.default].map((f) => f.replace('./src/', ''));
	if (JSON.stringify(real) !== JSON.stringify(modules)) throw new Error(`${spec} resolves to ${real}, not to ${modules}`);
}

// The server half of lib.motion.reduced.instance cannot be a test of the suite, whose harness loads the
// server build of svelte/reactivity twice; so the two modules are evaluated here in a plain process per variant.
const PROBE = `globalThis.window = globalThis;
globalThis.matchMedia = (media) => Object.assign(new EventTarget(), { media, matches: true });
const { prefersReducedMotion: p } = await import('svelte/motion');
const { MediaQuery } = await import('svelte/reactivity');
console.log(JSON.stringify([p instanceof MediaQuery, { val: p.current }]));`;
for (const variant of VARIANTS) {
	const flags = variant === 'client' ? ['--conditions', 'browser'] : [];
	const real = execFileSync(process.execPath, [...flags, '--input-type=module', '-e', PROBE], { cwd: ROOT, encoding: 'utf8' }).trim();
	const expected = JSON.stringify(model({ variant, reduce: true, fifo: true, ops: [['isMediaQuery', 0], ['cur', 0]] }).log.map((/** @type {any[]} */ l) => l[0]));
	if (real !== expected) throw new Error(`prefersReducedMotion (${variant}): [instanceof MediaQuery, current] is ${real} in the reference, ${expected} in the model`);
}

// ---- cases --------------------------------------------------------------------------------------

/**
 * @typedef {any[]} Op an operation of the command
 * @typedef {{ name: string, spec: string[], description: string, variants: Array<'client' | 'server'>, reduce: boolean, ops: Op[] }} Case
 */
/** @type {Case[]} */
const cases = [];
const Q = '(prefers-reduced-motion: reduce)';
const LIB = (/** @type {string} */ s) => `lib.motion.reduced.${s}`;
/** The function that reads `current` of the object i and returns it. */
const read = (i = 0) => ['cur', i, true, false];
/** The host changes the value of a list and dispatches the event. */
const switchTo = (/** @type {boolean} */ b, i = 0) => [['host', i, b], ['change', i]];

const EXPORTS = {
	'svelte/easing': ['linear', ...['back', 'bounce', 'circ', 'cubic', 'elastic', 'expo', 'quad', 'quart', 'quint', 'sine'].flatMap((n) => ['In', 'Out', 'InOut'].map((s) => n + s))],
	'svelte/transition': ['fade', 'blur', 'fly', 'slide', 'scale', 'draw', 'crossfade'],
	'svelte/animate': ['flip'],
	'svelte/motion': ['Spring', 'Tween', 'spring', 'tweened', 'prefersReducedMotion'],
	'svelte/events': ['on'],
	'svelte/attachments': ['createAttachmentKey', 'fromAction']
};
cases.push({
	name: 'exports',
	variants: ['client', 'server'],
	reduce: false,
	// only the clause of svelte/easing says that there is no other export
	ops: [['names', 'svelte/easing'], ...Object.entries(EXPORTS).flatMap(([spec, names]) => names.map((n) => ['typeof', spec, n]))],
	spec: ['easing', 'transition', 'animate', 'motion', 'events', 'attachments'].map((m) => `lib.${m}.exports`),
	description: 'The exports of svelte/easing, svelte/transition, svelte/animate, svelte/motion, svelte/events and svelte/attachments, and their types'
});

cases.push({
	name: 'current',
	variants: ['client'],
	reduce: true,
	ops: [
		['isMediaQuery', 0], ['calls'], ['cur', 0], ['host', 0, false], ['cur', 0], ['new', Q, true, true], ['cur', 0], ['cur', 1], ['host', 1, false], ['host', 0, true], ['cur', 0], ['cur', 1],
		['change', 0], ['cur', 0], ['listeners', 0], ['new', 'min-width: 1px', null, false], ['new', 'screen', null, true], ['isMediaQuery', 2], ['cur', 3], ['cur', 0], ['calls']
	],
	spec: [LIB('instance'), LIB('current')],
	description: 'prefersReducedMotion is a MediaQuery whose current value is, at each read, the matches value of the list that matchMedia returned to svelte/motion, not that of another list for the same query'
});

cases.push({
	name: 'reactive',
	variants: ['client'],
	reduce: false,
	ops: [
		['effect', read()], ['effect', ['cur', 0, ['untrack', 0, true, false], true]], ['effect', ['untrack', 0, true, false]], ['state', true], ['effect', ['st', 0, read(), false]], ['flush'], ['listeners', 0],
		['host', 0, true], ['flush'], ['change', 0], ['flush'], ['change', 0], ['flush'], ['change', 0], ['change', 0], ['flush'], // an event without a change re-runs too, two events once
		['new', Q, null, true], ['effect', read(1)], ['flush'], ...switchTo(false, 1), ['flush'], // the event of another list
		['set', 0, false], ['flush'], ...switchTo(false), ['flush'], ['set', 0, true], ['flush'], ...switchTo(true), ['flush'], // reads it again
		['destroy', 0], ...switchTo(false), ['flush'], ['destroy', 1], ['destroy', 3], ['flush'], ['listeners', 0], ['change', 0], ['flush'], ...switchTo(true), ['cur', 0],
		['effect', read()], ['flush'], ['listeners', 0], ...switchTo(false), ['flush'], ['destroy', 5], ['effect', read()], ['flush'], ...switchTo(true), ['flush'] // a new subscription
	],
	spec: [LIB('reactive'), LIB('current')],
	description: 'An effect whose last run read prefersReducedMotion.current outside untrack runs again after each change event of its list, and then sees the current value'
});

cases.push({
	name: 'derived',
	variants: ['client'],
	reduce: false,
	ops: [
		['derived', read()], ['state', false], ['derived', ['cur', 0, true, ['st', 0, true, false]]], ['effect', ['der', 0, true, false]], ['effect', ['der', 1, ['der', 0, true, false], read()]], ['flush'], ['listeners', 0],
		...switchTo(true), ['flush'], ['change', 0], ['flush'], ...switchTo(false), ['readDer', 0], ['flush'], ['set', 0, true], ['flush'], ...switchTo(true), ['flush'],
		['destroy', 0], ['flush'], ...switchTo(false), ['flush'], ['destroy', 1], ['flush'], ['listeners', 0], ['host', 0, true], ['readDer', 0], ['listeners', 0], // read outside a reaction after the last subscription ended
		...switchTo(false), ['readDer', 0], ['readDer', 0], ['effect', ['der', 0, true, false]], ['flush'], ...switchTo(true), ['flush'], ['destroy', 2], ['effect', ['der', 0, true, false]], ['flush'], ['listeners', 0]
	],
	spec: [LIB('reactive'), LIB('current')],
	description: 'A derived that read prefersReducedMotion.current is evaluated again after a change event, and the effects that read the derived run again when its value changes'
});

cases.push({
	name: 'server',
	variants: ['server'],
	reduce: true,
	ops: [
		['cur', 0], ['calls'], ['new', Q, null, true], ['cur', 1], ['new', Q, true, false], ['cur', 2], ['cur', 0], ['derived', read()], ['readDer', 0], ['calls']
	],
	spec: [LIB('server')],
	description: 'In the server variant prefersReducedMotion.current is false on a host whose media queries match, and matchMedia is not called'
});

// ---- random programs ----------------------------------------------------------------------------

/** A deterministic generator (mulberry32). */
function rng(/** @type {number} */ seed) {
	return () => {
		seed = (seed + 0x6d2b79f5) | 0;
		let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

function randomOps(/** @type {number} */ seed) {
	const r = rng(seed);
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const bool = () => r() < 0.5;
	let insts = 1;
	let states = 0;
	let deriveds = 0;
	let effects = 0;
	/** @type {number[]} */
	const alive = [];
	/** prefersReducedMotion more often than the other objects */
	const inst = () => (r() < 0.7 ? 0 : int(insts));
	/** @returns {any} */
	const body = (/** @type {boolean} */ ders, /** @type {number} */ depth) => {
		if (depth === 0 || r() < 0.15) return bool();
		const rest = () => [body(ders, depth - 1), body(ders, depth - 1)];
		const x = r();
		if (ders && deriveds && x < 0.35) return ['der', int(deriveds), ...rest()];
		if (states && x < 0.55) return ['st', int(states), ...rest()];
		return [x < 0.65 ? 'untrack' : 'cur', inst(), ...rest()];
	};
	/** @type {Op[]} */
	const ops = [['state', bool()], ['derived', body(false, 2)]];
	states++, deriveds++;
	while (ops.length < OPS) {
		const x = r();
		if (x < 0.02 && insts < 3) ops.push(['new', Q, null, bool()]), insts++;
		else if (x < 0.04 && states < 3) ops.push(['state', bool()]), states++;
		else if (x < 0.08 && deriveds < 4) ops.push(['derived', body(false, 2)]), deriveds++;
		else if (x < 0.2 && alive.length < 5) ops.push(['effect', body(true, 3)]), alive.push(effects++);
		else if (x < 0.27 && alive.length) ops.push(['destroy', alive.splice(int(alive.length), 1)[0]]);
		else if (x < 0.4) ops.push(['set', int(states), bool()]);
		else if (x < 0.5) ops.push(['host', inst(), bool()]);
		else if (x < 0.62) ops.push(['change', inst()]);
		else if (x < 0.66) ops.push(['cur', inst()]);
		else if (x < 0.71) ops.push(['readDer', int(deriveds)]);
		else if (x < 0.76) ops.push(['listeners', inst()]);
		else ops.push(['flush']);
	}
	return ops;
}

// A program whose result depends on the order of the teardown tasks of createSubscriber and the batch
// (the field `fifo` of the model) is not used: sec-flush and the reference differ there.
for (let i = 0, seed = SEED; i < RANDOM; i++) {
	const reduce = i % 2 === 1;
	let ops = randomOps(seed++);
	while (process.env.FIFO !== '1' && new Set([true, false].map((fifo) => JSON.stringify(model({ variant: 'client', reduce, fifo, ops })))).size > 1) ops = randomOps(seed++);
	cases.push({
		name: `random-${i}`,
		variants: ['client'],
		reduce,
		ops,
		spec: [LIB('current'), LIB('reactive'), 'lib.reactivity.mediaquery.listener'],
		description: `Random program ${i} of effects, deriveds, change events and flushes over prefersReducedMotion`
	});
}

// ---- output -------------------------------------------------------------------------------------

/** The entries of an operation, ordered by kind and index: the order of effects of different roots is not compared. */
const order = `(a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : a[1] - b[1])`;
const compare = /** @type {(a: any, b: any) => number} */ (new Function(`return ${order}`)());

const HEAD = `// Generated by ${SCRIPT}. Do not edit: regenerate.\n`;

const media = (/** @type {boolean} */ reduce) => `${HEAD}// The host: jsdom does not implement window.matchMedia. Each call gives a new list with a matches value of its own.
export const host = { calls: [], lists: [], next: ${reduce} };

window.matchMedia = (media) => {
	const list = Object.assign(new window.EventTarget(), { media, matches: host.next, listeners: new Set() });
	const { addEventListener: add, removeEventListener: remove } = list;
	list.addEventListener = (type, fn, ...rest) => {
		if (type === 'change') list.listeners.add(fn);
		add.call(list, type, fn, ...rest);
	};
	list.removeEventListener = (type, fn, ...rest) => {
		if (type === 'change') list.listeners.delete(fn);
		remove.call(list, type, fn, ...rest);
	};
	host.calls.push(media);
	host.lists.push(list);
	return list;
};
`;

const MAIN = `${HEAD}import { host } from './media.js';
import * as easing from 'svelte/easing';
import * as transition from 'svelte/transition';
import * as animate from 'svelte/animate';
import * as motion from 'svelte/motion';
import * as events from 'svelte/events';
import * as attachments from 'svelte/attachments';
import { MediaQuery } from 'svelte/reactivity';
import { untrack } from 'svelte';

const modules = {
	'svelte/easing': easing,
	'svelte/transition': transition,
	'svelte/animate': animate,
	'svelte/motion': motion,
	'svelte/events': events,
	'svelte/attachments': attachments
};

/** Runs a program (the operations are described in ${SCRIPT}); gives, for each operation, its result and the runs of effects and evaluations of deriveds. */
export function execute(ops, flushSync) {
	const queries = [motion.prefersReducedMotion];
	const states = [];
	const deriveds = [];
	const effects = [];
	let entries = [];

	/** Follows the decision tree and records the values that it reads. */
	function evaluate(kind, index, body) {
		const reads = [];
		while (typeof body !== 'boolean') {
			const [read, i, yes, no] = body;
			const value =
				read === 'cur' ? queries[i].current : read === 'untrack' ? untrack(() => queries[i].current) : read === 'st' ? states[i].value : deriveds[i].value;
			reads.push(value);
			body = value ? yes : no;
		}
		entries.push([kind, index, reads, body]);
		return body;
	}

	const operations = {
		new(query, fallback, matches) {
			host.next = matches;
			queries.push(new MediaQuery(query, fallback ?? undefined));
		},
		cur: (i) => ({ val: queries[i].current }),
		host(i, matches) {
			host.lists[i].matches = matches;
		},
		change(i) {
			host.lists[i].dispatchEvent(new window.Event('change'));
		},
		effect(body) {
			const e = effects.length;
			effects.push($effect.root(() => {
				$effect(() => {
					evaluate('run', e, body);
				});
			}));
		},
		destroy(e) {
			effects[e]();
		},
		derived(body) {
			const d = deriveds.length;
			const value = $derived.by(() => evaluate('eval', d, body));
			deriveds.push({
				get value() {
					return value;
				}
			});
		},
		readDer: (d) => ({ val: deriveds[d].value }),
		state(initial) {
			let value = $state(initial);
			states.push({
				get value() {
					return value;
				},
				set value(v) {
					value = v;
				}
			});
		},
		set(x, v) {
			states[x].value = v;
		},
		flush() {
			flushSync();
		},
		isMediaQuery: (i) => queries[i] instanceof MediaQuery,
		listeners: (i) => host.lists[i].listeners.size,
		calls: () => [...host.calls],
		names: (spec) => Object.keys(modules[spec]).sort(),
		typeof: (spec, name) => typeof modules[spec][name]
	};

	const log = [];
	for (const [op, ...args] of ops) {
		entries = [];
		const result = operations[op](...args) ?? null;
		log.push([result, entries.sort(${order})]);
	}
	for (const destroy of effects) destroy?.();
	return log;
}
`;

const lines = (/** @type {any[]} */ l) => `[\n${l.map((x) => `\t${JSON.stringify(x)}`).join(',\n')}\n]`;

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const logs = c.variants.map((variant) => {
		const o = model({ variant, reduce: c.reduce, fifo: true, ops: c.ops });
		if (process.env.FIFO !== '1' && JSON.stringify(model({ variant, reduce: c.reduce, fifo: false, ops: c.ops })) !== JSON.stringify(o)) throw new Error(`${c.name}: the result depends on the order of the tasks`);
		if (o.reducedMotion !== 0) throw new Error(`${c.name}: prefersReducedMotion is not the first object`);
		return o.log.map((/** @type {[any, any[]]} */ [out, es], /** @type {number} */ i) => [c.ops[i], c.ops[i][0] === 'names' ? out.sort() : out, es.sort(compare)]);
	});
	if (logs.some((l) => JSON.stringify(l) !== JSON.stringify(logs[0]))) throw new Error(`${c.name}: the variants differ`);
	const body = `const log = module.execute(cases.map((c) => c[0]), flushSync);
	for (const [i, [op, result, entries]] of cases.entries()) assert.deepEqual(log[i], [result, entries], \`operation \${i}: \${JSON.stringify(op)}\`);`;
	files.set(`${c.name}/media.js`, media(c.reduce));
	files.set(`${c.name}/main.svelte.js`, MAIN);
	files.set(
		`${c.name}/test.js`,
		`${HEAD}// The expected values come from the Lean model (formal/lean/SvelteStdlib/Pkg21StdlibMotion02.lean, Annex D.10).
import { defineTest } from '#harness';

/** The operations, and for each its result and the runs ('run', effect) and evaluations ('eval', derived) with the values read and the value returned. */
const cases = ${lines(logs[0])};

function check({ module, assert, flushSync }) {
	${body}
}

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ${JSON.stringify(c.variants)},
	isolate: true,${c.variants.includes('client') ? '\n\ttest: check,' : ''}${c.variants.includes('server') ? '\n\ttestServer: check' : ''}
});
`.replace(/,\n\}\);\n$/, '\n});\n')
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
