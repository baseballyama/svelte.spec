#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-20-stdlib-reactivity-06) for createSubscriber
 * (sec-createsubscriber) from the Lean model of SvelteStdlib/Pkg20StdlibReactivity06*.lean: the command
 * `svelte-model create-subscriber`, which runs the functions that the theorems are about.
 *
 * A program has start functions, deriveds and statements (code outside every reaction, the creation and
 * the destruction of effects). Every function is a list of instructions; World.svelte of each test
 * interprets the same lists that the model runs. After each statement the test flushes and compares what
 * happened: calls of start with their arguments, calls of the functions that start returned, runs of
 * effects and evaluations of deriveds with what they observed, and exceptions. The order of effects of
 * independent roots is implementation-defined, so the entries of one statement are compared as a multiset.
 *
 * A flush runs after each statement, so the generated programs do not depend on the order of the queued
 * tasks and the batch in a flush, which is implementation-defined. The random programs leave out three
 * things in which svelte 5.59.2 differs from the model (sec-annex-d-stdlib-pkg-subscriber):
 * a derived that calls *update* and reads another derived; a derived that calls *update* while an effect
 * evaluates it (hence the variable 5, which is 1 only in code outside every reaction); a derived that throws when it is read
 * outside every reaction (sec-annex-f-derived-error-connect).
 *
 *   node tools/lean-packages/20-stdlib-reactivity-06.js [--check] [--fuzz <seed>,<count>]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * With --fuzz, the test random-programs has other programs (to look for differences; do not commit).
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..', '..');
const OUT = path.join(ROOT, 'tests', 'suite', '90-formal-pkg-20-stdlib-reactivity-06');
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal', 'lean', '.lake', 'build', 'bin', 'svelte-model');
const check = process.argv.includes('--check');
const fuzz = process.argv.includes('--fuzz') ? process.argv[process.argv.indexOf('--fuzz') + 1].split(',').map(Number) : null;

/**
 * @typedef {any[]} Instr
 * @typedef {{ name: string, starts: { body: Instr[], stop: number | null }[], deriveds?: Instr[][], program: any[] }} Program
 */

/** @param {Program} p @param {'client' | 'server'} variant @returns {string[][]} */
function model(p, variant, sorted = true) {
	const input = JSON.stringify({ variant, starts: p.starts, deriveds: p.deriveds ?? [], program: p.program });
	const out = JSON.parse(execFileSync(BIN, ['create-subscriber'], { input, encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${p.name}: ${out.error}`);
	for (const s of out) {
		if (!s.ends) throw new Error(`${p.name}: a flush does not end`);
		if (s.events.includes('overflow') || s.events.some((/** @type {string} */ e) => /!(overflow|self|type)/.test(e))) {
			throw new Error(`${p.name}: ${JSON.stringify(s.events)}`);
		}
	}
	return out.map((/** @type {any} */ s) => (sorted ? s.events.sort() : s.events));
}

/* The variables: 0 holds *update* of record 0, 1 is the external value, 2 a flag, 3 a counter of start,
 * 4 *update* of record 1, 5 a flag for the deriveds of the random programs. */
const start = { body: [['save', 0]], stop: 0 };
const read = [['sub', 0], ['ext', 1]];
/** @param {number} n */
const change = (n) => ['act', [['assign', 1, n], ['call', 0]]];

const R = (/** @type {string} */ s) => `lib.reactivity.subscriber.${s}`;

/** @type {{ name: string, spec: string[], description: string, strict?: boolean, programs: Program[] }[]} */
const tests = [
	{
		name: 'untracked',
		spec: [R('untracked')],
		description: 'subscribe outside every reaction, and in untrack in an effect, a derived and a start function, neither calls start nor makes the reaction depend on update',
		programs: [
			{
				name: 'outside, and in untrack',
				starts: [start],
				deriveds: [[['untrack', read]]],
				program: [
					['act', read],
					['act', [['untrack', read]]],
					['effect', [['untrack', read], ['state', 0]]],
					['effect', [['derived', 0]]],
					// a reaction that subscribes; the others do not run on update
					['effect', read],
					change(1),
					change(2),
					['act', [['derived', 0]]]
				]
			},
			{
				name: 'in a start function of another record',
				starts: [{ body: [['save', 0], ['sub', 1]], stop: 0 }, { body: [['save', 4]], stop: 1 }],
				program: [['effect', [['sub', 0]]], ['effect', [['sub', 1]]], ['act', [['call', 0]]], ['act', [['call', 4]]]]
			}
		]
	},
	{
		name: 'start',
		spec: [R('start'), R('shared')],
		description: 'start is called once, during the first call of subscribe, with a function as its only argument, and again after the subscription ended or start threw; also if start reads deriveds that subscribe to another record',
		programs: [
			{
				name: 'synchronously, once',
				starts: [{ body: [['save', 0], ['inc', 3]], stop: 0 }],
				program: [
					['effect', [['ext', 3], ['sub', 0], ['ext', 3], ['sub', 0], ['ext', 3]]],
					['effect', [['sub', 0], ['ext', 3]]],
					['destroy', 0],
					['effect', [['sub', 0], ['ext', 3]]],
					['destroy', 1],
					['destroy', 2],
					['effect', [['sub', 0], ['ext', 3]]]
				]
			},
			{
				name: 'in a derived that is read outside, and then in an effect',
				starts: [start],
				deriveds: [read],
				program: [['act', [['derived', 0]]], ['act', [['derived', 0]]], ['effect', [['derived', 0]]], ['effect', read], ['destroy', 0], ['destroy', 1]]
			},
			{
				name: 'that reads deriveds which subscribe to another record, and calls subscribe itself',
				starts: [{ body: [['save', 0], ['sub', 0], ['derived', 1]], stop: 0 }, { body: [['save', 4], ['sub', 0]], stop: 1 }],
				deriveds: [[['sub', 1], ['ext', 1]], [['derived', 0]]],
				program: [
					['effect', [['sub', 0], ['state', 0]]],
					['effect', [['derived', 1]]],
					['act', [['set', 0, 1]]],
					['destroy', 1],
					['destroy', 0],
					// both subscriptions ended: each start is called once more
					['effect', [['sub', 0], ['derived', 1]]]
				]
			},
			{
				name: 'that throws',
				starts: [{ body: [['when', 2, 1, [['throw', 3]]], ['save', 0]], stop: 0 }],
				program: [['act', [['assign', 2, 1]]], ['effect', [['sub', 0], ['state', 0]]], ['act', [['assign', 2, 0]]], ['effect', [['sub', 0]]], ['act', [['call', 0]]]]
			}
		]
	},
	{
		name: 'start-untracked',
		spec: [R('start-untracked')],
		description: 'What start reads (state, a derived, a derived that subscribes to another record) is no dependency of the effect or the derived that called subscribe',
		programs: [
			{
				name: 'state and deriveds',
				starts: [{ body: [['save', 0], ['state', 0], ['derived', 1], ['derived', 2]], stop: 0 }, { body: [['save', 4]], stop: 1 }],
				deriveds: [read, [['state', 1]], [['sub', 1], ['ext', 2]]],
				program: [
					['effect', [['sub', 0], ['state', 2]]],
					['effect', [['derived', 0]]],
					['act', [['set', 0, 5]]],
					['act', [['set', 1, 5]]],
					['act', [['assign', 2, 1], ['call', 4]]],
					['act', [['set', 2, 5]]],
					change(1)
				]
			},
			{
				name: 'unless the effect reads it itself',
				starts: [{ body: [['state', 0]], stop: 0 }],
				program: [['effect', [['sub', 0], ['state', 0]]], ['act', [['set', 0, 5]]]]
			}
		]
	},
	{
		name: 'update',
		spec: [R('update')],
		description: 'update runs every connected reaction again that called subscribe (effects, deriveds, deriveds read through deriveds), and no other one',
		programs: [
			{
				name: 'effects and deriveds',
				starts: [start, { body: [['save', 4]], stop: 1 }],
				deriveds: [read, [['derived', 0]], [['sub', 1], ['ext', 1]]],
				program: [
					['effect', read],
					['effect', [['derived', 1]]],
					['effect', [['derived', 0]]],
					['effect', [['state', 0], ['ext', 1]]],
					['effect', [['derived', 2]]],
					change(1),
					change(2),
					// the value of the deriveds stays: they are evaluated, the effects that read them do not run
					['act', [['call', 0]]],
					['act', [['call', 4]]],
					['destroy', 1],
					['destroy', 2],
					// derived 0 is not connected any more: it is evaluated when it is read
					change(3),
					['act', [['derived', 1]]],
					['destroy', 0],
					// no subscription
					['act', [['call', 0]]]
				]
			},
			{
				name: 'a reaction that no longer calls subscribe',
				starts: [start],
				program: [['effect', [['state', 0], ['when', 3, 0, read]]], ['act', [['assign', 3, 0], ['set', 0, 1]]], change(4), ['act', [['assign', 3, 1], ['set', 0, 2]]], change(5)]
			},
			{
				name: 'called by an effect, before and after the readers',
				starts: [start],
				program: [
					['effect', read],
					['effect', [['state', 0], ['when', 2, 1, [['assign', 2, 0], ['inc', 1], ['call', 0]]]]],
					['effect', read],
					['act', [['assign', 2, 1], ['set', 0, 1]]]
				]
			}
		]
	},
	{
		name: 'update-in-run',
		spec: [R('update')],
		description: 'update during the run of the subscriber: an effect runs again; a derived keeps the value of that evaluation until update is called again or another dependency changes, also a derived that no effect reads',
		programs: [
			{
				name: 'an effect in its second run',
				starts: [start],
				program: [['effect', [['sub', 0], ['state', 0], ['ext', 1], ['when', 2, 1, [['assign', 2, 0], ['inc', 1], ['call', 0]]]]], ['act', [['assign', 2, 1], ['set', 0, 1]]]]
			},
			{
				name: 'an effect that calls update before subscribe',
				starts: [start],
				program: [['effect', [['state', 0], ['when', 2, 1, [['assign', 2, 0], ['inc', 1], ['call', 0]]], ['sub', 0], ['ext', 1]]], ['act', [['assign', 2, 1], ['set', 0, 1]]]]
			},
			{
				name: 'by start',
				starts: [{ body: [['save', 0], ['inc', 1], ['call', 0]], stop: 0 }],
				deriveds: [read],
				program: [['effect', read], ['destroy', 0], ['effect', [['derived', 0]]], ['act', [['call', 0]]]]
			},
			...[true, false].map((connected) => ({
				name: connected ? 'a derived read by an effect' : 'a derived read outside',
				starts: [start],
				deriveds: [[['sub', 0], ['ext', 1], ['state', 0], ['when', 2, 1, [['assign', 2, 0], ['inc', 1], ['untrack', [['call', 0]]]]]]],
				program: [
					['act', [['assign', 2, 1]]],
					connected ? ['effect', [['derived', 0]]] : ['act', [['derived', 0]]],
					['act', [['derived', 0]]],
					change(7),
					['act', [['derived', 0]]],
					['act', [['assign', 2, 1], ['set', 0, 1]]],
					['act', [['derived', 0]]],
					['act', [['set', 0, 2]]],
					['act', [['derived', 0]]]
				]
			}))
		]
	},
	{
		name: 'update-unsafe',
		spec: [R('update-unsafe')],
		strict: true,
		description: 'update in a derived throws state_unsafe_mutation and re-runs no subscriber; in untrack it does not throw and re-runs them; in an effect it does not throw',
		programs: [
			{
				name: 'outside and inside untrack',
				starts: [start],
				deriveds: [
					[['state', 0], ['call', 0]],
					[['state', 1], ['untrack', [['call', 0]]]],
					[['sub', 0], ['call', 0], ['ext', 1]]
				],
				program: [
					['effect', read],
					['act', [['derived', 0]]],
					['effect', [['derived', 0]]],
					['act', [['assign', 1, 1], ['set', 0, 1]]],
					['act', [['derived', 1]]],
					['effect', [['derived', 1]]],
					['act', [['assign', 1, 2], ['set', 1, 1]]],
					['effect', [['derived', 2]]],
					['effect', [['state', 2], ['call', 0]]],
					['act', [['assign', 1, 3], ['set', 2, 1]]]
				]
			}
		]
	},
	{
		name: 'resubscribe-derived',
		spec: [R('resubscribe-derived'), R('stop')],
		description: 'A derived that was read while subscribed is evaluated again by the first read in a new subscription, also if start returned no function, and by a read outside a subscription',
		programs: [
			...[0, null].map((stop) => ({
				name: stop === null ? 'without a stop function' : 'with a stop function',
				starts: [{ body: [['save', 0]], stop }],
				deriveds: [read, [['derived', 0]]],
				program: [
					['effect', [['derived', 0]]],
					['destroy', 0],
					['act', [['assign', 1, 1]]],
					['effect', [['derived', 0]]],
					['destroy', 1],
					['act', [['assign', 1, 2]]],
					// through another derived, and next to an effect that subscribes itself
					['effect', [['sub', 0]]],
					['effect', [['derived', 1]]],
					// while the subscription lasts, a new reader does not evaluate it
					['act', [['assign', 1, 3]]],
					['effect', [['derived', 0]]],
					['destroy', 2],
					['destroy', 3],
					['destroy', 4],
					['act', [['derived', 1]]]
				]
			}))
		]
	}
];

/* Random programs. */

/** mulberry32 @param {number} a */
function random(a) {
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

/** @param {number} seed @returns {Program} */
function randomProgram(seed) {
	const rnd = random(seed);
	const int = (/** @type {number} */ n) => Math.floor(rnd() * n);
	const pick = (/** @type {any[]} */ l) => l[int(l.length)];
	const updates = [0, 4];
	/** @param {'start' | 'pure' | 'writer' | 'effect' | 'act'} role @param {number} max the deriveds that may be read @param {number} depth */
	const body = (role, max, depth = 0) => {
		/** @type {Instr[]} */
		const out = [];
		for (let n = 1 + int(role === 'start' ? 2 : 4); n > 0; n--) {
			const x = rnd();
			if (x < 0.3 && role !== 'start') out.push(['sub', int(2)]);
			else if (x < 0.42) out.push(['state', int(2)]);
			else if (x < 0.62 && max > 0 && role !== 'writer') out.push(['derived', int(max)]);
			else if (x < 0.74) out.push(['ext', 1]);
			else if (x < 0.8 && depth === 0) out.push(['untrack', body(role, max, 1)]);
			else if (x < 0.86 && depth === 0 && role !== 'pure') {
				// only code outside every reaction changes the external value: the order of effects does not matter then
				const once = role === 'writer' ? 5 : 2;
				const inc = role === 'writer' || role === 'act' ? [['inc', 1]] : [];
				out.push(['when', once, 1, [['assign', once, 0], ...inc, ['untrack', [['call', pick(updates)]]]]]);
			}
			else if (role === 'act' && x < 0.93) out.push(['set', int(2), int(3)]);
			else if (role === 'act') out.push(['inc', 1], ['call', pick(updates)]);
			else out.push(['when', 3, 1, [['throw', int(3)]]]);
		}
		return out;
	};
	const deriveds = [body('writer', 0), body('pure', 1), body('pure', 2)];
	const starts = updates.map((x, s) => ({ body: [['save', x], ...body('start', 0)], stop: rnd() < 0.8 ? s : null }));
	/** @type {any[]} */
	const program = [];
	/** @type {number[]} */
	const alive = [];
	let effects = 0;
	for (let n = 9; n > 0; n--) {
		const x = rnd();
		if (x < 0.35 || effects === 0) {
			// *update* is called by an effect only in its first run, when no other effect is dirty: the order of effects does not matter
			const once = rnd() < 0.4;
			if (once) program.push(['act', [['assign', 2, 1]]]);
			program.push(['effect', body('effect', 3)]);
			if (once) program.push(['act', [['assign', 2, 0]]]);
			alive.push(effects++);
		} else if (x < 0.5 && alive.length > 0) {
			program.push(['destroy', alive.splice(int(alive.length), 1)[0]]);
		} else {
			program.push(['act', [...pick([[], [['assign', 3, int(2)]], [['assign', 5, 1]]]), ...body('act', 3), ['assign', 5, 0]]]);
		}
	}
	return { name: `random ${seed}`, starts, deriveds, program };
}

/** A call of a variable that holds no function yet is a TypeError: such programs are left out. @param {Program} p */
const usable = (p) => {
	try {
		return !model(p, 'client').some((events, i) => p.program[i][0] === 'act' && events.some((e) => /^d\d !/.test(e)));
	} catch (e) {
		if (/a flush does not end|!type|!self|overflow/.test(String(e))) return false;
		throw e;
	}
};

{
	const [seed, count] = fuzz ?? [1, 24];
	/** @type {Program[]} */
	const programs = [];
	for (let i = seed; programs.length < count; i++) {
		const p = randomProgram(i);
		if (usable(p)) programs.push(p);
	}
	tests.push({
		name: 'random-programs',
		spec: [R('untracked'), R('start'), R('shared'), R('update'), R('start-untracked'), R('resubscribe-derived'), R('stop'), R('rerun')],
		description: 'Random programs with two records, three deriveds, effects and event handlers',
		programs
	});
}

/** @type {Program} */
const serverProgram = {
	name: 'server',
	starts: [start],
	deriveds: [read, [['untrack', [['derived', 0]]]]],
	program: [['act', read], ['act', [['derived', 0]]], ['act', [['derived', 1], ['untrack', read]]]]
};

/* On the server a program runs without flushes, so the order of the events is known. */
const serverEvents = model(serverProgram, 'server', false).flat();

const EFFECT = `<!-- Generated by tools/lean-packages/20-stdlib-reactivity-06.js. Do not edit: regenerate. -->
<script>
	let { run } = $props();
	$effect(() => run());
</script>
`;

const WORLD = `<!-- Generated by tools/lean-packages/20-stdlib-reactivity-06.js. Do not edit: regenerate. -->
<script>
	import { mount, unmount, untrack } from 'svelte';
	import { createSubscriber } from 'svelte/reactivity';
	import Effect from './Effect.svelte';

	let { program, ready, strict = false, now = false } = $props();

	/** What happens. */
	const log = [];
	/** Variables that are not reactive, and state variables. */
	const variables = [];
	class State {
		value = $state(0);
	}
	const states = [new State(), new State(), new State()];

	class Thrown extends Error {}
	const show = (v) => (v === undefined ? 'u' : typeof v === 'string' ? \`(\${v})\` : typeof v === 'function' ? 'function' : String(v));
	/** The exceptions other than those that the functions throw themselves: only \`strict\` looks at the code. */
	const error = (e) => (e instanceof Thrown ? '!' + e.message : !strict || /state_unsafe_mutation/.test(e.message) ? '!unsafe' : '!' + e.message);

	/** Runs a function, given as a list of instructions; returns the text of what it observed. */
	function run(body, args = [], text = '') {
		const attempt = (fn) => {
			try {
				return fn() ?? '';
			} catch (e) {
				return error(e);
			}
		};
		for (const [op, x, y, z] of body) {
			if (op === 'sub') text += attempt(() => void subscribers[x]());
			else if (op === 'state') text += show(states[x].value) + ';';
			else if (op === 'derived') text += attempt(() => show(deriveds[x]())) + ';';
			else if (op === 'ext') text += show(variables[x]) + ';';
			else if (op === 'set') text += attempt(() => void (states[x].value = y));
			else if (op === 'assign') variables[x] = y;
			else if (op === 'inc') variables[x] = typeof variables[x] === 'number' ? variables[x] + 1 : 1;
			else if (op === 'save') variables[x] = args[0];
			else if (op === 'call') text += attempt(() => void variables[x]());
			else if (op === 'when') text = variables[x] === y ? run(z, args, text) : text;
			else if (op === 'throw') throw new Thrown(x);
			else {
				try {
					text = untrack(() => run(x, args, text));
				} catch (e) {
					text += error(e);
				}
			}
		}
		return text;
	}

	/** Runs a function and logs its result. */
	function logged(name, body) {
		try {
			const text = run(body);
			log.push(\`\${name} (\${text})\`);
			return text;
		} catch (e) {
			log.push(\`\${name} \${error(e)}\`);
			throw e;
		}
	}

	const subscribers = program.starts.map(({ body, stop }, s) =>
		createSubscriber((...args) => {
			log.push(\`start\${s} \${args.map(show).join(',')}\`);
			run(body, args);
			if (stop !== null) return () => void log.push(\`stop\${stop}\`);
		})
	);

	function evaluated(body, d) {
		const value = $derived.by(() => logged(\`d\${d}\`, body));
		return () => value;
	}
	/** Created by \`setup\`, which the test calls outside every effect, so that no effect owns them. */
	let deriveds;
	const setup = () => (deriveds = program.deriveds.map(evaluated));

	const effects = [];
	function perform([op, x]) {
		if (op === 'effect') {
			const name = \`e\${effects.length}\`;
			const run = () => {
				try {
					logged(name, x);
				} catch {}
			};
			effects.push(mount(Effect, { target: document.createElement('div'), props: { run } }));
		} else if (op === 'destroy') {
			unmount(effects[x]);
			effects[x] = null;
		} else {
			try {
				logged('act', x);
			} catch {}
		}
	}
	// svelte-ignore state_referenced_locally
	if (now) {
		setup();
		program.program.forEach(perform);
	}
	/** Destroys the effects that are left. */
	const end = () => effects.forEach((effect) => effect && unmount(effect));
	// svelte-ignore state_referenced_locally
	ready?.({ setup, perform, log, end });
</script>

<pre>{JSON.stringify(log)}</pre>
`;

const MAIN = `<!-- Generated by tools/lean-packages/20-stdlib-reactivity-06.js. Do not edit: regenerate. -->
<script>
	import World from './World.svelte';

	let { programs, worlds, strict } = $props();
</script>

{#each programs as program, i}
	<World {program} {strict} ready={(world) => (worlds[i] = world)} />
{/each}
`;

const HEAD = `// Generated by tools/lean-packages/20-stdlib-reactivity-06.js from the Lean model of createSubscriber
// (formal/lean/SvelteStdlib/Pkg20StdlibReactivity06.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @param {any} v */
const js = (v) => JSON.stringify(v).replace(/'/g, '\u2019').replace(/\\"/g, "'");
/** @param {any} v */
const lit = (v) => (typeof v === 'string' ? `'${v}'` : Array.isArray(v) ? `[${v.map(lit).join(', ')}]` : js(v));

/** @param {Program} p */
const programText = (p) => `	{
		name: ${lit(p.name)},
		starts: [${p.starts.map((s) => `{ body: ${lit(s.body)}, stop: ${s.stop} }`).join(', ')}],
		deriveds: [${(p.deriveds ?? []).map((d) => `\n			${lit(d)}`).join(',')}${p.deriveds?.length ? '\n		' : ''}],
		// each statement, and what happens until the end of the flush after it
		program: [
${model(p, 'client').map((events, i) => `			[${lit(p.program[i])}, ${lit(events)}]`).join(',\n')}
		]
	}`;

/** @param {typeof tests[number]} t */
const testFile = (t) => `${HEAD}
const programs = [
${t.programs.map(programText).join(',\n')}
];

export default defineTest({
	spec: ${lit(t.spec)},
	description: ${JSON.stringify(`${t.description} (generated from the Lean model; client only, since no effect runs on the server)`)},
	kind: 'runtime',${t.strict ? "\n	level: 'diagnostic',\n	isolate: true, // a legacy component of another test turns off the check for deriveds created outside components" : ''}
	modes: ['client'],
	props: { programs, worlds: []${t.strict ? ', strict: true' : ''} },

	async test({ assert, flushSync, props }) {
		for (const [i, { name, program }] of programs.entries()) {
			const { setup, perform, log, end } = props.worlds[i];
			setup();
			for (const [n, [statement, events]] of program.entries()) {
				log.length = 0;
				perform(statement);
				flushSync();
				assert.deepEqual(log.sort(), events, \`\${name}, statement \${n}: \${JSON.stringify(statement)}\`);
			}
			end();
			flushSync();
		}
	}
});
`;

/** @type {Map<string, string>} */
const files = new Map();
for (const t of tests) {
	files.set(`${t.name}/test.js`, testFile(t));
	files.set(`${t.name}/main.svelte`, MAIN);
	files.set(`${t.name}/World.svelte`, WORLD);
	files.set(`${t.name}/Effect.svelte`, EFFECT);
}
files.set(
	'server/test.js',
	`${HEAD}
const program = {
	starts: [${serverProgram.starts.map((s) => `{ body: ${lit(s.body)}, stop: ${s.stop} }`).join(', ')}],
	deriveds: ${lit(serverProgram.deriveds)},
	program: ${lit(serverProgram.program)}
};

export default defineTest({
	spec: ${lit([R('server')])},
	description: 'On the server, subscribe calls start neither in a component, nor in a derived, nor in untrack (generated from the Lean model)',
	kind: 'ssr',
	props: { program, now: true },
	html: ${JSON.stringify(`<pre>${JSON.stringify(serverEvents)}</pre>`)}
});
`
);
files.set('server/main.svelte', WORLD);
files.set('server/Effect.svelte', EFFECT);

const count = tests.length + 1;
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
	console.log(`90-formal-pkg-20-stdlib-reactivity-06: ${count} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`90-formal-pkg-20-stdlib-reactivity-06: ${count} tests written`);
}
