#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-21-stdlib-motion-15) for lib.motion.reduced.reactive
 * (sec-prefers-reduced-motion) from the Lean model of SvelteStdlib/Pkg21StdlibMotion15*.lean: the command
 * `svelte-model reduced-motion`, which runs `runN`, the function that the theorems are about.
 *
 * The effects of the programs dispatch the `change` event of the list of `prefersReducedMotion` themselves, write state and create
 * effects. Every function is a list of instructions; main.svelte.js of each test interprets the same lists that the
 * model runs, on a browser whose media query lists setup.js controls. After each statement the test flushes and compares what
 * happened: the listeners that were added and removed, and the runs of effects and evaluations of deriveds with what they
 * read. The order of effects of independent roots is implementation-defined, so the entries of one statement are
 * compared as a multiset.
 *
 * The media query list 0 is the one of svelte/reactivity/window (sec-watchresolution), the list 1 that of
 * `prefersReducedMotion`. No program dispatches an event in the first run of an effect after that run read what the event
 * changes: there svelte 5.59.2 differs from the specification (sec-annex-f-inv-read-version; the hand-written test is
 * 20-stdlib-reactivity/mediaquery-change-in-first-run). No derived dispatches an event for a list that a derived which it has already
 * read depends on, as in 20-stdlib-reactivity-07.js.
 *
 *   node tools/lean-packages/21-stdlib-motion-15.js [--check] [--fuzz <seed>,<count>]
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
const NAME = '90-formal-pkg-21-stdlib-motion-15';
const OUT = path.join(ROOT, 'tests', 'suite', NAME);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal', 'lean', '.lake', 'build', 'bin', 'svelte-model');
const check = process.argv.includes('--check');
const fuzz = process.argv.includes('--fuzz') ? process.argv[process.argv.indexOf('--fuzz') + 1].split(',').map(Number) : null;

/**
 * @typedef {any[]} Instr
 * @typedef {{ name: string, description: string, deriveds: Instr[][], program: any[] }} Test
 */

/** The events of the evaluation of the modules, and of each statement. @param {Test} t @returns {string[][]} */
function model(t) {
	const input = JSON.stringify({ variant: 'client', deriveds: t.deriveds, matching: [], program: t.program });
	const out = JSON.parse(execFileSync(BIN, ['reduced-motion'], { input, encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (out.error) throw new Error(`${t.name}: ${out.error}`);
	for (const s of out) {
		if (!s.ends) throw new Error(`${t.name}: a flush does not end`);
		if (s.events.some((/** @type {string} */ e) => /overflow|!/.test(e))) throw new Error(`${t.name}: ${JSON.stringify(s.events)}`);
	}
	return out.map((/** @type {any} */ s, /** @type {number} */ i) => s.events.filter((/** @type {string} */ e) => i > 0 || e !== 'act u').sort());
}

const reduced = ['reduced'];
/** The preference changes, and the list dispatches the event. @param {boolean} b */
const change = (b) => [['matches', 1, b], ['change', 1]];
/** `body`, once, in a run after the variable `x` was set to 1. @param {number} x @param {Instr[]} body */
const once = (x, body) => ['when', x, 1, [['assign', x, 0], ...body]];
/** The variable `x` is set to 1 and the state variable `s` changes. @param {number} x @param {number} s @param {number} n */
const trigger = (x, s, n) => ['act', [['assign', x, 1], ['set', s, n]]];

/** @type {Test[]} */
const tests = [
	{
		name: 'dispatch-in-run',
		description: 'An effect that read prefersReducedMotion.current runs again when its own run, or another effect, dispatches the change event of the list, and it then sees the new value',
		deriveds: [],
		program: [
			// after the read; before the read; between two reads; after a read in untrack only
			['effect', 'after', [reduced, ['state', 0], once(0, change(true))]],
			trigger(0, 0, 1),
			['destroy', 'after'],
			['effect', 'before', [['state', 0], once(0, change(false)), reduced]],
			trigger(0, 0, 2),
			['destroy', 'before'],
			['effect', 'between', [reduced, ['state', 0], once(0, change(true)), reduced]],
			trigger(0, 0, 3),
			['destroy', 'between'],
			['effect', 'untracked', [['untrack', [reduced]], ['state', 0], once(0, change(false))]],
			trigger(0, 0, 4),
			['destroy', 'untracked'],
			// an effect that dispatches the event in untrack, and one that reads current, whichever is older
			['effect', 'old', [reduced]],
			['effect', 'other', [['state', 0], once(0, [['untrack', change(true)]])]],
			['effect', 'new', [reduced]],
			trigger(0, 0, 5),
			// an event without a change of the value
			['act', [['change', 1]]],
			// the run that the event causes writes state
			['effect', 'writer', [reduced, once(1, [['set', 1, 1]])]],
			['effect', 'reader', [['state', 1]]],
			['act', [['assign', 1, 1], ...change(false)]],
			// an effect that does not read current in its last run
			['effect', 'stops', [['state', 2], ['when', 2, 0, [reduced]]]],
			['act', [['assign', 2, 0], ['set', 2, 1]]],
			['act', change(true)],
			['act', [['assign', 2, 1], ['set', 2, 2]]],
			['act', change(false)]
		]
	},
	{
		name: 'nested',
		description: 'Effects that are created by effects run again after the change event without their parents, a child can dispatch the event that its parent depends on, and a parent the one that its child depends on',
		deriveds: [],
		program: [
			['effect', 'a', [['state', 0], ['effect', 'b', [reduced, ['effect', 'c', [reduced]]]], ['effect', 'd', [reduced]]]],
			['act', change(true)],
			// the parent runs again: its children are new, and the old ones do not run
			['act', [['set', 0, 1]]],
			['act', change(false)],
			['destroy', 'a'],
			['act', change(true)],
			// a child dispatches the event that its parent depends on; in the second run there is another child
			['effect', 'p', [reduced, ['state', 1], ['effect', 'q', [['state', 2], once(0, change(false))]]]],
			trigger(0, 2, 1),
			trigger(0, 1, 1),
			// effects that run when they are created
			['effect', 'r', [['state', 1], ['pre', 's', [reduced, ['pre', 't', [reduced]]]], ['effect', 'u', [reduced]]]],
			['act', change(true)],
			['pre', 'v', [reduced, ['state', 0], once(0, change(false))]],
			trigger(0, 0, 2),
			// the parent dispatches it after it created the child
			['destroy', 'p'],
			['effect', 'w', [['state', 2], ['effect', 'x', [reduced]], once(0, change(true))]],
			trigger(0, 2, 2)
		]
	},
	{
		name: 'derived',
		description: 'A derived that read prefersReducedMotion.current is evaluated again after an event that an effect dispatches, also between two reads in one run, and so are deriveds that read it; the event that a derived dispatches while it is evaluated is the exception',
		deriveds: [[reduced], [['derived', 0]], [reduced, once(1, change(true))]],
		program: [
			['effect', 'e', [['state', 0], ['effect', 'f', [['derived', 1]]]]],
			['act', change(true)],
			// between two reads in one run, the first one in untrack; and after the only read
			['effect', 'g', [['state', 1], ['untrack', [['derived', 0]]], once(0, change(false)), ['derived', 0]]],
			trigger(0, 1, 1),
			['destroy', 'g'],
			['effect', 'g', [['derived', 0], ['state', 1], once(0, change(true))]],
			trigger(0, 1, 2),
			['effect', 'h', [['state', 2], once(0, change(true))]],
			trigger(0, 2, 1),
			['destroy', 'e'],
			['destroy', 'g'],
			// no effect depends on it
			['act', [...change(false), ['derived', 1], ['derived', 1]]],
			['act', change(true)],
			['act', [['derived', 1]]],
			// the exception, and the next event
			['act', [['assign', 1, 1], ['derived', 2]]],
			['act', [['derived', 2]]],
			['act', change(false)],
			['act', [['derived', 2]]]
		]
	}
];

/* Random programs: segments, each with new effects that it destroys at the end. */

/** mulberry32 @param {number} a */
function random(a) {
	return () => {
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

{
	const [seed, count] = fuzz ?? [1, 5];
	const rnd = random(seed);
	const int = (/** @type {number} */ n) => Math.floor(rnd() * n);
	let effects = 0;
	/** The body of an effect. Only the outermost effect of a root dispatches, and only when the variable 0 is 1, that is, not in its first run. @param {number} depth */
	const body = (depth) => {
		/** @type {Instr[]} */
		const out = [];
		for (let n = 1 + int(4); n > 0; n--) {
			const x = rnd();
			if (x < 0.35) out.push(reduced);
			else if (x < 0.5) out.push(['derived', int(2)]);
			else if (x < 0.65) out.push(['state', int(2)]);
			else if (x < 0.75) out.push(['untrack', [reduced]]);
			else if (depth < 3) out.push([int(3) ? 'effect' : 'pre', `n${effects++}`, body(depth + 1)]);
		}
		return out;
	};
	/** @type {any[]} */
	const program = [];
	for (let s = 0; s < count; s++) {
		/** @type {string[]} */
		const alive = [];
		let dispatcher = '';
		for (let n = 14; n > 0; n--) {
			const x = rnd();
			if (x < 0.35 || alive.length === 0) {
				const name = `n${effects++}`;
				const b = body(1);
				// one dispatch, at a random place of the body, in one root: only this root reads the state variable 2, which triggers it, since the
				// order of independent roots is implementation-defined
				if (!dispatcher && int(2)) {
					const at = int(b.length + 1);
					// no derived is read before and after the dispatch, which is the third case of sec-annex-f-inv-read-version
					const rest = b.splice(at).filter((i) => i[0] !== 'derived' || !b.some((j) => j[0] === 'derived'));
					b.push(once(0, change(int(2) === 1)), ...rest);
					b.unshift(['state', 2]);
					dispatcher = name;
				}
				program.push([int(4) ? 'effect' : 'pre', name, b]);
				alive.push(name);
			} else if (x < 0.45) {
				const [name] = alive.splice(int(alive.length), 1);
				if (name === dispatcher) dispatcher = '';
				program.push(['destroy', name]);
			}
			else if (x < 0.6) program.push(['act', change(int(2) === 1)]);
			else if (x < 0.7) program.push(['act', [['set', int(2), int(3)], ['derived', int(2)], ...(int(2) ? change(int(2) === 1) : []), reduced]]);
			else if (dispatcher) program.push(trigger(0, 2, program.length + 1));
		}
		for (const e of alive) program.push(['destroy', e]);
	}
	tests.push({
		name: 'random-programs',
		description: 'A random program over prefersReducedMotion, deriveds, and effects that create effects and dispatch the change event',
		deriveds: [[reduced, ['state', 0]], [['derived', 0], ['state', 1]]],
		program
	});
}

const NOTE = '// Generated by tools/lean-packages/21-stdlib-motion-15.js. Do not edit: regenerate.\n';

const SETUP = `${NOTE}
/** What happens. */
export const log = [];

/** The media query lists, in the order of the calls of matchMedia. */
export const lists = [];
window.matchMedia = (media) => {
	const number = lists.length;
	log.push(\`matchMedia \${media}\`);
	const list = Object.assign(new window.EventTarget(), { media, matches: false });
	const { addEventListener, removeEventListener } = list;
	list.addEventListener = function (type, ...rest) {
		log.push(\`add \${type} of list \${number}\`);
		addEventListener.call(this, type, ...rest);
	};
	list.removeEventListener = function (type, ...rest) {
		log.push(\`remove \${type} of list \${number}\`);
		removeEventListener.call(this, type, ...rest);
	};
	lists.push(list);
	return list;
};
`;

const MAIN = `${NOTE}import { log, lists } from './setup.js';
import 'svelte/reactivity/window';
import { prefersReducedMotion } from 'svelte/motion';
import { untrack } from 'svelte';

export { log };

/** Variables that are not reactive, and state variables. */
const variables = [];
class State {
	value = $state(0);
}
const states = [new State(), new State(), new State()];

const show = (v) => (v === undefined ? 'u' : typeof v === 'string' ? \`(\${v})\` : String(v));

/** Runs a function, given as a list of instructions; returns the text of what it observed. */
function run(body, text = '') {
	for (const [op, x, y, z] of body) {
		if (op === 'reduced') text += show(prefersReducedMotion.current) + ';';
		else if (op === 'state') text += show(states[x].value) + ';';
		else if (op === 'derived') text += show(deriveds[x]()) + ';';
		else if (op === 'set') states[x].value = y;
		else if (op === 'assign') variables[x] = y;
		else if (op === 'when') text = variables[x] === y ? run(z, text) : text;
		else if (op === 'untrack') text = untrack(() => run(x, text));
		else if (op === 'matches') lists[x].matches = y;
		else if (op === 'change') lists[x].dispatchEvent(new window.Event('change'));
		else if (op === 'effect' || op === 'pre') create(op, x, y);
		else throw new Error(op);
	}
	return text;
}

/** Creates an effect, which logs its name and what each run observed. */
function create(kind, name, body) {
	const fn = () => {
		log.push(run(body, \`\${name}:\`));
	};
	if (kind === 'pre') $effect.pre(fn);
	else $effect(fn);
}

function evaluated(body, d) {
	const value = $derived.by(() => {
		const text = run(body);
		log.push(\`d\${d} (\${text})\`);
		return text;
	});
	return () => value;
}
let deriveds;
export const setup = (bodies) => (deriveds = bodies.map(evaluated));

const roots = {};
export function perform([op, x, y]) {
	if (op === 'destroy') roots[x]();
	else if (op === 'act') log.push(\`act (\${run(x)})\`);
	else roots[x] = $effect.root(() => create(op, x, y));
}
`;

/** @param {any} v @returns {string} */
const lit = (v) => (typeof v === 'string' ? `'${v}'` : Array.isArray(v) ? `[${v.map(lit).join(', ')}]` : JSON.stringify(v));

/** @param {Test} t */
function testFile(t) {
	const [first, ...events] = model(t);
	return `// Generated by tools/lean-packages/21-stdlib-motion-15.js from the Lean model of prefersReducedMotion
// (formal/lean/SvelteStdlib/Pkg21StdlibMotion15.lean, Annex D.10). Do not edit: regenerate.
import { defineTest } from '#harness';

const deriveds = [${t.deriveds.map((d) => `\n	${lit(d)}`).join(',')}
];

// each statement, and what happens until the end of the flush after it
const program = [
${t.program.map((s, i) => `	[${lit(s)}, ${lit(events[i])}]`).join(',\n')}
];

export default defineTest({
	spec: ['lib.motion.reduced.reactive'],
	description: ${JSON.stringify(`${t.description} (generated from the Lean model)`)},
	kind: 'runtime',
	isolate: true, // setup.js replaces window.matchMedia before svelte/motion is evaluated
	modes: ['client'],

	test({ module, assert, flushSync }) {
		const { log, setup, perform } = module;
		// the evaluation of the modules svelte/reactivity/window and svelte/motion
		assert.deepEqual(log.sort(), ${lit(first)});
		setup(deriveds);
		for (const [n, [statement, events]] of program.entries()) {
			log.length = 0;
			perform(statement);
			flushSync();
			assert.deepEqual(log.sort(), events, \`statement \${n}: \${JSON.stringify(statement)}\`);
		}
	}
});
`;
}

/** @type {Map<string, string>} */
const files = new Map();
for (const t of tests) {
	files.set(`${t.name}/test.js`, testFile(t));
	files.set(`${t.name}/main.svelte.js`, MAIN);
	files.set(`${t.name}/setup.js`, SETUP);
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
	console.log(`${NAME}: ${tests.length} tests are up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`${NAME}: ${tests.length} tests written`);
}
