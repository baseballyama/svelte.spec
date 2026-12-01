#!/usr/bin/env node
// Differential random testing of the reactivity model (formal/model/reactivity.js) against the reference runtime
// (Annex D.2). See spec/93-annex-d-formal/02-model.md.
//
//   node formal/model/fuzz.js [--runs N] [--seed S] [--summary] [--verbose] [--fail-fast] [--multi-root]
//   node formal/model/fuzz.js --show SEED [--no-shrink] [--json] [--compat] [--multi-root]
//
//   --runs N, --seed S  run the programs of seeds S..S+N-1 (default 2000 programs from seed 1)
//   --summary           print one line per disagreement instead of the shrunk program
//   --verbose           print every unexplained disagreement (default: the first three)
//   --multi-root        also generate programs with two independent effect roots (see 02-model.md)
//   --show SEED         print the (shrunk) program of one seed and both traces side by side
//   --json, --compat    with --show: also print the program as JSON; compare with the emulation of the reference
//                       defect "retained edges" enabled
//
// The exit code is 1 if a disagreement is not explained by a documented reference defect.
//
// Each run generates a random reactive program from a seed, prints it twice from one abstract syntax tree:
//   - as a Svelte module (`.svelte.js`, runes), compiled with `svelte/compiler`'s compileModule and run against the
//     client runtime of the pinned `svelte` package;
//   - as plain JavaScript calling the abstract operations of the model.
// Both print the same trace through `log`; the traces must be equal.

import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import * as M from './reactivity.js';
import { generate, print, wellScoped } from './program.js';

// The client runtime is only selected under the `browser` export condition. Re-run under it if needed.
if (!process.execArgv.includes('--conditions=browser') && !process.env.SVELTE_MODEL_CHILD) {
	const result = spawnSync(
		process.execPath,
		['--conditions=browser', fileURLToPath(import.meta.url), ...process.argv.slice(2)],
		{ stdio: 'inherit', env: { ...process.env, SVELTE_MODEL_CHILD: '1' } }
	);
	process.exit(result.status ?? 1);
}

const { compileModule } = await import('svelte/compiler');
const svelteUrl = import.meta.resolve('svelte');
const internalUrl = import.meta.resolve('svelte/internal/client');

// -------------------------------------------------------------------------------------------------------------
// Running

let uncaught = null;
process.on('uncaughtException', (error) => {
	if (uncaught !== null) uncaught(error);
	else throw error;
});
M.setUncaughtErrorHandler((error) => {
	if (uncaught !== null) uncaught(error);
	else throw error;
});

/** The reference defect "self-invalidation after flushSync" (02-model.md): a TypeError thrown by this function */
const isFlushSyncSelfInvalidationCrash = (error) =>
	error instanceof TypeError && String(error.stack).includes('schedule_possible_effect_self_invalidation');

const errorText = (error) =>
	isFlushSyncSelfInvalidationCrash(error) ? 'error TypeError (self-invalidation after flushSync)' :
	`error ${error?.code ?? /svelte\.dev\/e\/(\w+)/.exec(String(error?.message))?.[1] ?? error?.constructor?.name ?? 'unknown'}`;

/** Wait for every pending microtask (and the microtask flushes they cause) to run. */
const settle = () => new Promise((resolve) => setTimeout(resolve, 0));

async function runTrace(start) {
	const trace = [];
	// (a program whose effects keep invalidating each other is stopped by the update depth limit; this bounds the
	// trace of a program that stops otherwise, e.g. never)
	const log = (x) => {
		if (trace.length > 100000) throw new Error('trace limit');
		trace.push(String(x));
	};
	uncaught = (error) => trace.push(`uncaught ${errorText(error).slice(6)}`);
	// runtime warnings are observable (their codes are normative): record them in the trace
	const warn = console.warn;
	console.warn = (...args) => {
		const text = args.map(String).join(' ');
		trace.push(`warn ${/svelte\.dev\/e\/(\w+)/.exec(text)?.[1] ?? text}`);
	};
	try {
		await start(log);
	} catch (error) {
		trace.push(errorText(error));
	}
	await settle();
	console.warn = warn;
	uncaught = null;
	return trace;
}

async function runReference(program) {
	const source = print(program, 'runes');
	let code;
	try {
		code = compileModule(source, { generate: 'client', dev: false, filename: 'program.svelte.js' }).js.code;
	} catch (error) {
		return [`compile error ${error.code ?? error.message}`];
	}
	code = code
		.replace(/from 'svelte\/internal\/client'/g, `from '${internalUrl}'`)
		.replace(/from 'svelte'/g, `from '${svelteUrl}'`);
	const module = await import('data:text/javascript;base64,' + Buffer.from(code).toString('base64'));
	return runTrace((log) => module.run(log));
}

const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor;

const R = {
	state: (v) => M.CreateState(v),
	derived: (f) => M.InitializeDerivedDeclarator(f),
	get: (s) => M.Get(s),
	set: (s, v) => M.Set(s, v),
	untrack: (f) => M.Untrack(f),
	effect: (f) => M.CreateUserEffect(f),
	pre: (f) => M.CreatePreEffect(f),
	root: (f) => M.CreateEffectRoot(f),
	flushSync: (f) => M.Flush(f)
};

async function runModel(program) {
	M.ResetAgent();
	const body = print(program, 'model');
	const fn = new AsyncFunction('R', 'log', body);
	return runTrace((log) => fn(R, log));
}

function firstDifference(a, b) {
	const n = Math.max(a.length, b.length);
	for (let i = 0; i < n; i++) if (a[i] !== b[i]) return i;
	return -1;
}

async function compare(program) {
	const reference = await runReference(program);
	const model = await runModel(program);
	return { reference, model, diff: firstDifference(reference, model) };
}

// -------------------------------------------------------------------------------------------------------------
// Shrinking: remove list elements (steps, statements, deriveds, roots' statements) while the traces still differ

function* candidates(program) {
	const clone = () => structuredClone(program);
	// remove steps
	for (let i = 0; i < program.steps.length; i++) {
		const p = clone();
		p.steps.splice(i, 1);
		yield p;
	}
	// remove deriveds
	for (let i = 0; i < program.deriveds.length; i++) {
		const p = clone();
		p.deriveds.splice(i, 1);
		yield p;
	}
	// remove statements anywhere, or replace an effect by its body, or drop a teardown
	const lists = [];
	const walk = (list) => {
		lists.push(list);
		for (const s of list) {
			if (s.t === 'if') {
				walk(s.a);
				walk(s.b);
			} else if (s.t === 'untrack') walk(s.body);
			else if (s.t === 'effect') {
				walk(s.body);
				if (s.teardown !== null) walk(s.teardown);
			}
		}
	};
	for (const root of program.roots) walk(root.body);
	for (let li = 0; li < lists.length; li++) {
		for (let i = 0; i < lists[li].length; i++) {
			const p = clone();
			const plists = [];
			const pwalk = (list) => {
				plists.push(list);
				for (const s of list) {
					if (s.t === 'if') {
						pwalk(s.a);
						pwalk(s.b);
					} else if (s.t === 'untrack') pwalk(s.body);
					else if (s.t === 'effect') {
						pwalk(s.body);
						if (s.teardown !== null) pwalk(s.teardown);
					}
				}
			};
			for (const root of p.roots) pwalk(root.body);
			const s = plists[li][i];
			plists[li].splice(i, 1);
			yield p;
			if (s.t === 'effect' && s.teardown !== null) {
				const q = clone();
				const qlists = [];
				const qwalk = (list) => {
					qlists.push(list);
					for (const x of list) {
						if (x.t === 'if') {
							qwalk(x.a);
							qwalk(x.b);
						} else if (x.t === 'untrack') qwalk(x.body);
						else if (x.t === 'effect') {
							qwalk(x.body);
							if (x.teardown !== null) qwalk(x.teardown);
						}
					}
				};
				for (const root of q.roots) qwalk(root.body);
				qlists[li][i].teardown = null;
				yield q;
			}
		}
	}
	// simplify expressions to literals or a single signal is left out: statements are small already
}

/**
 * Compare a program in a fresh process. The reference runtime keeps global state, and a program that throws in the
 * middle of a flush can leave it in a state that changes how later programs run; every disagreement is confirmed
 * this way before it is reported.
 */
function compareIsolated(program) {
	const result = spawnSync(process.execPath, ['--conditions=browser', fileURLToPath(import.meta.url), '--stdin'], {
		input: JSON.stringify(program),
		env: { ...process.env, SVELTE_MODEL_CHILD: '1' },
		maxBuffer: 1 << 28
	});
	return JSON.parse(result.stdout.toString());
}

/** Remove parts of a program while it still disagrees in the same way (the same class, see `classify`). */
async function shrink(program) {
	const first = compareIsolated(program);
	if (first.diff === -1) return program;
	const kind = await classify(program, first.reference, first.model);
	// a crash of the reference can leave its global state broken: such candidates are run in a fresh process
	const isolated = kind === 'flushsync-crash';
	let current = program;
	let progress = true;
	while (progress) {
		progress = false;
		for (const candidate of candidates(current)) {
			if (!wellScoped(candidate)) continue;
			const { reference, model, diff } = isolated ? compareIsolated(candidate) : await compare(candidate);
			if (diff === -1) continue;
			if (!isolated && reference.some((x) => x.startsWith('error') || x.startsWith('uncaught'))) continue;
			if ((await classify(candidate, reference, model)) !== kind) continue;
			current = candidate;
			progress = true;
			break;
		}
	}
	// confirm in isolation (shrinking ran many programs in this process)
	return compareIsolated(current).diff === -1 ? program : current;
}

// -------------------------------------------------------------------------------------------------------------
// CLI

function parseArgs(argv) {
	const args = { runs: 2000, seed: 1, verbose: false, show: null, shrink: true, failFast: false, stdin: false, summary: false, multiRoot: false, json: false, compat: false };
	for (let i = 0; i < argv.length; i++) {
		const a = argv[i];
		if (a === '--runs') args.runs = Number(argv[++i]);
		else if (a === '--seed') args.seed = Number(argv[++i]);
		else if (a === '--show') args.show = Number(argv[++i]);
		else if (a === '--verbose' || a === '-v') args.verbose = true;
		else if (a === '--no-shrink') args.shrink = false;
		else if (a === '--fail-fast') args.failFast = true;
		else if (a === '--stdin') args.stdin = true;
		else if (a === '--summary') args.summary = true;
		else if (a === '--multi-root') args.multiRoot = true;
		else if (a === '--json') args.json = true;
		else if (a === '--compat') args.compat = true;
		else throw new Error(`unknown argument ${a}`);
	}
	return args;
}

function report(program, reference, model, diff) {
	const lines = [];
	lines.push(`program (seed ${program.seed}):`);
	lines.push(print(program, 'runes'));
	lines.push(`first difference at trace index ${diff}`);
	const from = Math.max(0, diff - 6);
	lines.push(`  reference: ${JSON.stringify(reference.slice(from, diff + 4))}`);
	lines.push(`  model:     ${JSON.stringify(model.slice(from, diff + 4))}`);
	return lines.join('\n');
}

const args = parseArgs(process.argv.slice(2));

if (args.stdin) {
	// internal: compare the program given as JSON on standard input, print the result as JSON
	const chunks = [];
	for await (const chunk of process.stdin) chunks.push(chunk);
	const program = JSON.parse(Buffer.concat(chunks).toString());
	const out = JSON.stringify(await compare(program));
	process.stdout.write(out, () => process.exit(0));
	await new Promise(() => {});
}

if (args.show !== null) {
	let program = generate(args.show, args);
	if (args.shrink) program = await shrink(program);
	let { reference, model, diff } = compareIsolated(program);
	if (args.compat) {
		M.compat.staleEdges = true;
		model = await runModel(program);
		M.compat.staleEdges = false;
		diff = firstDifference(reference, model);
	}
	console.log(print(program, 'runes'));
	if (args.json) console.log(JSON.stringify(program));
	const n = Math.max(reference.length, model.length);
	for (let i = 0; i < n; i++) {
		const mark = reference[i] === model[i] ? ' ' : '*';
		console.log(`${mark} ${String(i).padStart(4)}  ${String(reference[i] ?? '').padEnd(24)} ${model[i] ?? ''}`);
		if (i > diff + 25 && diff !== -1) break;
	}
	console.log(diff === -1 ? 'traces agree' : `first difference at ${diff}`);
	process.exit(diff === -1 ? 0 : 1);
}

function withoutEvaluations(trace) {
	return trace.filter((x) => !x.endsWith(' eval'));
}

function sameEffects(a, b) {
	return firstDifference(withoutEvaluations(a), withoutEvaluations(b)) === -1;
}

/**
 * Classify a confirmed disagreement (see 02-model.md, "Results"):
 * - `retained-edges`: the model agrees with the reference once the emulation of that reference defect is enabled
 *   (exactly, or apart from evaluations of deriveds, which the emulation does not reproduce in every case);
 * - `evaluations-only`: the traces only differ in when, or how many times, derived functions are called;
 * - `unexplained`: anything else.
 */
async function classify(program, reference, model) {
	M.compat.staleEdges = true;
	let emulated;
	try {
		emulated = await runModel(program);
	} finally {
		M.compat.staleEdges = false;
	}
	if (reference.some((x) => x.endsWith('(self-invalidation after flushSync)'))) return 'flushsync-crash';
	if (firstDifference(reference, emulated) === -1) return 'retained-edges';
	if (sameEffects(reference, model)) return 'evaluations-only';
	if (sameEffects(reference, emulated)) return 'retained-edges';
	// (classified by construction, not by emulation: see 02-model.md)
	if (JSON.stringify(program.roots).includes('{"t":"flush"}')) return 'nested-flush';
	return 'unexplained';
}

let events = 0;
let unconfirmed = 0;
const byClass = { 'retained-edges': [], 'flushsync-crash': [], 'nested-flush': [], 'evaluations-only': [], unexplained: [] };
for (let i = 0; i < args.runs; i++) {
	const seed = args.seed + i;
	const program = generate(seed, args);
	let { reference, model, diff } = await compare(program);
	events += reference.length;
	if (diff === -1) continue;
	({ reference, model, diff } = compareIsolated(program));
	if (diff === -1) {
		unconfirmed++;
		continue;
	}
	const kind = await classify(program, reference, model);
	byClass[kind].push(seed);
	if (args.summary) {
		console.log(
			`seed ${seed}: ${kind} @${diff}: reference ${JSON.stringify(reference.slice(diff, diff + 3))} ` +
				`model ${JSON.stringify(model.slice(diff, diff + 3))}`
		);
	} else if (kind === 'unexplained' && (args.verbose || byClass.unexplained.length <= 3)) {
		let shown = program;
		let r = reference;
		let m = model;
		let d = diff;
		if (args.shrink) {
			shown = await shrink(program);
			({ reference: r, model: m, diff: d } = compareIsolated(shown));
		}
		console.log(report(shown, r, m, d));
		console.log('');
	}
	if (args.failFast && kind === 'unexplained') break;
}

const list = (seeds) => (seeds.length > 20 ? `${seeds.slice(0, 20).join(', ')}, ...` : seeds.join(', '));
const agree = args.runs - Object.values(byClass).reduce((n, seeds) => n + seeds.length, 0);
console.log(
	`${args.runs} programs (seeds ${args.seed}..${args.seed + args.runs - 1}), ${events} trace events: ${agree} agree; ` +
		`differ by the reference defect "retained edges": ${byClass['retained-edges'].length}` +
		(byClass['retained-edges'].length > 0 ? ` (seeds ${list(byClass['retained-edges'])})` : '') +
		`; differ by the reference defect "self-invalidation after flushSync": ${byClass['flushsync-crash'].length}` +
		(byClass['flushsync-crash'].length > 0 ? ` (seeds ${list(byClass['flushsync-crash'])})` : '') +
		`; differ by the reference defect "lost effects after a nested flushSync": ${byClass['nested-flush'].length}` +
		(byClass['nested-flush'].length > 0 ? ` (seeds ${list(byClass['nested-flush'])})` : '') +
		`; differ only in evaluations of deriveds: ${byClass['evaluations-only'].length}` +
		(byClass['evaluations-only'].length > 0 ? ` (seeds ${list(byClass['evaluations-only'])})` : '') +
		`; unexplained: ${byClass.unexplained.length}` +
		(byClass.unexplained.length > 0 ? ` (seeds ${list(byClass.unexplained)})` : '') +
		(unconfirmed > 0 ? `; ${unconfirmed} did not reproduce in a fresh process` : '')
);
process.exit(byClass.unexplained.length === 0 ? 0 : 1);
