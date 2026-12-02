#!/usr/bin/env node
// Differential random testing of the reactivity model (formal/model/reactivity.js) against the reference runtime
// (Annex D.2). See spec/93-annex-d-formal/02-model.md.
//
//   node formal/model/fuzz.js [--runs N] [--seed S] [--summary] [--no-history] [--controls] [--multi-root]
//   node formal/model/fuzz.js --show SEED [--no-shrink] [--json] [--multi-root]
//
//   --runs N, --seed S  run the programs of seeds S..S+N-1 (default 2000 programs from seed 1)
//   --summary           print one line per disagreement instead of both traces
//   --no-history        do not also run all programs in one process
//   --controls          apply each hypothesis to every program that agrees, and report the programs that it changes
//   --multi-root        also generate programs with two independent effect roots (see 02-model.md)
//   --show SEED         print the program of one seed (shrunk, unless unexplained) and both traces side by side
//   --json              with --show: also print the program as JSON
//
// The exit code is 1 if a disagreement has an attribution that is not to confirmed defects of the reference only
// (interventions.js) and is not listed in baseline.json with the attribution found, if a listed seed no longer disagrees
// in that way, or if the programs that leave effects out of date in the model, or that run differently after others in
// one process, are not those of baseline.json.
//
// Each run generates a random reactive program from a seed, prints it twice from one abstract syntax tree:
//   - as a Svelte module (`.svelte.js`, runes), compiled with `svelte/compiler`'s compileModule and run against the
//     client runtime of the pinned `svelte` package, in an instance of the runtime of its own (reference-process.js);
//   - as plain JavaScript calling the abstract operations of the model.
// Both print the same trace through `log`; the traces must be equal.

import { spawn, spawnSync } from 'node:child_process';
import { readFileSync } from 'node:fs';
import { availableParallelism } from 'node:os';
import { fileURLToPath } from 'node:url';
import { compileModule } from 'svelte/compiler';
import * as M from './reactivity.js';
import { hypotheses, unlinkLeaked } from './interventions.js';
import { checkedFlush } from './invariant.js';
import { generate, print, wellScoped } from './program.js';
import { firstDifference, isCutOff, reportUncaught, runTrace } from './trace.js';

// Programs whose effects flush themselves recurse up to the update depth limit, which the default stack of V8 does not
// hold (a RangeError would hide what they do): both sides run with the same larger stack.
const STACK = '--stack-size=3900';
if (!process.execArgv.includes(STACK)) {
	const file = fileURLToPath(import.meta.url);
	const result = spawnSync(process.execPath, [STACK, file, ...process.argv.slice(2)], { stdio: 'inherit' });
	process.exit(result.status ?? 2);
}

process.on('uncaughtException', (error) => {
	try {
		reportUncaught(error);
	} catch {
		console.error(error);
		process.exit(2);
	}
});
M.setUncaughtErrorHandler(reportUncaught);

// -------------------------------------------------------------------------------------------------------------
// Running

const processFile = fileURLToPath(new URL('./reference-process.js', import.meta.url));

/** The compiled module of a program, or the error code if the compiler rejects it */
function compile(program) {
	try {
		return {
			code: compileModule(print(program, 'runes'), { generate: 'client', dev: false, filename: 'program.svelte.js' }).js.code
		};
	} catch (error) {
		return { error: `compile error ${error.code ?? error.message}` };
	}
}

/** Run jobs ({ code, interventions }) in one child process; see reference-process.js */
function runProcess(jobs, { shared = false } = {}) {
	return new Promise((resolve, reject) => {
		const child = spawn(process.execPath, [STACK, '--conditions=browser', processFile], {
			stdio: ['pipe', 'pipe', 'inherit'],
			env: { ...process.env, NODE_ENV: 'production' }
		});
		let out = '';
		child.stdout.setEncoding('utf8');
		child.stdout.on('data', (chunk) => (out += chunk));
		child.on('error', reject);
		child.on('close', (status) => {
			const results = out.split('\n').filter((line) => line !== '').map((line) => JSON.parse(line));
			if (results.length !== jobs.length) {
				reject(new Error(`the reference process stopped (${status}) after ${results.length} of ${jobs.length} programs`));
			} else resolve(results);
		});
		child.stdin.end(JSON.stringify({ jobs, shared }));
	});
}

/** The results of jobs ({ compiled, interventions }), each in an instance of the runtime of its own */
async function runReference(jobs, size = 80) {
	const results = new Array(jobs.length);
	const open = [];
	jobs.forEach(({ compiled, interventions }, i) => {
		if (compiled.error !== undefined) results[i] = { trace: [compiled.error], leaked: [] };
		else open.push({ i, job: { code: compiled.code, interventions } });
	});
	let next = 0;
	const worker = async () => {
		while (next < open.length) {
			const part = open.slice(next, (next += size));
			const out = await runProcess(part.map((x) => x.job));
			part.forEach((x, k) => (results[x.i] = out[k]));
		}
	};
	await Promise.all(Array.from({ length: Math.max(1, Math.min(6, availableParallelism() - 1)) }, worker));
	return results;
}

const AsyncFunction = Object.getPrototypeOf(async function () {}).constructor;

/** Run a program in the model, with the variants named; `outdated` is the result of the check of invariant.js */
async function runModel(program, variants = []) {
	M.ResetAgent();
	for (const name of Object.keys(M.variants)) M.variants[name] = variants.includes(name);
	const roots = [];
	const outdated = new Set();
	let silent = false;
	const untrack = (f) => M.Untrack(f);
	const R = {
		state: (v) => M.CreateState(v),
		derived: (f) => M.InitializeDerivedDeclarator(f),
		get: (s) => M.Get(s),
		set: (s, v) => M.Set(s, v),
		untrack,
		effect: (f) => M.CreateUserEffect(f),
		pre: (f) => M.CreatePreEffect(f),
		root: (f) =>
			M.CreateEffectRoot(() => {
				roots.push(M.agent.ActiveEffect);
				return f();
			}),
		flushSync: (f) => checkedFlush(f, roots, evaluate, (why) => outdated.add(why))
	};
	// (the function of a derived without any effect on the model or the trace)
	const evaluate = (derived) => {
		const saved = { get: R.get, untrack: R.untrack, silent };
		silent = true;
		R.get = (s) => (s.type === 'derived' ? evaluate(s) : s.Value);
		R.untrack = (f) => f();
		try {
			return derived.Fn();
		} finally {
			silent = saved.silent;
			R.get = saved.get;
			R.untrack = saved.untrack;
		}
	};
	const fn = new AsyncFunction('R', 'log', print(program, 'model'));
	const trace = await runTrace((log) => fn(R, (x) => silent || log(x)));
	for (const name of Object.keys(M.variants)) M.variants[name] = false;
	return { trace, outdated: [...outdated] };
}

// -------------------------------------------------------------------------------------------------------------
// Attribution (02-model.md, "Attribution")

function* subsets(list, size, from = 0, chosen = []) {
	if (chosen.length === size) {
		yield chosen;
		return;
	}
	for (let i = from; i < list.length; i++) yield* subsets(list, size, i + 1, [...chosen, list[i]]);
}

const patchesOf = (set) => set.filter((h) => h.patches.length > 0).map((h) => h.id);
const variantsOf = (set) => set.flatMap((h) => h.variants ?? []);

/**
 * The attributions of disagreeing programs: for each, the Lists of the hypotheses' ids that are minimal, all of one
 * size (at most 4); empty if there is none.
 */
async function attribute(items) {
	const result = new Map(items.map((item) => [item, []]));
	let open = items;
	for (const tier of [hypotheses.filter((h) => !h.last), hypotheses]) {
		for (let size = 1; size <= 4 && open.length > 0; size++) {
			const sets = [...subsets(tier, size)].filter((set) => tier !== hypotheses || set.some((h) => h.last));
			const pairs = open.flatMap((item) => sets.map((set) => ({ item, set })));
			// (sets with the same patches share one run of the reference: hypotheses that only change the model have none)
			const refKeys = new Map();
			for (const { item, set } of pairs) {
				const key = `${item.seed} ${patchesOf(set)}`;
				if (!refKeys.has(key)) refKeys.set(key, { item, patches: patchesOf(set) });
			}
			const refJobs = [...refKeys.values()];
			const refResults = await runReference(refJobs.map(({ item, patches }) => ({ compiled: item.compiled, interventions: patches })));
			const references = new Map(refJobs.map(({ item, patches }, i) => [`${item.seed} ${patches}`, refResults[i]]));
			const models = new Map();
			for (const { item, set } of pairs) {
				const variants = variantsOf(set);
				const key = `${item.seed} ${variants}`;
				if (!models.has(key)) models.set(key, (await runModel(item.program, variants)).trace);
				const reference = references.get(`${item.seed} ${patchesOf(set)}`);
				if (firstDifference(reference.trace, models.get(key)) === -1) result.get(item).push(set.map((h) => h.id));
			}
			open = open.filter((item) => result.get(item).length === 0);
		}
	}
	return result;
}

/** The text of an attribution, as baseline.json has it */
const attributionText = (sets) => (sets.length === 0 ? 'unexplained' : sets.map((set) => set.join('+')).join(' | '));

/** Whether every smallest explanation consists of confirmed defects only */
const isAccepted = (sets) => sets.length > 0 && sets.every(isConfirmed);

const isConfirmed = (set) => set.every((id) => hypotheses.find((h) => h.id === id)?.status === 'defect');

// -------------------------------------------------------------------------------------------------------------
// Shrinking: remove list elements (steps, statements, deriveds, roots' statements) while the traces still differ

function* candidates(program) {
	const clone = () => structuredClone(program);
	for (let i = 0; i < program.steps.length; i++) {
		const p = clone();
		p.steps.splice(i, 1);
		yield p;
	}
	for (let i = 0; i < program.deriveds.length; i++) {
		const p = clone();
		p.deriveds.splice(i, 1);
		yield p;
	}
	const walk = (list, out) => {
		out.push(list);
		for (const s of list) {
			if (s.t === 'if') {
				walk(s.a, out);
				walk(s.b, out);
			} else if (s.t === 'untrack') walk(s.body, out);
			else if (s.t === 'effect') {
				walk(s.body, out);
				if (s.teardown !== null) walk(s.teardown, out);
			}
		}
		return out;
	};
	const listsOf = (p) => p.roots.flatMap((root) => walk(root.body, []));
	const lists = listsOf(program);
	for (let li = 0; li < lists.length; li++) {
		for (let i = 0; i < lists[li].length; i++) {
			const s = lists[li][i];
			const p = clone();
			listsOf(p)[li].splice(i, 1);
			yield p;
			// (the list of a teardown and those after it move when it is removed, so it is removed last)
			if (s.t === 'effect' && s.teardown !== null) {
				const q = clone();
				listsOf(q)[li][i].teardown = null;
				yield q;
			}
			if (s.t === 'untrack') {
				const q = clone();
				listsOf(q)[li].splice(i, 1, ...structuredClone(s.body));
				yield q;
			}
		}
	}
}

/** Remove parts of a disagreeing program while it still disagrees and the same set of hypotheses explains it */
async function shrink(program, set) {
	let current = program;
	for (;;) {
		const list = [...candidates(current)].filter(wellScoped);
		let smaller = null;
		for (let i = 0; i < list.length && smaller === null; i += 24) {
			const part = list.slice(i, i + 24).map((p) => ({ program: p, compiled: compile(p) }));
			const jobs = part.flatMap(({ compiled }) => [
				{ compiled, interventions: [] },
				{ compiled, interventions: patchesOf(set) }
			]);
			const results = await runReference(jobs, 48);
			for (const [k, item] of part.entries()) {
				const model = (await runModel(item.program)).trace;
				if (firstDifference(results[2 * k].trace, model) === -1) continue;
				if (set.length > 0) {
					const variant = (await runModel(item.program, variantsOf(set))).trace;
					if (firstDifference(results[2 * k + 1].trace, variant) !== -1) continue;
				}
				smaller = item.program;
				break;
			}
		}
		if (smaller === null) return current;
		current = smaller;
	}
}

// -------------------------------------------------------------------------------------------------------------
// CLI

function parseArgs(argv) {
	const args = { runs: 2000, seed: 1, show: null, shrink: true, summary: false, multiRoot: false, json: false, history: true, controls: false };
	for (let i = 0; i < argv.length; i++) {
		const a = argv[i];
		if (a === '--runs') args.runs = Number(argv[++i]);
		else if (a === '--seed') args.seed = Number(argv[++i]);
		else if (a === '--show') args.show = Number(argv[++i]);
		else if (a === '--no-shrink') args.shrink = false;
		else if (a === '--summary') args.summary = true;
		else if (a === '--multi-root') args.multiRoot = true;
		else if (a === '--json') args.json = true;
		else if (a === '--no-history') args.history = false;
		else if (a === '--controls') args.controls = true;
		else throw new Error(`unknown argument ${a}`);
	}
	return args;
}

const args = parseArgs(process.argv.slice(2));

/** A program, its compiled module and both traces */
async function load(seeds) {
	const items = seeds.map((seed) => {
		const program = generate(seed, args);
		return { seed, program, compiled: compile(program) };
	});
	const references = await runReference(items.map(({ compiled }) => ({ compiled, interventions: [] })));
	for (const [i, item] of items.entries()) {
		item.reference = references[i].trace;
		item.leaked = references[i].leaked;
		const { trace, outdated } = await runModel(item.program);
		item.model = trace;
		item.outdated = outdated;
		item.diff = firstDifference(item.reference, item.model);
	}
	return items;
}

const sideBySide = (reference, model, from, to) => {
	const lines = [];
	for (let i = Math.max(0, from); i < Math.min(to, Math.max(reference.length, model.length)); i++) {
		const mark = reference[i] === model[i] ? ' ' : '*';
		lines.push(`${mark} ${String(i).padStart(4)}  ${String(reference[i] ?? '').padEnd(24)} ${model[i] ?? ''}`);
	}
	return lines.join('\n');
};

if (args.show !== null) {
	const [item] = await load([args.show]);
	if (item.diff === -1) {
		console.log(print(item.program, 'runes'));
		console.log(sideBySide(item.reference, item.model, 0, Infinity));
		console.log('traces agree');
		process.exit(0);
	}
	const sets = (await attribute([item])).get(item);
	const set = hypotheses.filter((h) => sets[0]?.includes(h.id));
	// (shrinking a program that no set explains would end at a program with some known cause)
	const program = args.shrink && set.length > 0 ? await shrink(item.program, set) : item.program;
	const [{ trace: reference }] = await runReference([{ compiled: compile(program), interventions: [] }]);
	const { trace: model } = await runModel(program);
	const diff = firstDifference(reference, model);
	console.log(print(program, 'runes'));
	if (args.json) console.log(JSON.stringify(program));
	console.log(sideBySide(reference, model, 0, diff + 25));
	console.log(`first difference at ${diff}; attributed to: ${attributionText(sets)}${set.length === 0 ? ' (not shrunk)' : ''}`);
	process.exit(1);
}

const seeds = Array.from({ length: args.runs }, (_, i) => args.seed + i);
const items = await load(seeds);
let failed = false;
const fail = (text) => {
	failed = true;
	console.log(`FAIL: ${text}`);
};
const list = (xs) => (xs.length === 0 ? '' : ` (seeds ${xs.map((x) => x.seed).join(', ')})`);

// --- agreement, and the disagreements by attribution

const disagreeing = items.filter((item) => item.diff !== -1);
// an instance of the runtime per program must be as good as a process per program
for (const item of disagreeing) {
	if (item.compiled.error !== undefined) continue;
	const [{ trace }] = await runProcess([{ code: item.compiled.code, interventions: [] }]);
	if (firstDifference(trace, item.reference) !== -1) fail(`seed ${item.seed}: another trace in a process of its own`);
}
const attributions = await attribute(disagreeing);

const listed = args.multiRoot
	? { disagreements: {}, invariant: {}, history: null }
	: JSON.parse(readFileSync(new URL('./baseline.json', import.meta.url), 'utf8'));
const baseline = listed.disagreements;
const groups = new Map();
for (const item of disagreeing) {
	const sets = attributions.get(item);
	const text = attributionText(sets);
	if (!groups.has(text)) groups.set(text, []);
	groups.get(text).push(item);
	const entry = baseline[item.seed];
	const accepted = isAccepted(sets);
	if (args.summary) {
		const part = (trace) => JSON.stringify(trace.slice(item.diff, item.diff + 3));
		console.log(`seed ${item.seed}: ${text} @${item.diff}: reference ${part(item.reference)} model ${part(item.model)}`);
	}
	if (accepted) {
		if (entry !== undefined) fail(`seed ${item.seed} is in baseline.json but attributed to confirmed defects (${text})`);
	} else if (entry === undefined) {
		fail(`seed ${item.seed}: ${text}, not in baseline.json`);
		if (!args.summary) console.log(sideBySide(item.reference, item.model, item.diff - 6, item.diff + 4));
	} else if (entry.attribution !== text) {
		fail(`seed ${item.seed}: ${text}, but baseline.json has ${entry.attribution}`);
	} else if (!entry.reason) fail(`seed ${item.seed} has no reason in baseline.json`);
}
for (const seed of Object.keys(baseline).map(Number)) {
	const item = items.find((x) => x.seed === seed);
	if (item !== undefined && item.diff === -1) fail(`seed ${seed} is in baseline.json but agrees`);
}

const events = items.reduce((n, item) => n + item.reference.length, 0);
console.log(`${items.length} programs (seeds ${args.seed}..${args.seed + args.runs - 1}), ${events} trace events`);
const cutOff = items.filter((item) => item.diff === -1 && isCutOff(item.reference));
console.log(`  equal traces: ${items.length - disagreeing.length - cutOff.length}`);
console.log(`  equal up to the trace limit, then cut off: ${cutOff.length}${list(cutOff)}`);
const accepted = [...groups].filter(([, xs]) => isAccepted(attributions.get(xs[0])));
const others = [...groups].filter(([, xs]) => !isAccepted(attributions.get(xs[0])));
const total = (xs) => xs.reduce((n, [, g]) => n + g.length, 0);
console.log(`  attributed to confirmed defects: ${total(accepted)}`);
for (const [text, xs] of accepted) console.log(`    ${text}: ${xs.length}${list(xs)}`);
const attributed = others.filter(([text]) => text !== 'unexplained');
console.log(`  attributed, but not to confirmed defects only: ${total(attributed)}`);
for (const [text, xs] of attributed) console.log(`    ${text}: ${xs.length}${list(xs)}`);
const unexplained = groups.get('unexplained') ?? [];
console.log(`  unexplained: ${unexplained.length}${list(unexplained)}`);

// --- the model by itself

const pending = items.filter((item) => item.outdated.length > 0);
console.log(
	`  the model leaves effects out of date after a flush: ${pending.length}${list(pending)}, ` +
		`of which equal traces: ${pending.filter((x) => x.diff === -1).length}`
);
for (const item of items) {
	const expected = listed.invariant[item.seed] !== undefined;
	if (item.outdated.length > 0 && !expected) fail(`seed ${item.seed}: effects out of date, not in baseline.json`);
	if (item.outdated.length === 0 && expected) fail(`seed ${item.seed}: no effect out of date, but baseline.json says so`);
}

// --- history dependence

if (args.history) {
	const runnable = items.filter((item) => item.compiled.error === undefined);
	const jobs = (interventions) => runnable.map((item) => ({ code: item.compiled.code, interventions }));
	const [shared, sharedUnlinked] = await Promise.all([
		runProcess(jobs([]), { shared: true }),
		runProcess(jobs([unlinkLeaked.id]), { shared: true })
	]);
	const differs = runnable.filter((item, i) => firstDifference(shared[i].trace, item.reference) !== -1);
	// the patch may change what a program does by itself, so its effect on the history is measured with the patch on
	const suspects = runnable
		.map((item, i) => ({ item, trace: sharedUnlinked[i].trace }))
		.filter(({ item, trace }) => firstDifference(trace, item.reference) !== -1);
	const alone = await runReference(
		suspects.map(({ item }) => ({ compiled: item.compiled, interventions: [unlinkLeaked.id] }))
	);
	const remaining = suspects.filter(({ trace }, i) => firstDifference(trace, alone[i].trace) !== -1).map((x) => x.item);
	const leaking = runnable.filter((item) => item.leaked.some((x) => x.startsWith('linked batches')));
	const agreeing = differs.filter((x) => x.diff === -1);
	console.log(`history: programs that leave batches linked: ${leaking.length}${list(leaking)}`);
	console.log(`  run differently after the others in one process: ${differs.length}${list(differs)}`);
	console.log(`    of which equal to the model by themselves: ${agreeing.length}`);
	console.log(`  still run differently if left-over batches are unlinked: ${remaining.length}${list(remaining)}`);
	if (remaining.length > 0) fail('history dependence that left-over batches do not explain');
	for (const name of new Set(runnable.flatMap((item) => item.leaked))) {
		if (name.startsWith('linked batches')) continue;
		const xs = runnable.filter((item) => item.leaked.includes(name));
		console.log(`  programs that leave ${name} set: ${xs.length}${list(xs)}`);
	}
	// which programs run differently depends on all programs before them
	const { history } = listed;
	const expected = history?.first === args.seed && history.runs === args.runs ? history.seeds : [];
	if (String(expected) !== String(differs.map((x) => x.seed))) {
		fail('the programs that run differently after the others are not those in baseline.json');
	}
}

// --- controls

if (args.controls) {
	const agreeing = items.filter((item) => item.diff === -1);
	for (const h of hypotheses) {
		const references = await runReference(
			agreeing.map(({ compiled }) => ({ compiled, interventions: patchesOf([h]) }))
		);
		const changed = [];
		for (const [i, item] of agreeing.entries()) {
			const model = h.variants === undefined ? item.model : (await runModel(item.program, h.variants)).trace;
			if (firstDifference(references[i].trace, model) !== -1) changed.push(item);
		}
		console.log(`control ${h.id}: ${changed.length} of ${agreeing.length} agreeing programs disagree with it${list(changed)}`);
	}
}

process.exit(failed ? 1 : 0);
