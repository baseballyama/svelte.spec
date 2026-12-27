#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-11) for equal values of async deriveds
 * (async.derived.equal) and for the abort signals of synchronous deriveds, blocks and effects across batches and forks
 * (async.abort.effect), from the Lean model formal/lean/SvelteAsync/Pkg08Async11*.lean (`svelte-model
 * pkg-08-async-11`). The model gives, after the mount and after each input, the values shown, the evaluations started
 * and the aborted signals. lib/08-async-11-programs.js makes the component and the test of a program.
 *
 *   node tools/lean-packages/08-async-11.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { component, steps, test } from './lib/08-async-11-programs.js';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '08-async-11';
const OUT = path.join(ROOT, 'tests', 'suite', `90-formal-pkg-${KEY}`);
const MODEL = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

// ---- the notation of the programs ----------------------------------------------------------------

const s = (/** @type {number} */ i) => ['src', i];
const n = (/** @type {number} */ k) => ['nod', k];
const add = (/** @type {any} */ a, /** @type {any} */ b) => ['add', a, b];
const ite = (/** @type {any} */ c, /** @type {any} */ a, /** @type {any} */ b) => ['ite', c, a, b];
const lit = (/** @type {number} */ v) => ['lit', v];

/** A reaction with and without `getAbortSignal()`. @param {string} kind @param {string} [as] */
const node = (kind, as) => (/** @type {any} */ expr, /** @type {any} */ more = {}) => ({ kind, ...(as ? { as } : {}), expr, ...more });
const derived = node('sync');
const asyncDerived = node('asy');
const awaited = node('asy', 'await');
const effect = node('eff', 'user');
const pre = node('eff', 'pre');
const text = node('eff', 'text');
const block = node('block');
const sig = { sig: true };

const update = (/** @type {number[][]} */ ...ws) => ({ update: ws });
const fork = (/** @type {number[][]} */ ...ws) => ({ fork: ws });
/** The k-th pending evaluation, the oldest first, settles. @param {number} pick @param {number} [value] */
const settle = (pick, value) => (value === undefined ? { pick } : { pick, value });

const EQUAL = 'async.derived.equal';
const EFFECT = 'async.abort.effect';

/** @type {{ name: string, spec: string[], description: string, sources: number[], nodes: any[], inputs: any[] }[]} */
const PROGRAMS = [
	{
		name: 'equal-committed',
		spec: [EQUAL],
		description: 'an async derived resolves to its committed value: no async expression, sync derived, block or effect that depends only on it runs again; with another value, all of them do',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), effect(n(0)), awaited(n(1)), text(n(0)), block(ite(n(0), lit(1), lit(0)), sig)],
		inputs: [settle(0, 5), settle(0), update([0, 1]), settle(0, 5), update([0, 2]), settle(0, 6), settle(0)]
	},
	{
		name: 'equal-own-batch',
		spec: [EQUAL, 'async.abort.rerun'],
		description: 'the runs of an async derived request signals, so that a second update joins the open batch of the first: the second run resolves to the value of the first one, which only the batch has, and the pending evaluation that a reader started with it is kept',
		sources: [0],
		nodes: [asyncDerived(s(0), sig), derived(n(0), sig), awaited(n(1)), awaited(s(0))],
		inputs: [settle(0, 5), settle(0), settle(0), update([0, 1]), settle(0, 7), update([0, 2]), settle(1, 7), settle(0), settle(0)]
	},
	{
		name: 'equal-included-batch',
		spec: [EQUAL, 'async.batch.view'],
		description: 'the run of an async derived in a later batch resolves to the value that an earlier open batch gave the derived: no reader runs in the later batch',
		sources: [0],
		nodes: [asyncDerived(s(0)), awaited(n(0)), awaited(s(0))],
		inputs: [settle(0, 5), settle(0), settle(0), update([0, 1]), settle(0, 7), update([0, 2]), settle(2, 7), settle(0), settle(0), settle(0)]
	},
	{
		name: 'equal-not-committed',
		spec: [EQUAL],
		description: 'the run of an async derived in a later batch resolves to the committed value while an earlier open batch in its view has another one: the value has changed in the view, and the reader runs',
		sources: [0],
		nodes: [asyncDerived(s(0)), awaited(n(0)), awaited(s(0))],
		inputs: [settle(0, 5), settle(0), settle(0), update([0, 1]), settle(0, 7), update([0, 2]), settle(2, 5), settle(0), settle(0), settle(0), settle(0)]
	},
	{
		name: 'equal-chain',
		spec: [EQUAL],
		description: 'an async derived that reads another one: an equal value of the first keeps the second as it is, and an equal value of the second keeps its reader as it is',
		sources: [0],
		nodes: [asyncDerived(s(0)), asyncDerived(n(0)), awaited(n(1))],
		inputs: [settle(0, 5), settle(0, 6), settle(0), update([0, 1]), settle(0, 5), update([0, 2]), settle(0, 7), settle(0, 6)]
	},
	{
		name: 'equal-fork',
		spec: [EQUAL, 'async.abort.fork-speculative'],
		description: 'in a fork, an async derived resolves to its committed value: nothing that depends only on it runs in the fork or when it is committed, and no signal is aborted',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), effect(n(0)), awaited(n(1))],
		inputs: [settle(0, 5), settle(0), fork([0, 1]), settle(0, 5), { commit: 0 }]
	},
	{
		name: 'derived-async-value',
		spec: [EFFECT],
		description: 'the signal of a synchronous derived that reads an async derived is aborted when the async derived has a new value, not when its run starts',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), update([0, 1]), settle(0), settle(0)]
	},
	{
		name: 'derived-source-and-async',
		spec: [EFFECT],
		description: 'a synchronous derived reads a source and an async derived that depends on it: it is evaluated with the old and then with the new value of the async derived, and each time the signal of the evaluation before is aborted',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(add(n(0), s(0)), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), update([0, 1]), settle(0), settle(0)]
	},
	{
		name: 'derived-batches',
		spec: [EFFECT, 'async.abort.rerun', 'async.batch.merge'],
		description: 'a synchronous derived evaluated in a later batch replaces its evaluation in the earlier batch of the view: that signal is aborted, and the changes are shown together',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), awaited(n(1)), awaited(s(0))],
		inputs: [settle(0), settle(0), settle(0), update([0, 1]), settle(0), update([0, 2]), settle(2), settle(0), settle(0)]
	},
	{
		name: 'derived-batches-kept',
		spec: [EFFECT, 'async.batch.view'],
		description: 'a later batch that does not evaluate the synchronous derived again does not abort its signal in the earlier batch',
		sources: [0, 0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), awaited(n(1)), awaited(add(s(0), s(1)))],
		inputs: [settle(0), settle(0), settle(0), update([0, 1]), settle(0), update([0, 1], [1, 5]), settle(0), settle(0), settle(0)]
	},
	{
		name: 'derived-chain',
		spec: [EFFECT],
		description: 'synchronous deriveds that read each other, each with a signal: one whose value is the same does not make its reader run, and the signal of the reader stays',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(ite(n(0), lit(1), lit(0)), sig), derived(n(1), sig), awaited(n(2))],
		inputs: [settle(0, 5), settle(0), update([0, 1]), settle(0, 6), update([0, 2]), settle(0, 0), settle(0)]
	},
	{
		name: 'effects-async-value',
		spec: [EFFECT],
		description: 'effects of all kinds with signals that read an async derived run when the batch is committed, and only then are the signals of their last runs aborted',
		sources: [0],
		nodes: [asyncDerived(s(0)), pre(n(0), sig), effect(n(0), sig), awaited(s(0)), text(n(0), sig)],
		inputs: [settle(0), settle(0), update([0, 1]), settle(0), settle(0)]
	},
	{
		name: 'effects-batches',
		spec: [EFFECT, 'async.batch.effects', 'async.batch.overlap'],
		description: 'effects with signals read a source that two open batches write: at the commit of each batch they run once, and only then are the signals of their last runs aborted',
		sources: [0],
		nodes: [pre(s(0), sig), effect(s(0), sig), awaited(s(0))],
		inputs: [settle(0), update([0, 1]), update([0, 2]), settle(0), settle(0)]
	},
	{
		name: 'effects-merged',
		spec: [EFFECT, 'async.batch.effects', 'async.batch.supersede'],
		description: 'a later batch is merged into an earlier one that writes the same source: effects with signals run once for both, and one signal is aborted for each',
		sources: [0],
		nodes: [pre(s(0), sig), effect(s(0), sig), awaited(s(0)), text(s(0), sig)],
		inputs: [settle(0), update([0, 1]), update([0, 2]), settle(1)]
	},
	{
		name: 'effects-independent',
		spec: [EFFECT, 'async.batch.effects', 'async.batch.independent'],
		description: 'an effect with a signal reads two sources that two batches without a common source write: the commit of the later batch runs it, and that of the earlier one runs it again; each run aborts the signal of the last one',
		sources: [0, 0],
		nodes: [effect(add(s(0), s(1)), sig), awaited(s(0)), awaited(s(1))],
		inputs: [settle(0), settle(0), update([0, 1]), update([1, 10]), settle(1), settle(0)]
	},
	{
		name: 'block-batches',
		spec: [EFFECT, 'async.abort.rerun', 'async.batch.merge'],
		description: 'the condition of a block requests a signal: a later batch evaluates it again, which aborts the signal of its evaluation in the earlier batch of the view, and the changes are shown together',
		sources: [0],
		nodes: [awaited(s(0)), block(ite(s(0), lit(1), lit(0)), sig)],
		inputs: [settle(0), update([0, 1]), update([0, 2]), settle(0)]
	},
	{
		name: 'fork-new-content',
		spec: [EFFECT, 'async.abort.fork-discard'],
		description: 'a fork creates the content of a block, in which a synchronous derived and an async expression request signals: the discard of the fork aborts them',
		sources: [0],
		nodes: [block(ite(s(0), lit(1), lit(0))), derived(s(0), { ...sig, par: [0, 1] }), awaited(n(1), { ...sig, par: [0, 1] }), awaited(lit(3))],
		inputs: [settle(0), fork([0, 1]), { discard: 0 }]
	},
	{
		name: 'fork-discard',
		spec: [EFFECT, 'async.abort.fork-discard', 'async.abort.fork-speculative'],
		description: 'evaluations of a synchronous derived in a fork abort nothing in the real world, and the discard of the fork aborts their signals',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), effect(n(1), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), fork([0, 1]), settle(0), { discard: 0 }]
	},
	{
		name: 'fork-commit',
		// fails after some tests of packages 08-async-03, -05 and -08, which leave state of svelte 5.59.2 behind
		isolate: true,
		spec: [EFFECT, 'async.abort.fork-commit', 'async.abort.fork-speculative'],
		description: 'the commit of a fork whose work is done aborts the signals of the evaluations of a synchronous derived and of an effect in the real world that those of the fork replace',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), effect(n(1), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), fork([0, 1]), settle(0), settle(0), { commit: 0 }]
	},
	{
		name: 'fork-commit-pending',
		spec: [EFFECT, 'async.abort.fork-commit'],
		description: 'a fork is committed while an async derived is pending: the synchronous derived that reads it is evaluated when it settles, and then the signal of its evaluation in the real world is aborted',
		sources: [0],
		nodes: [asyncDerived(s(0)), derived(n(0), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), fork([0, 1]), { commit: 0 }, settle(0), settle(0)]
	},
	{
		name: 'fork-and-update',
		spec: [EFFECT, 'async.abort.fork-speculative'],
		description: 'an update is made and committed while a fork is open: it aborts the signals of the real world, and not those of the fork',
		sources: [0, 0],
		nodes: [asyncDerived(add(s(0), s(1))), derived(n(0), sig), awaited(n(1))],
		inputs: [settle(0), settle(0), fork([0, 1]), settle(0), update([1, 10]), { discard: 0 }, settle(0), settle(0)]
	},
	{
		name: 'block-destroyed',
		spec: [EFFECT, 'async.abort.destroy'],
		description: 'the signals of a synchronous derived, an async expression and an effect in a block are aborted when the batch that removes the content is committed',
		sources: [0, 1],
		nodes: [awaited(s(1)), block(ite(s(1), lit(1), lit(0))), derived(s(0), { ...sig, par: [1, 1] }), awaited(n(2), { ...sig, par: [1, 1] }), text(s(0), { ...sig, par: [1, 1] })],
		inputs: [settle(0), settle(0), update([1, 0]), settle(0)]
	},
	{
		name: 'derived-disconnected',
		spec: [EFFECT, 'reactivity.abort.disconnect'],
		description: 'the signal of a synchronous derived is aborted when the effect that read it runs again without reading it',
		sources: [0],
		nodes: [derived(lit(3), sig), effect(ite(s(0), lit(1), n(0))), awaited(s(0))],
		inputs: [settle(0), update([0, 1]), settle(0)]
	}
];

// ---- output --------------------------------------------------------------------------------------

const results = JSON.parse(execFileSync(MODEL, ['pkg-08-async-11'], { input: JSON.stringify(PROGRAMS), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (results.error) throw new Error(results.error);

/** @type {Map<string, string>} */
const files = new Map();
PROGRAMS.forEach((p, i) => {
	const last = results[i].at(-1);
	if (!last.shown || last.batches || last.pending.length) throw new Error(`${p.name}: work is left: ${JSON.stringify(last)}`);
	results[i].forEach((/** @type {any} */ r, /** @type {number} */ k) => {
		if (k > 0 && 'pick' in p.inputs[k - 1] && !r.input) throw new Error(`${p.name}: input ${k} settles nothing`);
	});
	const api = `__formal_pkg_08_async_11_${p.name.replaceAll('-', '_')}`;
	const logged = p.nodes.flatMap((x, j) => (x.kind === 'asy' || x.kind === 'eff' ? [j] : []));
	files.set(`${p.name}/main.svelte`, component(p, api));
	files.set(`${p.name}/test.js`, test({ ...p, logged }, steps(p, results[i]), api));
});

const names = new Set(PROGRAMS.map((p) => p.name));
const extra = fs.existsSync(OUT) ? fs.readdirSync(OUT).filter((d) => !names.has(d)) : [];
if (check) {
	const bad = [...files].filter(([f, t]) => !fs.existsSync(path.join(OUT, f)) || fs.readFileSync(path.join(OUT, f), 'utf8') !== t).map(([f]) => f);
	if (bad.length || extra.length) {
		console.error(`out of date: ${[...bad, ...extra].join(', ')}`);
		process.exit(1);
	}
} else {
	for (const d of extra) fs.rmSync(path.join(OUT, d), { recursive: true });
	for (const [f, t] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), t);
	}
}
console.log(`${PROGRAMS.length} tests in ${path.relative(ROOT, OUT)}`);
