#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-05) for fork objects and for abort
 * signals across batches, from the Lean model of asynchronous reactivity
 * (formal/lean/SvelteAsync/Pkg08Async05*.lean, `svelte-model pkg-08-async-05`):
 *
 * - commit-*: `commit()` of forks whose work has settled, or is pending (async.fork.commit,
 *   async.fork.commit-promise);
 * - overlap-*: `commit()` of a settled fork that overlaps an earlier open batch (async.fork.commit,
 *   async.fork.commit-promise);
 * - again-*: `commit()` and `discard()` of committed and of discarded forks (async.fork.commit-again,
 *   async.fork.discard-after-commit, async.fork.commit-discarded);
 * - superseded-*: `commit()` of a fork whose writes were all written again by a committed batch
 *   (async.fork.commit-superseded);
 * - calls-*: `fork()` in an effect, in the function of a fork, after unflushed changes, and with a
 *   function that throws (async.fork.timing, async.fork.throws);
 * - abort-*: the signals of evaluations that batches replace (async.abort.rerun, async.abort.reason);
 * - fork-abort-*: the signals while forks evaluate and are committed (async.abort.fork-speculative,
 *   async.abort.fork-commit, async.abort.reason);
 * - fixed-*: programs written by hand for cases that the random ones do not reach.
 *
 * A step of a program is a list of calls that are made without returning to the event loop. A test checks,
 * at the end of the calls, the DOM, the values of the sources and the results of the calls of `fork()`, and
 * after a flush the signals that were aborted, and
 * after the step has settled the DOM, the promises of `commit()`, the calls of `q` that started, and the
 * signals that were aborted. A program is cut at the first step after which the result is
 * implementation-defined, or decided by a known defect of the reference (`cutAt`).
 *
 * When `commit()` is called while the work of the fork is pending, the model aborts the signals of the
 * replaced evaluations at once (async.abort.fork-commit), and the reference when the batch of the fork is
 * committed. The tests accept both (`late`): they require that the signals are aborted when the promise of
 * `commit()` has resolved. A program is cut before such a call that replaces an evaluation of another open
 * batch, because the reference then does not merge the two batches at once (step 3 of sec-commitbatch), and
 * shows other intermediate states. It is also cut before a step that commits an evaluation of which an
 * older run in another open batch is still valid: the text does not say whether that run replaces the
 * committed evaluation at once (the model) or when its batch is committed (the reference).
 *
 *   node tools/lean-packages/08-async-05.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-05';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** @param {number} a */
function rng(a) {
	return () => {
		a |= 0;
		a = (a + 0x6d2b79f5) | 0;
		let t = Math.imul(a ^ (a >>> 15), 1 | a);
		t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

// ---- programs -----------------------------------------------------------------------------------

/** An expression: `{src}`, `{add: [a, b]}`. @typedef {any} Expr */

/** @param {Expr} e @returns {string} */
const js = (e) => ('src' in e ? `s${e.src}` : `${js(e.add[0])} + ${js(e.add[1])}`);

/** @param {any} node */
const bold = (node) => ({ el: 'b', children: [node] });

/** @param {number} nS @param {any[]} asyncs @param {any[][]} steps */
const component = (nS, asyncs, steps) => ({
	sources: Array(nS).fill(0),
	asyncs,
	template: [{ el: 'p', children: [...Array.from({ length: nS }, (_, i) => bold({ tag: { src: i } })), ...asyncs.map((_, j) => bold({ await: j }))] }],
	steps: [...asyncs.map(() => [{ pick: 0 }]), ...steps]
});

/**
 * A random component and random steps.
 * @param {() => number} r
 * @param {{ update: number, fork: number, commit: number, discard?: number, again?: number, odd?: number,
 *   overlap: number }} o the weights of the steps (the rest settles a run): updates,
 *   forks, `commit()` and `discard()` of a fork that is neither committed nor discarded, a call on a fork
 *   that is, and calls of `fork()` that throw or follow a change; and the probability that an update writes
 *   source 0
 */
function program(r, o) {
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const asyncs = Array.from({ length: 1 + int(2) }, (_, j) => ({
		expr: j === 0 ? { src: 0 } : r() < 0.5 ? { src: 1 } : { add: [{ src: 0 }, { src: 1 }] },
		sig: true
	}));
	const next = Array.from({ length: nS }, () => 1);
	const writes = () => {
		/** @type {number[][]} */
		const ws = [];
		const write = (/** @type {number} */ i) => {
			if (!ws.some((w) => w[0] === i)) ws.push([i, next[i]++ * 10 ** i]);
		};
		write(r() < o.overlap ? 0 : 1 + int(nS - 1));
		if (r() < 0.3) write(int(nS));
		return ws;
	};
	const fn = () => writes().map((w) => (r() < 0.2 ? { add: [w[0], int(nS), 10 ** w[0] * (3 + int(3))] } : { write: w }));
	/** @type {any[][]} */
	const steps = [];
	let made = 0;
	/** @type {number[]} */
	const live = [];
	/** @type {number[]} */
	const over = [];
	for (let k = 0; k < 14; k++) {
		let x = r();
		const on = (/** @type {number | undefined} */ w) => {
			if (w !== undefined && x >= 0 && x < w) return ((x = -1), true);
			if (x >= 0) x -= w ?? 0;
			return false;
		};
		if (on(o.update)) steps.push([{ write: writes() }]);
		else if (on(o.fork)) {
			live.push(made++);
			steps.push([{ fork: fn() }]);
		} else if (on(o.commit)) {
			if (!live.length) continue;
			const [m] = live.splice(int(live.length), 1);
			over.push(m);
			steps.push([{ commit: m }]);
		} else if (on(o.discard)) {
			if (!live.length) continue;
			const [m] = live.splice(int(live.length), 1);
			over.push(m);
			steps.push([{ discard: m }]);
		} else if (on(o.again)) {
			if (!over.length) continue;
			const m = over[int(over.length)];
			steps.push([[{ commit: m }], [{ discard: m }], [{ discard: m }, { commit: m }]][int(3)]);
		} else if (on(o.odd)) {
			const kind = int(5);
			if (kind === 0) steps.push([{ effectFork: [{ throw: 9 }] }]);
			else if (kind === 1) steps.push([...(int(2) ? [{ write: writes() }] : []), { fork: [...fn(), { throw: 1 + int(9) }] }]);
			else if (kind === 2) steps.push([{ fork: [...fn(), { fork: [{ throw: 9 }], catch: false }] }]);
			else {
				live.push(made++);
				if (kind === 3) steps.push([{ fork: [{ fork: [{ throw: 9 }], catch: true }, ...fn()] }]);
				else steps.push([{ write: writes() }, { fork: fn() }]);
			}
		} else steps.push([{ pick: int(4) }]);
	}
	return component(nS, asyncs, steps);
}

/**
 * One or two batches that overlap, then a fork that overlaps them; the work of the fork settles, it is
 * committed, and the work of the merged batch settles. An independent update may come between them.
 * @param {() => number} r
 */
function overlapping(r) {
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const p = program(r, { update: 1, fork: 0, commit: 0, overlap: 1 });
	const n = p.asyncs.length;
	const last = Array.from({ length: n }, () => [{ pick: 59 }]);
	const steps = [
		[{ write: [[0, 1], ...(int(2) ? [[1, 10]] : [])] }],
		...(int(2) ? [[{ write: [[0, 2]] }]] : []),
		[{ fork: [{ write: [0, 3] }, ...(int(2) ? [{ write: [1, 30] }] : [])] }],
		...last.slice(int(2)),
		...(int(3) ? [] : [[{ write: [[1, 40]] }]]),
		[{ commit: 0 }],
		...Array.from({ length: 6 }, () => [{ pick: int(3) }])
	];
	return component(p.sources.length, p.asyncs, steps);
}

const FAMILIES = [
	{
		name: 'commit',
		spec: ['async.fork.commit', 'async.fork.commit-promise'],
		description: 'commit() applies the changes of a fork before it returns, shows them at once if the work of the fork has settled, and its promise resolves when the batch is committed',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.08, fork: 0.2, commit: 0.2, overlap: 0.6 }),
		keep: (/** @type {(e: string) => number} */ n) => n('shown-at-once') >= 1 && n('commit-waits') >= 1 && n('resolved-later') >= 1,
		count: 6
	},
	{
		name: 'overlap',
		spec: ['async.fork.commit', 'async.fork.commit-promise'],
		description: 'the changes of a settled fork that overlaps an earlier batch do not show, and the promise of commit() does not resolve, before that batch is committed',
		make: overlapping,
		keep: (/** @type {(e: string) => number} */ n) => n('commit-merged') >= 1 && n('resolved-later') >= 1,
		count: 6
	},
	{
		name: 'again',
		spec: ['async.fork.commit-again', 'async.fork.discard-after-commit', 'async.fork.commit-discarded'],
		description: 'commit() of a committed fork applies nothing again and resolves, discard() of it has no effect, and commit() of a discarded fork rejects with fork_discarded',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.1, fork: 0.15, commit: 0.15, discard: 0.1, again: 0.25, overlap: 0.6 }),
		keep: (/** @type {(e: string) => number} */ n) => n('commit-committed') >= 1 && n('discard-committed') >= 1 && n('commit-discarded') >= 1,
		count: 5
	},
	{
		name: 'superseded',
		spec: ['async.fork.commit-superseded', 'async.fork.commit-promise'],
		description: 'commit() of a fork whose writes were all replaced by those of a later committed batch applies nothing, and its promise resolves',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.25, fork: 0.15, commit: 0.2, overlap: 0.9 }),
		keep: (/** @type {(e: string) => number} */ n) => n('commit-superseded') >= 1,
		sup: true,
		count: 5
	},
	{
		name: 'calls',
		spec: ['async.fork.timing', 'async.fork.throws'],
		description: 'fork() throws fork_timing in an effect and in the function of a fork, flushes the pending changes first, and applies nothing if its function throws',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.05, fork: 0.05, commit: 0.15, odd: 0.4, overlap: 0.6 }),
		keep: (/** @type {(e: string) => number} */ n) => n('effect-timing') >= 1 && n('nested-timing') >= 1 && n('nested-caught') >= 1 && n('throws') >= 1 && n('flushed-first') >= 1,
		count: 5
	},
	{
		name: 'abort',
		spec: ['async.abort.rerun', 'async.abort.reason'],
		description: 'a new run aborts, with an Error, the signals of the committed run and of the runs of the earlier batches in its view, and not those of the other batches',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.5, fork: 0, commit: 0, overlap: 0.5 }),
		keep: (/** @type {(e: string) => number} */ n) => n('abort') >= 3 && n('not-aborted') >= 1,
		count: 6
	},
	{
		name: 'fork-abort',
		spec: ['async.abort.fork-speculative', 'async.abort.fork-commit', 'async.abort.reason'],
		description: 'the evaluations of a fork abort no signal of the evaluations outside it; commit() aborts, with an Error, the signals of those that they replace',
		make: (/** @type {() => number} */ r) => program(r, { update: 0.15, fork: 0.2, commit: 0.2, overlap: 0.7 }),
		keep: (/** @type {(e: string) => number} */ n) => n('speculative') >= 2 && n('commit-aborts') >= 2,
		count: 6
	}
];

const S0 = { expr: { src: 0 }, sig: true };
const S1 = { expr: { src: 1 }, sig: true };
/** Programs written by hand. */
const FIXED = [
	{
		name: 'fixed-unchanged',
		spec: ['async.fork.commit-superseded', 'async.fork.commit-promise'],
		description: 'commit() of a fork whose writes left the state unchanged applies nothing, and its promise resolves',
		program: component(2, [S0], [[{ fork: [{ write: [0, 0] }] }], [{ commit: 0 }], [{ fork: [] }], [{ commit: 1 }, { commit: 1 }]])
	},
	{
		name: 'fixed-superseded-twice',
		spec: ['async.fork.commit-superseded', 'async.fork.commit-promise'],
		description: 'commit() of a fork each of whose writes was replaced by that of another committed batch applies nothing, and its promise resolves',
		sup: true,
		program: component(2, [], [[{ fork: [{ write: [0, 7] }, { write: [1, 70] }] }], [{ write: [[0, 1]] }], [{ write: [[1, 10]] }], [{ commit: 0 }], [{ commit: 0 }]])
	},
	{
		name: 'fixed-superseded-discarded',
		spec: ['async.fork.commit-discarded', 'async.fork.commit-superseded'],
		description: 'commit() of a superseded fork rejects if discard() was called on it before, and resolves if it was called after the first commit()',
		sup: true,
		program: component(1, [S0], [
			[{ fork: [{ write: [0, 7] }] }],
			[{ fork: [{ write: [0, 8] }] }],
			[{ write: [[0, 1]] }],
			[{ resolve: [0, 1, 1001] }],
			[{ discard: 0 }, { commit: 0 }],
			[{ commit: 1 }, { discard: 1 }, { commit: 1 }]
		])
	},
	{
		name: 'fixed-other-writes',
		spec: ['async.fork.commit', 'async.fork.commit-promise', 'async.abort.fork-commit'],
		description: 'commit() applies the writes of a fork, also one that reads what it wrote, and aborts the signals of the evaluations that it replaces',
		program: component(2, [S0, S1], [
			[{ fork: [{ write: [0, 5] }, { add: [1, 0, 10] }] }],
			[{ resolve: [0, 5, 1005] }],
			[{ resolve: [1, 15, 2015] }],
			[{ commit: 0 }]
		])
	},
	{
		name: 'fixed-commit-unflushed',
		spec: ['async.fork.commit', 'async.fork.commit-promise', 'async.abort.fork-commit'],
		description: 'commit() called after changes that have not been flushed applies the writes of the fork as made when the fork was created, before it returns',
		program: component(3, [S1], [
			[{ fork: [{ write: [0, 5] }, { write: [1, 10] }] }],
			[{ resolve: [0, 10, 1010] }],
			[{ write: [[2, 100]] }, { commit: 0 }],
			[{ fork: [{ write: [0, 6] }, { write: [2, 200] }] }],
			[{ write: [[2, 300]] }, { commit: 1 }]
		])
	},
	{
		name: 'fixed-discard-committed-pending',
		spec: ['async.fork.discard-after-commit', 'async.fork.commit-again', 'async.fork.commit-promise'],
		description: 'discard() of a fork that is committed, but whose batch still waits for its work, has no effect, and the promises of all calls of commit() resolve with the batch',
		program: component(2, [S0], [
			[{ fork: [{ write: [0, 5] }, { write: [1, 10] }] }],
			[{ commit: 0 }, { discard: 0 }],
			[{ discard: 0 }, { commit: 0 }],
			[{ resolve: [0, 5, 1005] }],
			[{ discard: 0 }, { commit: 0 }]
		])
	},
	{
		name: 'fixed-superseded-pending',
		spec: ['async.fork.commit-superseded', 'async.fork.commit-promise'],
		description: 'commit() of a fork that still waits for its work applies nothing and its promise resolves at once, if a later committed batch has written all that it wrote',
		sup: true,
		program: component(2, [S0], [
			[{ fork: [{ write: [0, 7] }] }],
			[{ write: [[0, 1], [1, 10]] }],
			[{ resolve: [0, 1, 1001] }],
			[{ commit: 0 }],
			[{ commit: 0 }]
		])
	}
];

// ---- the component ------------------------------------------------------------------------------

/** @param {any} p @param {string} name @param {any[]} steps */
function source(p, name, steps) {
	const text = JSON.stringify(steps.map((s) => s.calls));
	const has = (/** @type {string} */ s) => text.includes(`"${s}":`);
	const forks = has('fork') || has('effectFork');
	const sig = p.asyncs.length > 0;
	const imports = [...(has('effectFork') ? ['flushSync'] : []), ...(forks ? ['fork'] : []), ...(sig ? ['getAbortSignal'] : [])];
	const lines = ['<script>', ...(imports.length ? [`\timport { ${imports.join(', ')} } from 'svelte';`, ''] : [])];
	p.sources.forEach((/** @type {number} */ v, /** @type {number} */ i) => lines.push(`\tlet s${i} = $state(${v});`));
	lines.push('', '\t// the calls of `q`: `key` is the expression and its request, `signal` that of the evaluation', '\tconst calls = [];', '');
	if (sig)
		lines.push(
			'\tfunction q(j, request) {',
			'\t\tconst call = { key: `${j}:${request}`, signal: getAbortSignal(), settled: false };',
			'\t\tcalls.push(call);',
			'\t\treturn new Promise((resolve) => (call.resolve = resolve));',
			'\t}',
			''
		);
	lines.push(
		'\tconst values = () => [' + p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `s${i}`).join(', ') + '];',
		'',
		'\tfunction write([i, v]) {',
		...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
		'\t}',
		''
	);
	if (forks)
		lines.push(
			'\t// the function of a fork, given by its statements',
			'\tfunction run(statements) {',
			'\t\tfor (const s of statements) {',
			'\t\t\tif (s.write) write(s.write);',
			...(has('add') ? ['\t\t\tif (s.add) write([s.add[0], values()[s.add[1]] + s.add[2]]);'] : []),
			...(has('throw') ? ["\t\t\tif ('throw' in s) throw `user:${s.throw}`;"] : []),
			...(has('catch')
				? ['\t\t\tif (s.fork) {', '\t\t\t\ttry {', '\t\t\t\t\tfork(() => run(s.fork));', '\t\t\t\t} catch (error) {', '\t\t\t\t\tif (!s.catch) throw error;', '\t\t\t\t}', '\t\t\t}']
				: []),
			'\t\t}',
			'\t}',
			''
		);
	lines.push(`\tglobalThis.${name} = {`, '\t\tcalls,', '\t\tvalues,', '\t\tupdate: (writes) => writes.forEach(write),');
	if (forks) lines.push('\t\tfork: (statements) => fork(() => run(statements)),');
	if (has('effectFork'))
		lines.push(
			'\t\teffectFork(statements) {',
			'\t\t\tlet error;',
			'\t\t\tconst stop = $effect.root(() => {',
			'\t\t\t\t$effect(() => {',
			'\t\t\t\t\ttry {',
			'\t\t\t\t\t\tfork(() => run(statements));',
			'\t\t\t\t\t} catch (e) {',
			'\t\t\t\t\t\terror = e;',
			'\t\t\t\t\t}',
			'\t\t\t\t});',
			'\t\t\t});',
			'\t\t\tflushSync();',
			'\t\t\tstop();',
			'\t\t\tif (error) throw error;',
			'\t\t},'
		);
	lines.push(
		'\t\tresolve(key, value) {',
		'\t\t\tconst found = calls.filter((c) => c.key === key && !c.settled);',
		'\t\t\tfor (const c of found) {',
		'\t\t\t\tc.settled = true;',
		'\t\t\t\tc.resolve(value);',
		'\t\t\t}',
		'\t\t\treturn found.length;',
		'\t\t}',
		'\t};',
		'</script>',
		'',
		markup(p, p.template),
		''
	);
	return lines.join('\n');
}

/** @param {any} p @param {any[]} nodes @returns {string} */
function markup(p, nodes) {
	return nodes
		.map((n) => {
			if ('tag' in n) return `{${js(n.tag)}}`;
			if ('await' in n) return `{await q(${n.await}, ${js(p.asyncs[n.await].expr)})}`;
			return `<${n.el}>${markup(p, n.children)}</${n.el}>`;
		})
		.join('');
}

// ---- the expectations ---------------------------------------------------------------------------

/** The values that the DOM shows (`null`: nothing is shown). @param {string[] | null} dom */
const shown = (dom) => (dom === null ? null : dom.filter((t) => t.startsWith('v:')).map((t) => t.slice(2)).join(' '));

/** @param {any[]} calls */
const keys = (calls) => calls.map(([j, q]) => `${j}:${q}`).sort();
/** @param {any} o */
const aborted = (o) => o.calls.filter((/** @type {any} */ c) => c[3]);

/**
 * What the state after a step adds to that before it. The number of equal calls in one step is not
 * compared.
 * @param {any} o @param {any} prev
 */
function expectation(o, prev) {
	const before = keys(aborted(prev));
	const now = keys(aborted(o)).filter((k) => {
		const i = before.indexOf(k);
		if (i >= 0) before.splice(i, 1);
		return i < 0;
	});
	return { shown: shown(o.dom), promises: o.promises, started: [...new Set(keys(o.calls.slice(prev.calls.length)))], aborted: now };
}

/**
 * The number of steps that are compared; see `cutAt` of 08-async-03.js for the flags. `sup`
 * (sec-annex-e-async-list: whether a batch or fork of which a write was superseded evaluates again) does
 * not cut the programs about superseded forks.
 * @param {any} res @param {boolean} [sup]
 */
function cutAt(res, sup) {
	const n = res.steps.findIndex((/** @type {any} */ s) => {
		const o = s.after;
		return o.multi || o.overlap || (!sup && o.sup) || o.view || o.viewGap || o.forkPrevious || o.forkLate;
	});
	return n < 0 ? res.steps.length : n;
}

/** The kinds of the events of a step. @param {any[]} calls @param {any} prev @param {any} step @param {any} state @returns {string[]} */
function events(calls, prev, step, state) {
	const { sync, after } = step;
	/** @type {string[]} */
	const out = [];
	const added = after.promises.slice(prev.promises.length);
	if (prev.promises.some((/** @type {string} */ p, /** @type {number} */ i) => p === 'pending' && after.promises[i] === 'resolved')) out.push('resolved-later');
	const newAborts = aborted(after).length - aborted(prev).length;
	let forked = 0;
	for (const c of calls) {
		if ('commit' in c) {
			const st = state[c.commit];
			if (st) out.push(`commit-${st}`);
			else {
				state[c.commit] = 'committed';
				if (prev.gone[c.commit]) out.push('commit-superseded');
				else if (shown(sync.dom) !== shown(prev.dom)) out.push('shown-at-once');
				else if (added.includes('pending')) {
					out.push('commit-waits');
					if (state.settledFork(c.commit)) out.push('commit-merged');
				}
			}
		} else if ('discard' in c) {
			if (state[c.discard]) out.push(`discard-${state[c.discard]}`);
			else state[c.discard] = 'discarded';
		} else if (c.effectFork) out.push('effect-timing');
		else if (c.fork) {
			const result = step.sync.results[forked++];
			if (result === 'fork_timing') out.push('nested-timing');
			else if (result !== 'ok') out.push('throws');
			else if (c.fork.some((/** @type {any} */ s) => s.fork)) out.push('nested-caught');
			if (calls[0].write) out.push('flushed-first');
			if (after.calls.length > prev.calls.length && newAborts === 0 && !calls[0].write) out.push('speculative');
		} else if (c.write && after.calls.length > prev.calls.length) {
			if (newAborts > 0) out.push('abort');
			// a run of an earlier batch for the same expression keeps its signal
			const mine = after.calls.slice(prev.calls.length).map((/** @type {any} */ x) => x[0]);
			if (prev.pending.length && prev.calls.some((/** @type {any} */ x, /** @type {number} */ i) => mine.includes(x[0]) && !after.calls[i][3])) out.push('not-aborted');
		}
	}
	return out;
}

/** @param {any} f @param {any} mount @param {any[]} steps @param {string} name */
function test(f, mount, steps, name) {
	const rows = steps.map((s) => `\t${JSON.stringify(s)}`).join(',\n');
	const text = JSON.stringify(steps.map((s) => s.calls));
	const has = (/** @type {string} */ s) => text.includes(`"${s}":`);
	const forks = has('fork') || has('effectFork');
	const late = steps.some((s) => s.late);
	return `// Generated by tools/lean-packages/08-async-05.js from the Lean model of asynchronous reactivity
// (formal/lean/SvelteAsync/Pkg08Async05*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * \`calls\`: what the step calls, without returning to the event loop. \`sync\`: the values that the
 * paragraph shows and those of the state when the calls have returned${forks ? ', and the results of `fork()`' : ''}. The rest is
 * compared when everything has settled: the values that the paragraph shows, the promises of all calls of
 * \`commit()\`, and the calls of \`q\` (the expression and its request) that started and whose signal was
 * aborted, which is compared also after a \`flushSync()\` that follows the calls.${late ? ' `late`: calls whose signal is aborted in this step or in a later one.' : ''}
 */
const mount = ${JSON.stringify(mount)};
const steps = [
${rows}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick, flushSync }) {
		const api = globalThis.${name};
		const promises = [];
		const reported = new Set();
		let seen = 0;
		const shown = () => {
			const p = target.querySelector('p');
			return p && [...p.querySelectorAll('b')].map((x) => x.textContent).join(' ');
		};
		const code = (error) => (typeof error === 'string' ? error : /fork_\\w+/.exec(error.message)[0]);
		// the calls whose signal is aborted, other than those of earlier steps
		const newlyAborted = (expected) => api.calls.filter((c) => c.signal.aborted && !reported.has(c)${late ? ' && !expected.late?.includes(c.key)' : ''});
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			assert.equal(shown(), expected.shown, label + ': DOM');
			assert.deepEqual(promises, expected.promises, label + ': promises');
			const started = [...new Set(api.calls.slice(seen).map((c) => c.key))].sort();
			seen = api.calls.length;
			assert.deepEqual(started, expected.started, label + ': started calls');
			const aborted = newlyAborted(expected);
			for (const c of aborted) {
				reported.add(c);
				assert.ok(c.signal.reason instanceof Error, label + ': reason of ' + c.key);
			}
			assert.deepEqual(aborted.map((c) => c.key).sort(), expected.aborted, label + ': aborted signals');
		};
		await check('mount', mount);${forks ? '\n\t\tconst forks = [];' : ''}
		for (const [n, step] of steps.entries()) {
			const label = 'step ' + n + ': ' + JSON.stringify(step.calls);${forks ? '\n\t\t\tconst results = [];' : ''}
			for (const c of step.calls) {
				if (c.write) api.update(c.write);
				if (c.resolve) assert.ok(api.resolve(...c.resolve) > 0, label + ': pending call');${
					forks
						? `
				if (c.fork${has('effectFork') ? ' || c.effectFork' : ''}) {
					try {
						${has('effectFork') ? 'forks.push(c.fork ? api.fork(c.fork) : api.effectFork(c.effectFork));' : 'forks.push(api.fork(c.fork));'}
						results.push('ok');
					} catch (error) {
						results.push(code(error));
					}
				}`
						: ''
				}${
					has('commit')
						? `
				if ('commit' in c) {
					const i = promises.push('pending') - 1;
					forks[c.commit].commit().then(
						() => (promises[i] = 'resolved'),
						(error) => (promises[i] = code(error))
					);
				}`
						: ''
				}${has('discard') ? `\n\t\t\t\tif ('discard' in c) forks[c.discard].discard();` : ''}
			}
			if (step.sync) {
				assert.deepEqual({ shown: shown(), values: api.values()${forks ? ', results' : ''} }, step.sync, label + ': before anything settles');
				// the signals are aborted in the flush, not when the work settles
				flushSync();
				assert.deepEqual(newlyAborted(step).map((c) => c.key).sort(), step.aborted, label + ': aborted in the flush');
			}
			await check(label, step);
		}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

/** @param {any[]} programs @returns {any[]} */
function runModel(programs) {
	const res = JSON.parse(execFileSync(BIN, ['pkg-08-async-05'], { input: JSON.stringify(programs), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (res.error) throw new Error(res.error);
	return res;
}

/** @type {Map<string, string>} */
const files = new Map();

/**
 * Write the test of a program, if it is kept. @param {any} f @param {string} name @param {any} p
 * @param {any} res @param {(n: (e: string) => number) => boolean} keep @returns {boolean}
 */
function emit(f, name, p, res, keep) {
	let prev = res.mount;
	const mount = { ...expectation(res.mount, { ...res.mount, calls: [] }), aborted: keys(aborted(res.mount)) };
	/** @type {string[]} */
	const seen = [];
	/** @type {any} */
	const state = {};
	const steps = [];
	const cut = cutAt(res, f.sup);
	/** the requests of the runs of each fork @type {Map<number, any[]>} */
	const work = new Map();
	state.settledFork = (/** @type {number} */ k) =>
		(work.get(k) ?? []).length > 0 && (work.get(k) ?? []).every(([j, q]) => !prev.pending.some((/** @type {any} */ r) => r[0] === j && r[1] === q));
	/** the signals of which the abort may be seen later, and the promise that must be pending then @type {any[]} */
	const late = [];
	/** the forks of which `commit()` was called */
	const first = new Set();
	const finish = () => {
		if (!keep((e) => seen.filter((x) => x === e).length)) return false;
		if (!steps.some((s) => s.calls.some((/** @type {any} */ c) => c.fork || c.effectFork))) for (const s of steps) delete s.sync?.results;
		const api = `__formal_pkg_08_async_05_${name.replaceAll('-', '_')}`;
		files.set(`${name}/main.svelte`, source(p, api, steps));
		files.set(`${name}/test.js`, test(f, mount, steps, api));
		return true;
	};
	let made = 0;
	for (let m = 0; m < cut; m++) {
		const s = res.steps[m];
		/** @type {any[]} */
		let calls = p.steps[m];
		const settles = calls.some((c) => 'pick' in c || 'resolve' in c);
		if (settles) {
			if (!s.resolved.length) continue;
			const [j, q, v] = s.resolved[0];
			calls = [{ resolve: [`${j}:${q}`, v] }];
		}
		seen.push(...events(calls, prev, s, state));
		for (const r of s.sync.results) if (r === 'ok') work.set(made++, s.after.calls.slice(prev.calls.length));
		const exp = expectation(s.after, prev);
		const committed = s.after.commits.slice(prev.commits.length).flat();
		if (s.after.calls.some((/** @type {any} */ x, /** @type {number} */ n) => x[3] && x[5] && !prev.calls[n]?.[3] && committed.includes(x[2]))) return finish();
		for (const c of calls) {
			if (!('commit' in c) || prev.promises.length === s.after.promises.length || first.has(c.commit)) continue;
			first.add(c.commit);
			const i = s.after.promises.length - 1;
			if (s.after.promises[i] !== 'pending' || state.settledFork(c.commit) || !exp.aborted.length) {
				if (exp.aborted.length) seen.push('commit-aborts');
				continue;
			}
			const open = new Set(prev.open.flat());
			const replaced = s.after.calls.filter((/** @type {any} */ x, /** @type {number} */ n) => x[3] && !prev.calls[n]?.[3]);
			if (replaced.some((/** @type {any} */ x) => open.has(x[2]))) return finish();
			late.push({ keys: exp.aborted, promise: i });
			exp.aborted = [];
		}
		for (const l of [...late]) {
			if (s.after.promises[l.promise] === 'pending') continue;
			exp.aborted = [...exp.aborted, ...l.keys].sort();
			seen.push('commit-aborts');
			late.splice(late.indexOf(l), 1);
		}
		const waiting = late.flatMap((l) => l.keys);
		if (exp.aborted.some((/** @type {string} */ k) => waiting.includes(k))) return finish();
		const sync = settles ? undefined : { shown: shown(s.sync.dom), values: s.sync.values, ...(f.forks === false ? {} : { results: s.sync.results }) };
		steps.push({ calls, sync, ...exp, ...(waiting.length ? { late: waiting } : {}) });
		prev = s.after;
	}
	return finish();
}

/** @type {Record<string, number>} */
const stats = {};
for (const [k, f] of FAMILIES.entries()) {
	const r = rng(8500 + k);
	const programs = Array.from({ length: 1500 }, () => f.make(r));
	const results = runModel(programs);
	let n = 0;
	for (const [i, p] of programs.entries()) {
		if (n === f.count) break;
		if (emit(f, `${f.name}-${String(n).padStart(2, '0')}`, p, results[i], f.keep)) n++;
	}
	if (n < f.count) throw new Error(`${f.name}: only ${n} programs`);
	stats[f.name] = n;
}
for (const [i, res] of runModel(FIXED.map((f) => f.program)).entries()) {
	const f = FIXED[i];
	if (cutAt(res, f.sup) < res.steps.length) throw new Error(`${f.name} is cut`);
	emit(f, f.name, f.program, res, () => true);
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!files.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${[...files.keys()].filter((f) => f.endsWith('/test.js')).length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(JSON.stringify(stats));
}
