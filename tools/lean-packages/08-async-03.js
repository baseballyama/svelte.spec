#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-03) for synchronized updates: the view,
 * the commit, the rebase and the merge of batches, from the Lean model of asynchronous reactivity
 * (formal/lean/SvelteAsync/Pkg08Async03*.lean, `svelte-model pkg-08-async-03`):
 *
 * - view-*: updates while an overlapping and an independent batch are open: the requests of the new
 *   evaluations contain the writes of the first and not those of the second (async.batch.view);
 * - wait-*: an update with several async expressions that settle one after the other
 *   (async.batch.wait, async.batch.commit);
 * - independent-*: a batch commits, and its effects run, while an earlier batch waits, also when both
 *   evaluate the same expression (async.batch.independent);
 * - rebase-*: a commit after which an open batch evaluates an expression again (async.batch.rebase);
 * - merge-*: batches that are done first, or have no async work, and overlap an earlier batch
 *   (async.batch.merge);
 * - overlap-*: two to four batches that write the same source and settle in their order
 *   (async.batch.overlap);
 * - supersede-*: the outcome of a replaced run arrives after the merge, with a value that no evaluation
 *   computes (async.batch.supersede);
 * - fork-*: forks are in no view, and a committed fork behaves as a batch (async.batch.view,
 *   async.batch.commit, async.batch.merge).
 * - signal-*: an evaluation that requested an abort signal is replaced by one of a later batch, which is
 *   merged at once, while it has pending work (async.batch.merge, step 3 of sec-commitbatch);
 * - past-*: such a merge past a third batch, which the merged one overlaps too: the two are committed
 *   while the third one is open (async.batch.merge). From the merge on, the calls are not compared, because
 *   the evaluations of the third batch in its new view are implementation-defined.
 *
 * Every test checks, after the mount and after every input, the DOM, the runs of the effects with the
 * values that they read, and the calls that the input started. A program is cut at the first input after
 * which the result is implementation-defined, or decided by a known defect of the reference (`cutAt`).
 *
 *   node tools/lean-packages/08-async-03.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-03';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');
const PER_FAMILY = 7;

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

/** An expression: `{src}`, `{der}`, `{add: [a, b]}`. @typedef {any} Expr */

/** @param {Expr} e @returns {string} */
function js(e) {
	if ('src' in e) return `s${e.src}`;
	if ('der' in e) return `d${e.der}`;
	return `${js(e.add[0])} + ${js(e.add[1])}`;
}

/** @param {any} node */
const bold = (node) => ({ el: 'b', children: [node] });

/**
 * A random component and a random list of inputs.
 * @param {() => number} r
 * @param {{ overlap: number, fork?: boolean, order?: 'first' | 'last', stale?: boolean, sig?: boolean }} o the
 *   probability that an update writes source 0; whether there are forks; which pending run settles more
 *   often; whether obsolete runs settle; whether expression 0 calls `getAbortSignal()`
 */
function program(r, o) {
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const nS = 2 + int(2);
	const src = () => ({ src: int(nS) });
	const sum = () => {
		const a = int(nS);
		return { add: [{ src: a }, { src: (a + 1 + int(nS - 1)) % nS }] };
	};
	const deriveds = int(2) ? [sum()] : [];
	const asyncs = Array.from({ length: 1 + int(3) }, (_, j) => ({ expr: j === 0 ? { src: 0 } : r() < 0.6 ? sum() : src(), ...(o.sig && j === 0 ? { sig: true } : {}) }));
	// no effect reads the derived: the reference runs it again although the derived is unchanged
	// (test 08-async/effect-unchanged-derived-while-batch-pending)
	const effects = Array.from({ length: 1 + int(2) }, src);
	const template = [
		{
			el: 'p',
			children: [
				...Array.from({ length: nS }, (_, i) => bold({ tag: { src: i } })),
				...deriveds.map((_, k) => bold({ tag: { der: k } })),
				...asyncs.map((_, j) => bold({ await: j }))
			]
		}
	];
	const next = Array.from({ length: nS }, () => 1);
	const writes = () => {
		/** @type {number[][]} */
		const ws = [];
		const write = (/** @type {number} */ i) => {
			// the sum of values of different sources tells which writes it contains
			if (!ws.some((w) => w[0] === i)) ws.push([i, next[i]++ * 10 ** i]);
		};
		write(r() < o.overlap ? 0 : 1 + int(nS - 1));
		if (r() < 0.25) write(int(nS));
		return ws;
	};
	/** @type {any[]} */
	const inputs = asyncs.map(() => ({ pick: 0 }));
	/** @type {number[]} */
	const forks = [];
	for (let k = 0; k < 14; k++) {
		const x = r();
		if (o.fork && x < 0.15) {
			forks.push(inputs.length);
			inputs.push({ fork: writes() });
		} else if (o.fork && x < 0.35 && forks.length) {
			const [m] = forks.splice(int(forks.length), 1);
			inputs.push(r() < 0.75 ? { commit: m } : { discard: m });
		} else if (o.stale && x < 0.25) inputs.push({ stale: 0 });
		else if (x < 0.55) inputs.push({ update: writes() });
		else inputs.push({ pick: o.order === 'first' ? 0 : o.order === 'last' ? 60 - 1 - int(2) : int(4) });
	}
	return { sources: Array(nS).fill(0), deriveds, asyncs, effects, template, inputs };
}

/** `count` batches that write source 0, then their work settles in their order. @param {() => number} r */
function inTurn(r) {
	const p = program(r, { overlap: 1 });
	const count = 2 + Math.floor(r() * 3);
	const updates = Array.from({ length: count }, (_, k) => ({
		update: [[0, k + 1], ...(r() < 0.4 ? [[1, 10 * (k + 1)]] : [])]
	}));
	return { ...p, inputs: [...p.asyncs.map(() => ({ pick: 0 })), ...updates, ...Array.from({ length: count * p.asyncs.length }, () => ({ pick: 0 }))] };
}

/**
 * Batch x writes source 0, batch y sources 1 and 2, and batch z sources 0 and 1. The evaluation of
 * expression 0 in z replaces that of x, which requested an abort signal, so z is merged into x, past y,
 * which it overlaps. Then the work of the merged batch settles, in any order; the work of y never does.
 * @param {() => number} r
 */
function past(r) {
	const p = program(r, { overlap: 1, sig: true });
	const int = (/** @type {number} */ n) => Math.floor(r() * n);
	const asyncs = [{ expr: { src: 0 }, sig: true }, { expr: { add: [{ src: 1 }, { src: 2 }] } }];
	if (int(2)) asyncs.push({ expr: { add: [{ src: 0 }, { src: 1 }] } });
	const deriveds = [{ add: [{ src: int(3) }, { src: int(3) }] }];
	const effects = [{ src: 0 }, { src: 1 }, { src: 2 }].filter(() => r() < 0.7);
	const template = [{ el: 'p', children: [...[0, 1, 2].map((i) => bold({ tag: { src: i } })), bold({ tag: { der: 0 } }), ...asyncs.map((_, j) => bold({ await: j }))] }];
	const [x, y1, y2, z0, z1] = [1 + int(3), 10 * (1 + int(3)), 100 * (1 + int(3)), 4 + int(3), 10 * (4 + int(3))];
	const requests = [z0, z1, z0 + z1].slice(0, asyncs.length);
	const settle = requests.map((q, j) => ({ resolve: [j, q, 1000 * (j + 1) + q] }));
	for (let i = settle.length - 1; i > 0; i--) settle.push(...settle.splice(int(i + 1), 1));
	return {
		...p,
		sources: [0, 0, 0],
		deriveds,
		asyncs,
		effects,
		template,
		inputs: [...asyncs.map(() => ({ pick: 0 })), { update: [[0, x]] }, { update: [[1, y1], [2, y2]] }, { update: [[0, z0], [1, z1]] }, ...settle]
	};
}

// ---- the component ------------------------------------------------------------------------------

/** @param {any} p @param {string} name */
function component(p, name) {
	const sig = p.asyncs.some((/** @type {any} */ a) => a.sig);
	const imports = [...(p.inputs.some((/** @type {any} */ i) => i.fork) ? ['fork'] : []), ...(sig ? ['getAbortSignal'] : [])];
	const lines = ['<script>', ...(imports.length ? [`\timport { ${imports.join(', ')} } from 'svelte';`, ''] : [])];
	p.sources.forEach((/** @type {number} */ v, /** @type {number} */ i) => lines.push(`\tlet s${i} = $state(${v});`));
	p.deriveds.forEach((/** @type {Expr} */ e, /** @type {number} */ k) => lines.push(`\tlet d${k} = $derived(${js(e)});`));
	lines.push(
		'',
		'\t// the calls of `q`: `key` is the expression and its request',
		'\tconst calls = [];',
		'\t// the runs of the effects: the effect and the value that it read',
		'\tconst effects = [];',
		'',
		'\tfunction q(j, request) {',
		'\t\tconst call = { key: `${j}:${request}`, settled: false };',
		'\t\tcalls.push(call);',
		'\t\treturn new Promise((resolve) => (call.resolve = resolve));',
		'\t}',
		'',
		...(sig ? ['\t// a call of `q` whose evaluation requests its abort signal', '\tfunction withSignal(j, request) {', '\t\tgetAbortSignal();', '\t\treturn q(j, request);', '\t}', ''] : [])
	);
	p.effects.forEach((/** @type {Expr} */ e, /** @type {number} */ i) => lines.push(`\t$effect(() => void effects.push([${i}, ${js(e)}]));`));
	lines.push(
		'',
		'\tfunction update(writes) {',
		'\t\tfor (const [i, v] of writes) {',
		...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\t\t${i ? 'else ' : ''}if (i === ${i}) s${i} = v;`),
		'\t\t}',
		'\t}',
		'',
		`\tglobalThis.${name} = {`,
		'\t\tcalls,',
		'\t\teffects,',
		'\t\tupdate,',
		...(p.inputs.some((/** @type {any} */ i) => i.fork) ? ['\t\tfork: (writes) => fork(() => update(writes)),'] : []),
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
			if ('await' in n) return `{await ${p.asyncs[n.await].sig ? 'withSignal' : 'q'}(${n.await}, ${js(p.asyncs[n.await].expr)})}`;
			return `<${n.el}>${markup(p, n.children)}</${n.el}>`;
		})
		.join('');
}

// ---- the expectations ---------------------------------------------------------------------------

/** The values that the DOM shows (`null`: nothing is shown). @param {string[] | null} dom */
const values = (dom) => (dom === null ? null : dom.filter((t) => t.startsWith('v:')).map((t) => t.slice(2)).join(' '));

/** @param {any} o */
function expectation(o) {
	const started = o.started.map((/** @type {any} */ [j, q]) => `${j}:${q}`);
	return { shown: values(o.dom), effects: o.effects, calls: [...new Set(started)].sort() };
}

/**
 * The number of inputs that are compared. Not compared (sec-annex-e-async-list, unless another section
 * is named): runs of several batches that settle in one task (`multi`,
 * sec-annex-f-async-settled-one-task); batches that overlap only by the outcomes of one expression
 * (`overlap`); a write of an open batch or fork that a commit supersedes (`sup`); a merge that changes the view of
 * a batch that stays open (`view`); a source that two earlier batches write, of which one is in the
 * view (`viewGap`); and a committed fork that writes a source to which another batch has given a new
 * committed value since the fork was created (`forkPrevious`): while the fork's batch is open, the
 * reference evaluates the other batches with the value from before the fork, and shows it when they are
 * committed, so that a committed value is reverted; and a fork that is committed while an earlier open batch
 * holds a later write to one of its sources (`forkLate`): the reference replaces the later write by that of
 * the fork (against async.fork.commit-order).
 *
 * With `past`, a program ends with the first commit past an open batch. A new view of the batch that stays
 * open does not cut it: what shows is specified, and only the evaluations of that batch are not.
 * @param {any} res @param {boolean} [past]
 */
function cutAt(res, past) {
	const n = res.steps.findIndex((/** @type {any} */ o) => o.multi || o.overlap || (!past && (o.sup || o.view)) || o.viewGap || o.forkPrevious || o.forkLate);
	return n < 0 ? res.steps.length : n;
}

/**
 * The kinds of the events that an input causes. The batch of the `m`-th input has the id `m + 1`.
 * @param {any} input @param {any} prev @param {any} o @param {any[]} inputs @returns {Set<string>}
 */
function events(input, prev, o, inputs) {
	const out = new Set();
	const n = o.commits.length - prev.commits.length;
	const last = o.commits.at(-1) ?? [];
	const has = (/** @type {any[]} */ l, /** @type {number} */ x) => l.some((ids) => ids.includes(x));
	if (n > 0) {
		out.add('commit');
		if (last.length > 1) out.add('merged-commit');
		// an earlier batch stays open
		if (o.open.some((/** @type {number[]} */ ids) => ids[0] < last[0])) {
			out.add('independent');
			if (o.effects.length) out.add('independent-effects');
		}
		// a merged batch is committed before an earlier batch that it overlaps
		const srcs = (/** @type {number} */ id) => (inputs[id - 1].update ?? []).map((/** @type {number[]} */ w) => w[0]);
		if (last.some((/** @type {number} */ b) => o.open.flat().some((/** @type {number} */ a) => a > last[0] && a < b && srcs(a).some((/** @type {number} */ i) => srcs(b).includes(i))))) out.add('past');
		// a batch that stays open evaluates an expression again
		if (o.started.length) out.add('rebase');
	}
	if (o.open.some((/** @type {number[]} */ ids) => ids.length > 1 && !prev.open.some((/** @type {number[]} */ x) => x.length === ids.length && x[0] === ids[0]))) out.add('merge');
	if (input.update && o.open.length > prev.open.length && prev.open.length > 1) {
		const mine = input.update.map((/** @type {number[]} */ w) => w[0]);
		const over = prev.written.map((/** @type {number[]} */ ws) => ws.some((i) => mine.includes(i)));
		if (over.includes(true) && over.includes(false)) out.add('view');
	}
	// the batch of an update is merged although its work has only begun (step 3 of CommitBatch)
	if (input.update && n === 0 && o.started.length && o.open.length === prev.open.length) out.add('merge-at-once');
	if (input.update && n === 0 && o.pending.length > prev.pending.length) out.add('wait');
	if (input.stale !== undefined && o.resolved) out.add('stale');
	if (input.commit !== undefined) out.add(n > 0 ? 'fork-commit' : has(o.open, input.commit + 1) ? 'fork-open' : 'fork-other');
	if (input.fork) out.add('fork');
	return out;
}

/** @typedef {{ steps: any[], seen: string[], count: (e: string) => number }} Run */

const FAMILIES = [
	{
		name: 'view',
		spec: ['async.batch.view', 'async.batch.commit'],
		description: 'the evaluations of a batch see the writes of the earlier open batches that overlap it, and not those of the other open batches',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.5, order: 'first' }),
		keep: (/** @type {Run} */ x) => x.count('view') >= 1 && x.count('commit') >= 2
	},
	{
		name: 'wait',
		spec: ['async.batch.wait', 'async.batch.commit'],
		description: 'while a batch has pending work, nothing that it changed shows and its effects do not run; when its last run settles, the batch is committed',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.7, order: 'first' }),
		keep: (/** @type {Run} */ x, /** @type {any} */ p) => p.asyncs.length === 3 && x.steps.some((s) => s.calls.length === 3 && s.action.update) && x.count('commit') >= 3 && x.count('independent') === 0
	},
	{
		name: 'independent',
		spec: ['async.batch.independent', 'async.batch.wait'],
		description: 'a batch that overlaps no earlier open batch is committed as soon as its own work is done, and its effects run, while the earlier batches wait',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.5, order: 'last' }),
		keep: (/** @type {Run} */ x) => x.count('independent') >= 2 && x.count('independent-effects') >= 1
	},
	{
		name: 'rebase',
		spec: ['async.batch.rebase', 'async.batch.independent'],
		description: 'after the commit of another batch, an open batch evaluates again the expressions whose dependencies have changed, and waits for them',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.5 }),
		keep: (/** @type {Run} */ x) => x.count('rebase') >= 2 && x.steps.length >= 9
	},
	{
		name: 'merge',
		spec: ['async.batch.merge', 'async.batch.wait'],
		description: 'a batch that is done and overlaps an earlier open batch is merged into it, and both show together',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.4, order: 'last' }),
		keep: (/** @type {Run} */ x) => x.count('merge') >= 1 && x.count('merged-commit') >= 1
	},
	{
		name: 'overlap',
		spec: ['async.batch.overlap', 'async.batch.commit'],
		description: 'batches that change the same state and whose work settles in their order are committed in turn, and every intermediate state shows',
		make: inTurn,
		keep: (/** @type {Run} */ x) => x.count('commit') >= 3
	},
	{
		name: 'supersede',
		spec: ['async.batch.supersede', 'async.batch.merge'],
		description: 'the run of a later batch replaces the run of the earlier batch into which it is merged: the earlier batch does not wait for the replaced run, whose outcome never shows',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.9, order: 'last', stale: true }),
		keep: (/** @type {Run} */ x) => x.count('stale') >= 1 && x.count('merged-commit') >= 1
	},
	{
		name: 'fork',
		spec: ['async.batch.view', 'async.batch.commit', 'async.batch.merge'],
		description: 'the writes of a fork are in no view of another batch and do not show; a committed fork is committed, or merged, like any other batch',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.4, order: 'first', fork: true }),
		keep: (/** @type {Run} */ x) => x.count('fork-commit') >= 1 && x.count('fork-open') >= 1
	},
	{
		name: 'signal',
		spec: ['async.batch.merge', 'async.batch.wait'],
		description: 'a batch that replaces an evaluation that requested an abort signal is merged at once into the batch of that evaluation, and both show together',
		make: (/** @type {() => number} */ r) => program(r, { overlap: 0.6, sig: true }),
		keep: (/** @type {Run} */ x) => x.count('merge-at-once') >= 2 && x.count('merged-commit') >= 1
	},
	{
		name: 'past',
		spec: ['async.batch.merge'],
		description: 'a batch that replaced an evaluation that requested an abort signal is committed with the batch of that evaluation, although another earlier batch that it overlaps is still open',
		past: true,
		make: past,
		keep: (/** @type {Run} */ x) => x.count('past') === 1
	}
];

/** @param {any} f @param {any} mount @param {any[]} steps @param {string} name */
function test(f, mount, steps, name) {
	const rows = steps.map((s) => `\t${JSON.stringify(s)}`).join(',\n');
	const forks = steps.some((s) => s.action.fork);
	return `// Generated by tools/lean-packages/08-async-03.js from the Lean model of asynchronous reactivity
// (formal/lean/SvelteAsync/Pkg08Async03*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * After the mount and after each input: the values that the paragraph shows, the runs of the effects
 * (the effect and the value that it read), and the calls that the input started (the expression and its
 * request).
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

	async test({ assert, target, tick }) {
		const api = globalThis.${name};
		let seen = 0;
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			const p = target.querySelector('p');
			assert.equal(p && [...p.querySelectorAll('b')].map((x) => x.textContent).join(' '), expected.shown, label + ': DOM');
			assert.deepEqual(api.effects.splice(0), expected.effects, label + ': effects');
			const calls = [...new Set(api.calls.slice(seen).map((c) => c.key))].sort();
			seen = api.calls.length;
			${f.past ? 'if (expected.calls !== undefined) ' : ''}assert.deepEqual(calls, expected.calls, label + ': calls');
		};
		await check('mount', mount);${forks ? '\n\t\tconst forks = [];' : ''}
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);${
				forks
					? `
			else if (action.fork) forks[n] = api.fork(action.fork);
			else if ('commit' in action) forks[action.commit].commit();
			else if ('discard' in action) forks[action.discard].discard();`
					: ''
			}
			else assert.ok(api.resolve(...action.resolve) > 0, 'step ' + n + ': pending call');
			await check('step ' + n + ': ' + JSON.stringify(action), step);
		}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

/** @param {any[]} programs @returns {any[]} */
function runModel(programs) {
	const res = JSON.parse(execFileSync(BIN, ['pkg-08-async-03'], { input: JSON.stringify(programs), encoding: 'utf8', maxBuffer: 1 << 28 }));
	if (res.error) throw new Error(res.error);
	return res;
}

/** @type {Map<string, string>} */
const files = new Map();
/** @type {Record<string, any>} */
const stats = {};
for (const [k, f] of FAMILIES.entries()) {
	const r = rng(8300 + k);
	const programs = Array.from({ length: 1500 }, () => f.make(r));
	const results = runModel(programs);
	let n = 0;
	for (const [i, p] of programs.entries()) {
		if (n === PER_FAMILY) break;
		const res = results[i];
		const mount = expectation(res.mount);
		let prev = res.mount;
		/** @type {string[]} */
		const seen = [];
		/** the index of the step of each input @type {number[]} */
		const index = [];
		const cut = cutAt(res, f.past);
		const steps = res.steps.slice(0, cut).flatMap((/** @type {any} */ o, /** @type {number} */ m) => {
			const input = p.inputs[m];
			if (('pick' in input || 'stale' in input) && !o.resolved) return [];
			index[m] = index.filter((x) => x !== undefined).length;
			seen.push(...events(input, prev, o, p.inputs));
			const action = o.resolved
				? { resolve: [`${o.resolved[0]}:${o.resolved[1]}`, o.resolved[2]] }
				: 'commit' in input
					? { commit: index[input.commit] }
					: 'discard' in input
						? { discard: index[input.discard] }
						: input;
			const step = { action, ...expectation(o) };
			if (f.past && (o.view || o.sup)) step.calls = undefined;
			prev = o;
			return [step];
		});
		if (!f.keep({ steps, seen, count: (e) => seen.filter((x) => x === e).length }, p)) continue;
		const name = `${f.name}-${String(n++).padStart(2, '0')}`;
		const api = `__formal_pkg_08_async_03_${name.replace('-', '_')}`;
		files.set(`${name}/main.svelte`, component({ ...p, inputs: steps.map((/** @type {any} */ s) => s.action) }, api));
		files.set(`${name}/test.js`, test(f, mount, steps, api));
	}
	if (n < PER_FAMILY) throw new Error(`${f.name}: only ${n} programs`);
	stats[f.name] = n;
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
