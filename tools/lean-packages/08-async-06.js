#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-06) for effects in async mode from the Lean
 * model (formal/lean/SvelteAsync/Pkg08Async06*.lean, `svelte-model pkg-08-async-06`):
 *
 * - wait-*: effects that depend on a change of a batch run when it is committed, and not before
 *   (async.batch.effects);
 * - deferred-*: the `$effect`s of the content of a boundary run when the content is shown, those outside
 *   are not affected (async.pending.effects-deferred);
 * - fork-*: what a fork writes shows, and runs effects, only after `commit()` (async.fork.speculative);
 * - await-*: `$effect`, `$effect.pre` and `$derived` declared after top-level awaits, and context-*: the
 *   component context and the owner of such declarations, with two scripts that run interleaved
 *   (async.script.effects-after-await);
 * - abort-*: `getAbortSignal()` in effects and synchronous deriveds (async.abort.effect);
 * - pending-*: readers of `$effect.pending()` (async.effect-pending.reactive);
 * - order-*: blocks and `$effect.pre` effects in the flush of a batch, in async mode and without it
 *   (async.order.block-before-pre).
 *
 *   node tools/lean-packages/08-async-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-06';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** An expression: `['src', i]`, `['asy', j]`, `['drv', d]`, `['pend', B]`, `['lit', n]`, `['add' | 'mul', a, b]`. @typedef {any[]} Expr */

const s = (/** @type {number} */ i) => ['src', i];
const asy = (/** @type {number} */ j) => ['asy', j];
const drv = (/** @type {number} */ d) => ['drv', d];
const pend = (/** @type {number} */ B) => ['pend', B];
const lit = (/** @type {number} */ n) => ['lit', n];
const add = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ['add', a, b];
const mul = (/** @type {Expr} */ a, /** @type {Expr} */ b) => ['mul', a, b];

/** The form of an expression of a request in the model. @param {Expr} e @returns {any} */
const request = (e) => (e[0] === 'add' ? { add: [request(e[1]), request(e[2])] } : { [e[0]]: e[1] });

/** The expression in the component. @param {Expr} e @param {boolean} child @returns {string} */
function js(e, child) {
	switch (e[0]) {
		case 'src': return child ? `api.s${e[1]}` : `s${e[1]}`;
		case 'asy': return `x${e[1]}`;
		case 'drv': return `d${e[1]}`;
		case 'pend': return '$effect.pending()';
		case 'lit': return String(e[1]);
		case 'add': return `${js(e[1], child)} + ${js(e[2], child)}`;
		default: return `${js(e[1], child)} * ${js(e[2], child)}`;
	}
}

// ---- programs of mode `run` ---------------------------------------------------------------------

/**
 * A program. `script[U]` are the statements of the component of the content of unit `U`, in order:
 * `{ step: j }` a top-level `await` of expression `j` (`$derived(await ...)` if something reads it, a
 * plain await if `plain`), `{ syn: j }` a synchronous derived that async expressions read, `{ drv: d }` a
 * derived, `{ r: i }` a reaction. `template[U]` are the values that the paragraph of the unit shows:
 * expressions, and `{ await: j }`. `gone` lists reactions of a component inside an `{#if}` of the root
 * content, which `{ destroy: [...] }` removes. The reactions are listed in the order of a flush.
 * @typedef {any} Program
 */

/** @type {{ name: string, spec: string[], description: string, program: Program }[]} */
const RUNS = [
	{
		name: 'wait-commit',
		spec: ['async.batch.effects', 'async.batch.independent'],
		description: 'the $effect.pre and $effect effects that read a change of a batch run when its last run settles; those of a batch without async work run at once meanwhile',
		program: {
			sources: [0, 0, 0],
			asyncs: [{ expr: s(0) }, { expr: add(s(0), s(1)) }],
			reactions: [
				{ kind: 'pre', expr: s(0) },
				{ kind: 'pre', expr: s(2) },
				{ kind: 'user', expr: add(s(0), s(1)) },
				{ kind: 'user', expr: s(2) }
			],
			script: [[{ r: 0 }, { r: 1 }, { r: 2 }, { r: 3 }]],
			template: [[s(0), s(1), s(2), { await: 0 }, { await: 1 }]],
			inputs: [
				{ pick: 0 }, { pick: 0 },
				{ update: [[0, 1]] }, { update: [[2, 100]] }, { pick: 0 }, { update: [[2, 200]] }, { pick: 0 },
				{ update: [[1, 10], [2, 300]] }, { pick: 0 }
			]
		}
	},
	{
		name: 'wait-turn',
		spec: ['async.batch.effects', 'async.batch.overlap'],
		description: 'two batches change the same state and settle in their order: the effects run once for each of them, with its values',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', expr: add(s(0), s(1)) }, { kind: 'user', expr: s(0) }, { kind: 'user', expr: s(1) }],
			script: [[{ r: 0 }, { r: 1 }, { r: 2 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { update: [[0, 1]] }, { update: [[0, 2], [1, 10]] }, { pick: 0 }, { pick: 0 }]
		}
	},
	{
		name: 'wait-merge',
		spec: ['async.batch.effects', 'async.batch.merge'],
		description: 'the work of the later of two overlapping batches settles first: its effects run only when the batch into which it is merged is committed',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }, { expr: s(1) }],
			reactions: [{ kind: 'pre', expr: s(0) }, { kind: 'user', expr: add(s(0), s(1)) }],
			script: [[{ r: 0 }, { r: 1 }]],
			template: [[s(0), s(1), { await: 0 }, { await: 1 }]],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[0, 1], [1, 10]] }, { update: [[0, 2]] }, { resolve: [0, 2, 1002] }, { resolve: [1, 10, 2010] }]
		}
	},
	{
		name: 'wait-value',
		spec: ['async.batch.effects', 'async.script.effects-after-await'],
		description: 'an effect that reads an async derived and the state on which it depends never sees them from different batches',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', gate: [0], expr: add(asy(0), s(0)) }, { kind: 'user', gate: [0], expr: add(asy(0), s(0)) }, { kind: 'user', gate: [0], expr: add(asy(0), s(1)) }],
			script: [[{ step: 0 }, { r: 0 }, { r: 1 }, { r: 2 }]],
			template: [[s(0), s(1), asy(0)]],
			inputs: [{ pick: 0 }, { update: [[0, 1]] }, { update: [[1, 10]] }, { pick: 0 }]
		}
	},
	{
		name: 'deferred-show',
		spec: ['async.pending.effects-deferred', 'async.pending.initial'],
		description: 'the $effects of the content of a boundary run, once each and with the current values, when the content replaces the pending snippet; the effects outside run at once',
		program: {
			sources: [0, 0],
			boundaries: [{}, { parent: 0, pending: true }],
			asyncs: [{ expr: s(1), boundary: 1 }],
			reactions: [{ kind: 'pre', expr: s(0) }, { kind: 'user', unit: 1, expr: s(0) }, { kind: 'user', unit: 1, expr: lit(7) }, { kind: 'user', expr: s(0) }],
			script: [[{ r: 0 }, { r: 3 }], [{ r: 1 }, { r: 2 }]],
			template: [[s(0)], [s(0), { await: 0 }]],
			inputs: [{ update: [[0, 1]] }, { update: [[0, 2]] }, { pick: 0 }, { update: [[0, 3]] }]
		}
	},
	{
		name: 'deferred-steps',
		spec: ['async.pending.effects-deferred', 'async.script.effects-after-await'],
		description: 'an $effect declared between two top-level awaits inside a boundary does not run when its step has run, but when the content is shown',
		program: {
			sources: [0],
			boundaries: [{}, { parent: 0, pending: true }],
			asyncs: [{ expr: lit(0), boundary: 1 }, { expr: lit(1), gate: [0], boundary: 1 }],
			reactions: [{ kind: 'user', unit: 1, expr: s(0) }, { kind: 'user', unit: 1, gate: [0], expr: s(0) }, { kind: 'user', unit: 1, gate: [0, 1], expr: s(0) }, { kind: 'user', expr: s(0) }],
			script: [[{ r: 3 }], [{ r: 0 }, { step: 0, plain: true }, { r: 1 }, { step: 1, plain: true }, { r: 2 }]],
			template: [[s(0)], [asy(1)]],
			inputs: [{ pick: 0 }, { update: [[0, 1]] }, { pick: 0 }, { update: [[0, 2]] }]
		}
	},
	{
		name: 'deferred-nested',
		spec: ['async.pending.effects-deferred', 'async.pending.nearest'],
		description: 'with nested boundaries, the $effects of the inner content wait for the inner boundary, and those of the outer content do not',
		program: {
			sources: [0, 0],
			boundaries: [{}, { parent: 0, pending: true }, { parent: 1, pending: true }],
			asyncs: [{ expr: s(1), boundary: 1 }, { expr: s(1), boundary: 2 }],
			reactions: [{ kind: 'user', unit: 2, expr: s(0) }, { kind: 'user', unit: 1, expr: s(0) }, { kind: 'user', expr: s(0) }],
			script: [[{ r: 2 }], [{ r: 1 }], [{ r: 0 }]],
			template: [[s(0)], [{ await: 0 }], [{ await: 1 }]],
			inputs: [{ resolve: [0, 0, 1000] }, { update: [[0, 1]] }, { resolve: [1, 0, 2000] }, { update: [[0, 2]] }]
		}
	},
	{
		name: 'fork-settled',
		spec: ['async.fork.speculative', 'async.fork.commit'],
		description: 'a fork without async work, or whose work has settled, shows nothing and runs no effect before commit(); then its changes show and the effects run',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(1) }],
			reactions: [{ kind: 'pre', expr: s(0) }, { kind: 'user', expr: add(s(0), s(1)) }],
			script: [[{ r: 0 }, { r: 1 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { fork: [[0, 1]] }, { commit: 1 }, { fork: [[0, 2], [1, 10]] }, { pick: 0 }, { commit: 3 }]
		}
	},
	{
		name: 'fork-around',
		spec: ['async.fork.speculative', 'async.fork.discard'],
		description: 'while a fork is pending, another update runs the effects with its own values, not with those of the fork; after discard() nothing of the fork shows',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', expr: add(s(0), s(1)) }, { kind: 'user', expr: s(0) }, { kind: 'user', expr: s(1) }],
			script: [[{ r: 0 }, { r: 1 }, { r: 2 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { fork: [[0, 5]] }, { update: [[1, 10]] }, { pick: 0 }, { update: [[1, 20]] }, { discard: 1 }, { update: [[1, 30]] }]
		}
	},
	{
		name: 'fork-late',
		spec: ['async.fork.speculative', 'async.batch.effects'],
		description: 'the effects that read a write of a fork that is committed with pending work run when the work settles',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', expr: s(0) }, { kind: 'user', expr: add(s(0), s(1)) }],
			script: [[{ r: 0 }, { r: 1 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { fork: [[0, 5]] }, { commit: 1 }, { update: [[1, 10]] }, { pick: 0 }]
		}
	},
	{
		name: 'await-declare',
		spec: ['async.script.effects-after-await'],
		description: '$effect, $effect.pre and $derived declared after top-level awaits: an $effect.pre runs when it is declared, the $effects run in the order of the script when the content shows, and all react to later updates',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: lit(0) }, { expr: lit(1), gate: [0] }],
			drvs: [{ expr: add(s(0), s(0)) }],
			reactions: [
				{ kind: 'pre', expr: s(0) },
				{ kind: 'pre', gate: [0], expr: add(s(0), lit(100)) },
				{ kind: 'pre', gate: [0, 1], expr: drv(0) },
				{ kind: 'user', expr: s(0) },
				{ kind: 'user', gate: [0], expr: drv(0) },
				{ kind: 'user', gate: [0, 1], expr: add(drv(0), s(1)) }
			],
			script: [[{ r: 0 }, { r: 3 }, { step: 0, plain: true }, { drv: 0 }, { r: 1 }, { r: 4 }, { step: 1, plain: true }, { r: 2 }, { r: 5 }]],
			template: [[s(0), drv(0)]],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[0, 1]] }, { update: [[1, 10]] }]
		}
	},
	{
		name: 'await-read',
		spec: ['async.script.effects-after-await', 'async.batch.effects'],
		description: 'a $derived after an async derived reads it, and the effects after it react to the async derived when its batch is committed',
		program: {
			sources: [0],
			asyncs: [{ expr: s(0) }],
			drvs: [{ expr: add(asy(0), s(0)) }],
			reactions: [{ kind: 'pre', gate: [0], expr: drv(0) }, { kind: 'user', gate: [0], expr: add(drv(0), asy(0)) }],
			script: [[{ step: 0 }, { drv: 0 }, { r: 0 }, { r: 1 }]],
			template: [[asy(0), drv(0)]],
			inputs: [{ pick: 0 }, { update: [[0, 1]] }, { pick: 0 }]
		}
	},
	{
		name: 'abort-effect',
		spec: ['async.abort.effect', 'async.batch.effects'],
		description: 'the signal of an $effect or $effect.pre is not aborted while the batch that changes what it read is pending, and is aborted before the effect runs again; a merged batch aborts it once',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', sig: true, expr: s(0) }, { kind: 'user', sig: true, expr: add(s(0), s(1)) }, { kind: 'user', sig: true, expr: s(1) }],
			script: [[{ r: 0 }, { r: 1 }, { r: 2 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { update: [[0, 1]] }, { update: [[1, 10]] }, { pick: 0 }, { update: [[0, 2]] }, { update: [[0, 3]] }, { resolve: [0, 3, 1003] }, { resolve: [0, 2, 1002] }]
		}
	},
	{
		name: 'abort-effect-fork',
		spec: ['async.abort.effect', 'async.abort.fork-speculative', 'async.abort.fork-commit'],
		description: 'creating, settling and discarding a fork that changes what an effect read does not abort its signal; commit() does',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', sig: true, expr: s(0) }, { kind: 'user', sig: true, expr: s(0) }, { kind: 'user', sig: true, expr: s(1) }],
			script: [[{ r: 0 }, { r: 1 }, { r: 2 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { fork: [[0, 5]] }, { pick: 0 }, { discard: 1 }, { fork: [[0, 6]] }, { pick: 0 }, { commit: 4 }]
		}
	},
	{
		name: 'abort-effect-destroy',
		spec: ['async.abort.effect', 'async.abort.destroy'],
		description: 'the signals of the last runs of the effects of a block are aborted when the block is removed, also while a batch that changes what they read is pending',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			reactions: [{ kind: 'pre', sig: true, expr: s(0) }, { kind: 'user', sig: true, expr: s(1) }, { kind: 'user', sig: true, expr: s(0) }],
			// no effect of the root: the reference runs it before those of the block in the mount
			// (against effect.order.component)
			gone: [0, 1, 2],
			script: [[]],
			template: [[s(0), { await: 0 }]],
			inputs: [{ pick: 0 }, { update: [[1, 10]] }, { update: [[0, 1]] }, { destroy: [0, 1, 2] }, { pick: 0 }]
		}
	},
	{
		name: 'abort-derived-effect',
		spec: ['async.abort.effect', 'async.batch.effects'],
		description: 'the signal of a derived that an effect reads is aborted when the derived is evaluated again, after the commit of the batch that changes it',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }],
			drvs: [{ expr: add(s(0), s(1)) }],
			reactions: [{ kind: 'der', d: 0, late: true, sig: true, expr: add(s(0), s(1)) }, { kind: 'user', expr: drv(0) }],
			script: [[{ r: 0 }, { r: 1 }]],
			template: [[s(0), s(1), { await: 0 }]],
			inputs: [{ pick: 0 }, { update: [[1, 10]] }, { update: [[0, 1]] }, { pick: 0 }]
		}
	},
	{
		name: 'abort-derived-batch',
		spec: ['async.abort.effect', 'async.abort.rerun', 'async.batch.merge'],
		description: 'a synchronous derived that an async expression reads is evaluated for a batch with pending work: the signal of the evaluation that this replaces is aborted at once, also when it belongs to an earlier batch',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0), sig: true }, { expr: asy(0) }, { expr: s(1) }],
			syn: [0],
			reactions: [{ kind: 'user', expr: s(1) }],
			script: [[{ syn: 0 }, { r: 0 }]],
			template: [[s(1), { await: 1 }, { await: 2 }]],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[0, 1]] }, { update: [[1, 10]] }, { pick: 1 }, { update: [[0, 2]] }, { pick: 0 }]
		}
	},
	{
		name: 'abort-derived-fork',
		spec: ['async.abort.effect', 'async.abort.fork-speculative', 'async.abort.fork-discard', 'async.abort.fork-commit'],
		description: 'the evaluation of a synchronous derived in a fork aborts no signal; discard() aborts its own signal, and commit() that of the evaluation in the real world',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0), sig: true }, { expr: asy(0) }],
			syn: [0],
			reactions: [{ kind: 'user', expr: s(1) }],
			script: [[{ syn: 0 }, { r: 0 }]],
			template: [[s(1), { await: 1 }]],
			inputs: [{ pick: 0 }, { fork: [[0, 3]] }, { discard: 1 }, { fork: [[0, 4]] }, { update: [[1, 10]] }, { pick: 0 }, { commit: 3 }]
		}
	},
	{
		name: 'pending-readers',
		spec: ['async.effect-pending.reactive', 'async.effect-pending.count'],
		description: 'an expression, a derived, an $effect.pre and an $effect that read $effect.pending() are updated whenever the count changes, while the batch is pending',
		program: {
			sources: [0, 0],
			asyncs: [{ expr: s(0) }, { expr: add(s(0), s(1)) }],
			drvs: [{ expr: mul(pend(0), lit(10)) }],
			reactions: [
				{ kind: 'pre', expr: add(pend(0), s(0)) },
				{ kind: 'expr', expr: add(pend(0), drv(0)) },
				{ kind: 'user', expr: pend(0) },
				{ kind: 'user', expr: drv(0) },
				{ kind: 'user', expr: s(0) }
			],
			script: [[{ drv: 0 }, { r: 0 }, { r: 2 }, { r: 3 }, { r: 4 }]],
			template: [[s(0), { await: 0 }, { await: 1 }]],
			inputs: [{ pick: 0 }, { pick: 0 }, { update: [[0, 1]] }, { pick: 0 }, { update: [[1, 10]] }, { pick: 0 }, { pick: 0 }]
		}
	},
	{
		name: 'pending-hidden',
		spec: ['async.effect-pending.reactive', 'async.effect-pending.count'],
		description: 'an $effect.pre and a derived inside a boundary that shows its pending snippet read the count of the boundary, and run again whenever it changes, also before the content is shown',
		program: {
			sources: [0, 0],
			boundaries: [{}, { parent: 0, pending: true }],
			asyncs: [{ expr: s(0), boundary: 1 }, { expr: lit(5), boundary: 1 }],
			drvs: [{ unit: 1, expr: mul(pend(1), lit(10)) }],
			reactions: [
				{ kind: 'pre', expr: pend(0) },
				{ kind: 'pre', unit: 1, expr: pend(1) },
				{ kind: 'pre', unit: 1, expr: drv(0) },
				{ kind: 'user', unit: 1, expr: s(0) }
			],
			script: [[{ r: 0 }], [{ drv: 0 }, { r: 1 }, { r: 2 }, { r: 3 }]],
			template: [[s(1)], [s(0), { await: 0 }, { await: 1 }]],
			inputs: [{ resolve: [0, 0, 1000] }, { update: [[1, 1]] }, { resolve: [1, 5, 2005] }, { update: [[0, 1]] }, { pick: 0 }]
		}
	},
	{
		name: 'pending-boundary',
		spec: ['async.effect-pending.reactive', 'async.effect-pending.root'],
		description: 'readers of $effect.pending() inside and outside a boundary are updated when the count of their own boundary changes',
		program: {
			sources: [0, 0],
			boundaries: [{}, { parent: 0, pending: true }],
			asyncs: [{ expr: s(0) }, { expr: s(1), boundary: 1 }],
			reactions: [
				{ kind: 'expr', expr: pend(0) },
				// no `$effect` here: whether one that runs for the first time when the content is shown sees the
				// count before or after the microtask that updates it is a matter of timing
				{ kind: 'expr', unit: 1, expr: pend(1) }
			],
			script: [[], []],
			template: [[{ await: 0 }], [{ await: 1 }]],
			inputs: [{ resolve: [0, 0, 1000] }, { resolve: [1, 0, 2000] }, { update: [[1, 10]] }, { update: [[0, 1]] }, { resolve: [1, 10, 2010] }, { resolve: [0, 1, 1001] }]
		}
	}
];

/** What the command reads. @param {Program} p */
function runInput(p) {
	const cell = (/** @type {any} */ x) => ({ el: 'b', children: [Array.isArray(x) ? null : x] });
	const boundaries = p.boundaries ?? [{}];
	/** @type {(U: number) => any[]} */
	const content = (U) => [
		...p.template[U].map((/** @type {any} */ x) => (Array.isArray(x) ? cell({ tag: x[0] === 'drv' ? request(p.drvs[x[1]].expr) : request(x) }) : cell(x))),
		...boundaries.flatMap((/** @type {any} */ b, /** @type {number} */ B) => (B > 0 && b.parent === U ? [{ boundary: B, children: content(B) }] : []))
	];
	return {
		mode: 'run',
		sources: p.sources,
		asyncs: p.asyncs.map((/** @type {any} */ a) => ({ ...a, expr: request(a.expr) })),
		boundaries,
		template: content(0),
		syn: p.syn ?? [],
		drvs: p.drvs ?? [],
		reactions: p.reactions,
		inputs: p.inputs
	};
}

/** The components of a program. @param {Program} p @param {string} api @returns {Record<string, string>} */
function components(p, api) {
	const unread = (/** @type {number} */ j) => !JSON.stringify([p.reactions, p.drvs ?? [], p.template]).includes(`["asy",${j}]`);
	const q = (/** @type {number} */ j, /** @type {boolean} */ child) => `q(${j}, ${js(p.asyncs[j].expr, child)})`;
	/** @param {any} item @param {boolean} child @returns {string} */
	const statement = (item, child) => {
		if ('step' in item) {
			if (!item.plain) return `let x${item.step} = $derived(await ${q(item.step, child)});`;
			return unread(item.step) ? `await ${q(item.step, child)};` : `const x${item.step} = await ${q(item.step, child)};`;
		}
		if ('syn' in item) return `const x${item.syn} = $derived.by(() => {\n\t\tconst v = ${js(p.asyncs[item.syn].expr, child)};\n\t\tonAbort(() => signals.push([${item.syn}, v]));\n\t\treturn v;\n\t});`;
		if ('drv' in item) return `const d${item.drv} = $derived(${js(p.drvs[item.drv].expr, child)});`;
		const r = p.reactions[item.r];
		const call = `run(${item.r}, () => ${js(r.expr, child)}${r.sig ? ', onAbort' : ''})`;
		if (r.kind === 'der') return `const d${r.d} = $derived.by(() => ${call});`;
		return `${r.kind === 'pre' ? '$effect.pre' : '$effect'}(() => void ${call});`;
	};
	const sig = p.reactions.some((/** @type {any} */ r) => r.sig) || (p.syn ?? []).length > 0;
	const helper = sig ? ["\tconst onAbort = (fn) => getAbortSignal().addEventListener('abort', fn);"] : [];
	const boundaries = p.boundaries ?? [{}];
	/** @param {number} U @returns {string} */
	const markup = (U) => {
		const child = U > 0;
		const cells = p.template[U].map((/** @type {any} */ x) => `<b>{${Array.isArray(x) ? js(x, child) : `await ${q(x.await, child)}`}}</b>`).join('');
		const exprs = p.reactions.flatMap((/** @type {any} */ r) => (r.kind === 'expr' && (r.unit ?? 0) === U ? [`<u>{${js(r.expr, child)}}</u>`] : [])).join('');
		const inner = boundaries.flatMap((/** @type {any} */ b, /** @type {number} */ B) =>
			B > 0 && b.parent === U ? [`\n<svelte:boundary>\n\t<Unit${B} {api} />\n\t{#snippet pending()}<i>pend:${B}</i>{/snippet}\n</svelte:boundary>`] : []
		).join('');
		return `<p>${cells}</p>${exprs}${inner}${U === 0 && p.gone ? '\n{#if show}<Gone {api} />{/if}' : ''}\n`;
	};
	const imports = (/** @type {number} */ U) => [
		...boundaries.flatMap((/** @type {any} */ b, /** @type {number} */ B) => (B > 0 && b.parent === U ? [`\timport Unit${B} from './Unit${B}.svelte';`] : [])),
		...(U === 0 && p.gone ? ["\timport Gone from './Gone.svelte';"] : [])
	];
	const forks = p.inputs.some((/** @type {any} */ i) => i.fork);
	const names = [...(forks ? ['fork'] : []), ...(sig ? ['getAbortSignal'] : [])];
	/** @type {Record<string, string>} */
	const files = {};
	files['main.svelte'] = [
		'<script>',
		...(names.length ? [`\timport { ${names.join(', ')} } from 'svelte';`] : []),
		...imports(0),
		'',
		...p.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
		...(p.gone ? ['\tlet show = $state(true);'] : []),
		'',
		'\t// the calls of `q`: the expression, its request, and the function that settles the call',
		'\tconst calls = [];',
		'\tconst q = (j, request) => new Promise((resolve) => calls.push([j, request, resolve]));',
		'\t// the runs of the effects and deriveds, `[number, run, value]`, and the aborts of their signals, `[number, run]`',
		'\tconst log = [];',
		'\tconst count = {};',
		'\tfunction run(i, value, onAbort) {',
		'\t\tconst n = (count[i] = (count[i] ?? -1) + 1);',
		'\t\tonAbort?.(() => log.push([i, n]));',
		'\t\tlog.push([i, n, value()]);',
		'\t\treturn log.at(-1)[2];',
		'\t}',
		...(sig ? ['\t// the aborted signals of deriveds that an async expression reads: the derived and its value', '\tconst signals = [];'] : []),
		...helper,
		'',
		`\tconst api = (globalThis.${api} = {`,
		'\t\tcalls,',
		'\t\tlog,',
		...(sig ? ['\t\tsignals,'] : []),
		'\t\tq,',
		'\t\trun,',
		...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\tget s${i}() { return s${i}; },`),
		'\t\tupdate(writes) {',
		...p.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\t\tif (${i} in writes) s${i} = writes[${i}];`),
		'\t\t},',
		...(forks ? ['\t\tfork: (writes) => fork(() => api.update(writes)),'] : []),
		...(p.gone ? ['\t\tdestroy: () => (show = false),'] : []),
		'\t});',
		'',
		...p.script[0].map((/** @type {any} */ x) => `\t${statement(x, false)}`),
		'</script>',
		'',
		markup(0)
	].join('\n');
	const child = (/** @type {any[]} */ script, /** @type {string[]} */ imp, /** @type {string} */ body) =>
		[
			'<script>',
			...(sig ? ["\timport { getAbortSignal } from 'svelte';"] : []),
			...imp,
			'\tconst { api } = $props();',
			'\tconst { q, run } = api;',
			...helper,
			'',
			...script.map((/** @type {any} */ x) => `\t${statement(x, true)}`),
			'</script>',
			'',
			body
		].join('\n');
	for (let U = 1; U < boundaries.length; U++) files[`Unit${U}.svelte`] = child(p.script[U], imports(U), markup(U));
	if (p.gone) files['Gone.svelte'] = child(p.gone.map((/** @type {number} */ r) => ({ r })), [], '<p>gone</p>\n');
	return files;
}

/** The expectations after the mount or after an input. @param {Program} p @param {any} o */
function expectation(p, o) {
	const dom = o.dom === null ? [] : o.dom.flatMap((/** @type {string} */ t) => (t.startsWith('v:') ? [t.slice(2)] : t.startsWith('pend:') ? [t] : []));
	const exprs = o.dom === null ? [] : o.exprs.filter((/** @type {number[]} */ [i]) => o.shown.includes(p.reactions[i].unit ?? 0)).map((/** @type {number[]} */ x) => x[1]);
	return { dom: dom.join(' '), exprs: exprs.join(' '), log: o.log, signals: o.signals.sort() };
}

const HEADER = `// Generated by tools/lean-packages/08-async-06.js from the Lean model of effects in async mode
// (formal/lean/SvelteAsync/Pkg08Async06*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';
`;

/** @param {any} f @param {any} res @param {string} api */
function runTest(f, res, api) {
	const p = f.program;
	/** @type {any[]} */
	const steps = [];
	/** @type {number[]} */
	const index = [];
	for (const [m, o] of res.steps.entries()) {
		if (o.synLeft) throw new Error(`${f.name}: evaluations left`);
		const input = p.inputs[m];
		if (('pick' in input || 'resolve' in input) && !o.resolved) throw new Error(`${f.name}: input ${m} settles nothing`);
		index[m] = steps.length;
		const action = o.resolved ? { resolve: o.resolved }
			: input.commit !== undefined ? { commit: index[input.commit] }
			: input.discard !== undefined ? { discard: index[input.discard] }
			: input.destroy ? { destroy: true }
			: { [input.fork ? 'fork' : 'update']: Object.fromEntries(input.fork ?? input.update) };
		steps.push({ action, ...expectation(p, o) });
	}
	const has = (/** @type {string} */ k) => steps.some((x) => k in x.action);
	const sig = (p.syn ?? []).length > 0;
	const exprs = p.reactions.some((/** @type {any} */ r) => r.kind === 'expr');
	const strip = (/** @type {any} */ x) => {
		const { signals, exprs: e, ...rest } = x;
		return { ...rest, ...(exprs ? { exprs: e } : {}), ...(sig ? { signals } : {}) };
	};
	return `${HEADER}
/**
 * After the mount and after each input: the values that show (\`pend:B\` for the snippet of boundary B), and the runs
 * \`[effect, run, value]\` and aborts \`[effect, run]\` of the effects, in their order${exprs ? '; the texts of the `<u>` elements' : ''}${sig ? '; the aborted\n * signals of deriveds that async expressions read, with the value of the evaluation' : ''}.
 */
const mount = ${JSON.stringify(strip(expectation(p, res.mount)))};
const steps = [
${steps.map((x) => `\t${JSON.stringify(strip(x))}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(f.spec)},
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],${sig && has('commit') ? `
	// a worker of its own: with an open fork that an earlier test left in the same process, commit() aborts
	// the signal of the wrong evaluation (sec-annex-f-fork-commit-abort)
	isolate: true,` : ''}
	compileOptions: { experimental: { async: true } },

	async test({ assert, target, tick }) {
		const api = globalThis.${api};
		const check = async (label, expected) => {
			for (let k = 0; k < 8; k++) await tick();
			const texts = (selector) => [...target.querySelectorAll(selector)].map((x) => x.textContent).join(' ');
			assert.equal(texts('b, i'), expected.dom, label + ': DOM');${exprs ? "\n\t\t\tassert.equal(texts('u'), expected.exprs, label + ': expressions');" : ''}
			assert.deepEqual(api.log.splice(0), expected.log, label + ': effects');${sig ? "\n\t\t\tassert.deepEqual(api.signals.splice(0).sort(), expected.signals, label + ': signals of deriveds');" : ''}
		};
		await check('mount', mount);${has('fork') ? '\n\t\tconst forks = [];' : ''}
		for (const [n, step] of steps.entries()) {
			const { action } = step;
			if (action.update) api.update(action.update);${has('fork') ? '\n\t\t\telse if (action.fork) forks[n] = api.fork(action.fork);' : ''}${has('commit') ? "\n\t\t\telse if ('commit' in action) forks[action.commit].commit();" : ''}${has('discard') ? "\n\t\t\telse if ('discard' in action) forks[action.discard].discard();" : ''}${has('destroy') ? '\n\t\t\telse if (action.destroy) api.destroy();' : ''}
			else {
				const [j, request, value] = action.resolve;
				const found = api.calls.filter((c) => c[0] === j && c[1] === request);
				assert.ok(found.length > 0, 'step ' + n + ': call');
				for (const c of found) c[2](value);
			}
			await check('step ' + n + ': ' + JSON.stringify(action), step);
		}
	}
});
`;
}

// ---- scripts of several components --------------------------------------------------------------

const A = 'await';
/**
 * Two components whose scripts have awaits; `events` are settlements of their awaits, in the order of the
 * test, and the destruction of a component.
 */
const SCRIPTS = [
	{
		name: 'context-interleaved',
		description: 'the scripts of two components resume in turn after their awaits: every declaration has the context of its own component, and its effects are destroyed with it',
		scripts: [
			[['derived', 0], A, ['user', 1], ['pre', 2], A, ['derived', 3], ['user', 4]],
			[A, ['pre', 0], ['user', 1], A, ['derived', 2], ['user', 3]]
		],
		events: [['settle', 1], ['settle', 0], ['settle', 0], ['settle', 1]]
	},
	{
		name: 'context-nested-order',
		description: 'the script of one component resumes twice before that of the other one resumes: the declarations of both keep their contexts',
		scripts: [
			[A, ['user', 0], A, ['pre', 1], ['user', 2]],
			[['user', 0], A, ['user', 1], ['derived', 2]]
		],
		events: [['settle', 0], ['settle', 0], ['settle', 1]]
	}
];

/** @param {any} f @returns {any} */
const scriptInput = (f) => ({
	mode: 'script',
	scripts: f.scripts,
	events: [...f.scripts.map((/** @type {any} */ _, /** @type {number} */ c) => ['init', c, c, 100 + c]), ['other', 7, 7], ...f.events]
});

/** @param {any} f @param {string} api @returns {Record<string, string>} */
function scriptComponents(f, api) {
	/** @type {Record<string, string>} */
	const files = {
		'main.svelte': [
			'<script>',
			...f.scripts.map((/** @type {any} */ _, /** @type {number} */ c) => `\timport C${c} from './C${c}.svelte';`),
			'',
			`\tlet show = $state([${f.scripts.map(() => 'true').join(', ')}]);`,
			'\t// `made`: the declarations, with the component whose context they see; `gone`: the teardowns',
			`\tconst api = (globalThis.${api} = { made: [], gone: [], calls: [], hide: (c) => (show[c] = false) });`,
			'</script>',
			'',
			...f.scripts.map((/** @type {any} */ _, /** @type {number} */ c) => `{#if show[${c}]}<svelte:boundary><C${c} {api} />{#snippet pending()}{/snippet}</svelte:boundary>{/if}`),
			''
		].join('\n')
	};
	for (const [c, script] of f.scripts.entries()) {
		files[`C${c}.svelte`] = [
			'<script>',
			"\timport { getContext, setContext } from 'svelte';",
			'\tconst { api } = $props();',
			`\tsetContext('owner', ${c});`,
			`\tconst note = (id) => api.made.push([${c}, id, getContext('owner')]);`,
			`\tconst wait = () => new Promise((resolve) => api.calls.push([${c}, resolve]));`,
			'',
			...script.map((/** @type {any} */ x) => {
				if (x === A) return '\tawait wait();';
				const [k, id] = x;
				if (k === 'derived') return `\tnote(${id});\n\tconst d${id} = $derived(show_(${id}));`;
				return `\tnote(${id});\n\t${k === 'pre' ? '$effect.pre' : '$effect'}(() => () => api.gone.push([${c}, ${id}]));`;
			}),
			...(script.some((/** @type {any} */ x) => x[0] === 'derived') ? ['', '\tfunction show_(id) {', '\t\treturn id;', '\t}'] : []),
			'</script>',
			'',
			`<p>${script.filter((/** @type {any} */ x) => x[0] === 'derived').map((/** @type {any} */ x) => `{d${x[1]}}`).join(' ')}</p>`,
			''
		].join('\n');
	}
	return files;
}

/** @param {any} f @param {any[]} res @param {string} api */
function scriptTest(f, res, api) {
	const n = f.scripts.length;
	const made = (/** @type {any[]} */ l) => l.map(([c, id, [comp]]) => [c, id, comp]);
	const mount = res.slice(0, n + 1).flatMap(made);
	const steps = f.events.map((/** @type {any} */ e, /** @type {number} */ k) => ({ settle: e[1], made: made(res[n + 1 + k]) }));
	// the effects owned by a component are those that the model gives the owner `100 + c`
	const owned = f.scripts.map((/** @type {any[]} */ script, /** @type {number} */ c) =>
		res.flat().filter(([, , ctx]) => ctx[1] === 100 + c).map(([d, id]) => [d, id]).filter(([, id]) => script.some((x) => x !== A && x[1] === id && x[0] !== 'derived')));
	return `${HEADER}
/** The declarations made in the mount and after each settlement: the component, the declaration, and the context it sees. */
const mount = ${JSON.stringify(mount)};
const steps = [
${steps.map((/** @type {any} */ x) => `\t${JSON.stringify(x)}`).join(',\n')}
];
/** The effects that are destroyed with each component. */
const owned = ${JSON.stringify(owned)};

export default defineTest({
	spec: ["async.script.effects-after-await","async.script.context-restored"],
	description: ${JSON.stringify(`${f.description} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true } },

	async test({ assert, tick }) {
		const api = globalThis.${api};
		const settled = async () => {
			for (let k = 0; k < 8; k++) await tick();
		};
		await settled();
		assert.deepEqual(api.made.splice(0), mount, 'mount');
		for (const [n, step] of steps.entries()) {
			const k = api.calls.findIndex((c) => c[0] === step.settle);
			api.calls.splice(k, 1)[0][1]();
			await settled();
			assert.deepEqual(api.made.splice(0), step.made, 'settlement ' + n);
		}
		for (const [c, effects] of owned.entries()) {
			assert.deepEqual(api.gone, [], 'before component ' + c + ' is destroyed');
			api.hide(c);
			await settled();
			assert.deepEqual(api.gone.splice(0).sort(), effects.sort(), 'component ' + c + ' is destroyed');
		}
	}
});
`;
}

// ---- the order of a flush -----------------------------------------------------------------------

/**
 * A component: its `$effect.pre` effects, its template, and its `$effect`s. A template is a list of
 * `['if' | 'key', expr, odd, even]`, `['text', expr]` (last in its list) and components.
 * @typedef {{ pre: Expr[], tpl: any[], user: Expr[] }} Comp
 */
const ORDERS = [
	{
		name: 'if',
		description: 'the condition of an {#if} block is evaluated before the $effect.pre effects of the component run',
		sources: [0, 0],
		main: { pre: [s(0), s(1)], tpl: [['if', s(0), [['text', s(1)]], []], ['text', s(0)]], user: [s(0)] },
		updates: [[[0, 1]], [[1, 10]], [[0, 3], [1, 20]], [[0, 4]]]
	},
	{
		name: 'nested',
		description: 'an outer and an inner block run before the $effect.pre effects, also when the outer one keeps its content',
		sources: [1, 1],
		main: { pre: [s(0), add(s(0), s(1))], tpl: [['if', s(0), [['key', s(1), [['text', s(0)]]]], [['text', s(1)]]]], user: [s(1)] },
		updates: [[[1, 2]], [[0, 3], [1, 3]], [[0, 4], [1, 4]], [[0, 5]]]
	},
	{
		name: 'component',
		description: 'the blocks of a component and of its child run before the $effect.pre effects of both',
		sources: [0, 1],
		main: {
			pre: [s(0)],
			tpl: [['key', s(1), []], { pre: [s(0), s(1)], tpl: [['if', s(0), [['text', s(1)]], [['text', s(0)]]]], user: [s(0)] }],
			user: [add(s(0), s(1))]
		},
		updates: [[[0, 1]], [[1, 2]], [[0, 2], [1, 3]]]
	},
	{
		name: 'created',
		description: 'the $effect.pre effects of a component that a block creates run when it is created, those that exist run after the blocks',
		sources: [0, 0],
		main: {
			pre: [s(0)],
			tpl: [['if', s(0), [{ pre: [s(1)], tpl: [['key', s(1), []]], user: [s(1)] }], []], ['key', s(0), []]],
			user: [s(0)]
		},
		updates: [[[0, 1]], [[1, 10]], [[0, 2]], [[0, 3], [1, 20]]]
	}
];

/** The effects of a component in the order of the tree, and its number. @param {any} f */
function orderTree(f) {
	let id = 0;
	let comps = 0;
	/** @param {Comp} c @returns {any[]} */
	const comp = (c) => {
		const n = comps++;
		c.n = n;
		const leaf = (/** @type {string} */ kind) => (/** @type {Expr} */ expr) => ({ id: id++, comp: n, kind, expr });
		const pre = c.pre.map(leaf('pre'));
		/** @param {any[]} tpl @returns {any[]} */
		const nodes = (tpl) =>
			tpl.flatMap((t) => {
				if (!Array.isArray(t)) return comp(t);
				const me = { id: id++, comp: n, expr: t[1] };
				t.id = me.id;
				if (t[0] === 'text') return [{ ...me, kind: 'render' }];
				const odd = nodes(t[2]);
				return [{ ...me, kind: 'block', key: t[0] === 'key', odd, even: t[0] === 'key' ? odd : nodes(t[3]) }];
			});
		const body = nodes(c.tpl);
		c.ids = { pre: pre.map((x) => x.id), user: [] };
		const user = c.user.map(leaf('user'));
		c.ids.user = user.map((x) => x.id);
		return [...pre, ...body, ...user];
	};
	return comp(f.main);
}

/** @param {any} f @param {string} api @returns {Record<string, string>} */
function orderComponents(f, api) {
	/** @type {Record<string, string>} */
	const files = {};
	/** @param {any} c */
	const comp = (c) => {
		const child = c.n > 0;
		/** @type {string[]} */
		const imports = [];
		/** @param {any[]} tpl @returns {string} */
		const nodes = (tpl) =>
			tpl.map((t) => {
				if (!Array.isArray(t)) {
					comp(t);
					imports.push(`\timport C${t.n} from './C${t.n}.svelte';`);
					return `<C${t.n} {api} />`;
				}
				const e = `log(${t.id}, ${js(t[1], child)})`;
				if (t[0] === 'text') return `<i>{${e}}</i>`;
				if (t[0] === 'key') return `{#key ${e}}${nodes(t[2]) || '-'}{/key}`;
				return `{#if ${e} % 2}${nodes(t[2]) || 'odd'}{:else}${nodes(t[3]) || 'even'}{/if}`;
			}).join('');
		const body = nodes(c.tpl);
		files[child ? `C${c.n}.svelte` : 'main.svelte'] = [
			'<script>',
			...imports,
			...(child
				? ['\tconst { api } = $props();', '\tconst { log } = api;']
				: [
					...(imports.length ? [''] : []),
					...f.sources.map((/** @type {number} */ v, /** @type {number} */ i) => `\tlet s${i} = $state(${v});`),
					'\t// the runs of the effects and blocks: the number and the value',
					'\tconst runs = [];',
					'\tfunction log(id, value) {',
					'\t\truns.push([id, value]);',
					'\t\treturn value;',
					'\t}',
					`\tconst api = (globalThis.${api} = {`,
					'\t\truns,',
					'\t\tlog,',
					...f.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\tget s${i}() { return s${i}; },`),
					'\t\tupdate(writes) {',
					...f.sources.map((/** @type {any} */ _, /** @type {number} */ i) => `\t\t\tif (${i} in writes) s${i} = writes[${i}];`),
					'\t\t}',
					'\t});'
				]),
			'',
			...c.pre.map((/** @type {Expr} */ e, /** @type {number} */ k) => `\t$effect.pre(() => void log(${c.ids.pre[k]}, ${js(e, child)}));`),
			...c.user.map((/** @type {Expr} */ e, /** @type {number} */ k) => `\t$effect(() => void log(${c.ids.user[k]}, ${js(e, child)}));`),
			'</script>',
			'',
			body,
			''
		].join('\n');
	};
	comp(f.main);
	return files;
}

/** @param {any} f @param {any} res @param {boolean} async @param {string} api */
function orderTest(f, res, async, api) {
	const runs = (/** @type {any[]} */ l) => l.map(([id, v]) => [id, v]);
	const steps = f.updates.map((/** @type {any} */ w, /** @type {number} */ k) => ({ update: Object.fromEntries(w), runs: runs(res.steps[k]) }));
	return `${HEADER}
/** The runs of the effects and blocks in the mount and in the flush of each update: the number and the value. */
const mount = ${JSON.stringify(runs(res.mount))};
const steps = [
${steps.map((/** @type {any} */ x) => `\t${JSON.stringify(x)}`).join(',\n')}
];

export default defineTest({
	spec: ["async.order.block-before-pre"],
	description: ${JSON.stringify(`${async ? f.description : `without async mode, the $effect.pre effects of a component run before its blocks (${f.name})`} (generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],${async ? '\n\tcompileOptions: { experimental: { async: true } },' : ''}

	async test({ assert, tick }) {
		const api = globalThis.${api};
		await tick();
		assert.deepEqual(api.runs.splice(0), mount, 'mount');
		for (const [n, step] of steps.entries()) {
			api.update(step.update);
			await tick();
			assert.deepEqual(api.runs.splice(0), step.runs, 'update ' + n);
		}
	}
});
`;
}

// ---- generation ---------------------------------------------------------------------------------

const trees = ORDERS.map(orderTree);
const orderCases = ORDERS.flatMap((f, k) => [true, false].map((async) => ({ f, async, input: { mode: 'order', async, sources: f.sources, tree: trees[k], updates: f.updates } })));
const programs = [...RUNS.map((f) => runInput(f.program)), ...SCRIPTS.map(scriptInput), ...orderCases.map((x) => x.input)];
const results = JSON.parse(execFileSync(BIN, ['pkg-08-async-06'], { input: JSON.stringify(programs), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (results.error) throw new Error(results.error);

/** @type {Map<string, string>} */
const files = new Map();
/** @param {string} name @param {Record<string, string>} components @param {string} test */
const emit = (name, components, test) => {
	for (const [f, text] of Object.entries(components)) files.set(`${name}/${f}`, text);
	files.set(`${name}/test.js`, test);
};
const global = (/** @type {string} */ name) => `__formal_pkg_08_async_06_${name.replaceAll('-', '_')}`;
let at = 0;
for (const f of RUNS) emit(f.name, components(f.program, global(f.name)), runTest(f, results[at++], global(f.name)));
for (const f of SCRIPTS) emit(f.name, scriptComponents(f, global(f.name)), scriptTest(f, results[at++], global(f.name)));
for (const { f, async } of orderCases) {
	const name = `order-${f.name}${async ? '' : '-sync'}`;
	emit(name, orderComponents(f, global(name)), orderTest(f, results[at++], async, global(name)));
}

const present = fs.existsSync(OUT)
	? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
	: [];
const extra = present.filter((f) => !files.has(f));
const count = [...files.keys()].filter((f) => f.endsWith('/test.js')).length;
if (check) {
	const problems = extra.map((f) => `extra: ${f}`);
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${count} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${count} tests`);
}
