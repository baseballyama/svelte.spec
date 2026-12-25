#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-08-async-04) for evaluations that go on after an
 * await, from the Lean model of asynchronous reactivity (formal/lean/SvelteAsync/Pkg08Async04*.lean,
 * `svelte-model pkg-08-async-04`):
 *
 * - tracked-*: state read before and after the awaits of an expression or of an async derived is a
 *   dependency (async.expr.context-restored, async.derived.rerun);
 * - lost-*: state read by an async function after one of its awaits is not
 *   (async.expr.function-not-restored);
 * - signal-*: getAbortSignal() after an await of the expression (async.abort.after-await);
 * - script-*: effects and context in the functions that a script calls
 *   (async.script.function-context-lost);
 * - loss-*, ignore-*, loop-*: the warning await_reactivity_loss (async.warn.reactivity-loss and its
 *   companions);
 * - waterfall-*: the warning await_waterfall (async.warn.waterfall).
 *
 * A case is the code of the async signals, written as a list of statements that add to a sum, and a
 * list of inputs. The model gives, after the mount and after every input, what the paragraph shows (or
 * the error that the boundary shows), the evaluations that have started, the warnings, and the number
 * of the effects that a script has created. Not generated (the reference does not follow the
 * specification): a function called after an await of the expression, or by a module that is not
 * compiled after an await, whose reads do not warn; a read in development mode after an await that
 * rejected, which does not warn; a covered `for await` statement after a marked await, whose first call
 * of `next` warns; and a waterfall outside a fork (sec-annex-f-waterfall).
 *
 *   node tools/lean-packages/08-async-04.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL_BIN names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const KEY = '90-formal-pkg-08-async-04';
const OUT = path.join(ROOT, 'tests/suite', KEY);
const BIN = process.env.SVELTE_MODEL_BIN ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const check = process.argv.includes('--check');

/** A statement of the code of an evaluation (see Pkg08Async04Exe.lean). @typedef {any} Stm */

/**
 * @typedef {object} Case
 * @property {string} name
 * @property {string[]} spec
 * @property {string} description
 * @property {'expr' | 'derived' | 'script'} kind where the code is: in the template, in async deriveds, or
 *   in the instance script of a child component
 * @property {boolean} [dev]
 * @property {Stm[][]} asyncs
 * @property {any[][]} [tags] the template expressions (default: one for each async signal)
 * @property {any[]} inputs
 */

// ---- statements ---------------------------------------------------------------------------------

/** The source `s0`, `s1`, `s2`, the derived `d0 = s0 + s1`, or the async derived `a0`, ... @param {string} n */
const sig = (n) => (n[0] === 'a' ? { asy: Number(n.slice(1)) } : n[0] === 'd' ? { der: Number(n.slice(1)) } : { src: Number(n.slice(1)) });
/** @param {string} n */
const rd = (n) => ({ rd: sig(n) });
/** @param {string} n */
const un = (n) => ({ rd: sig(n), how: 'untracked' });
/** Await the promise `n`, which settles with `n`. @param {number} n */
const aw = (n, kind = 'watched') => ({ aw: n, kind });
/** Call an async function and await its result. @param {Stm[]} body */
const call = (body, kind = 'watched') => ({ call: body, kind });
/** Call an async function and keep its promise. @param {Stm[]} body */
const start = (body) => ({ start: body });
/** Await the promise of call `i` of `start`. @param {number} i */
const wait = (i, kind = 'watched') => ({ wait: i, kind });
/** `await Promise.all(...)` of the calls of these functions. @param {Stm[][]} bodies */
const all = (bodies) => ({ all: bodies, kind: 'watched' });
/** `try` and `catch`, in a function. @param {Stm[]} body @param {Stm[]} handler */
const attempt = (body, handler) => ({ try: body, catch: handler });
/** Call an async function of a plain JavaScript module. @param {Stm[]} body */
const foreign = (body) => ({ call: body, kind: 'watched', foreign: true });
/** @param {Stm[][]} steps what each call of `next` does @param {Stm[]} body */
const loop = (steps, body = [], kind = 'watched') => ({ loop: kind, kind, steps, body });
const signal = { sig: 1 };
const effect = { use: 'effect' };
const context = { use: 'context' };

/** @param {...[number, number]} writes */
const update = (...writes) => ({ update: writes });
/** @param {...[number, number]} writes */
const fork = (...writes) => ({ fork: writes });
/** @param {number} n */
const resolve = (n) => ({ resolve: n });
/** @param {number} n */
const reject = (n) => ({ reject: n });

const RESTORED = 'async.expr.context-restored';
const LOST = 'async.expr.function-not-restored';
const RERUN = 'async.derived.rerun';
const SIGNAL = 'async.abort.after-await';
const SCRIPT = 'async.script.function-context-lost';
const WARN = 'async.warn.reactivity-loss';
const IGNORE = 'async.warn.reactivity-loss-ignore';
const LOOP = 'async.warn.reactivity-loss-for-await';
const LOOP_IGNORE = 'async.warn.reactivity-loss-for-await-ignore';
const WATERFALL = 'async.warn.waterfall';

/** The initial values of the sources: sums tell which values were read. */
const SOURCES = [100, 1000, 10000];

/** @type {Case[]} */
const CASES = [
	...['expr', 'derived'].map((kind) => /** @type {Case} */ ({
		name: `tracked-${kind}`,
		spec: kind === 'expr' ? [RESTORED] : [RESTORED, RERUN],
		description: 'state read before, between and after two awaits is a dependency, also while the evaluation is suspended; the new value shows with the change',
		kind,
		asyncs: [[rd('s0'), aw(1), rd('s1'), aw(2), rd('s2')]],
		tags: [[{ asy: 0 }], [{ src: 1 }], [{ src: 2 }]],
		inputs: [
			resolve(1), resolve(2),
			update([2, 20000]), resolve(1), resolve(2),
			update([1, 2000]), resolve(1),
			// `s1` was read after the first await, `s2` has not been read yet
			update([1, 3000]), resolve(1), resolve(2),
			update([0, 200], [2, 30000]), resolve(1), resolve(2)
		]
	})),
	{
		name: 'tracked-call',
		spec: [RESTORED],
		description: 'after an await, state read by a called function before its own first await, state read after the call, and a derived are dependencies; state read in untrack is not',
		kind: 'expr',
		asyncs: [[aw(1), call([rd('s0'), aw(2)]), un('s2'), rd('s1')], [aw(3), rd('d0')]],
		inputs: [
			resolve(1), resolve(2), resolve(3),
			update([2, 20000]),
			update([0, 200]), resolve(1), resolve(2), resolve(3),
			update([1, 2000]), resolve(3), resolve(1), resolve(2)
		]
	},
	{
		name: 'tracked-deriveds',
		spec: [RESTORED, RERUN],
		description: 'only the async deriveds that read the changed state, before or after their awaits, are evaluated again; readers of all of them change together',
		kind: 'derived',
		asyncs: [[aw(1), rd('s0')], [rd('s1'), aw(2), rd('s0')], [aw(3), rd('s2')]],
		tags: [[{ asy: 0 }, { asy: 1 }], [{ asy: 1 }], [{ asy: 2 }], [{ src: 0 }]],
		inputs: [
			resolve(1), resolve(2), resolve(3),
			update([0, 200]), resolve(2), resolve(1),
			update([1, 2000]), resolve(2),
			update([2, 20000]), resolve(3)
		]
	},
	{
		name: 'tracked-overlap',
		spec: [RESTORED, RERUN],
		description: 'two updates of state that is read after an await, the second one while the first one waits, each evaluate the async derived again',
		kind: 'derived',
		asyncs: [[aw(1), rd('s0'), aw(2)]],
		tags: [[{ asy: 0 }], [{ src: 0 }]],
		inputs: [resolve(1), resolve(2), update([0, 200]), update([0, 300]), resolve(1), resolve(2)]
	},
	...['expr', 'derived'].map((kind) => /** @type {Case} */ ({
		name: `lost-${kind}`,
		spec: [LOST],
		description: 'state read by a called async function is a dependency before its first await, and not after it',
		kind,
		asyncs: [[call([rd('s0'), aw(1), rd('s1'), rd('d0'), aw(2), rd('s2')])]],
		tags: [[{ asy: 0 }], [{ src: 1 }]],
		inputs: [resolve(1), resolve(2), update([1, 2000]), update([2, 20000]), update([0, 200]), resolve(1), resolve(2)]
	})),
	{
		name: 'lost-nested',
		spec: [LOST],
		description: 'a function that has awaited the result of another function has lost the context, and so has a function that it calls then; a read of the same state by the expression itself is a dependency',
		kind: 'expr',
		asyncs: [
			[call([call([]), rd('s0'), call([rd('s1')])])],
			[call([call([aw(1), rd('s0')]), rd('s1')]), rd('s1')]
		],
		inputs: [resolve(1), update([0, 200]), update([1, 2000]), resolve(1)]
	},
	{
		name: 'lost-module',
		spec: [LOST],
		description: 'the same for an async function of a plain JavaScript module',
		kind: 'expr',
		asyncs: [[foreign([rd('s0'), aw(1), rd('s1')])]],
		inputs: [resolve(1), update([1, 2000]), update([0, 200]), resolve(1)]
	},

	{
		name: 'tracked-concurrent',
		spec: [RESTORED, LOST],
		description: 'an async function that the expression has called without awaiting it runs while the expression waits: what the expression reads then is a dependency, what the function reads after its await is not',
		kind: 'expr',
		asyncs: [[start([rd('s2'), aw(1), rd('s0')]), aw(2), rd('s1'), wait(0)]],
		inputs: [resolve(1), resolve(2), update([0, 200]), update([1, 2000]), resolve(2), resolve(1), update([2, 20000]), resolve(1), resolve(2)]
	},
	{
		name: 'tracked-chain',
		spec: [RESTORED, RERUN],
		description: 'an async derived that reads another one after its await is evaluated again when the other one has its new value, in the same update; a third one reads the second one before its await',
		kind: 'derived',
		asyncs: [[rd('s1'), aw(1)], [aw(2), rd('a0')], [rd('a1'), aw(3), rd('s2')]],
		tags: [[{ asy: 0 }, { asy: 1 }], [{ asy: 2 }], [{ src: 1 }]],
		inputs: [
			resolve(1), resolve(2), resolve(3),
			update([1, 2000]), resolve(1), resolve(2), resolve(3),
			update([2, 20000]), resolve(3)
		]
	},
	{
		name: 'tracked-chain-both',
		spec: [RESTORED, RERUN],
		description: 'an update evaluates two async deriveds, one of which reads the other one after its await: when the other one has its new value before this read, that is all; otherwise the first one is evaluated again',
		kind: 'derived',
		asyncs: [[rd('s0'), aw(1)], [rd('s0'), aw(2), rd('a0')]],
		tags: [[{ asy: 0 }], [{ asy: 1 }]],
		inputs: [
			resolve(1), resolve(2),
			update([0, 200]), resolve(1), resolve(2),
			update([0, 300]), resolve(2), resolve(1), resolve(2)
		]
	},
	{
		name: 'lost-concurrent',
		spec: [LOST],
		description: 'two async functions that run at the same time (Promise.all): state that they read before their first awaits is a dependency, state that they read after them is not',
		kind: 'expr',
		asyncs: [[all([[rd('s0'), aw(1), rd('s1')], [aw(2), rd('s2')]])]],
		inputs: [resolve(2), resolve(1), update([1, 2000]), update([2, 20000]), update([0, 200]), resolve(1), resolve(2)]
	},
	{
		name: 'lost-catch',
		spec: [LOST],
		description: 'state read after an await that has rejected, in the catch clause and after the statement, is not a dependency',
		kind: 'expr',
		asyncs: [[call([rd('s2'), attempt([aw(1), rd('d0')], [rd('s0')]), rd('s1')])]],
		inputs: [reject(1), update([0, 200]), update([1, 2000]), update([2, 20000]), resolve(1)]
	},

	{
		name: 'signal-own',
		spec: [SIGNAL],
		description: 'getAbortSignal() after an await of the expression and a read of state',
		kind: 'expr',
		asyncs: [[signal, aw(1), rd('s0'), signal]],
		inputs: [resolve(1)]
	},
	{
		name: 'signal-second',
		spec: [SIGNAL],
		description: 'getAbortSignal() after the second await, which is the call of an async function, in an async derived',
		kind: 'derived',
		asyncs: [[aw(1), call([aw(2)]), signal]],
		inputs: [resolve(1), resolve(2)]
	},
	{
		name: 'signal-called',
		spec: [SIGNAL],
		description: 'getAbortSignal() in a function that the expression calls after an await, before the first await of the function',
		kind: 'expr',
		asyncs: [[aw(1), call([signal, aw(2)])]],
		inputs: [resolve(1)]
	},
	{
		name: 'signal-caught',
		spec: [SIGNAL],
		description: 'the error can be caught in the function that has called getAbortSignal(), and the expression goes on; also after an await that has rejected in another function',
		kind: 'expr',
		asyncs: [[aw(1), call([attempt([signal, rd('s0')], [rd('s1')])])], [call([attempt([aw(2)], [])]), call([attempt([signal, rd('s0')], [rd('s2')])])]],
		inputs: [resolve(1), reject(2)]
	},
	{
		name: 'signal-concurrent',
		spec: [SIGNAL],
		description: 'getAbortSignal() after an await of the expression, while a function that it has called before is running',
		kind: 'expr',
		asyncs: [[start([signal, aw(1)]), signal, aw(2), signal, wait(0)]],
		inputs: [resolve(2)]
	},
	{
		name: 'signal-before',
		spec: [SIGNAL],
		description: 'near miss: getAbortSignal() before the first await, in the expression and in a function that it calls',
		kind: 'expr',
		asyncs: [[signal, call([signal, aw(1)]), aw(2)]],
		inputs: [resolve(1), resolve(2)]
	},

	{
		name: 'script-effect',
		spec: [SCRIPT],
		description: 'an effect created by a called function after its await is an effect_orphan, although the same function has created one before the await',
		kind: 'script',
		asyncs: [[call([effect, aw(1), effect])]],
		inputs: [resolve(1)]
	},
	{
		name: 'script-nested',
		spec: [SCRIPT],
		description: 'an effect created by a function after it has awaited the result of another function, after a top-level await',
		kind: 'script',
		asyncs: [[aw(1), effect, call([call([]), effect])]],
		inputs: [resolve(1)]
	},
	{
		name: 'script-context',
		spec: [SCRIPT],
		description: 'getContext in a called function after its await throws lifecycle_outside_component',
		kind: 'script',
		asyncs: [[call([context, aw(1), context])]],
		inputs: [resolve(1)]
	},
	{
		name: 'script-concurrent',
		spec: [SCRIPT],
		description: 'a function that the script has called without awaiting it creates an effect before its await, and cannot create one after it, although the script itself creates one in the meantime; the errors are caught',
		kind: 'script',
		asyncs: [[start([effect, aw(1), attempt([effect], []), attempt([context], [])]), effect, aw(2), effect, wait(0)]],
		inputs: [resolve(2), resolve(1)]
	},
	{
		name: 'script-caught',
		spec: [SCRIPT],
		description: 'effect_orphan can be caught in the function; no effect is created, and the script goes on with its context',
		kind: 'script',
		asyncs: [[call([effect, aw(1), attempt([effect, effect], [aw(2)])]), effect]],
		inputs: [resolve(1), resolve(2)]
	},
	{
		name: 'script-restored',
		spec: [SCRIPT],
		description: 'near miss: effects and context in functions before their first await, and at the top level after every await',
		kind: 'script',
		asyncs: [[call([effect, aw(1)]), effect, context, aw(2), call([effect, context, aw(3)]), effect]],
		inputs: [resolve(1), resolve(2), resolve(3)]
	},

	{
		name: 'loss-once-per-run',
		spec: [WARN, LOST],
		description: 'reads of three states after an await warn once in every run, also in a run that another one has replaced',
		kind: 'expr',
		dev: true,
		asyncs: [[call([rd('s0'), aw(1), rd('s1'), aw(2), rd('s2'), rd('d0')])]],
		inputs: [resolve(1), resolve(2), update([0, 200]), update([0, 300]), resolve(1), resolve(2)]
	},
	{
		name: 'loss-derived',
		spec: [WARN, LOST],
		description: 'an async derived: the read of a derived warns, although its dependencies are dependencies of the expression',
		kind: 'derived',
		dev: true,
		asyncs: [[rd('s0'), rd('s1'), call([aw(1), rd('d0')])]],
		inputs: [resolve(1)]
	},
	{
		name: 'loss-nested',
		spec: [WARN],
		description: 'a read in a function called by a function after its await warns, and a read after an await of a function that is called by another one',
		kind: 'expr',
		dev: true,
		asyncs: [[call([aw(1), call([rd('s0')])])], [call([rd('s1'), call([aw(2), rd('s0')])])]],
		inputs: [resolve(1), resolve(2)]
	},
	{
		name: 'loss-module',
		spec: [WARN],
		description: 'reads after an await of a function of a plain JavaScript module do not warn; reads of the function of the component that awaits its result do',
		kind: 'expr',
		dev: true,
		asyncs: [[foreign([aw(1), rd('s0')])], [call([foreign([aw(2)]), rd('s1')])]],
		inputs: [resolve(1), resolve(2)]
	},
	{
		name: 'loss-concurrent',
		spec: [WARN],
		description: 'functions that run at the same time: a run warns once for all of them, and state that the expression has read in the meantime does not warn',
		kind: 'expr',
		dev: true,
		asyncs: [
			[all([[rd('s0'), aw(1), rd('s1')], [aw(2), rd('s2')]])],
			[start([aw(4), rd('s0')]), aw(3), rd('s1'), wait(0)],
			[start([aw(4), rd('s1')]), rd('s1'), wait(0)]
		],
		inputs: [resolve(2), resolve(1), resolve(3), resolve(4)]
	},
	{
		name: 'loss-not-awaited',
		spec: [WARN],
		description: 'a function that the expression has called and never awaits warns also after the expression has its value',
		kind: 'expr',
		dev: true,
		asyncs: [[start([aw(1), rd('s0')]), aw(2)]],
		inputs: [resolve(2), resolve(1), update([0, 200])]
	},
	{
		name: 'loss-none',
		spec: [WARN],
		description: 'near misses: state read before the first await of the function, in untrack, or as a dependency of the expression does not warn',
		kind: 'expr',
		dev: true,
		asyncs: [[rd('s1'), call([rd('s0'), aw(1), rd('s0'), rd('s1'), un('s2')])]],
		inputs: [resolve(1), update([2, 20000]), update([1, 2000]), resolve(1)]
	},
	{
		name: 'loss-prod',
		spec: [WARN, LOOP],
		description: 'near miss: outside development mode nothing warns',
		kind: 'expr',
		asyncs: [[call([aw(1), rd('s0'), loop([[], [rd('s1')]])])]],
		inputs: [resolve(1)]
	},

	{
		name: 'ignore-covers',
		spec: [IGNORE],
		description: 'reads that follow a covered await do not warn: directly, when another await came before, and in a function that is called then',
		kind: 'expr',
		dev: true,
		asyncs: [
			[call([aw(1, 'ignored'), rd('s0')])],
			[call([aw(2), aw(1, 'ignored'), rd('s0')])],
			[call([aw(1, 'ignored'), call([rd('s0')])])]
		],
		inputs: [resolve(1), resolve(2), resolve(1)]
	},
	{
		name: 'ignore-concurrent',
		spec: [IGNORE, WARN],
		description: 'a covered await covers the functions that are called after it, but not (near miss) one that is already running',
		kind: 'expr',
		dev: true,
		asyncs: [
			[call([aw(1, 'ignored'), start([rd('s0'), aw(2)]), wait(0)])],
			[call([start([aw(3), rd('s0')]), aw(1, 'ignored'), wait(0)])]
		],
		inputs: [resolve(1), resolve(2), resolve(3)]
	},
	{
		name: 'ignore-other-function',
		spec: [IGNORE, WARN],
		description: 'near miss: a covered await in a called function does not cover the reads of its caller',
		kind: 'expr',
		dev: true,
		asyncs: [[call([call([aw(1, 'ignored'), rd('s1')]), rd('s0')])]],
		inputs: [resolve(1)]
	},

	{
		name: 'loop-second',
		spec: [LOOP, LOST],
		description: 'state read by the second call of next warns and is not a dependency; state read by the first call is one',
		kind: 'expr',
		dev: true,
		asyncs: [[call([loop([[rd('s0')], [rd('s1')], [rd('s2')]])])]],
		inputs: [update([1, 2000]), update([2, 20000]), update([0, 200])]
	},
	{
		name: 'loop-first',
		spec: [LOOP],
		description: 'near miss: the first call of next, and a later one that reads a dependency or in untrack, do not warn',
		kind: 'expr',
		dev: true,
		asyncs: [[call([rd('s1'), loop([[rd('s0')], [rd('s0'), rd('s1'), un('s2')]])])]],
		inputs: [update([2, 20000]), update([0, 200]), update([1, 2000])]
	},
	{
		name: 'loop-body-awaits',
		spec: [LOOP],
		description: 'the third call of next warns, after a body that awaits; and the first call of next when an await of the function precedes the statement',
		kind: 'derived',
		dev: true,
		asyncs: [[call([loop([[], [], [rd('s0')]], [aw(1)])])], [call([aw(2), loop([[rd('s1')]])])]],
		inputs: [resolve(1), resolve(1), resolve(1), resolve(2)]
	},
	{
		name: 'loop-ignored',
		spec: [LOOP_IGNORE, LOST],
		description: 'the same reads of the iterator of a covered for await statement do not warn; those after the first call of next are still no dependencies',
		kind: 'expr',
		dev: true,
		asyncs: [[call([loop([[rd('s0')], [rd('s1')], [rd('s2')]], [aw(1)], 'ignored')])]],
		inputs: [resolve(1), resolve(1), resolve(1), update([1, 2000]), update([2, 20000])]
	},

	{
		name: 'waterfall-fork',
		spec: [WATERFALL],
		description: 'two async deriveds obtain new values in a fork, where nothing reads them, and each warns at the timer task that follows; a third one, whose dependencies the fork does not change, does not',
		kind: 'derived',
		dev: true,
		asyncs: [[rd('s0'), aw(1)], [aw(2), rd('s0')], [rd('s2'), aw(3)]],
		inputs: [resolve(1), resolve(2), resolve(3), 'timer', fork([0, 200]), resolve(1), 'timer', resolve(2), 'timer', 'timer', 'discard']
	},
	{
		name: 'waterfall-chain',
		spec: [WATERFALL],
		description: 'near miss: the new value of an async derived in a fork that the code of another async derived reads does not warn; that of the other one does',
		kind: 'derived',
		dev: true,
		asyncs: [[rd('s0'), aw(1)], [rd('a0'), aw(2)]],
		inputs: [resolve(1), resolve(2), 'timer', fork([0, 200]), resolve(1), 'timer', resolve(2), 'timer', 'discard']
	},
	{
		name: 'waterfall-equal',
		spec: [WATERFALL],
		description: 'near miss: an async derived that resolves in a fork to the value that it already has has no new value',
		kind: 'derived',
		dev: true,
		asyncs: [[rd('s0'), rd('s1'), aw(1)]],
		inputs: [resolve(1), 'timer', fork([0, 1000], [1, 100]), resolve(1), 'timer', 'discard']
	},
	{
		name: 'waterfall-read',
		spec: [WATERFALL],
		description: 'near miss: the template, or other code, reads the new values before the timer task, after the creation and after an update; two async deriveds resolve one after the other in the meantime',
		kind: 'derived',
		dev: true,
		asyncs: [[rd('s0'), aw(1)], [rd('s0'), aw(2)]],
		inputs: [resolve(1), resolve(2), 'timer', update([0, 200]), resolve(1), resolve(2), 'timer', fork([0, 300]), resolve(1), { peek: 0 }, 'timer', 'discard']
	}
];

// ---- the component ------------------------------------------------------------------------------

/** @param {any} s */
const name = (s) => ('asy' in s ? `a${s.asy}` : 'der' in s ? `d${s.der}` : `s${s.src}`);
const INDENT = '\t';

/** The functions of a case: those of the component and those of `lib.js`. */
class Functions {
	/** @type {string[]} */
	own = [];
	/** @type {string[]} */
	lib = [];

	/** The expression that calls a new async function with this body. @param {Stm} s */
	call(s) {
		if (s.foreign) {
			const i = this.lib.length;
			this.lib.push('');
			this.lib[i] = `export async function g${i}(P, get) {\n\tlet r = 0;\n${this.body(s.call, 1, true)}\treturn r;\n}`;
			return `g${i}(P, get)`;
		}
		const i = this.own.length;
		this.own.push('');
		this.own[i] = `async function f${i}() {\n\tlet r = 0;\n${this.body(s.call, 1)}\treturn r;\n}`;
		return `f${i}()`;
	}

	/**
	 * An expression for a statement that adds a value. `keep` gives the variable of a kept promise.
	 * @param {Stm} s @param {(i: number) => string} [keep]
	 */
	value(s, foreign = false, keep = (i) => `k${i}`) {
		if (s.rd) {
			const n = foreign ? `get.${name(s.rd)}()` : name(s.rd);
			return s.how === 'untracked' ? `untrack(() => ${n})` : n;
		}
		if ('aw' in s) return `await P(${s.aw})`;
		if (s.call) return `await ${this.call(s)}`;
		if ('wait' in s) return `await ${keep(s.wait)}`;
		if (s.all) return `sum(await Promise.all([${s.all.map((/** @type {Stm[]} */ b) => this.call({ call: b })).join(', ')}]))`;
		if (s.sig) return '(getAbortSignal(), 0)';
		throw new Error(`no value: ${JSON.stringify(s)}`);
	}

	/** The statements of a function. @param {Stm[]} body @param {number} depth */
	body(body, depth, foreign = false) {
		let out = '';
		let kept = 0;
		const line = (/** @type {string} */ s, d = depth) => (out += `${INDENT.repeat(d)}${s}\n`);
		for (const s of body) {
			if (s.kind === 'ignored') line('// svelte-ignore await_reactivity_loss');
			if (s.loop) {
				line(`for await (const n of iterator([`);
				for (const step of s.steps) {
					line('async () => {', depth + 1);
					line('let r = 0;', depth + 2);
					out += this.body(step, depth + 2, foreign);
					line('return r;', depth + 2);
					line('},', depth + 1);
				}
				line('])) {');
				line('r += n;', depth + 1);
				out += this.body(s.body, depth + 1, foreign);
				line('}');
			} else if (s.try) {
				line('try {');
				out += this.body(s.try, depth + 1, foreign);
				line('} catch {');
				out += this.body(s.catch, depth + 1, foreign);
				line('}');
			} else if (s.start) line(`const k${kept++} = ${this.call({ call: s.start })};`);
			else if (s.use) line(use(s));
			else line(`r += ${this.value(s, foreign)};`);
		}
		return out;
	}

	/** The code of an async signal, as an expression. @param {Stm[]} body @param {number} j */
	expression(body, j) {
		let kept = 0;
		return [
			`start(${j})`,
			...body.map((s) => {
				if (s.start) return `keep(${j}, ${kept++}, ${this.call({ call: s.start })})`;
				const v = this.value(s, false, (i) => `kept[${j}][${i}]`);
				return v.startsWith('await ') ? `(${v})` : v;
			})
		].join(' + ');
	}
}

/** @param {Stm} s */
const use = (s) => (s.use === 'effect' ? '$effect(() => void effects.push(1));' : "getContext('key');");

/** @param {string} text */
const indent = (text) => text.split('\n').map((l) => (l ? INDENT + l : l)).join('\n');

/** The files of a case. @param {Case} c @param {string} api @returns {Record<string, string>} */
function files(c, api) {
	const fns = new Functions();
	const script = c.kind === 'script';
	const values = c.asyncs.map((body, j) => (script ? '' : fns.expression(body, j)));
	let kept = 0;
	const top = script
		? c.asyncs[0].map((s) => (s.use ? use(s) : s.start ? `const k${kept++} = ${fns.call({ call: s.start })};` : `${fns.value(s)};`))
		: c.kind === 'derived'
			? values.map((v, j) => `let a${j} = $derived(${v});`)
			: [];
	const code = [...fns.own, ...fns.lib, ...top, ...values].join('\n');
	const has = (/** @type {string} */ s) => code.includes(s);
	const tags = tagsOf(c);
	const text = JSON.stringify(c.inputs);
	const from = ['fork', 'getAbortSignal', 'getContext', 'untrack'].filter((f) => (f === 'fork' ? text.includes('"fork"') : has(`${f}(`)));
	/** @type {string[]} */
	const lines = [];
	if (from.length) lines.push(`import { ${from.join(', ')} } from 'svelte';`);
	if (fns.lib.length) lines.push(`import { ${fns.lib.map((_, i) => `g${i}`).join(', ')} } from './lib.js';`);
	if (lines.length) lines.push('');
	if (!script) {
		lines.push(...SOURCES.map((v, i) => `let s${i} = $state(${v});`), 'let d0 = $derived(s0 + s1);', '');
	}
	lines.push('// the promises that evaluations wait for: P(n) settles with n', 'const waiting = [];');
	if (script) lines.push('// the runs of the effects', 'const effects = [];');
	else lines.push('// the evaluations that have started', 'const started = [];');
	lines.push('', 'function P(n) {', text.includes('"reject"') ? '\treturn new Promise((resolve, reject) => waiting.push({ n, resolve, reject }));' : '\treturn new Promise((resolve) => waiting.push({ n, resolve }));', '}', '');
	if (!script) lines.push('function start(j) {', '\tstarted.push(j);', '\treturn 0;', '}', '');
	if (has('sum(')) lines.push('const sum = (values) => values.reduce((a, b) => a + b, 0);', '');
	if (has('keep(')) {
		lines.push('// the promises of the functions that evaluation j has called without awaiting them', 'const kept = {};', '', 'function keep(j, i, promise) {', '\t(kept[j] ??= [])[i] = promise;', '\treturn 0;', '}', '');
	}
	if (has('iterator(')) {
		lines.push(
			'// an async iterator whose calls of next run the steps',
			'function iterator(steps) {',
			'\tlet i = 0;',
			'\treturn {',
			'\t\t[Symbol.asyncIterator]() {',
			'\t\t\treturn this;',
			'\t\t},',
			'\t\tnext() {',
			'\t\t\tconst step = steps[i++];',
			'\t\t\treturn step ? step().then((value) => ({ done: false, value })) : Promise.resolve({ done: true });',
			'\t\t}',
			'\t};',
			'}',
			''
		);
	}
	if (fns.lib.length) lines.push(`const get = { ${[...SOURCES.map((_, i) => `s${i}: () => s${i}`), 'd0: () => d0'].join(', ')} };`, '');
	for (const f of fns.own) lines.push(...f.split('\n'), '');
	lines.push(
		`globalThis.${api} = {`,
		script ? '\teffects,' : '\tstarted,',
		'\tresolve(n) {',
		'\t\tconst found = waiting.filter((w) => w.n === n);',
		'\t\tfor (const w of found) {',
		'\t\t\twaiting.splice(waiting.indexOf(w), 1);',
		'\t\t\tw.resolve(n);',
		'\t\t}',
		'\t\treturn found.length;',
		'\t}' + (script && !text.includes('"reject"') ? '' : ',')
	);
	if (text.includes('"reject"')) {
		lines.push('\treject(n) {', '\t\tconst found = waiting.filter((w) => w.n === n);', '\t\tfor (const w of found) {', '\t\t\twaiting.splice(waiting.indexOf(w), 1);', "\t\t\tw.reject(new Error('rejected ' + n));", '\t\t}', '\t\treturn found.length;', '\t}' + (script ? '' : ','));
	}
	if (!script) {
		lines.push('\tupdate(writes) {', '\t\tfor (const [i, v] of writes) {', ...SOURCES.map((_, i) => `\t\t\tif (i === ${i}) s${i} = v;`), '\t\t}', '\t}' + (from.includes('fork') ? ',' : ''));
		if (from.includes('fork')) lines.push(`\tfork: (writes) => fork(() => globalThis.${api}.update(writes))` + (text.includes('peek') ? ',' : ''));
		if (text.includes('peek')) lines.push(`\tpeek: [${values.map((_, j) => `() => a${j}`).join(', ')}]`);
	}
	lines.push('};');
	if (top.length) lines.push('', ...top);
	const body = `<script>\n${indent(lines.join('\n'))}\n</script>\n`;
	/** @param {any} t */
	const term = (t) => ('asy' in t ? (c.kind === 'derived' ? `a${t.asy}` : values[t.asy]) : name(t));
	const p = script ? '<p>done</p>' : `<p>${tags.map((t) => `<i>{${t.map(term).join(' + ')}}</i>`).join('')}</p>`;
	/** @type {Record<string, string>} */
	const out = {};
	if (fns.lib.length) out['lib.js'] = `${fns.lib.join('\n\n')}\n`;
	if (!c.spec.includes(SIGNAL) && !script) {
		out['main.svelte'] = `${body}\n${p}\n`;
	} else {
		out['Child.svelte'] = `${body}\n${p}\n`;
		out['main.svelte'] = `<script>
	import Child from './Child.svelte';

	// the code at the start of the message
	const code = (e) => /[a-z]+(_[a-z]+)+/.exec(e.message)?.[0] ?? e.message;
</script>

<svelte:boundary>
	<Child />
	{#snippet failed(e)}<b>{code(e)}</b>{/snippet}
</svelte:boundary>
`;
	}
	return out;
}

/** @param {Case} c */
const tagsOf = (c) => c.tags ?? (c.kind === 'script' ? [] : c.asyncs.map((_, j) => [{ asy: j }]));

// ---- the tests ----------------------------------------------------------------------------------

/** @param {Case} c @param {any[]} out the output of the model, after the mount and after every input */
function steps(c, out) {
	/** @type {any[]} */
	const rows = [];
	let started = [];
	let warnings = [];
	/** the effects that the script has created */
	let effects = 0;
	/** @type {any[]} */
	let actions = [];
	for (const [n, o] of out.entries()) {
		if (o.free) throw new Error(`${c.name}: a read for which the warning is implementation-defined`);
		const input = n ? c.inputs[n - 1] : null;
		if (input) actions.push(input);
		started.push(...o.started);
		effects += o.effects;
		warnings.push(...Array(o.loss).fill('await_reactivity_loss'), ...o.waterfall.map(() => 'await_waterfall'));
		const dom = o.dom === null ? null : o.dom.error ?? (c.kind === 'script' ? 'done' : o.dom.join(' '));
		rows.push({ actions, dom, ...(c.kind === 'script' ? (dom === 'done' ? { effects } : {}) : { started: started.sort() }), ...(c.dev ? { warnings } : {}) });
		actions = [];
		started = [];
		warnings = [];
	}
	return rows;
}

/** @param {Case} c @param {string} api @param {any[]} rows */
function test(c, api, rows) {
	const script = c.kind === 'script';
	const text = JSON.stringify(c.inputs);
	const all = rows.flatMap((r) => r.warnings ?? []);
	return `// Generated by tools/lean-packages/08-async-04.js from the Lean model of asynchronous reactivity
// (formal/lean/SvelteAsync/Pkg08Async04*.lean, Annex D). Do not edit: regenerate.
import { defineTest } from '#harness';

/**
 * The inputs, and after them: the text of the content (null: none) or of the failed snippet, ${script ? 'the number of\n * effects that the script has created, once the content is shown' : `the\n * async signals of which an evaluation has started${c.dev ? ', and the new warnings' : ''}`}.
 */
const steps = [
${rows.map((r) => `\t${JSON.stringify(r)}`).join(',\n')}
];

export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (client only: the server does not evaluate again and has no such warnings; generated from the Lean model)`)},
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { experimental: { async: true }${c.dev ? ', dev: true' : ''} },
	runtimeWarnings: ${JSON.stringify(all)},

	async test({ assert, target${c.dev ? ', warnings, level' : ''} }) {
		const api = globalThis.${api};${text.includes('"fork"') ? '\n\t\tlet fork;' : ''}${c.dev ? '\n\t\tlet seen = 0;' : ''}
		// microtasks only: a timer task is an input
		const settle = async () => {
			for (let i = 0; i < 100; i++) await Promise.resolve();
		};
		await settle();
		for (const [n, step] of steps.entries()) {
			const label = 'step ' + n + ' ' + JSON.stringify(step.actions);
			for (const action of step.actions) {
				if (action.resolve) assert.ok(api.resolve(action.resolve) > 0, label + ': pending');${text.includes('"reject"') ? "\n\t\t\t\telse if (action.reject) assert.ok(api.reject(action.reject) > 0, label + ': pending');" : ''}${text.includes('"update"') ? '\n\t\t\t\telse if (action.update) api.update(action.update);' : ''}${text.includes('"fork"') ? "\n\t\t\t\telse if (action.fork) fork = api.fork(action.fork);\n\t\t\t\telse if (action === 'discard') fork.discard();" : ''}${text.includes('timer') ? "\n\t\t\t\telse if (action === 'timer') await new Promise((f) => setTimeout(f));" : ''}${text.includes('peek') ? "\n\t\t\t\telse if ('peek' in action) api.peek[action.peek]();" : ''}
				await settle();
			}
			const content = target.querySelector('p, b');
			assert.equal(content && [...content.childNodes].map((x) => x.textContent).join(' '), step.dom, label + ': content');
			${script ? "// they run once the content is shown\n\t\t\tif ('effects' in step) assert.equal(api.effects.length, step.effects, label + ': effects');" : "assert.deepEqual(api.started.splice(0).sort(), step.started, label + ': evaluations');"}${c.dev ? "\n\t\t\tif (level !== 'language') assert.deepEqual(warnings.slice(seen), step.warnings, label + ': warnings');\n\t\t\tseen = warnings.length;" : ''}
		}
	}
});
`;
}

/** Replace the kinds that the model takes from the module of the function. @param {Stm[]} body @returns {Stm[]} */
const modelCode = (body, foreign = false) =>
	body.map((s) => ({
		...s,
		...(foreign && s.kind ? { kind: 'foreign' } : {}),
		...(s.call ? { call: modelCode(s.call, !!s.foreign) } : {}),
		...(s.start ? { start: modelCode(s.start) } : {}),
		...(s.all ? { all: s.all.map((/** @type {Stm[]} */ b) => modelCode(b)) } : {}),
		...(s.try ? { try: modelCode(s.try, foreign), catch: modelCode(s.catch, foreign) } : {}),
		...(s.loop ? { loop: s.steps.map((/** @type {Stm[]} */ b) => modelCode(b, foreign)), body: modelCode(s.body, foreign) } : {})
	}));

const request = CASES.map((c) => ({
	dev: !!c.dev,
	sources: SOURCES,
	deriveds: [[{ src: 0 }, { src: 1 }]],
	asyncs: c.asyncs.map((b) => modelCode(b)),
	tags: tagsOf(c),
	der: c.asyncs.map(() => c.kind === 'derived'),
	inputs: c.inputs
}));
const res = JSON.parse(execFileSync(BIN, ['pkg-08-async-04'], { input: JSON.stringify(request), encoding: 'utf8', maxBuffer: 1 << 28 }));
if (res.error) throw new Error(res.error);

/** @type {Map<string, string>} */
const out = new Map();
for (const [i, c] of CASES.entries()) {
	const api = `__formal_pkg_08_async_04_${c.name.replaceAll('-', '_')}`;
	for (const [f, text] of Object.entries(files(c, api))) out.set(`${c.name}/${f}`, text);
	out.set(`${c.name}/test.js`, test(c, api, steps(c, res[i])));
}

if (check) {
	/** @type {string[]} */
	const problems = [];
	const present = fs.existsSync(OUT)
		? fs.readdirSync(OUT, { recursive: true, withFileTypes: true }).filter((e) => e.isFile()).map((e) => path.relative(OUT, path.join(e.parentPath, e.name)).split(path.sep).join('/'))
		: [];
	for (const f of present) if (!out.has(f)) problems.push(`extra: ${f}`);
	for (const [f, text] of out) {
		const p = path.join(OUT, f);
		if (!fs.existsSync(p)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(p, 'utf8') !== text) problems.push(`different: ${f}`);
	}
	if (problems.length) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${KEY}: ${CASES.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of out) {
		const p = path.join(OUT, f);
		fs.mkdirSync(path.dirname(p), { recursive: true });
		fs.writeFileSync(p, text);
	}
	console.log(`${KEY}: ${CASES.length} tests`);
}
