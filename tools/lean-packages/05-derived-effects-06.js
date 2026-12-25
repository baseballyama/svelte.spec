#!/usr/bin/env node
/**
 * Generate conformance tests (tests/suite/90-formal-pkg-05-derived-effects-06) for the order of
 * effects, self-invalidation, the round limit, teardown reads, effect roots and the granularity of
 * dependencies (sec-effects, sec-effect-ordering, sec-effect-root) from the Lean model
 * (formal/lean/SvelteReactivity/Pkg05DerivedEffects06*.lean, `svelte-model
 * pkg-05-derived-effects-06`, whose definitions the theorems of the package are about):
 *
 * - rounds-*, tree-*, mesh-*: trees of `$effect` and `$effect.pre` effects, some of which write sources or
 *   create effects (effect.order.rounds, effect.order.siblings, effect.order.pre-before-user);
 * - observed-*: a user effect that reads a source written by an earlier one in the same round
 *   (effect.order.rounds.observed-write);
 * - self-*: effects that write sources that they read, or that they only read untracked
 *   (effect.self-invalidation);
 * - depth-*: effects that never settle (effect.update-depth);
 * - teardown-*: teardowns that read and write sources, and read deriveds (effect.teardown.values,
 *   effect.teardown.write);
 * - pre-now-*, root-*: effects created while other effects run, and effect roots created by event
 *   handlers and by effects (effect.pre.immediate, effect.root, effect.root.independent);
 * - granularity-*: effects that read a variable, properties of the state proxy that it holds, or a
 *   derived (effect.deps.granularity).
 *
 * In every mode the model gives the runs and teardown calls in order; the test also compares the
 * values that the effects and the teardowns read and those of the sources.
 *
 * Not generated, because the reference has a defect listed in Annex F: an `$effect.pre` that
 * invalidates itself in a run other than its first (sec-annex-f-self-invalidation-dropped), and a
 * flush in which both the creator of an effect root re-runs and a dependency of the effects of the
 * root changes. Not generated either: an `$effect` that a re-run of a `$effect.pre` creates and that
 * invalidates itself in its first run. The traversal collects such an effect twice (step 4.a of
 * CreateEffect and step 2.d of TraverseEffectTree), so that it runs again at once and not in a later
 * round, against effect.order.rounds. Not generated, because the extended machine does not model the order between
 * effects of different subtrees: programs of the mode "roots" in which a flush runs more than one
 * effect that was not created by it, unless their order is the order of their creation.
 *
 *   node tools/lean-packages/05-derived-effects-06.js [--check]
 *
 * With --check, nothing is written; the script fails if a file is missing, extra or different.
 * SVELTE_MODEL names another build of svelte-model.
 */
import fs from 'node:fs';
import path from 'node:path';
import { execFileSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '../..');
const MODEL = process.env.SVELTE_MODEL ?? path.join(ROOT, 'formal/lean/.lake/build/bin/svelte-model');
const OUT = path.join(ROOT, 'tests/suite/90-formal-pkg-05-derived-effects-06');
const check = process.argv.includes('--check');

/** @param {any} program */
const model = (program) => {
	const res = JSON.parse(
		execFileSync(MODEL, ['pkg-05-derived-effects-06'], { input: JSON.stringify(program), maxBuffer: 1 << 28 }).toString()
	);
	if (res.error) throw new Error(res.error);
	return res;
};

/** mulberry32 @param {number} seed */
function rng(seed) {
	let a = seed >>> 0;
	return () => {
		a = (a + 0x6d2b79f5) >>> 0;
		let t = a;
		t = Math.imul(t ^ (t >>> 15), t | 1);
		t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
		return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
	};
}

const F = { flush: true };
const s = (/** @type {number} */ i) => ({ s: i });
const d = (/** @type {number} */ i) => ({ d: i });
const read = (/** @type {any} */ sig) => ({ read: sig });
const readU = (/** @type {any} */ sig) => ({ readU: sig });
const write = (/** @type {number} */ i, /** @type {any} */ x) => ({ write: [i, x] });
const set = (/** @type {number} */ i, /** @type {any} */ v) => ({ set: [i, v] });
const v = (/** @type {number} */ k) => ({ v: k });
const inc = (/** @type {number} */ k, max = 1 << 30) => ({ min: [{ add: [v(k), 1] }, max] });
const user = (/** @type {number} */ parent, /** @type {any[]} */ body, /** @type {any[]=} */ td) => ({ parent, kind: 'user', body, ...(td ? { td } : {}) });
const pre = (/** @type {number} */ parent, /** @type {any[]} */ body, /** @type {any[]=} */ td) => ({ parent, kind: 'pre', body, ...(td ? { td } : {}) });

/** @type {Array<{ name: string, spec: string[], description: string, program: any }>} */
const cases = [];
const add = (/** @type {string} */ name, /** @type {string[]} */ spec, /** @type {string} */ description, /** @type {any} */ program) =>
	cases.push({ name, spec, description, program });

const ROUNDS = 'effect.order.rounds';
const OBSERVED = 'effect.order.rounds.observed-write';
const SIBLINGS = 'effect.order.siblings';
const PRE_USER = 'effect.order.pre-before-user';
const SELF = 'effect.self-invalidation';
const DEPTH = 'effect.update-depth';
const IMMEDIATE = 'effect.pre.immediate';
const ER = 'effect.root';
const INDEPENDENT = 'effect.root.independent';
const VALUES = 'effect.teardown.values';
const WRITE = 'effect.teardown.write';
const GRANULARITY = 'effect.deps.granularity';

// ---- effect.order.* ----------------------------------------------------------------------------
const effects = (/** @type {number[]} */ src, /** @type {any[]} */ eff, /** @type {any[]} */ ops, /** @type {any[]} */ der = [], limit = 1000) => ({ mode: 'effects', src, der, eff, ops, limit });

add('rounds-created', [ROUNDS], 'an $effect that creates two $effects, followed by a sibling: the created effects run after every user effect of the round, on mount and on a re-run', effects([0], [user(0, [read(s(0))]), user(1, []), user(1, []), user(0, [read(s(0))])], [F, set(0, 1), F, { destroy: 0 }]));
add('rounds-created-deep', [ROUNDS], 'an $effect that creates an $effect that creates an $effect: each level runs in the next round, after the siblings of its creator', effects([0], [user(0, [read(s(0))]), user(1, []), user(2, []), user(0, [read(s(0))]), user(4, [])], [F, set(0, 1), F]));
add('rounds-write-earlier', [ROUNDS], 'an $effect writes a source that an earlier $effect read: the earlier one runs again in a later round, after the remaining user effects', effects([0, 0], [user(0, [read(s(1))]), user(0, [read(s(0)), write(1, v(0))]), user(0, [read(s(0))])], [F, set(0, 1), F]));
add('rounds-write-pre', [ROUNDS, PRE_USER], 'an $effect writes a source that a $effect.pre read: the $effect.pre runs again in the next round, after the remaining user effects of the round, and before the user effects of the next', effects([0, 0], [pre(0, [read(s(1))]), user(0, [read(s(0)), write(1, v(0))]), user(0, [read(s(1))]), user(0, [read(s(0))])], [F, set(0, 1), F]));
add('rounds-chain', [ROUNDS], 'three $effects in reverse order of their data flow: each write reaches the previous effect one round later', effects([0, 0, 0], [user(0, [read(s(2))]), user(0, [read(s(1)), write(2, v(0))]), user(0, [read(s(0)), write(1, v(0))])], [F, set(0, 5), F]));
add('observed-later', [ROUNDS, OBSERVED], 'an $effect writes a source before a later $effect of the same round reads it: the later one sees the new value and does not run again', effects([0, 0], [user(0, [read(s(0)), write(1, v(0))]), user(0, [read(s(0)), read(s(1))])], [F, set(0, 1), F, set(0, 2), F]));
add('observed-later-own-write', [ROUNDS, OBSERVED], 'a later $effect of the round depends on a source that an earlier one wrote, and a third $effect writes it after both ran: only the reader runs again', effects([0, 0], [user(0, [read(s(0)), write(1, v(0))]), user(0, [read(s(1)), read(s(0))]), user(0, [read(s(0)), write(1, { add: [v(0), 10] })])], [F, set(0, 1), F]));
add('observed-derived', [ROUNDS, OBSERVED], 'the same through a derived: the later $effect reads the value computed from the write and does not run again', effects([0, 0], [user(0, [read(s(0)), write(1, v(0))]), user(0, [read(s(0)), read(d(0))])], [F, set(0, 1), F], [{ reads: [s(0), s(1)] }]));
add('siblings-flat', [SIBLINGS], 'sibling $effects run in the order of their creation, on mount and when a later flush re-runs some of them, whatever the order of the writes', effects([0, 0, 0], [user(0, [read(s(0))]), user(0, [read(s(1))]), user(0, [read(s(2))]), user(0, [read(s(0)), read(s(2))])], [F, set(2, 1), set(1, 1), set(0, 1), F, set(2, 2), set(1, 2), F]));
add('siblings-tree', [SIBLINGS, PRE_USER], '$effect.pre effects with $effect.pre and $effect children in two branches: the effects of each phase run in the depth-first order of the tree', effects([0, 0], [pre(0, []), pre(1, [read(s(0))]), user(1, [read(s(0))]), pre(0, []), pre(4, [read(s(0))]), user(4, [read(s(1))]), user(0, [read(s(0))]), pre(0, [read(s(1))])], [F, set(1, 1), set(0, 1), F]));
add('pre-before-user', [PRE_USER], '$effect.pre effects after $effects in the tree run before them in every round', effects([0], [user(0, [read(s(0))]), pre(0, [read(s(0))]), user(0, [read(s(0))]), pre(0, [read(s(0))])], [F, set(0, 1), F, set(0, 2), F]));
add('pre-nested', [IMMEDIATE, PRE_USER], 'a $effect.pre nested in an $effect, both depending on the changed source: the existing one runs in the first phase, then the $effect destroys it and creates a new one, which runs at once', effects([0], [user(0, [read(s(0))], [read(s(0))]), pre(1, [read(s(0))], [read(s(0))]), pre(1, [], []), user(0, [read(s(0))])], [F, set(0, 1), F, set(0, 2), F]));

/** A random tree: every effect reads a source; user effects may write later sources; the writes make
 *  no cycle, so every program settles. */
function tree(/** @type {number} */ seed) {
	const rand = rng(seed);
	const pick = (/** @type {number} */ k) => Math.floor(rand() * k);
	const ns = 4;
	/** @type {any[]} */
	const eff = [];
	const n = 4 + pick(4);
	const build = (/** @type {number} */ parent, /** @type {number} */ depth) => {
		const kids = 1 + pick(3);
		for (let c = 0; c < kids && eff.length < n; c++) {
			const kind = pick(2) === 0 ? 'user' : 'pre';
			const src = pick(ns);
			/** @type {any[]} */
			const body = [read(s(src))];
			// a write goes to a source with a greater number than those read, of a value read
			if (kind === 'user' && src < ns - 1 && pick(2) === 0) body.push(write(src + 1 + pick(ns - 1 - src), v(0)));
			else if (pick(3) === 0) body.push(read(s(pick(ns))));
			eff.push({ parent, kind, body, ...(pick(2) === 0 ? { td: [read(s(pick(ns)))] } : {}) });
			if (depth < 2 && pick(2) === 0) build(eff.length, depth + 1);
		}
	};
	while (eff.length < n) build(0, 0);
	const ops = [F];
	for (let k = 0; k < 3; k++) {
		for (let i = 0; i < 1 + pick(2); i++) ops.push(set(pick(ns), 1 + pick(5)));
		ops.push(F);
	}
	return effects([0, 0, 0, 0], eff, [...ops, { destroy: 0 }]);
}
for (let k = 0; k < 12; k++) add(`tree-${String(k).padStart(2, '0')}`, [ROUNDS, OBSERVED, SIBLINGS, PRE_USER, VALUES], 'a random tree of $effect and $effect.pre effects, some of which write sources: runs, teardown calls and the values read by both', tree(100 + k));

/** A random tree in which user effects write any source, up to a bound, so that they invalidate
 *  themselves, each other and the `$effect.pre` effects, over several rounds. */
function mesh(/** @type {number} */ seed) {
	const rand = rng(seed);
	const pick = (/** @type {number} */ k) => Math.floor(rand() * k);
	const ns = 3;
	const n = 3 + pick(3);
	/** @type {any[]} */
	const eff = [];
	for (let k = 0; k < n; k++) {
		const kind = pick(4) === 0 ? 'pre' : 'user';
		const parent = k > 0 && pick(3) === 0 ? k : 0;
		const body = [read(s(pick(ns)))];
		if (pick(3) === 0) body.push(pick(2) === 0 ? read(d(0)) : read(s(pick(ns))));
		if (kind === 'user' && pick(3) > 0) {
			// a value that only grows, so that every flush settles
			const target = pick(ns);
			// not a dependency of the effect if a `pre` effect creates it (see above)
			const reads = body.flatMap((x) => (x.read.d === 0 ? [0, 1] : [x.read.s]));
			if (parent === 0 || eff[parent - 1].kind === 'user' || !reads.includes(target)) {
				body.push(readU(s(target)), write(target, inc(body.length, 3)));
			}
		}
		eff.push({ parent, kind, body, ...(pick(3) === 0 ? { td: [read(s(pick(ns)))] } : {}) });
	}
	const ops = [F];
	for (let k = 0; k < 3; k++) {
		for (let i = 0; i < 1 + pick(2); i++) ops.push(set(pick(ns), pick(3)));
		ops.push(F);
	}
	return effects(Array(ns).fill(0), eff, ops, [{ reads: [s(0), s(1)] }]);
}
for (let k = 0; k < 12; k++) add(`mesh-${String(k).padStart(2, '0')}`, [ROUNDS, OBSERVED, SELF, SIBLINGS, VALUES], 'a random tree of effects in which $effects write any source up to a bound: runs of every round, values read and values written', mesh(500 + k));

// ---- effect.self-invalidation ------------------------------------------------------------------
add('self-until', [SELF], 'an $effect that reads and increments a source up to a bound runs until the value stops changing, on mount and after an outside write', effects([0], [user(0, [read(s(0)), write(0, inc(0, 3))], [])], [F, set(0, 1), F]));
add('self-siblings', [SELF, ROUNDS], 'an $effect that invalidates itself runs again after the other user effects of the round', effects([0], [user(0, [read(s(0)), write(0, inc(0, 2))]), user(0, [read(s(0))])], [F, set(0, 0), F]));
add('self-derived', [SELF], 'an $effect that writes a source of a derived that it read is invalidated', effects([0], [user(0, [read(d(0)), write(0, inc(0, 3))])], [F], [{ reads: [s(0)] }]));
add('rounds-collected', [ROUNDS, OBSERVED, SELF], 'a flush that a write outside starts: the later $effect observed the first write of the earlier one, so its batch has collected it again, and the next write of the earlier one runs it in the same round', effects([0, 0], [user(0, [read(s(0)), write(0, inc(0, 3))]), user(0, [read(s(0))]), user(0, [read(s(1))])], [F, set(0, 0), set(1, 1), F]));
add('self-two', [SELF], 'an $effect that writes one of the two sources that it read', effects([0, 0], [user(0, [read(s(0)), read(s(1)), write(1, v(0))])], [F, set(0, 4), F]));
add('self-equal', [SELF], 'an $effect that writes the value that the source already has is not invalidated', effects([7], [user(0, [read(s(0)), write(0, v(0))])], [F, set(0, 8), F]));
add('self-write-only', [SELF], 'an $effect that writes a source without reading it is not re-run because of its write', effects([0, 0], [user(0, [read(s(0)), write(1, inc(0))])], [F, set(0, 1), F, set(1, 9), F]));
add('self-untracked', [SELF], 'an $effect that reads the source that it increments with untrack is not re-run', effects([0, 0], [user(0, [read(s(0)), readU(s(1)), write(1, inc(1))])], [F, set(0, 1), F]));
add('self-pre-first', [SELF], 'a $effect.pre that changes a source that it read runs again before the user effects', effects([0], [pre(0, [read(s(0)), write(0, inc(0, 1))]), user(0, [read(s(0))])], [F]));
add('self-read-after', [SELF], 'an $effect that writes a source and then reads it depends on it, so a write that changes it runs the effect again, although the run read the new value; the second run changes nothing', effects([0, 0], [user(0, [read(s(0)), write(1, v(0)), read(s(1))])], [F, set(0, 1), F]));

// ---- effect.update-depth -----------------------------------------------------------------------
add('depth-self', [DEPTH], 'an $effect that increments a source that it reads never settles: the flush stops and throws', effects([0], [user(0, [read(s(0)), write(0, inc(0))])], [F]));
add('depth-pair', [DEPTH], 'two $effects that invalidate each other: the flush stops and throws', effects([0, 0], [user(0, [read(s(0)), write(1, inc(0))]), user(0, [read(s(1)), write(0, inc(0))])], [F], [], 100));
add('depth-after-write', [DEPTH], 'an $effect that settles on mount and never settles after a write', effects([0, 0], [user(0, [read(s(0)), read(s(1)), write(1, { add: [v(0), v(1)] })])], [F, set(0, 1), F], [], 100));
add('depth-below', [DEPTH, SELF], 'an $effect that settles after 900 runs does not reach the limit', effects([0], [user(0, [read(s(0)), write(0, inc(0, 900))])], [F]));

// ---- effect.teardown.values, effect.teardown.write -----------------------------------------------
add('teardown-previous', [VALUES], 'the teardown of an effect that re-runs reads the values from before the change, also of a source that the effect did not read and of a derived', effects([1, 10], [user(0, [read(s(0))], [read(s(0)), read(s(1)), read(d(0))])], [F, set(0, 2), set(1, 20), F, set(0, 3), F, { destroy: 0 }], [{ reads: [s(0), s(1)] }]));
add('teardown-two-writes', [VALUES], 'two writes of a source before the flush: the teardown reads the value before the first', effects([1], [user(0, [read(s(0))], [read(s(0))]), pre(0, [read(s(0))], [read(s(0))])], [F, set(0, 2), set(0, 3), F, set(0, 4), F]));
add('teardown-destroyed-child', [VALUES], 'the teardowns of the children of an effect that re-runs read the values from before the change', effects([1], [user(0, [read(s(0))], [read(s(0))]), pre(1, [], [read(s(0))]), user(1, [], [read(s(0))])], [F, set(0, 2), F, set(0, 3), F]));
add('teardown-unmount', [VALUES], 'the teardowns called by the destruction of the root when no write is pending read the current values', effects([1, 1], [user(0, [read(s(0))], [read(s(0)), read(s(1))]), pre(0, [], [read(s(0)), read(d(0))])], [F, set(0, 2), F, set(1, 5), F, { destroy: 0 }], [{ reads: [s(0), s(1)] }]));
add('teardown-user-write', [VALUES], 'a source written by an earlier user effect of the same round: a later teardown reads the value that it had when the user effects started', effects([0, 1], [user(0, [read(s(0)), write(1, { add: [v(0), 100] })]), user(0, [read(s(0))], [read(s(1)), read(s(0))])], [F, set(0, 1), F, set(0, 2), F]));
add('teardown-own-write', [WRITE, VALUES], 'a teardown writes a source: it then reads the written value, and so do the later teardowns and the next run', effects([0, 5], [user(0, [read(s(0)), read(s(1))], [read(s(1)), write(1, inc(0)), read(s(1))]), user(0, [read(s(0))], [read(s(1))])], [F, set(0, 1), F, set(0, 2), F]));
add('teardown-write-then-user-write', [VALUES, WRITE], 'while the user effects run, a teardown writes a source and then a user effect writes it: the write of the teardown is replaced, and a later teardown reads the value that the source had when the user effects started', effects([0, 1], [user(0, [read(s(0)), write(1, { add: [v(0), 20] })], [write(1, 10), read(s(1))]), user(0, [read(s(0))], [read(s(1)), read(s(0))])], [F, set(0, 1), F, set(0, 2), F]));
add('teardown-write-kept', [WRITE], 'a write made by a teardown is kept after the flush, and runs the effects that read the source', effects([0, 0], [user(0, [read(s(0))], [readU(s(1)), write(1, inc(0))]), user(0, [read(s(1))])], [F, set(0, 1), F, set(0, 2), F, { destroy: 0 }]));
add('teardown-write-written', [WRITE, VALUES], 'a teardown writes the source that was written before the flush: the value it wrote is kept, not the one from before the change', effects([1], [user(0, [read(s(0))], [write(0, 50), read(s(0))])], [F, set(0, 2), F]));

// ---- effect.pre.immediate, effect.root, effect.root.independent ----------------------------------
const roots = (/** @type {number[]} */ src, /** @type {any[]} */ eff, /** @type {any[]} */ ops) => ({ mode: 'roots', src, eff, ops });
const t = (/** @type {string} */ kind, /** @type {any[]} */ body, /** @type {any[]=} */ teardown) => ({ kind, body, ...(teardown ? { teardown } : {}) });
const spawn = (/** @type {number} */ k) => ({ spawn: k });
const mount = (/** @type {number} */ k) => ({ mount: k });
const R = read(s(0));

add('pre-now-in-pre', [IMMEDIATE], 'a $effect.pre in a $effect.pre in a $effect.pre: each run is inside the run of its creator', roots([0], [t('root', [spawn(1)]), t('pre', [R, spawn(2), spawn(3)]), t('pre', [spawn(3)]), t('pre', [])], [mount(0), F, set(0, 1), F]));
add('pre-now-in-user', [IMMEDIATE], 'a $effect.pre in an $effect that runs during a flush: it runs inside the run of the $effect, on the first run and on a re-run', roots([0], [t('root', [spawn(1)]), t('user', [R, spawn(2), spawn(2)], []), t('pre', [], [])], [mount(0), F, set(0, 1), F, { destroy: 0 }]));
add('pre-now-in-root', [IMMEDIATE, ER], '$effect.pre and $effect in the function of a $effect.root called from an event handler: the $effect.pre runs inside the call, the $effect at the next flush', roots([0], [t('root', [spawn(1), spawn(2), spawn(1)]), t('pre', [R]), t('user', [R])], [mount(0), F]));
add('root-user-waits', [ER], 'the function of $effect.root runs inside the call; the $effects that it creates, also through a $effect.pre, run at the next flush', roots([0], [t('root', [spawn(1), spawn(2)]), t('user', [R], []), t('pre', [spawn(1)])], [mount(0), F, { destroy: 0 }, set(0, 1), F]));
add('root-twice', [ER], 'two effect roots created by event handlers before one flush, one of them destroyed later', roots([0], [t('root', [spawn(1)]), t('user', [R], [])], [mount(0), mount(0), F, { destroy: 0 }, set(0, 1), F, { destroy: 2 }, set(0, 2), F]));
add('root-in-root', [ER, INDEPENDENT], 'an effect root created in the function of another is not destroyed with it', roots([0], [t('root', [spawn(1), spawn(2)], []), t('root', [spawn(2)], []), t('user', [R], [])], [mount(0), F, { destroy: 0 }, set(0, 1), F, { destroy: 1 }, set(0, 2), F]));
add('root-flush-inside', [ER], 'flushSync() in the function of an effect root: it is the next flush for the $effect created before it', roots([0], [t('root', [spawn(1), { flush: true }, spawn(1)]), t('user', [R])], [mount(0), F]));
add('root-in-user-rerun', [INDEPENDENT], 'an $effect that creates an effect root re-runs: the first root is kept and a second one is created; the effects of both run after a later change', roots([0, 0], [t('root', [spawn(1)]), t('user', [R, spawn(2)], []), t('root', [spawn(3)], []), t('user', [read(s(1))], [])], [mount(0), F, set(0, 1), F, set(1, 1), F]));
add('root-in-pre-rerun', [INDEPENDENT], 'the same with a $effect.pre that creates the effect root', roots([0, 0], [t('root', [spawn(1)]), t('pre', [R, spawn(2)], []), t('root', [spawn(3)], []), t('user', [read(s(1))], [])], [mount(0), F, set(0, 1), F, set(1, 1), F]));
add('root-in-user-destroyed', [INDEPENDENT], 'the effect that created an effect root is destroyed: the effects of the root still run, until the function returned by $effect.root is called', roots([0, 0], [t('root', [spawn(1)]), t('user', [spawn(2)], []), t('root', [spawn(3)], []), t('user', [read(s(1))], [])], [mount(0), F, { destroy: 0 }, set(1, 1), F, { destroy: 2 }, set(1, 2), F]));
add('root-in-nested-destroyed', [INDEPENDENT], 'an effect root below two levels of effects that a re-run of the outermost destroys', roots([0, 0], [t('root', [spawn(1)]), t('user', [R, spawn(2)], []), t('pre', [spawn(3)], []), t('root', [spawn(4)], []), t('pre', [read(s(1))], [])], [mount(0), F, set(0, 1), F, { destroy: 0 }, set(1, 1), F]));

// ---- effect.deps.granularity --------------------------------------------------------------------
const proxy = (/** @type {any} */ init, /** @type {any[]} */ eff, /** @type {any[]} */ ops) => ({ mode: 'proxy', init, eff, ops });
const key = (/** @type {any} */ k) => ({ key: k });
const V = { var: true };
const put = (/** @type {any} */ k, /** @type {any} */ x) => ({ set: [k, x] });

add('granularity-variable', [GRANULARITY], 'an $effect that reads only the variable that holds a state proxy does not run when a property changes or is added, and runs when the variable changes', proxy({ a: 1, b: 2 }, [V], [F, put('a', 5), F, put('c', 3), F, { assign: { a: 5 } }, F]));
add('granularity-properties', [GRANULARITY], '$effects that read different properties: a write runs only the readers of the property', proxy({ a: 1, b: 2 }, [key('a'), key('b'), V, key('a')], [F, put('a', 5), F, put('b', 6), F, put('a', 5), F, put('a', 7), put('b', 7), F]));
add('granularity-missing', [GRANULARITY], 'an $effect that reads a property that does not exist runs when it is added, and not when another one is', proxy({ a: 1 }, [key('z'), key('a')], [F, put('y', 1), F, put('z', 1), F, put('a', 2), F]));
add('granularity-array', [GRANULARITY], 'the same for the elements of an array', proxy([1, 2, 3], [key(0), key(2), V], [F, put(0, 9), F, put(1, 9), F, put(2, 9), F]));
add('granularity-array-length', [GRANULARITY], '$effects that read the length, an element and the variable of an array: a new index changes the length, a shorter length removes elements, and neither runs the reader of the variable', proxy([1, 2, 3], [key('length'), key(2), key(0), key(3), V], [F, put(3, 4), F, put(1, 9), F, put('length', 2), F, put('length', 2), F, put(5, 1), F]));
add('granularity-object-value', [GRANULARITY], 'objects assigned to properties: the readers of the property run, also when the new object has the same content, and not the readers of another property or of the variable', proxy({ a: { b: 1 }, c: [1] }, [key('a'), key('c'), V, key('z')], [F, put('a', { b: 1 }), F, put('c', [2, 3]), F, put('z', { b: 2 }), F, put('a', 5), F]));
add('granularity-delete', [GRANULARITY], 'deleting a property runs its readers only, also when it is added again, and deleting one that does not exist runs none', proxy({ a: 1, b: 2 }, [key('a'), key('b'), V], [F, { delete: 'a' }, F, { delete: 'z' }, F, put('a', 1), F, { delete: 'b' }, put('b', 2), F]));
add('granularity-new-object', [GRANULARITY], 'a derived that evaluates to a new object is a change for its reader; one that evaluates to the same number is not', proxy({}, [{ der: 0 }, { der: 1 }], [F, { n: 1 }, F, { n: 2 }, F, { n: 3 }, F]));
{
	const rand = rng(7);
	const pick = (/** @type {number} */ k) => Math.floor(rand() * k);
	const keys = ['a', 'b', 'c', 'd'];
	for (let k = 0; k < 6; k++) {
		const eff = Array.from({ length: 5 }, () => (pick(4) === 0 ? V : pick(5) === 0 ? { der: pick(2) } : key(keys[pick(4)])));
		/** @type {any[]} */
		const ops = [F];
		for (let i = 0; i < 6; i++) {
			ops.push(pick(6) === 0 ? { assign: { a: pick(3), d: pick(3) } } : pick(5) === 0 ? { n: i + 1 } : put(keys[pick(4)], pick(4)), F);
		}
		add(`granularity-random-${k}`, [GRANULARITY], 'random reads of a variable, of properties of its state proxy and of deriveds, and random writes', proxy({ a: 1, b: 2 }, eff, ops));
	}
}

// ---- output -------------------------------------------------------------------------------------
const MARK = 'Generated by tools/lean-packages/05-derived-effects-06.js';

const MAIN = `// ${MARK}
import { flushSync, untrack } from 'svelte';
/** A source with an initial value. @param {number} init */
export function source(init) {
	let x = $state(init);
	return {
		get v() {
			return x;
		},
		set v(n) {
			x = n;
		}
	};
}
/** A derived. @param {() => any} fn */
export function derived(fn) {
	const d = $derived.by(fn);
	return {
		get v() {
			return d;
		}
	};
}
/** @param {() => any} fn */
export function root(fn) {
	return $effect.root(fn);
}
/** @param {() => any} fn */
export function user(fn) {
	$effect(fn);
}
/** @param {() => any} fn */
export function pre(fn) {
	$effect.pre(fn);
}
/** A variable that holds a state proxy, a raw variable, a derived that evaluates to a new object
 *  and one that evaluates to a number. @param {any} init */
export function variables(init) {
	let x = $state(init);
	let n = $state.raw(0);
	const d0 = $derived.by(() => (n, {}));
	const d1 = $derived(n > 0 ? 1 : 0);
	return {
		get x() {
			return x;
		},
		set x(y) {
			x = y;
		},
		set n(y) {
			n = y;
		},
		der: [() => d0, () => d1]
	};
}
export { flushSync, untrack };
`;

const EVAL = `		const ev = (x, env) => (typeof x === 'number' ? x : 'v' in x ? (env[x.v] ?? 0) : 'add' in x ? ev(x.add[0], env) + ev(x.add[1], env) : Math.min(ev(x.min[0], env), ev(x.min[1], env)));
`;

/** @type {Record<string, string>} */
const TESTS = {
	effects: `	test({ module: m, assert }) {
		const S = program.src.map((x) => m.source(x));
		const D = [];
		const val = (sig) => ('d' in sig ? D[sig.d].v : S[sig.s].v);
		for (const dd of program.der) D.push(m.derived(() => dd.reads.reduce((a, sig) => a + val(sig), 0)));
${EVAL}		// the children of each effect, in tree order (effect 0 is the root)
		const children = [[], ...program.eff.map(() => [])];
		program.eff.forEach((e, k) => children[e.parent].push(k + 1));
		const created = children.map(() => 0);
		let events = [];
		let tdr = [];
		let uw = [];
		let deps = {};
		/** Performs the statements of a function; \`seen\` receives the values of the tracked reads. */
		const perform = (body, seen, td) => {
			const env = [];
			for (const x of body) {
				if (x.read) {
					env.push(val(x.read));
					const name = 'd' in x.read ? 'd' + x.read.d : 's' + x.read.s;
					if (seen && !seen.some((y) => y[0] === name)) seen.push([name, env.at(-1)]);
					if (td) tdr.push(env.at(-1));
				} else if (x.readU) {
					env.push(m.untrack(() => val(x.readU)));
					if (td) tdr.push(env.at(-1));
				} else {
					const y = ev(x.write[1], env);
					if (!td && m.untrack(() => S[x.write[0]].v) !== y) uw.push([x.write[0], y]);
					S[x.write[0]].v = y;
				}
			}
		};
		const make = (e) => {
			const inst = created[e]++;
			const eff = program.eff[e - 1];
			m[eff.kind](() => {
				events.push(['run', e, inst]);
				deps[e] = [];
				perform(eff.body, deps[e], false);
				for (const c of children[e]) make(c);
				if (eff.td)
					return () => {
						events.push(['td', e, inst]);
						perform(eff.td, null, true);
					};
			});
		};
		created[0]++;
		const cleanup = m.root(() => {
			events.push(['run', 0, 0]);
			for (const c of children[0]) make(c);
		});
		const observed = [];
		program.ops.forEach((o, op) => {
			if (o.set) {
				S[o.set[0]].v = o.set[1];
				return;
			}
			let result = 'ok';
			try {
				if ('destroy' in o) {
					cleanup();
					deps = {};
				} else m.flushSync();
			} catch (e) {
				if (!String(e.message).includes('effect_update_depth_exceeded')) throw e;
				result = 'depth';
			}
			const src = S.map((x) => x.v);
			if (result === 'depth') {
				// the limit is at least 1000 rounds (batch.depth-limit): the model takes 1000 or less, and an
				// implementation with a higher limit runs each effect at least as often
				const runs = expected[observed.length]?.atLeast ?? {};
				for (const e in runs) assert.ok(events.filter((x) => x[0] === 'run' && x[1] === Number(e)).length >= runs[e], "the runs of effect " + e);
				observed.push({ op, result, atLeast: runs });
			} else observed.push({ op, result, events, tdr, uw, src, deps: Object.entries(deps).map(([e, l]) => [Number(e), l]) });
			events = [];
			tdr = [];
			uw = [];
		});
		assert.deepEqual(observed, expected);
	}
`,
	roots: `	test({ module: m, assert }) {
		const S = program.src.map((x) => m.source(x));
${EVAL}		let events = [];
		// effects are numbered in the order of their creation
		let next = 0;
		const cleanups = [];
		const make = (t) => {
			const e = next++;
			const eff = program.eff[t];
			events.push(['create', e, t]);
			const res = m[eff.kind](() => {
				events.push(['start', e]);
				const env = [];
				for (const x of eff.body) {
					if (x.read) env.push(S[x.read.s].v);
					else if (x.write) S[x.write[0]].v = ev(x.write[1], env);
					else if ('spawn' in x) make(x.spawn);
					else m.flushSync();
				}
				events.push(['end', e]);
				if (eff.teardown) return () => events.push(['td', e]);
			});
			if (eff.kind === 'root') cleanups[e] = res;
		};
		const observed = [];
		program.ops.forEach((o, op) => {
			if (o.set) S[o.set[0]].v = o.set[1];
			else if ('mount' in o) make(o.mount);
			else if ('destroy' in o) cleanups[o.destroy]();
			else m.flushSync();
			observed.push({ op, events });
			events = [];
		});
		assert.deepEqual(observed, expected);
	}
`,
	proxy: `	test({ module: m, assert }) {
		const vars = m.variables(program.init);
		let runs = [];
		const cleanup = m.root(() => {
			program.eff.forEach((r, e) =>
				m.user(() => {
					runs.push(e);
					if (r.var) vars.x;
					else if ('key' in r) vars.x[r.key];
					else vars.der[r.der]();
				})
			);
		});
		const observed = [];
		program.ops.forEach((o, op) => {
			if (o.set) vars.x[o.set[0]] = o.set[1];
			else if ('delete' in o) delete vars.x[o.delete];
			else if (o.assign) vars.x = o.assign;
			else if ('n' in o) vars.n = o.n;
			else {
				m.flushSync();
				observed.push({ op, runs });
				runs = [];
			}
		});
		cleanup();
		assert.deepEqual(observed, expected);
	}
`
};

/** What the test compares, from the output of the model. @param {any} program */
function expected(program) {
	const { steps } = model(program);
	return steps.map((/** @type {any} */ x) => {
		if (program.mode === 'effects') {
			if (x.result === 'depth') {
				/** @type {Record<string, number>} */
				const runs = {};
				for (const y of x.events) runs[y[1]] = (runs[y[1]] ?? 0) + 1;
				return { op: x.op, result: x.result, atLeast: runs };
			}
			if (x.result !== 'ok') throw new Error(`the flush of a program ended with ${x.result}`);
			return { op: x.op, result: x.result, events: x.events, tdr: x.tdr, uw: x.uw, src: x.src, deps: x.deps };
		}
		if (program.mode === 'roots') {
			if (x.error || x.active) throw new Error('an operation ended with an exception or an active effect');
			return { op: x.op, events: x.events };
		}
		if (x.result !== 'ok') throw new Error(`the flush of a program ended with ${x.result}`);
		return { op: x.op, runs: x.runs };
	});
}

/** @type {Record<string, string>} */
const WHAT = {
	effects: `/** The program: sources, deriveds (sums of their reads), effects below an \`$effect.root\` in tree order
 *  (parent, kind, statements of the function and of its teardown) and operations. */`,
	roots: `/** The program: sources, the functions of effects (kind, statements), and operations; \`spawn\` and
 *  \`mount\` create an effect, \`destroy\` calls the function that \`$effect.root\` returned. */`,
	proxy: `/** The program: the initial value of the variable, one read per effect, and operations. */`
};

const lines = (/** @type {any[]} */ l) => (l.length === 0 ? '[]' : `[\n${l.map((x) => '\t' + JSON.stringify(x)).join(',\n')}\n]`);

/** @type {Map<string, string>} */
const files = new Map();
for (const c of cases) {
	const { mode, limit, ...program } = c.program;
	files.set(`${c.name}/main.svelte.js`, MAIN);
	files.set(
		`${c.name}/test.js`,
		`// ${MARK} from the Lean model
// (formal/lean/SvelteReactivity/Pkg05DerivedEffects06*.lean, Annex D.1). Do not edit: regenerate.
import { defineTest } from '#harness';
${WHAT[mode]}
const program = ${JSON.stringify(program)};
/** What \`svelte-model pkg-05-derived-effects-06\` computes for each operation. */
const expected = ${lines(expected(c.program))};
export default defineTest({
	spec: ${JSON.stringify(c.spec)},
	description: ${JSON.stringify(`${c.description} (generated from the Lean model; client only, since effects do not run on the server)`)},
	kind: 'runtime',
	modes: ['client'],
	// a worker of its own: a legacy component loaded before in the same process changes the mode of
	// module code without a component context (sec-annex-f-unsafe-mutation)
	isolate: true,
${TESTS[mode]}});
`
	);
}

/** The files under a directory, relative to it. @param {string} dir @returns {string[]} */
const list = (dir) => (fs.existsSync(dir) ? fs.readdirSync(dir, { recursive: true, withFileTypes: true }).filter((x) => x.isFile()).map((x) => path.relative(dir, path.join(x.parentPath, x.name))) : []);

if (check) {
	const problems = [];
	const present = new Set(list(OUT));
	for (const [f, text] of files) {
		if (!present.delete(f)) problems.push(`missing: ${f}`);
		else if (fs.readFileSync(path.join(OUT, f), 'utf8') !== text) problems.push(`different: ${f}`);
	}
	for (const f of present) problems.push(`extra: ${f}`);
	if (problems.length > 0) {
		console.error(problems.join('\n'));
		process.exit(1);
	}
	console.log(`${cases.length} tests up to date`);
} else {
	fs.rmSync(OUT, { recursive: true, force: true });
	for (const [f, text] of files) {
		fs.mkdirSync(path.dirname(path.join(OUT, f)), { recursive: true });
		fs.writeFileSync(path.join(OUT, f), text);
	}
	console.log(`wrote ${cases.length} tests to ${path.relative(ROOT, OUT)}`);
}
