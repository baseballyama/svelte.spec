/**
 * The programs of tools/lean-packages/08-async-07.js: templates with blocks that create and destroy async
 * content, and their inputs. An input is `{update: [source, value][]}` or `{settle: [id, req, nth, value]}`:
 * the promise of the `nth` evaluation of expression `id` with the request `req` settles; a negative value
 * rejects.
 * The collection of `each` is the list of the digits of a number.
 */

/** @param {number} n */
const src = (n) => ({ src: n });
/** The item of the innermost `{#each}`. */
const item = { loc: 0 };
/** @param {any} a @param {any} b */
const add = (a, b) => ({ add: [a, b] });
/** @param {any} e */
const tag = (e) => ({ tag: e });
/** `{await q(id, req)}` @param {number} id @param {any} req */
const aexp = (id, req) => ({ aexp: { id, req } });
/** `{await q(id, req)}` where `q` calls `getAbortSignal()` @param {number} id @param {any} req */
const sexp = (id, req) => ({ aexp: { id, req, sig: true } });
/** `{@const d = own(req)}{await q(id, d)}` where the derived `d` calls `getAbortSignal()` @param {number} id @param {any} req */
const dexp = (id, req) => ({ aexp: { id, req, sig: true, derived: true } });
/** @param {number} id @param {any} req @param {boolean} [sig] */
const awb = (id, req, sig = false) => ({ awb: { id, req, sig } });
/** @param {any} c @param {any[]} t @param {any[]} [e] */
const iff = (c, t, e = []) => ({ if: c, then: t, else: e });
/** @param {any} c @param {any[]} body @param {any[]} [e] */
const each = (c, body, e = []) => ({ each: c, keyed: true, body, else: e });
/** @param {any} c @param {any[]} body @param {any[]} [e] */
const eachIndex = (c, body, e = []) => ({ each: c, keyed: false, body, else: e });
/** @param {any[]} children */
const pend = (...children) => ({ boundary: true, pending: true, children });
/** @param {any[]} children */
const bound = (...children) => ({ boundary: true, pending: false, children });
/** @param {number} id @param {any} value */
const eff = (id, value) => ({ effect: id, value });
const count = { count: true };
/** @param {[number, number][]} ws */
const up = (...ws) => ({ update: ws });
/** The promise of `q(id, req)` fulfills (of the call `nth` with these arguments). @param {number} id @param {number} req @param {number} value */
const ok = (id, req, value, nth = 0) => ({ settle: [id, req, nth, value] });
/** The promise rejects. @param {number} id @param {number} req @param {number} value */
const no = (id, req, value, nth = 0) => ({ settle: [id, req, nth, -value] });

/** @type {{ name: string, spec: string[], programs: any[] }[]} */
export const FAMILIES = [
	{
		name: 'untaken',
		spec: ['async.expr.untaken-branch', 'async.batch.new-content'],
		programs: [
			{
				description: 'only the async expressions of the selected branches of nested if blocks are evaluated',
				sources: [0, 0, 5],
				template: [tag(src(2)), iff(src(0), [aexp(0, src(2)), iff(src(1), [aexp(1, src(2))], [aexp(2, src(2))])], [aexp(3, src(2))])],
				inputs: [ok(3, 5, 100), up([1, 1]), up([0, 1]), ok(1, 5, 101), ok(0, 5, 102), up([2, 6]), ok(1, 6, 103), ok(0, 6, 104), up([1, 0]), ok(2, 6, 105), up([0, 0], [2, 7]), ok(3, 7, 106)]
			},
			{
				description: 'the body of an each block is evaluated once for each item, and the else branch only when there is no item',
				sources: [0, 1],
				template: [each(src(0), [tag(item), aexp(0, add(item, src(1)))], [aexp(1, src(1))])],
				inputs: [ok(1, 1, 100), up([0, 23]), ok(0, 3, 101), ok(0, 4, 102), up([0, 324]), ok(0, 5, 103), up([0, 0]), ok(1, 1, 104, 1), up([1, 2]), ok(1, 2, 105)]
			},
			{
				description: 'an index each block evaluates again the expressions of the items whose value changes, and those that read no item only for a new index',
				sources: [12],
				template: [eachIndex(src(0), [aexp(0, item), aexp(1, { lit: 7 })])],
				inputs: [ok(0, 1, 100), ok(1, 7, 101), ok(0, 2, 102), ok(1, 7, 103, 1), up([0, 13]), ok(0, 3, 104), up([0, 135]), ok(1, 7, 106, 2), ok(0, 5, 105), up([0, 1])]
			}
		]
	},
	{
		name: 'destroyed',
		spec: ['async.expr.destroyed', 'async.pending.destroyed-work'],
		programs: [
			{
				description: 'the outcomes of runs of a branch that was removed while they were pending change nothing',
				sources: [1, 0],
				template: [tag(src(1)), iff(src(0), [aexp(0, src(1)), aexp(1, src(1))], [tag({ lit: 9 })])],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), up([1, 1]), up([0, 0]), no(0, 1, 102), ok(1, 1, 103), up([1, 2]), up([0, 1]), ok(0, 2, 104), ok(1, 2, 105)]
			},
			{
				description: 'a branch that is created and removed again before its runs settle is never shown, and its runs are ignored',
				sources: [0, 3],
				template: [iff(src(0), [aexp(0, src(1))], [tag(src(1))])],
				inputs: [up([0, 1]), up([0, 0]), no(0, 3, 100), up([0, 1]), up([1, 4]), no(0, 3, 101, 1), ok(0, 4, 102)]
			},
			{
				description: 'the runs of the items that an update removes are ignored, those of the other items are not',
				sources: [12, 0],
				template: [tag(src(0)), each(src(0), [aexp(0, add(item, src(1)))])],
				inputs: [ok(0, 1, 100), ok(0, 2, 101), up([1, 10]), up([0, 2]), no(0, 11, 102), ok(0, 12, 103)]
			},
			{
				description: 'an update that removes a branch while an earlier update waits for its runs lets the earlier update commit',
				sources: [1, 0, 0],
				template: [tag(src(1)), tag(src(2)), iff(src(0), [aexp(0, src(1))]), aexp(1, src(2))],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), up([1, 5]), up([0, 0], [2, 1]), ok(1, 1, 103), no(0, 5, 102)]
			}
		]
	},
	{
		name: 'await',
		spec: ['async.expr.await-block', 'async.expr.untaken-branch'],
		programs: [
			{
				description: 'the operand of an await block with a suspending await holds up neither the mount nor an update; the block shows its branch for the run',
				sources: [1, 0],
				template: [tag(src(0)), awb(0, src(0)), count],
				inputs: [ok(0, 1, 100), up([0, 2]), no(0, 2, 101), up([0, 3]), up([0, 4]), ok(0, 3, 102), ok(0, 4, 103), up([1, 1])]
			},
			{
				description: 'a boundary and an update wait for the async expressions of the content and not for the operand of an await block in it',
				sources: [1, 1],
				template: [tag(src(0)), pend(awb(0, src(0)), aexp(1, src(1)), count)],
				inputs: [ok(1, 1, 101), ok(0, 1, 100), up([0, 2], [1, 2]), ok(1, 2, 103), ok(0, 2, 102)]
			},
			{
				description: 'an await block in a branch is evaluated only while the branch is selected, and a branch with nothing else pending appears at once',
				sources: [0, 1],
				template: [iff(src(0), [tag(src(1)), awb(0, src(1))], [tag({ lit: 9 })])],
				inputs: [up([1, 2]), up([0, 1]), up([0, 0]), no(0, 2, 100), up([0, 1]), no(0, 2, 101, 1)]
			},
			{
				description: 'while a pending update is going to remove an await block, the block still shows the branch for its latest run, whose signal is aborted only when the block is removed',
				sources: [1, 0, 0, 0],
				template: [iff(src(0), [awb(0, src(1), true)]), aexp(1, src(2)), aexp(2, src(3))],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), ok(2, 0, 102), up([1, 1], [2, 1], [3, 1]), up([0, 0], [2, 2]), ok(1, 2, 103), ok(0, 1, 104), ok(2, 1, 105)]
			},
			{
				description: 'when a branch that a pending update removes is selected again by another pending update, its await block evaluates the operand again and ignores the superseded run',
				sources: [1, 0, 0, 0],
				template: [iff(src(0), [awb(0, src(1))]), aexp(1, src(2)), aexp(2, src(3))],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), ok(2, 0, 102), up([1, 1], [2, 1], [3, 1]), up([0, 0], [2, 2]), ok(1, 2, 103), up([0, 1], [1, 0], [2, 3]), ok(0, 1, 104), ok(0, 0, 107, 1)]
			},
			{
				description: 'an await block without a pending branch shows nothing while the run is pending, also after an update',
				sources: [1, 5],
				template: [tag(src(1)), { awb: { id: 0, req: src(0), sig: false, bare: true } }],
				inputs: [ok(0, 1, 100), up([0, 2], [1, 6]), ok(0, 2, 101), up([0, 3]), no(0, 3, 102)]
			}
		]
	},
	{
		name: 'content',
		spec: ['async.batch.new-content', 'async.pending.not-for-updates'],
		programs: [
			{
				description: 'the content that a branch replaces stays, without a pending snippet, until all the runs of the new branch have settled',
				sources: [0, 0],
				template: [pend(tag(src(1)), iff(src(0), [aexp(0, src(1)), tag(src(1)), aexp(1, src(0))], [tag({ lit: 9 })]), tag(src(0)))],
				inputs: [up([0, 1], [1, 5]), ok(1, 1, 101), ok(0, 5, 100), up([0, 2]), ok(1, 2, 102), up([0, 0])]
			},
			{
				description: 'new items appear together with the other changes of their update, once their runs have settled',
				sources: [1, 0],
				template: [tag(src(1)), each(src(0), [tag(item), aexp(0, item)]), tag(src(0))],
				inputs: [ok(0, 1, 100), up([0, 312], [1, 4]), ok(0, 2, 102), ok(0, 3, 101), up([0, 2]), up([0, 23]), ok(0, 3, 103, 1)]
			},
			{
				description: 'the effects of new content run when it appears, and an update that writes other state does not wait for it',
				sources: [0, 0],
				template: [tag(src(1)), eff(1, src(1)), iff(src(0), [eff(2, src(0)), aexp(0, src(0))], [eff(3, src(0))])],
				inputs: [up([0, 1]), up([1, 7]), ok(0, 1, 100), up([0, 2]), ok(0, 2, 101), up([0, 0])]
			},
			{
				description: 'a boundary with a pending snippet in new content does not hold up the update: the new content shows with the snippet',
				sources: [0, 1],
				template: [tag(src(0)), iff(src(0), [aexp(0, src(1)), pend(aexp(1, src(1)), eff(1, src(1)))], [tag({ lit: 9 })])],
				inputs: [up([0, 1]), ok(0, 1, 101), ok(1, 1, 100), up([1, 2]), ok(1, 2, 102), ok(0, 2, 103)]
			},
			{
				description: 'the run of a later update that writes the same state replaces the run of the new content, and both updates appear together',
				sources: [0, 1],
				template: [tag(src(1)), iff(src(0), [aexp(0, src(1))], [tag({ lit: 9 })])],
				inputs: [up([0, 1], [1, 2]), up([1, 3]), ok(0, 3, 101), ok(0, 2, 100)]
			}
		]
	},
	{
		name: 'withdraw',
		spec: ['async.pending.destroyed-work', 'async.expr.destroyed'],
		programs: [
			{
				description: 'a boundary that waits only for a run whose branch is removed shows its content and runs its effects',
				sources: [1, 0],
				template: [count, pend(tag(src(1)), eff(1, src(1)), iff(src(0), [aexp(0, src(1)), eff(2, src(1))], [eff(3, src(1))]))],
				inputs: [up([1, 4]), up([0, 0]), ok(0, 0, 100)]
			},
			{
				description: 'a boundary still waits for its other runs when some of them are destroyed',
				sources: [123, 0],
				template: [pend(count, each(src(0), [aexp(0, item)]), eff(1, src(0)), aexp(1, src(1)))],
				inputs: [up([0, 3]), no(0, 1, 100), ok(1, 0, 103), ok(0, 2, 101), ok(0, 3, 102)]
			},
			{
				description: 'the mount waits no longer for a branch that is removed before it is inserted',
				sources: [1, 0],
				template: [tag(src(1)), eff(1, src(0)), iff(src(0), [aexp(0, src(1))], [tag({ lit: 9 })])],
				inputs: [up([0, 0]), no(0, 0, 100)]
			},
			{
				description: '$effect.pending() no longer counts the runs of a removed branch, in the nearest boundary',
				sources: [1, 0],
				template: [count, iff(src(0), [aexp(0, src(1))]), bound(count, iff(src(0), [aexp(1, src(1)), aexp(2, src(1))]))],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), ok(2, 0, 102), up([1, 1]), ok(1, 1, 104), up([0, 0]), no(0, 1, 103)]
			},
			{
				description: 'a boundary created by an update waits for its own runs and is removed with them',
				sources: [0, 0],
				template: [count, iff(src(0), [pend(aexp(0, src(1)), eff(1, src(1)))], [tag({ lit: 9 })])],
				inputs: [up([0, 1]), up([0, 0]), no(0, 0, 100), up([0, 1]), ok(0, 0, 101, 1)]
			},
			{
				description: 'the inner boundary of a removed branch no longer counts, and the outer one shows its content when its own work is done',
				sources: [1, 0],
				template: [pend(iff(src(0), [pend(aexp(0, src(1)))], []), aexp(1, src(1)), eff(1, src(0)))],
				inputs: [ok(1, 0, 101), up([0, 0]), no(0, 0, 100)]
			}
		]
	},
	{
		name: 'abort',
		spec: ['async.abort.destroy', 'async.abort.rerun'],
		programs: [
			{
				description: 'the signals of a removed branch are aborted, whether their runs have settled or not',
				sources: [1, 0, 0],
				template: [iff(src(0), [sexp(0, src(1)), sexp(1, src(2))]), sexp(2, src(1))],
				inputs: [ok(0, 0, 100), ok(1, 0, 101), ok(2, 0, 102), up([2, 1]), up([0, 0]), no(1, 1, 103), up([1, 1]), ok(2, 1, 104)]
			},
			{
				description: 'the signals of the removed items are aborted, those of the kept items are not',
				sources: [123],
				template: [each(src(0), [sexp(0, item)])],
				inputs: [ok(0, 1, 100), up([0, 31]), ok(0, 2, 101), ok(0, 3, 102), up([0, 3]), up([0, 0])]
			},
			{
				description: 'the signals of a branch that is removed before it was shown are aborted',
				sources: [0, 0],
				template: [iff(src(0), [sexp(0, src(1)), pend(sexp(1, src(1)))])],
				inputs: [up([0, 1]), up([0, 0]), no(1, 0, 100), up([0, 1]), ok(1, 0, 102, 1), up([0, 0])]
			},
			{
				description: 'the signal of the operand of an await block is aborted when the operand is evaluated again and when the block is removed',
				sources: [1, 0],
				template: [iff(src(0), [awb(0, src(1), true)])],
				inputs: [up([1, 1]), no(0, 0, 100), ok(0, 1, 101), up([0, 0])]
			},
			{
				description: 'the signals of the deriveds of a removed branch, which only its async expressions read, are aborted',
				sources: [1, 0],
				template: [iff(src(0), [dexp(0, src(1)), dexp(1, { lit: 7 })])],
				inputs: [ok(0, 0, 100), ok(1, 7, 101), up([0, 0]), up([0, 1]), ok(0, 0, 102, 1), up([0, 0])]
			}
		]
	},
	{
		name: 'unmount',
		spec: ['async.abort.destroy', 'async.expr.destroyed'],
		programs: [
			{
				description: 'unmounting the component aborts the signals of all its evaluations, and later outcomes are ignored',
				unmount: true,
				sources: [1, 0, 0],
				template: [tag(src(1)), eff(1, src(1)), sexp(0, src(1)), awb(1, src(1), true), iff(src(0), [sexp(2, src(2))])],
				inputs: [ok(0, 0, 100), ok(2, 0, 102), up([1, 1]), ok(1, 1, 101)]
			},
			{
				description: 'unmounting the component while it waits for its first content aborts the signals of the pending runs',
				unmount: true,
				sources: [1, 0],
				template: [pend(eff(1, src(1)), sexp(0, src(1))), sexp(1, src(0)), sexp(2, src(0))],
				inputs: [ok(1, 1, 101)]
			}
		]
	}
];

/** Server renders; the promises of the expressions of `stuck` never settle. @type {any[]} */
export const SERVER = [
	{
		description: 'the server evaluates only the async expressions of the selected branches and of the items',
		spec: ['async.expr.untaken-branch'],
		sources: [0, 1, 23],
		stuck: [],
		template: [iff(src(0), [aexp(0, src(1))], [aexp(1, src(1))]), iff(src(1), [aexp(2, src(1)), iff(src(0), [aexp(3, src(0))])], [aexp(4, src(1))]), each(src(2), [aexp(5, item)], [aexp(6, src(0))]), each(src(0), [aexp(7, item)], [aexp(8, src(2))])]
	},
	{
		description: 'the server renders the pending branch of an await block without waiting for its operand',
		spec: ['async.expr.await-block', 'async.expr.untaken-branch'],
		sources: [1, 0],
		stuck: [0, 3],
		template: [awb(0, src(0)), aexp(1, src(0)), iff(src(1), [awb(2, src(0))], [awb(3, src(1))])]
	},
	{
		description: 'the server renders nothing for an await block without a pending branch, and does not wait for its operand',
		spec: ['async.expr.await-block'],
		sources: [1, 0],
		stuck: [0],
		template: [tag(src(1)), { awb: { id: 0, req: src(0), sig: false, bare: true } }, aexp(1, src(0)), { awb: { id: 2, req: src(0), sig: false, bare: true } }]
	}
];
