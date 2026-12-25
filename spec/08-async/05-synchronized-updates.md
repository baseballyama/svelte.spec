---
id: sec-async-batches
title: Synchronized updates
---

In async mode, the DOM never shows a state in which some content reflects a change while other content that depends on the same change is still waiting for asynchronous work. This clause refines the batches and flushing of [[ref:sec-reactivity]] to achieve this.

## Runtime semantics: committing batches {#sec-async-commit}

Every change to state belongs to a batch (`CurrentBatch()`). Batches are ordered by the time they were created: a batch is *earlier* than the batches created after it. A batch *writes* a source when one of its changes sets the source. A batch is *open* from its creation until it is committed, discarded or merged into another batch (MergeBatch below). Two batches *overlap* when they write a common source. Whether a batch also writes the signal of an async expression when it records the outcome of one of its runs ([[ref:sec-settlerun]], step 4) is implementation-defined ([[ref:sec-annex-e-async]]).

### The view of a batch {#sec-async-batch-view}

When a batch is flushed, deriveds and effects that depend on its changes are evaluated *in the view of the batch*. The earlier batches that are open, are not forks, and overlap a batch B are *included* in the view of B. In the view of B, a source has the value of the latest of the writes to it by B and by the batches included in the view of B, if any; otherwise its committed value. Writes are ordered by the creation of the batch that made them, so that B's own write comes after those of the batches included in its view; a write that MergeBatch moved into another batch keeps the place of the batch that made it. A committed write that comes after B's own write to the same source in this order (a write of a later batch that step 3 of [[ref:sec-commitbatch]] merged into an earlier batch, past B, before that batch was committed) supersedes B's write: in the view of B the source has the committed value, and step 6 of CommitBatch does not make B's write current again. The writes of the other open batches (later batches, earlier batches that do not overlap B, and forks other than B) are not visible in the view of B. Evaluating an async expression in the view of B starts a run that is pending work of B ([[ref:sec-addpendingwork]]).

A batch is *validated* in its view by evaluating again, in that view, every derived and effect that depends on a change of the batch and whose last evaluation used by the batch read a value that differs in the view. The view of an open batch changes when another batch is committed or merged; the batch is then validated again before it is committed or merged itself, so that the values committed with its changes are computed in its current view.

When the view of an open batch changes because another batch is committed, whether an async expression that does not depend on a change of the batch, and whose dependencies have different values in the new view, is evaluated again in that view, so that the batch waits for the new run, is implementation-defined (Annex E). Its committed value was computed from the committed values.

> NOTE: The reference implementation evaluates such an expression again in some cases ([[ref:sec-annex-d-async-int-findings]]) but not in others: for `<p>{a} {await f(a)}</p><p>{b} {await g(b)}</p>`, with a write of `b` in a batch that is still pending when a later batch that writes `a` is committed, `f` is not called again.

> NOTE: A batch is included in the view of every later batch that overlaps it, and such a later batch cannot be committed before it (CommitBatch, step 5), unless step 3 of CommitBatch merges the later batch into a batch that is earlier still. The view of that batch does not include the batch that was passed over, and the merged changes are validated in it before they are committed. A batch's changes therefore never become visible without the changes of the earlier batches whose values were visible to it.

- [[req:async.batch.view]] The view in which a batch evaluates deriveds and async expressions MUST include the writes of the earlier open batches that are not forks and overlap it, and MUST NOT include the writes of other open batches.

### CommitBatch ( batch ) {#sec-commitbatch}

CommitBatch is performed when a batch has been flushed and whenever its pending work changes.

```algorithm
CommitBatch(batch)
1. Validate batch in its view.
2. If batch is a fork, return unused.
3. Let replaced be the list of the open batches, other than batch, that are not forks and an
   evaluation of which that requested an abort signal ([[ref:sec-getabortsignal]]) was
   replaced by an evaluation in the view of batch ([[ref:async.abort.rerun]]). If replaced is not empty, then
   a. Let current be batch.
   b. For each batch r of replaced, from the latest to the earliest, perform
      MergeBatch(current, r) and set current to r.
   c. Perform CommitBatch(current) and return unused.
4. If batch has blocking pending work ([[ref:sec-async-terms]]), return unused. CommitBatch is
   performed again by SettleRun when its last blocking pending run settles.
5. If an earlier open batch that is not a fork overlaps batch, then
   a. Let earlier be the latest such batch.
   b. Perform MergeBatch(batch, earlier).
   c. Perform CommitBatch(earlier) and return unused.
6. Make the values written in batch, other than its writes that a committed write supersedes
   ([[ref:sec-async-batch-view]]), and the fulfilled values of its runs, the current values.
7. Run the render, block and branch effects that batch scheduled, updating the DOM, then its
   $effect.pre and $effect effects, in the order defined by [[ref:sec-flush]] and
   [[ref:sec-async-order]].
8. Resolve the promises returned by settled() for batch and for every batch merged into it
   ([[ref:sec-async-settled]]).
9. For each other open batch other, do
   a. If other is earlier than batch, other writes at least one source, and every source that
      other writes is written by batch, discard other: its writes are never applied.
   b. Else, if the view of other has changed, perform CommitBatch(other) once the current
      flush is done.
10. Return unused.
```

### MergeBatch ( later, earlier ) {#sec-mergebatch}

MergeBatch makes the changes and the work of a batch part of an earlier batch, which commits them together with its own.

```algorithm
MergeBatch(later, earlier)
1. For each source that later writes, set the write of earlier to the later of the two writes,
   in the order of [[ref:sec-async-batch-view]] (the write of earlier stays when earlier had
   received it from a batch created after later).
2. For each async expression that has a run in later, make that run the run of the expression
   in earlier. The run of the expression that earlier had before, if any, becomes obsolete: it
   is removed from the pending work of earlier, its outcome is discarded when it settles, and
   its abort signal, if it requested one, is aborted.
3. The other pending work of later becomes pending work of earlier, and the effects that later
   scheduled and did not run are scheduled in earlier.
4. later is no longer open. It is never committed on its own; the promises returned by settled()
   for later resolve when earlier is committed ([[ref:async.settled.merged]]).
5. Return unused.
```

Step 1 can change the view of other open batches whose view includes the writes of earlier ([[ref:sec-async-batch-view]]). When such a batch evaluates again, in its new view, the deriveds and async expressions that read a source whose value the merge changed is implementation-defined (Annex E).

- [[req:async.batch.wait]] While a batch has blocking pending work, none of its changes MUST be visible in the DOM: content that depends on the changed state, including synchronous expressions such as `{a}` next to `{await add(a, b)}`, MUST keep showing the values from before the batch.
- [[req:async.batch.commit]] When the last pending run of a batch settles, the batch MUST be committed, unless it is merged into an earlier batch ([[ref:async.batch.merge]]), and the DOM MUST then show the changed state and the values of the runs.
- [[req:async.batch.atomic]] All DOM changes of a batch MUST be applied together: if one change affects several async expressions, none of the affected content is updated until all of them have settled.
- [[req:async.batch.new-content]] When a batch creates new content (for example a branch of an `{#if}` block or an item of an `{#each}` block) whose instantiation starts async expressions ([[ref:sec-async-template-instantiation]]), those runs MUST be pending work of the batch: the content that the new content replaces stays in the DOM, no `pending` snippet is shown for it ([[ref:async.pending.not-for-updates]]), and the new content appears together with the other changes of the batch when the batch is committed.
- [[req:async.batch.effects]] Effects (`$effect.pre` and `$effect`) that depend on a change of a batch with pending work MUST NOT run until the batch is committed.
- [[req:async.batch.independent]] A batch that overlaps no earlier open batch other than forks MUST be committed as soon as its own work is done, without waiting for earlier batches: its DOM updates are applied and its effects run while the earlier batches are still pending. This holds even when it evaluated again an async expression that has a pending run in an earlier batch; that run is not replaced ([[ref:async.abort.rerun]]).
- [[req:async.batch.rebase]] When a batch is committed, every open batch whose view has changed MUST be validated in its new view ([[ref:sec-async-batch-view]]) before it is committed: an async expression that depends on a change of the batch, and whose dependencies have different values in the new view, is evaluated again, the batch waits for the new run, and the DOM MUST NOT show the batch's changes together with values computed in its earlier view.
- [[req:async.batch.merge]] A batch that overlaps an earlier open batch that is not a fork MUST NOT be committed before that batch, except as part of a batch that is earlier than both, into which step 3 of [[ref:sec-commitbatch]] merges it because it replaced a run of that batch that had requested its abort signal. Otherwise, when its own work is done, it is merged into the latest such batch (MergeBatch; it can be merged before its work is done, see [[ref:async.abort.discard-outcome]]), and its changes MUST become visible only when that batch is committed, together with that batch's changes, even if it has no async work of its own.
- [[req:async.batch.overlap]] When several batches change the same state, no evaluation of an earlier batch that requested an abort signal is replaced by a later batch, and the work of each batch settles before the work of the later ones, each batch MUST be committed in turn, so the DOM shows each intermediate state.
- [[req:async.batch.supersede]] When a later batch evaluates again an async expression that has a pending run in an earlier batch included in its view, and the later batch's own work is done first, the later batch's run MUST replace the earlier run when the later batch is merged into the earlier one: the earlier batch MUST no longer wait for the replaced run, which is obsolete, its outcome MUST be discarded when it arrives, and the DOM MUST NOT show values computed by it. The merged changes are committed as soon as the earlier batch has no other pending work.

## Runtime semantics: ordering of effects in async mode {#sec-async-order}

- [[req:async.order.block-before-pre]] When the runtime is in async mode and a batch is flushed, block effects (such as the effect of an `{#if}` block that selects its branch) MUST run before the `$effect.pre` effects of the same component that were created before the flush. (When the runtime is not in async mode, `$effect.pre` effects run first.) An `$effect.pre` that is created during the flush, for example by a component in a branch that a block selects, runs when it is created ([[ref:effect.pre.immediate]]), before the blocks that the template of the component creates after it.

> NOTE: As a consequence, in rare situations where state is updated inside an effect, a block can be updated although it is about to be removed.

## `$state.eager` {#sec-async-eager}

The `$state.eager(expression)` rune is specified in [[ref:sec-state-eager]]. Its relation to synchronized updates is:

While a batch has pending work, `$state.eager(expression)` reflects its changes immediately ([[ref:state.eager.pending]]): content that depends on it is updated as soon as the batch is flushed, without waiting for the batch's async work, while the rest of the batch waits as specified in [[ref:sec-async-commit]].

- [[req:async.eager.fork]] Changes made in a fork ([[ref:sec-async-fork]]) MUST NOT be reflected by `$state.eager` until the fork is committed.

## `settled()` {#sec-async-settled}

`settled()` is exported by the `svelte` module. It takes no arguments and returns a promise.

- [[req:async.settled.resolves]] On the client, the promise returned by `settled()` MUST resolve after the batch that is current when `settled()` is called (a new batch if none is) has been committed, that is after all the async work caused by its changes has settled and the DOM has been updated.
- [[req:async.settled.merged]] When a batch is merged into an earlier batch ([[ref:sec-mergebatch]]), the promises returned by `settled()` for the merged batch MUST resolve when the earlier batch is committed.
- [[req:async.settled.idle]] If no state has been changed and no work is pending, the promise returned by `settled()` MUST still resolve.

Whether a promise returned by `settled()` resolves when its batch is discarded without being committed (a fork that is discarded, [[ref:sec-async-fork]]) is implementation-defined (Annex E).

> NOTE: On the server, `settled()` returns a promise that resolves immediately. To make a change visible before others, separate the changes with `await tick()`: changes made in the same task otherwise belong to the same batch.
