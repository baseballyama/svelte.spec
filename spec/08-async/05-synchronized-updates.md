---
id: sec-async-batches
title: Synchronized updates
---

In async mode, the DOM never shows a state in which some content reflects a change while other content that depends on the same change is still waiting for asynchronous work. This clause refines the batches and flushing of [[ref:sec-reactivity]] to achieve this.

## Runtime semantics: committing batches {#sec-async-commit}

Every change to state belongs to a batch (`CurrentBatch()`). When the batch is flushed, deriveds and effects that depend on the change are re-evaluated *in the view of the batch*: they read the values written in that batch (and in batches already committed), not values of other uncommitted batches. Re-evaluating an async expression starts a run that is pending work of the batch ([[ref:sec-addpendingwork]]).

### CommitBatch ( batch ) {#sec-commitbatch}

```algorithm
CommitBatch(batch)
1. If batch has pending work, return unused. It will be committed by SettleRun when its last
   pending run settles.
2. For each earlier batch earlier that is not committed and whose pending runs have all become
   obsolete because batch ran the same async expressions again, merge earlier into batch: its
   state changes are kept and are committed now, and the values of its obsolete runs are never
   shown.
3. Make the values written in batch, and the fulfilled values of its runs, the current values.
4. Run the render, block and branch effects that batch scheduled, updating the DOM, then its
   $effect.pre and $effect effects, in the order defined by [[ref:sec-flush]] and
   [[ref:sec-async-order]].
5. Resolve the promises returned by settled() for batch and for every batch merged into batch in
   step 2 ([[ref:sec-async-settled]]).
6. Return unused.
```

- [[req:async.batch.wait]] While a batch has pending work, none of its changes MUST be visible in the DOM: content that depends on the changed state, including synchronous expressions such as `{a}` next to `{await add(a, b)}`, MUST keep showing the values from before the batch.
- [[req:async.batch.commit]] When the last pending run of a batch settles, the batch MUST be committed, and the DOM MUST then show the changed state and the values of the runs.
- [[req:async.batch.atomic]] All DOM changes of a batch MUST be applied together: if one change affects several async expressions, none of the affected content is updated until all of them have settled.
- [[req:async.batch.new-content]] When a batch creates new content (for example a branch of an `{#if}` block or an item of an `{#each}` block) whose instantiation starts async expressions ([[ref:sec-async-template-instantiation]]), those runs MUST be pending work of the batch: the content that the new content replaces stays in the DOM, no `pending` snippet is shown for it ([[ref:async.pending.not-for-updates]]), and the new content appears together with the other changes of the batch when the batch is committed.
- [[req:async.batch.effects]] Effects (`$effect.pre` and `$effect`) that depend on a change of a batch with pending work MUST NOT run until the batch is committed.
- [[req:async.batch.independent]] A later batch whose changes do not depend on the pending work of an earlier batch MUST be committed without waiting for the earlier batch: its DOM updates are applied and its effects run while the earlier batch is still pending.
- [[req:async.batch.overlap]] When several batches change the same state and their runs settle in the order in which the batches were created, each batch MUST be committed in turn, so the DOM shows each intermediate state.
- [[req:async.batch.supersede]] When a later batch runs an async expression again and settles before an earlier batch whose pending run of that expression is now obsolete, the later batch MUST be committed as soon as its own work is done; the obsolete run's outcome MUST be discarded when it arrives, and the DOM MUST NOT show values computed by it.

## Runtime semantics: ordering of effects in async mode {#sec-async-order}

- [[req:async.order.block-before-pre]] When the runtime is in async mode and a batch is flushed, block effects (such as the effect of an `{#if}` block that selects its branch) MUST run before the `$effect.pre` effects of the same component. (When the runtime is not in async mode, `$effect.pre` effects run first.)

> NOTE: As a consequence, in rare situations where state is updated inside an effect, a block can be updated although it is about to be removed.

## `$state.eager` {#sec-async-eager}

The `$state.eager(expression)` rune is specified in [[ref:sec-state-eager]]. Its relation to synchronized updates is:

While a batch has pending work, `$state.eager(expression)` reflects its changes immediately ([[ref:state.eager.pending]]): content that depends on it is updated as soon as the batch is flushed, without waiting for the batch's async work, while the rest of the batch waits as specified in [[ref:sec-async-commit]].

- [[req:async.eager.fork]] Changes made in a fork ([[ref:sec-async-fork]]) MUST NOT be reflected by `$state.eager` until the fork is committed.

## `settled()` {#sec-async-settled}

`settled()` is exported by the `svelte` module. It takes no arguments and returns a promise.

- [[req:async.settled.resolves]] On the client, the promise returned by `settled()` MUST resolve after the batch that is current when `settled()` is called (a new batch if none is) has been committed, that is after all the async work caused by its changes has settled and the DOM has been updated.
- [[req:async.settled.merged]] When a batch is merged into a later batch that supersedes it ([[ref:async.batch.supersede]]), the promises returned by `settled()` for the earlier batch MUST resolve when the later batch is committed.
- [[req:async.settled.idle]] If no state has been changed and no work is pending, the promise returned by `settled()` MUST still resolve.

> NOTE: On the server, `settled()` returns a promise that resolves immediately. To make a change visible before others, separate the changes with `await tick()`: changes made in the same task otherwise belong to the same batch.
