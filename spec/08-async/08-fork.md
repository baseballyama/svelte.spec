---
id: sec-async-fork
title: fork()
---

`fork(fn)` is exported by the `svelte` module. It evaluates the consequences of a set of state changes, including the asynchronous work they cause, without applying them, so that the work can be done in advance (for example, preloading data when the user hovers a link). The result is a *fork* object with two methods, `commit()` and `discard()`.

> EXAMPLE
>
> ```svelte
> <script>
> 	import { fork } from 'svelte';
>
> 	let open = $state(false);
> 	let pending = null;
> </script>
>
> <button
> 	onpointerenter={() => (pending ??= fork(() => (open = true)))}
> 	onpointerleave={() => { pending?.discard(); pending = null; }}
> 	onclick={() => { pending?.commit(); pending = null; open = true; }}
> >open</button>
> ```

## Runtime semantics: client {#sec-async-fork-client}

### Fork ( fn ) {#sec-fork}

```algorithm
Fork(fn)
1. If the runtime is not in async mode, throw a runtime error with code
   experimental_async_required.
2. If an effect is active, or if the current batch is a fork, throw a runtime error with code
   fork_timing.
3. Perform Flush(), so that pending changes of the current batch are applied first.
4. Let batch be a new batch, marked as a fork.
5. Call fn with batch as the current batch, in a view in which the writes of fn are visible
   to fn. If this throws, discard batch and rethrow the exception.
6. Flush batch speculatively: deriveds and effects that depend on its changes are evaluated
   in the view of batch, starting their async work, but batch is never committed while it is
   a fork. Outside the view of batch, the state keeps its previous values.
7. Return a fork object whose commit and discard methods are defined below.
```

`commit()` returns a promise:

1. If the fork has already been committed, it returns a promise that resolves when the batch is committed.
2. If the fork has been discarded, the returned promise rejects with a runtime error with code `fork_discarded`.
3. Otherwise, synchronously, the fork's writes are applied, in order, as if they had been made when the fork was created: for a state that has been written by a batch created after the fork, the fork's write is replaced by that later write; other writes take effect now. The batch stops being a fork and is flushed, and CommitBatch applies to it like to any other batch ([[ref:sec-commitbatch]]): it is committed when it has no pending work, unless it overlaps an earlier open batch that is not a fork, into which it is then merged. The returned promise resolves when the batch has been committed (if it was merged, when the batch it was merged into has been committed).

`discard()` discards the fork's batch: its writes are never applied and its pending work is ignored. It does nothing if the fork has already been committed.

- [[req:async.fork.speculative]] The state changes made by `fn` MUST NOT be applied to the DOM, and effects depending on them MUST NOT run, until the fork is committed, even when the fork has no pending async work.
- [[req:async.fork.reverted]] After `fork(fn)` returns, reading the state written by `fn` outside the fork MUST give the values from before `fn` ran. Async expressions that depend on the changes MUST have been evaluated (their work started) in the fork.
- [[req:async.fork.commit]] `commit()` MUST apply the fork's changes synchronously, before it returns its promise. If the fork's async work has settled and the fork overlaps no earlier open batch other than forks ([[ref:sec-async-commit]]), the DOM MUST also be updated before `commit()` returns; otherwise it is updated when the work settles, as for any other batch ([[ref:sec-async-batches]]). If the fork overlaps such an earlier batch, it is merged into it ([[ref:async.batch.merge]]), and the DOM MUST NOT show the fork's changes before that batch is committed, even if the fork's own work has settled.
- [[req:async.fork.commit-promise]] The promise returned by `commit()` MUST resolve after the fork's batch has been committed.
- [[req:async.fork.commit-order]] A write of the fork to a state that a batch created after the fork has also written MUST NOT overwrite the later value when the fork is committed; the fork's other writes MUST be applied.
- [[req:async.fork.commit-superseded]] If, when `commit()` is called, no write of the fork would take effect (every state it wrote has been written by a batch created after the fork and since committed, or its writes left every state unchanged), `commit()` MUST apply nothing, and the promise it returns MUST resolve; it MUST NOT reject. If one batch wrote every source of the fork, the fork has been discarded by then (step 9.a of [[ref:sec-commitbatch]]) and the promise resolves at once. Otherwise the view of the fork consists of committed values, and the fork is validated in it like any batch: an async expression whose dependencies changed is evaluated again, the promise resolves when that evaluation has settled, and the expression then shows its outcome, which can differ from the outcome shown before if the function gives another one for the same values.
- [[req:async.fork.commit-again]] Calling `commit()` again on a committed fork MUST NOT apply its changes again; the promise it returns resolves.
- [[req:async.fork.discard]] After `discard()`, the fork's changes MUST never be applied, and later updates MUST behave as if the fork had never existed.
- [[req:async.fork.discard-after-commit]] Calling `discard()` on a fork that has been committed MUST have no effect.
- [[req:async.fork.commit-discarded]] Calling `commit()` on a discarded fork MUST return a promise that rejects with a runtime error with code `fork_discarded`.
- [[req:async.fork.timing]] Calling `fork()` while an effect is running, or inside the function passed to another `fork()`, MUST throw a runtime error with code `fork_timing`. Calling it after state changes that have not been flushed yet is allowed: those changes are flushed first.

> NOTE: This document does not restrict the places where `commit()` may be called. After the pinned version, sveltejs/svelte#19659 (commit f46274fa2) made `commit()` reject with `fork_timing` while an effect runs, while a derived is evaluated in a flush, and in the function passed to `fork()` ([[ref:sec-annex-f-later-changes]]).

- [[req:async.fork.throws]] If `fn` throws, `fork()` MUST discard the fork and rethrow the exception; the changes made by `fn` before it threw MUST NOT be applied.

## Runtime semantics: server {#sec-async-fork-server}

- [[req:async.fork.server]] During server rendering, `fork()` MUST throw a runtime error with code `lifecycle_function_unavailable`.
