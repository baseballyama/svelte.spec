---
id: sec-annex-e-07-reactivity
title: The reactivity model
---

## Implementation-defined aspects of the reactivity model {#sec-annex-e-07-reactivity-list}

- The representation of signals, reactions, versions, statuses and batches ([[ref:sec-reactivity]]): only the behavior observable through the public API and the DOM is normative.
- The round limit after which a flush throws `effect_update_depth_exceeded`, provided it is at least 1000 ([[ref:batch.depth-limit]]). The reference implementation throws on the 1002nd round of one flush, counting rounds across all batches that the flush processes.
- Additional diagnostic output that accompanies `effect_update_depth_exceeded` (the reference implementation logs, in development mode, the stack traces of the repeated writes with `console.error`).
- The exception thrown, outside development mode, when a derived reads itself during its own evaluation ([[ref:reactivity.derived.self-reference]]). The reference implementation exhausts the call stack.
- The value that a read of a derived returns when the exception thrown by the derived was handled by an error boundary ([[ref:reactivity.error.derived-boundary]]). The reference implementation returns `undefined`.
- When an exception ended the processing of a batch, whether a later flush that processes a batch which writes one of the sources that the ended batch wrote also runs the effects of the ended batch that did not run then, although the later writes do not affect them ([[ref:reactivity.error.effect-no-boundary-ends-flush]]). The reference implementation keeps the ended batch, merges it with such a later batch and runs them; without such a batch they stay pending.
- Whether the promise returned by `settled()` is resolved by a later flush, or stays pending, when an exception ended the processing of its batch ([[ref:batch.settled]]). In the reference implementation it stays pending until a later batch writes one of the sources that the failed batch wrote; that batch processes the failed batch too, and resolves the promise.
- Whether `flushSync()` runs the internal tasks that were queued after the current batch was created outside a flush before or after it flushes that batch ([[ref:sec-flush]]). The reference has one queue for these tasks and for the flush of the batch, so it runs them after; a `createSubscriber` subscription that ends and starts again between two flushes is then kept instead of stopped and started again.
- Whether `flushSync(fn)` calls fn during server rendering ([[ref:reactivity.server.flushsync]]). The reference implementation does not call it.
- The abort reason of signals returned by `getAbortSignal()` ([[ref:reactivity.abort.reason]]), beyond being an instance of `Error`; this is the same aspect as the one listed in [[ref:sec-annex-e-async-list]].
- The messages of the runtime errors `state_unsafe_mutation`, `effect_update_depth_exceeded`, `derived_references_self`, `get_abort_signal_outside_reaction`, `get_abort_signal_after_await` and of the runtime warning `derived_inert`.
- The exact moment, within a flush, at which the teardown view caches the values of deriveds that teardowns read ([[ref:sec-teardownvalue]]), as long as every teardown sees the values required by [[ref:reactivity.effect.teardown-previous-values]].
- When effects of different effect trees (root effects without a parent) are scheduled in the same batch, the relative order in which those trees are traversed by [[ref:sec-resolveroots]], and therefore the relative order of their effects, is implementation-defined. The reference implementation removes reactions from [[Reactions]] by swapping with the last element and re-adds dependency edges in its own order, so the order in which it schedules the effects of independent roots does not follow this specification's order of [[Reactions]].
- Whether the owned effects of a derived that is not connected are suspended, and the abort signal of its last run is aborted, when another derived that is not connected stops reading it ([[ref:sec-commitdependencies]]). The reference does both; the next read of the derived gives the current value in either case.
