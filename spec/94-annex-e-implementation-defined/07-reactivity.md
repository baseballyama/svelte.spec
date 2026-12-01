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
- Whether `flushSync(fn)` calls fn during server rendering ([[ref:reactivity.server.flushsync]]). The reference implementation does not call it.
- The abort reason of signals returned by `getAbortSignal()` ([[ref:reactivity.abort.reason]]), beyond being an instance of `Error`; this is the same aspect as the one listed in [[ref:sec-annex-e-async-list]].
- The messages of the runtime errors `state_unsafe_mutation`, `effect_update_depth_exceeded`, `derived_references_self`, `get_abort_signal_outside_reaction`, `get_abort_signal_after_await` and of the runtime warning `derived_inert`.
- The exact moment, within a flush, at which the teardown view caches the values of deriveds that teardowns read ([[ref:sec-teardownvalue]]), as long as every teardown sees the values required by [[ref:reactivity.effect.teardown-previous-values]].
- When effects of different effect trees (root effects without a parent) are scheduled in the same batch, the relative order in which those trees are traversed by [[ref:sec-resolveroots]], and therefore the relative order of their effects, is implementation-defined. The reference implementation removes reactions from [[Reactions]] by swapping with the last element and re-adds dependency edges in its own order, so the order in which it schedules the effects of independent roots does not follow this specification's order of [[Reactions]].
