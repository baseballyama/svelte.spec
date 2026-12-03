---
id: sec-reactivity-errors
title: Error propagation
---

Exceptions thrown by the functions of reactions and by teardown functions are propagated along the effect tree to the nearest **error boundary** (`<svelte:boundary>` with an `onerror` handler or a `failed` snippet, [[ref:sec-svelte-boundary]]).

## Propagation operations {#sec-reactivity-error-operations}

### HandleError ( error ) {#sec-handleerror}

HandleError is performed when the function of a reaction throws ([[ref:sec-updatereaction]]). Its result, if it returns, becomes the value of the run.

```algorithm
HandleError(error)
1. Let effect be ActiveEffect (for a derived, its owner).
2. If effect is null, return error. (A derived with no owner keeps the error as its value.)
3. If effect has not completed its first run and effect is not a user effect, throw error. (The error propagates to the code that created the effect.)
4. Perform ? InvokeErrorBoundary(error, effect).
5. Return undefined.
```

### InvokeErrorBoundary ( error, effect ) {#sec-invokeerrorboundary}

```algorithm
InvokeErrorBoundary(error, effect)
1. If effect is not null and effect has been destroyed, return unused.
2. Repeat, while effect is not null,
   a. If effect is the effect of an error boundary that is neither destroyed nor being destroyed, then
      i. If the boundary has not completed its first run, throw error.
      ii. Let result be Completion(the boundary handles error ([[ref:sec-svelte-boundary]])).
      iii. If result is a normal completion, return unused.
      iv. Set error to result's value (the boundary failed to handle the error, for example because it has no handler, or its handler threw).
   b. Set effect to effect.[[Parent]].
3. Throw error.
```

## Requirements {#sec-reactivity-error-requirements}

- [[req:reactivity.error.effect-boundary]] An exception thrown by the function of an effect that has an error boundary among its ancestors MUST be passed to the nearest such boundary.
- [[req:reactivity.error.effect-no-boundary]] An exception thrown by the function of an effect that has no error boundary among its ancestors MUST propagate out of the operation that performed the flush (`flushSync()`, `tick()`; from a microtask flush it is an uncaught exception).
- [[req:reactivity.error.effect-no-boundary-ends-flush]] When such an exception propagates out of a flush, the flush MUST end ([[ref:sec-flushbatch]]): the effects of the batch that have not run yet (for example the user effects after the failing one) MUST NOT run in that flush, nor in a later `flushSync()` that has nothing new to flush; each of them runs when it is next scheduled. The failing effect keeps the dependencies read by its failed run, and runs again when one of them changes after the run. (These effects are excluded from [[ref:reactivity.inv.no-lost-updates]]; whether they are to run in the next flush instead is an open question, [[ref:sec-annex-d-model-invariant]].)
- [[req:reactivity.error.creation]] An exception thrown while a non-user effect is created and run for the first time (for example a template effect while a component is mounted), with no error boundary between the effect and the creating code, MUST propagate to the code that created it (for example the caller of `mount`).
- [[req:reactivity.error.teardown]] An exception thrown by a teardown function MUST be passed to InvokeErrorBoundary with the parent of the effect ([[ref:sec-runteardown]]). If an error boundary handles it, the teardown sequence continues: the remaining teardowns of the destruction run.
- [[req:reactivity.error.teardown-no-boundary]] If no error boundary handles an exception thrown by a teardown function, the exception MUST propagate out of the operation that destroyed or re-ran the effect (for example the function returned by `$effect.root`, `unmount`, or the flush), and the teardowns of that destruction that had not run yet MUST NOT run.
- [[req:reactivity.error.derived-boundary]] An exception thrown by the function of a derived whose owner effect has completed its first run and has an error boundary among its ancestors MUST be passed to that boundary, even if the code that read the derived catches exceptions.

> NOTE: When the boundary handles the exception of a derived, the reference implementation stores `undefined` as the derived's value and the read returns it (Annex E). When no boundary handles it, InvokeErrorBoundary throws and the exception becomes the derived's value ([[ref:reactivity.derived.error-value]]).
