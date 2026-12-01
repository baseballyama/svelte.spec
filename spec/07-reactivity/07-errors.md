---
id: sec-reactivity-errors
title: Error propagation
---

Exceptions thrown by the functions of reactions and by teardown functions are propagated along the effect tree to the nearest **error boundary** (`<svelte:boundary>` with an `onerror` handler or a `failed` snippet, [[ref:sec-svelte-boundary]]).

## HandleError ( error ) {#sec-handleerror}

HandleError is performed when the function of a reaction throws ([[ref:sec-updatereaction]]). Its result, if it returns, becomes the value of the run.

```algorithm
HandleError(error)
1. Let effect be ActiveEffect (for a derived, its owner).
2. If effect is null, return error. (A derived with no owner keeps the error as its value.)
3. If effect has not completed its first run and effect is not a user effect, throw error. (The error propagates to the code that created the effect.)
4. Perform ? InvokeErrorBoundary(error, effect).
5. Return undefined.
```

## InvokeErrorBoundary ( error, effect ) {#sec-invokeerrorboundary}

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

- [[req:reactivity.error.effect-boundary]] An exception thrown by the function of an effect that has an error boundary among its ancestors MUST be passed to the nearest such boundary.
- [[req:reactivity.error.effect-no-boundary]] An exception thrown by the function of an effect that has no error boundary among its ancestors MUST propagate out of the operation that performed the flush (`flushSync()`, `tick()`; from a microtask flush it is an uncaught exception).
- [[req:reactivity.error.creation]] An exception thrown while a non-user effect is created and run for the first time (for example a template effect while a component is mounted), with no error boundary between the effect and the creating code, MUST propagate to the code that created it (for example the caller of `mount`).
- [[req:reactivity.error.teardown]] An exception thrown by a teardown function MUST be passed to InvokeErrorBoundary with the parent of the effect; the teardown sequence continues.
- [[req:reactivity.error.derived-boundary]] An exception thrown by the function of a derived whose owner effect has completed its first run and has an error boundary among its ancestors MUST be passed to that boundary, even if the code that read the derived catches exceptions.

> NOTE: When the boundary handles the exception of a derived, the reference implementation stores `undefined` as the derived's value and the read returns it (Annex E). When no boundary handles it, InvokeErrorBoundary throws and the exception becomes the derived's value ([[ref:reactivity.derived.error-value]]).
