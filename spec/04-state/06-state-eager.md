---
id: sec-state-eager
title: The $state.eager rune
---

`$state.eager(expression)` evaluates an expression against the most recent values of the state it reads, even while a batch that changed that state is still pending because of asynchronous work ([[ref:sec-async]]), and updates as soon as that state changes. It takes exactly one argument ([[ref:sec-runes-early-errors]]) and may be used in any expression position.

- [[req:state.eager.anywhere]] A rune call of `$state.eager` MUST be accepted in any expression position, including a template expression, an attribute value and a variable initializer.

## Runtime semantics: client {#sec-state-eager-runtime-client}

### EvaluateEager ( fn ) {#sec-evaluateeager}

`fn` is a function that evaluates the argument of the rune call.

```algorithm
EvaluateEager(fn)
1. Let reaction be the currently running reaction, or null.
2. If reaction is null, return ? fn().
3. Let version be the eager version source of reaction, creating it with CreateSource(0) if reaction has none. All $state.eager calls evaluated by the same reaction share one eager version source.
4. Perform Get(version).
5. Evaluate fn() with the latest value of every source it reads, ignoring the values that pending batches hide from the current view, and record the sources it reads as the dependencies of a new eager effect E. If the evaluation completes normally, let value be the result. Otherwise ignore the exception and let value be ? fn(), evaluated as an ordinary expression in the current view, with its reads tracked by reaction.
6. When one of the dependencies of E changes, schedule, in a microtask, a synchronous flush that increments version, unless reaction has been destroyed, or has run again and the batch of that run has been committed in the meantime (that run has already read the latest values). Incrementing version re-runs reaction.
7. Return value.
```

- [[req:state.eager.outside-reaction]] Outside a reaction (for example in an event handler or at the top level of a script), `$state.eager(e)` evaluates to the value of `e`.
- [[req:state.eager.no-pending]] When no batch is pending, `$state.eager(e)` in a template expression evaluates to the same value as `e` and is updated when the state that `e` reads changes.
- [[req:state.eager.pending]] When a change to state read by `e` belongs to a batch that is waiting for asynchronous work (with `experimental.async`), a template expression containing `$state.eager(e)` MUST show the new value without waiting for that work, while other expressions that read the same state keep showing the old value until the batch is committed.
- [[req:state.eager.failed-read]] When the evaluation of `e` with the latest values throws, the exception MUST be ignored and `e` MUST be evaluated again as an ordinary expression, with the values that the rest of the reaction reads; only an exception of this second evaluation is an error of the reaction. So content that a pending batch is about to remove stays unchanged although the latest state is no longer valid for it.
- [[req:state.eager.once]] A change of state that a reaction reads both directly and through `$state.eager` MUST run the reaction only once when the batch of the change has no pending work.

> NOTE: The reference implementation passes an exception of the evaluation with the latest values to the error boundary ([[ref:sec-annex-f-eager-failed-read]]), and it always performs the increment of step 6, with and without `experimental.async`, which runs the reaction twice ([[ref:sec-annex-f-eager-duplicate-run]]). This document had the same steps; both were corrected after the pinned version by sveltejs/svelte#19732 (commit f916714a4).

## Runtime semantics: server {#sec-state-eager-runtime-server}

- [[req:state.eager.server]] On the server, `$state.eager(e)` evaluates to the value of `e`.
