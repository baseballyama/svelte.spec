---
id: sec-async-abort-signal
title: getAbortSignal()
---

`getAbortSignal()` is exported by the `svelte` module. It takes no arguments and returns an [`AbortSignal`](https://dom.spec.whatwg.org/#interface-AbortSignal) tied to the current evaluation of the active reaction (a derived, an effect, or the effect of an async expression). It is typically passed to `fetch` so that obsolete requests are cancelled. It is available whether or not the runtime is in async mode.

## Runtime semantics: client {#sec-async-abort-signal-client}

### GetAbortSignal ( ) {#sec-getabortsignal}

```algorithm
GetAbortSignal()
1. Let reaction be the active reaction.
2. If reaction is null, throw a runtime error with code get_abort_signal_outside_reaction.
3. If reaction is not currently executing synchronously (its evaluation has been resumed after
   a suspending await), throw a runtime error with code get_abort_signal_after_await.
4. If the current evaluation of reaction already has an abort controller, return its signal.
5. Create a new AbortController controller, associate it with the current evaluation of
   reaction, and return controller.signal.
```

The controller of an evaluation is aborted, by calling its `abort` method with a reason, when that evaluation is replaced in the real world (outside any fork, [[ref:sec-async-fork]]), or when the reaction is destroyed. An evaluation in the view of a fork is speculative: it does not replace the evaluation of the real world until the fork is committed.

- [[req:async.abort.rerun]] The signal returned by `getAbortSignal()` MUST be aborted when the reaction that obtained it is evaluated again outside a fork. For an async expression or async derived, this happens when the new run starts (synchronously, while the batch that caused it is flushed), even if the earlier run belongs to an earlier batch that has not been committed.
- [[req:async.abort.discard-outcome]] When the signal of a run of an async expression has been aborted because the expression was evaluated again, the run MUST be obsolete: its fulfillment value is never shown, a rejection is never passed to an error boundary, and its batch waits for the run that replaced it, even if the aborted run settles first.
- [[req:async.abort.fork-speculative]] Evaluating a reaction again in the view of a fork MUST NOT abort the signal of the reaction's evaluation in the real world.
- [[req:async.abort.fork-discard]] When a fork is discarded, the signals of the evaluations made in its view MUST be aborted immediately.
- [[req:async.abort.fork-commit]] When a fork is committed, the signals of the real-world evaluations that the fork's evaluations replace MUST be aborted.

> NOTE: When a later batch is merged into an earlier one ([[ref:sec-commitbatch]], step 2), its runs move with their signals: the run that is committed is the one in the real world, and its signal is aborted only when a later evaluation replaces it or the reaction is destroyed.
- [[req:async.abort.destroy]] The signal MUST be aborted when the reaction that obtained it is destroyed (for example when the enclosing block or component is removed).
- [[req:async.abort.effect]] `getAbortSignal()` MUST be usable in effects and in synchronous deriveds as well as in async expressions, with the same abort conditions.
- [[req:async.abort.reason]] The abort reason MUST be an `Error` object.
- [[req:async.abort.outside-reaction]] On the client, calling `getAbortSignal()` when no reaction is active (for example in an event handler) MUST throw a runtime error with code `get_abort_signal_outside_reaction`.
- [[req:async.abort.after-await]] Calling `getAbortSignal()` in an async expression after one of its suspending awaits MUST throw a runtime error with code `get_abort_signal_after_await`; the error is handled like any other error of the expression ([[ref:async.error.boundary]]).

> NOTE: Call `getAbortSignal()` before the first `await` and keep the signal in a variable.

## Runtime semantics: server {#sec-async-abort-signal-server}

- [[req:async.ssr.abort-signal]] During server rendering, `getAbortSignal()` MUST NOT throw when called outside a reaction. Called while a component is being rendered, it returns a signal shared by the whole render that is not aborted while rendering and is aborted when the render has finished (successfully or not).
- [[req:async.ssr.abort-signal-outside-render]] On the server, `getAbortSignal()` called outside any render MUST return an `AbortSignal` that is not aborted.
