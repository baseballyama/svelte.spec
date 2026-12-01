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

The controller of an evaluation is aborted, by calling its `abort` method with a reason, when that evaluation becomes obsolete: when the reaction is evaluated again, or when it is destroyed.

- [[req:async.abort.rerun]] The signal returned by `getAbortSignal()` MUST be aborted when the reaction that obtained it is evaluated again. For an async expression or async derived, this happens when the new run starts (synchronously, while the batch that caused it is flushed).
- [[req:async.abort.destroy]] The signal MUST be aborted when the reaction that obtained it is destroyed (for example when the enclosing block or component is removed).
- [[req:async.abort.effect]] `getAbortSignal()` MUST be usable in effects and in synchronous deriveds as well as in async expressions, with the same abort conditions.
- [[req:async.abort.reason]] The abort reason MUST be an `Error` object.
- [[req:async.abort.outside-reaction]] On the client, calling `getAbortSignal()` when no reaction is active (for example in an event handler) MUST throw a runtime error with code `get_abort_signal_outside_reaction`.
- [[req:async.abort.after-await]] Calling `getAbortSignal()` in an async expression after one of its suspending awaits MUST throw a runtime error with code `get_abort_signal_after_await`; the error is handled like any other error of the expression ([[ref:async.error.boundary]]).

> NOTE: Call `getAbortSignal()` before the first `await` and keep the signal in a variable.

## Runtime semantics: server {#sec-async-abort-signal-server}

- [[req:async.ssr.abort-signal]] During server rendering, `getAbortSignal()` MUST NOT throw when called outside a reaction. Called while a component is being rendered, it returns a signal shared by the whole render that is not aborted while rendering and is aborted when the render has finished (successfully or not). Called outside any render, it returns a signal that is never aborted.
