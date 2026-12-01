---
id: sec-annex-e-async
title: Asynchronous reactivity
---

## Implementation-defined aspects of asynchronous reactivity {#sec-annex-e-async-list}

The following aspects of [[ref:sec-async]] are implementation-defined:

- How the statements of an instance script are grouped into steps ([[ref:sec-async-script-steps]]), beyond the ordering guarantees of [[ref:sec-async-script]].
- The number of microtasks or tasks between the settlement of a promise and the commit of the batch that waits for it, and between a change of the pending work and the update of the value of `$effect.pending()`. Tests wait with `await tick()` rather than counting microtasks.
- The exact time at which the development warning `await_waterfall` is emitted after an async derived resolves (the reference implementation checks after one `setTimeout` task), and whether `await_reactivity_loss` is followed by additional `console.warn` output such as a stack trace.
- Whether state read in the body of a `for await` statement, in the `return` method of its iterator when the loop exits early, or after the statement, causes the development warning `await_reactivity_loss` ([[ref:async.warn.reactivity-loss-for-await]]). The reference implementation detects none of these reads: it marks only the synchronous segment right after each await of an iterator result, which ends before the loop body runs, and it calls `return` outside that segment.
- The abort reason passed to signals returned by `getAbortSignal()`, beyond being an `Error` (the reference implementation uses an error named `StaleReactionError`).
- Whether asynchronous server rendering needs a host API such as Node.js `AsyncLocalStorage`, and the error raised when it is unavailable (the reference implementation throws `async_local_storage_unavailable`).
- The markers that the server inserts around content of boundaries and async blocks for hydration.
- How a program that loads components compiled both with and without `experimental.async` behaves before the first async component is loaded, and how the runtime async mode is represented ([[ref:sec-async-runtime-mode]]).
- Whether the remaining steps of an instance script on which no template content depends are still evaluated after a synchronous read of the result of `render()` has returned ([[ref:async.ssr.sync-independent-step]]; the reference implementation evaluates them afterwards).
