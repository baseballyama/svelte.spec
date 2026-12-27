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

The controller of an evaluation is aborted, by calling its `abort` method with a reason, when that evaluation is replaced, or when the reaction is destroyed. An evaluation of a reaction in the view of a batch that is not a fork ([[ref:sec-async-batch-view]]) *replaces* the evaluations of the reaction that are part of that view: the committed evaluation (the one whose value the real world holds), the earlier evaluation in the view of the same batch, and the evaluations in the views of the earlier open batches that are not forks and are included in the view of the batch. It does not replace the evaluations of other open batches that write sources, other than as stated below; whether it replaces the evaluations of earlier open batches whose writes, if any, are all committed (for example the batch of the initial render) is implementation-defined ([[ref:sec-annex-e-async]]). An evaluation of a batch is also replaced when the batch is merged into an earlier batch that has its own evaluation ([[ref:sec-mergebatch]], step 2), and when the batch is discarded. An evaluation in the view of a fork is speculative: it does not replace any evaluation until the fork is committed ([[ref:sec-async-fork]]).

Three moments are implementation-defined ([[ref:sec-annex-e-async]]):

- When `commit()` is called on a fork that has pending work, the evaluations of the fork replace the others either at the call or when its batch is committed ([[ref:sec-commitbatch]]).
- When the commit of a batch makes one of its evaluations the committed one, and a later open batch whose view includes that batch already has its own evaluation of the reaction, the former is replaced either at once or when the evaluation of the later batch is committed.
- When a reaction belongs to content that only open batches have created ([[ref:async.batch.new-content]]), and a later update removes that content from the view of every open batch before it has been shown, the reaction is destroyed, and its signal aborted, either at once or when the batch that created the content, or the batch into which it was merged, is committed or discarded.

In the requirements below, the reaction is the effect of an async expression or an async derived, unless the requirement says otherwise; [[ref:async.abort.effect]] extends them to effects and synchronous deriveds.

- [[req:async.abort.rerun]] The signal returned by `getAbortSignal()` MUST be aborted when the evaluation that obtained it is replaced by a new evaluation of the reaction outside a fork, as defined above. For an async expression or async derived, this happens when the new run starts (synchronously, while the batch that caused it is flushed), also when the replaced run belongs to an earlier batch that is included in the view of the batch. The signal of a run of an earlier open batch that is not included in the view MUST NOT be aborted then: it is aborted when that run is itself replaced, for example when its batch evaluates the expression again after the later batch is committed ([[ref:async.batch.rebase]]).
- [[req:async.abort.discard-outcome]] When the signal of a run of an async expression has been aborted because the expression was evaluated again, the run MUST be obsolete: its fulfillment value is never shown, a rejection is never passed to an error boundary, and its batch waits for the run that replaced it, even if the aborted run and all the other work of the batch settle first. When the replacing run belongs to a later batch, the later batch is merged into the batch of the replaced run at once ([[ref:sec-commitbatch]], step 3), and their changes are committed together.
- [[req:async.abort.fork-speculative]] Evaluating a reaction again in the view of a fork MUST NOT abort the signal of the reaction's evaluation in the real world.
- [[req:async.abort.fork-discard]] When a fork is discarded, the signals of the evaluations made in its view MUST be aborted immediately.
- [[req:async.abort.fork-commit]] When a fork is committed, the signals of the real-world evaluations that the fork's evaluations replace MUST be aborted: before `commit()` returns if the batch of the fork is committed by then, otherwise at the latest when that batch is committed.

> NOTE: Whether an evaluation requested an abort signal therefore changes when batches are committed. When the runs of an earlier batch do not request signals, a later batch that evaluates the same expression again does not replace them before it is merged, and the earlier batch can be committed first with its own runs ([[ref:async.batch.overlap]]). When they do, the later batch aborts them and the two batches are committed together, so that a batch never waits for a promise that its abort signal may have made reject. When a later batch is merged into an earlier one, its runs move with their signals ([[ref:sec-mergebatch]], step 2).
- [[req:async.abort.destroy]] The signal MUST be aborted when the reaction that obtained it is destroyed (for example when the enclosing block or component is removed). When content is removed before it has been shown, the moment is implementation-defined as stated above.
- [[req:async.abort.effect]] `getAbortSignal()` MUST be usable in effects and in synchronous deriveds as well as in async expressions, with the same abort conditions, also those that concern several batches and forks.

> NOTE: The reference implementation violates this for synchronous deriveds in two cases with several open batches ([[ref:sec-annex-f-abort-derived-independent-batch]], [[ref:sec-annex-f-abort-derived-commit]]).

- [[req:async.abort.reason]] The abort reason MUST be an `Error` object.
- [[req:async.abort.outside-reaction]] On the client, calling `getAbortSignal()` when no reaction is active (for example in an event handler) MUST throw a runtime error with code `get_abort_signal_outside_reaction`.
- [[req:async.abort.after-await]] Calling `getAbortSignal()` in an async expression after one of its suspending awaits MUST throw a runtime error with code `get_abort_signal_after_await`; the error is handled like any other error of the expression ([[ref:async.error.boundary]]).

> NOTE: Call `getAbortSignal()` before the first `await` and keep the signal in a variable.

## Runtime semantics: server {#sec-async-abort-signal-server}

- [[req:async.ssr.abort-signal]] During server rendering, `getAbortSignal()` MUST NOT throw when called outside a reaction. Called while a component is being rendered, it returns a signal shared by the whole render that is not aborted before the content of the render has been produced or has failed, and that is aborted when the render has finished (successfully or not). Async work that is still pending at that time, because the render has failed ([[ref:sec-rendercomponent]], step 10) or because a `failed` snippet has replaced the content that contains it, can continue after the abort and then sees an aborted signal.
- [[req:async.ssr.abort-signal-outside-render]] On the server, `getAbortSignal()` called outside any render MUST return an `AbortSignal` that is not aborted.
