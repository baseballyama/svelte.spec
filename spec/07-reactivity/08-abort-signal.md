---
id: sec-reactivity-abort-signal
title: Abort signals of reactions
---

`getAbortSignal()`, exported by `svelte`, returns an [`AbortSignal`](https://dom.spec.whatwg.org/#interface-AbortSignal) tied to the current run of the running reaction. Its use with async expressions is specified by [[ref:sec-async-abort-signal]].

## Abort signals of runs {#sec-reactivity-abort-runs}

`getAbortSignal()` performs GetAbortSignal ([[ref:sec-getabortsignal]]). In terms of this chapter, the "current evaluation" of a reaction is the run in progress of UpdateReaction ([[ref:sec-updatereaction]]), and the active reaction is ActiveReaction.

When the run ends, the controller of the last run of the reaction that ended before it, if any, is aborted (it usually has been aborted already, before the run started) and replaced by the controller of the run, if any. The two runs can overlap: when an effect runs again inside a `flushSync()` that its own run calls, the inner run ends first, so its signal is aborted when the outer run ends.

The **stale reaction error** is an implementation-provided object that is an instance of `Error`. Aborting a controller of this section means calling its `abort` method with the stale reaction error, while ActiveReaction and ActiveEffect are null.

On the client, `getAbortSignal()` called while no reaction runs throws a runtime error with code `get_abort_signal_outside_reaction` ([[ref:async.abort.outside-reaction]]); during server rendering it does not throw ([[ref:async.ssr.abort-signal]]).

- [[req:reactivity.abort.same-run]] Calls of `getAbortSignal()` during the same run of a reaction MUST return the same signal, which is not aborted while the run is current.
- [[req:reactivity.abort.rerun]] The signal of a run MUST be aborted before the next run of the same reaction that starts after its end (step 5 of [[ref:sec-updatereaction]]). If the reaction runs again while the run is in progress (because the run calls `flushSync()`), the signal of the outer run is not aborted by the inner run ([[ref:reactivity.abort.same-run]]), and the signal of the inner run MUST be aborted when the outer run ends.
- [[req:reactivity.abort.reason]] The abort reason MUST be the stale reaction error: `reason instanceof Error` is true.

> NOTE: In the reference implementation, `getAbortSignal()` throws after a nested run of the same effect ([[ref:sec-annex-f-abort-signal-after-nested-run]]).

> NOTE: Which `Error` object is used, and its `name` and `message`, are implementation-defined ([[ref:sec-annex-e-async-list]]). The reference implementation uses a single shared instance of a subclass of `Error` whose `name` is `"StaleReactionError"`.

- [[req:reactivity.abort.destroy]] The signal of an effect MUST be aborted when the effect is destroyed as a child of an effect that is destroyed or re-runs (DestroyEffectChildren, [[ref:sec-destroyeffectchildren]]), before its teardown and the teardowns of its descendants run. This covers every effect destroyed with its branch, its component or its parent effect. If the effect is destroyed during its own run (for example by a `flushSync()` that the run calls), the signal that this run requested MUST be aborted when the run ends, before the teardown that the run returns is called ([[ref:reactivity.abort.same-run]]).
- [[req:reactivity.abort.derived-owned]] The signal of an effect owned by a derived MUST NOT be aborted when the derived is re-evaluated and destroys the effect (step 5 of [[ref:sec-executederived]]). When the derived disconnects, the effect is suspended ([[ref:sec-suspendownedeffects]]): its teardown runs first, and then its signal is aborted.
- [[req:reactivity.abort.listener-writes]] Because a signal is aborted while ActiveReaction is null, a state write made by an abort listener MUST NOT throw `state_unsafe_mutation`, even when the aborted run is the run of a derived, and MUST be flushed like a write made by an event handler.
- [[req:reactivity.abort.disconnect]] The signal of a derived MUST be aborted when the derived becomes disconnected ([[ref:sec-reactivity-connection]]); the derived is then re-evaluated when it is next read (unless its owner has been destroyed or is inert, [[ref:reactivity.derived.inert]]). If the derived becomes disconnected during its own run, after the run requested a signal, that signal MUST be aborted when the run ends ([[ref:reactivity.abort.same-run]]), and the derived is re-evaluated when it is next read in this case too.
