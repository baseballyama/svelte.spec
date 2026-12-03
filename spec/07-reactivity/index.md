---
id: sec-reactivity
title: The reactivity model
---

This chapter defines the abstract machine that gives runes their runtime meaning on the client: **signals** that hold values, **reactions** that read them, the **dependency graph** that connects the two, and the **scheduler** that decides when reactions run. Other chapters describe their runtime semantics in terms of the operations defined here ([[ref:sec-reactivity-vocabulary]]).

The machine is specified as a set of records and abstract operations in the style of ECMA-262. An implementation is not required to use these records or operations; it MUST only produce the same observable behavior ([[ref:sec-observable-behavior]]). In particular, all data structures of this chapter (lists of dependencies, versions, status flags) are specification devices: no test observes them except through the public API (`$state`, `$derived`, `$effect`, `flushSync`, `tick`, `untrack`, `settled`, `getAbortSignal`) and the DOM.

Server rendering does not run this machine: on the server, effects do not run, and reads and writes have no reactive consequences. The behavior of the public scheduling functions on the server is specified in [[ref:sec-reactivity-server]].

## Overview {#sec-reactivity-overview}

- A **source** ([[ref:sec-reactivity-signals]]) holds a value that is set explicitly. `$state` and `$state.raw` declarations, the properties of state proxies ([[ref:sec-state]]) and the internal state of the reactive classes of `svelte/reactivity` are backed by sources.
- A **derived** holds a value computed by a function from other signals. It is evaluated lazily, when it is read, and only when one of the signals it read during its last evaluation has changed ([[ref:sec-reactivity-deriveds]]).
- An **effect** runs a function for its side effects. Effects form a tree ([[ref:sec-reactivity-effects]]); the template of a component instance is a subtree of effects whose functions update the DOM.
- Reading a signal while a reaction (a derived or an effect) runs records a **dependency** of the reaction on the signal ([[ref:sec-reactivity-tracking]]).
- Writing a source with a value that is not equal to its current one gives it a new **version** and marks its dependents ([[ref:sec-reactivity-writes]]). Effects that may be affected are **scheduled** in the current **batch**.
- A batch is **flushed** in a microtask queued by its first write, or synchronously by `flushSync()` ([[ref:sec-reactivity-scheduling]]). The flush re-runs the scheduled effects whose dependencies really changed, in a fixed order.
- The machine has a few properties that hold for every program, such as that no update is lost; they are stated as requirements in [[ref:sec-reactivity-invariants]].

Execution is single-threaded, as in ECMAScript: abstract operations of this chapter run to completion, interleaved only with user code that they call.

## Shared vocabulary {#sec-reactivity-vocabulary}

The following operations are referenced by other chapters. Their definitions are linked.

| Name | Definition |
|---|---|
| `CreateSource(v)` | [[ref:sec-createsource]] |
| `CreateDerived(fn)` | [[ref:sec-createderived]] |
| `Get(signal)` | [[ref:sec-get]] |
| `Set(source, value)` | [[ref:sec-set]] |
| `Untrack(fn)` | [[ref:sec-untrack]] |
| `CreateEffect(kind, fn)` | [[ref:sec-createeffect]] |
| `DestroyEffect(effect)` | [[ref:sec-destroyeffect]] |
| `PauseEffect(effect)`, `ResumeEffect(effect)` | [[ref:sec-pauseeffect]], [[ref:sec-resumeeffect]] |
| `CurrentBatch()` | [[ref:sec-currentbatch]] |
| `ScheduleEffect(effect)` | [[ref:sec-scheduleeffect]] |
| `Flush()` | [[ref:sec-flush]] |
| microtask flush | [[ref:sec-microtask-flush]] |

## Agent state {#sec-reactivity-agent-state}

The machine has the following global state. Each field is saved and restored by the operations that change it, as stated in their algorithms.

| Field | Value | Meaning |
|---|---|---|
| ActiveReaction | a reaction or null | The reaction whose reads are being recorded (null for branch and root effects, and outside reactions). |
| ActiveEffect | an effect or null | The effect that owns effects and deriveds created now. |
| Untracking | Boolean | Whether reads are currently untracked ([[ref:sec-untrack]]). |
| WriteVersion | integer | The last version allocated. Starts at 1 and only increases. |
| CurrentBatch | a batch or null | The batch that receives writes ([[ref:sec-currentbatch]]). |
| ProcessingBatch | a batch or null | The batch being processed by a flush, from the start of its traversal until the end of its user effects (while it commits, writes go to another batch). |
| ViewBatch | a batch or null | The batch whose commit defers the effects that writes invalidate (step 3 of [[ref:sec-scheduleeffect]]): ProcessingBatch, except that a `flushSync()` called by a user effect does not end it ([[ref:sec-flush]]). |
| IsFlushingSync | Boolean | Whether a `flushSync()` call is in progress. |
| FlushCount | integer | The number of FlushBatch operations started so far ([[ref:sec-flushbatch]], [[ref:sec-createeffect]]). Starts at 0. |
| CollectedEffects | a List of effects or null | While a batch traverses the effect tree, the user effects to run after the traversal. |
| TraversalUpdates | a List of effects or null | While a batch traverses the effect tree, the effects marked by writes of user code ([[ref:sec-processbatch]]). |
| EagerBlocks | a List of effects or null | While a user effect of a flush runs, and right after it, the block effects that its writes marked ([[ref:sec-runusereffects]]). |
| the current run record | a run record or null | The record of the innermost UpdateReaction in progress ([[ref:sec-updatereaction]]). |
| TeardownView | a teardown view or null | The values that teardown functions see during a flush, and the deriveds that a teardown run outside a flush has evaluated ([[ref:sec-teardown-view]]). |
| InTeardown | Boolean | Whether a teardown function is running. |

The **runes flag** of an execution context is true when the running code belongs to a component in runes mode ([[ref:sec-term-runes-mode]]) or, for code of a Svelte module, when the component whose initialization called it is in runes mode; for a reaction it is fixed by the component during whose initialization the reaction was created ([[ref:state.unsafe-mutation.mode]]). For code that runs outside the initialization of every component and outside the reactions created there, the runes flag is true if no legacy-mode component has been loaded, and implementation-defined otherwise ([[ref:sec-annex-e-04-state]]). The operations of this chapter are specified for runes mode; where legacy mode differs, the difference is stated and specified in Annex B ([[ref:sec-annex-b-legacy]]).

> NOTE: In the reference implementation, the runes flag is derived from the component context that is current when a reaction runs. In production mode, a runes component that does not need a component context of its own runs in the context of its caller, so once any legacy-mode component has been loaded, such a component is treated as a legacy-mode component by the checks of this chapter (for example, `state_unsafe_mutation` is not thrown). This is a defect ([[ref:state.unsafe-mutation.mode]]); development builds always create a context. That module code run by a legacy-mode component is treated as legacy-mode code is intended (sveltejs/svelte#16211).

**Experimental async mode.** When the program is compiled with `experimental.async` ([[ref:sec-async]]), a few rules of this chapter differ; each difference is stated where it applies. Async values, pending work and forks are specified by [[ref:sec-async]].
