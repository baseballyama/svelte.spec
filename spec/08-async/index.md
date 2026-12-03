---
id: sec-async
title: Asynchronous reactivity
---

This chapter specifies the features that are enabled by the `experimental.async` compile option: `await` expressions in the instance script, in `$derived` declarations and in the template; synchronized updates; pending states of boundaries and `$effect.pending()`; abort signals (`getAbortSignal()`); speculative updates (`fork()`); `settled()`; and asynchronous server rendering.

The reactivity model (sources, deriveds, effects, batches, `Flush()`) is defined in [[ref:sec-reactivity]]. This chapter extends that model with *async expressions* and with the rule that a batch is *committed* only when the asynchronous work it caused has settled. The `svelte:boundary` element is defined in [[ref:sec-svelte-boundary]]; this chapter defines how its `pending` snippet interacts with asynchronous work.

## Terms and definitions {#sec-async-terms}

**Async mode.** A component, or a module compiled with `compileModule`, is compiled in *async mode* when its `experimental.async` compile option is `true`. [[ref:sec-async-enabling]] defines what async mode allows. The runtime is in async mode when at least one component or module compiled in async mode has been loaded (see [[ref:sec-async-runtime-mode]]).

**Suspending await expression.** An `AwaitExpression` (or a `for await` statement) that pauses the evaluation of a component's instance script, of an async derived, or of a template expression, as determined by [[ref:sec-issuspendingawait]]. Every other `await` is an ordinary ECMAScript `await` inside an async function, and is not affected by this chapter.

**Async expression.** A template expression, or the expression of a `$derived` declaration, that contains a suspending await expression. Its evaluation produces a promise; its *value* is the fulfillment value of that promise.

**Async derived.** A derived whose expression is an async expression ([[ref:sec-async-derived]]).

**Run.** One evaluation of an async expression. A run is *pending* from the time the expression is evaluated until its promise settles. A run is *obsolete* when, before it settles in a way that is committed, the async expression is evaluated again in its batch, the run is replaced by a run of a later batch ([[ref:sec-mergebatch]], [[ref:async.abort.discard-outcome]]), or the expression is destroyed.

**Pending work of a batch.** The set of pending runs that were started while that batch was the current batch (see `CurrentBatch()` in [[ref:sec-reactivity]]), together with suspended instance scripts started in it, and the pending work of the batches merged into it ([[ref:sec-mergebatch]]). The *blocking* pending work of a batch is its pending work other than the runs that a boundary showing its pending snippet waits for ([[ref:sec-addpendingwork]], step 4); only blocking pending work holds up the commit of the batch ([[ref:async.pending.nearest]]).

**Commit.** Applying a batch to the DOM: running the render, block and branch effects it scheduled, and then its other effects. In async mode a batch is committed only when it has no blocking pending work ([[ref:sec-async-batches]]).

> NOTE: The option is called `experimental` because its details may still change; this specification describes the behavior of the reference version. Async mode is expected to become the default in a future major version.

## Overview {#sec-async-overview}

- [[req:async.enable.option]] The `experimental.async` compile option is a boolean and defaults to `false`. When it is `true`, a runes-mode component MAY contain suspending await expressions in the positions listed in [[ref:sec-async-suspending-positions]].

The remaining clauses of this chapter are:

- [[ref:sec-async-enabling]]: when `await` is allowed, and the related compile errors;
- [[ref:sec-async-expressions]]: await expressions in the template;
- [[ref:sec-async-derived]]: `$derived` with `await`;
- [[ref:sec-async-script]]: top-level `await` in the instance script;
- [[ref:sec-async-batches]]: synchronized updates, `$state.eager` and `settled()`;
- [[ref:sec-async-pending]]: pending snippets and `$effect.pending()`;
- [[ref:sec-async-abort-signal]]: `getAbortSignal()`;
- [[ref:sec-async-fork]]: `fork()`;
- [[ref:sec-async-server]]: server rendering and hydration.
