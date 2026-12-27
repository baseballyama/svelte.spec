---
id: sec-async-derived
title: Async deriveds
---

A `$derived(expression)` declaration whose expression contains a suspending await expression declares an *async derived*. The `$derived` rune itself is specified in [[ref:sec-derived]].

> EXAMPLE
>
> ```svelte
> <script>
> 	let count = $state(1);
> 	let doubled = $derived(await fetchDouble(count));
> </script>
> ```

## Runtime semantics: client {#sec-async-derived-runtime}

An async derived is backed by an async signal created with [[ref:sec-createasyncexpression]], with the declaration's expression as `fn`. Unlike a synchronous derived, it is evaluated eagerly: it is evaluated when it is created and again whenever one of its dependencies changes, whether or not it is read, until the component that declared it is destroyed.

In a component, the declaration is a suspension point of the instance script: the statements after it run only once the async derived has its first value ([[ref:sec-async-script]]). Reading the declared name then reads the value of the async signal in the current batch.

- [[req:async.derived.value]] After its first run settles, an async derived MUST hold the fulfillment value of its expression.
- [[req:async.derived.rerun]] When a dependency of an async derived changes, including state read after a suspending await in its expression, the derived MUST be evaluated again, and readers MUST observe the new value once the batch of the change is committed.
- [[req:async.derived.equal]] If a run of an async derived resolves to a value equal to the derived's current value, reactions that depend only on the derived MUST NOT be re-run. The current value is the one that the derived has in the view of the batch of the run ([[ref:sec-async-batches]]) just before the outcome is recorded: a value that an open batch in that view gave the derived counts, and an evaluation that a reaction started with that value is kept. The exception is an outcome that makes the batch overlap an earlier open batch, where recording an outcome counts as a write of the derived (implementation-defined, [[ref:sec-annex-e-async]]): the evaluations of the earlier batch then belong to the view too, and a reaction that this batch evaluated with another value of the derived is evaluated again.
- [[req:async.derived.independent]] Once created, async deriveds are independent: a change that affects several of them evaluates all of them at once, without waiting for one to settle before evaluating the next, even if they were declared one after the other and were therefore created sequentially.

On the client, an async derived can only be created while a step of an instance script that is evaluated in steps ([[ref:sec-async-script-steps]]), or a declaration tag ([[ref:sec-declaration-tag]]), is executing synchronously. This includes functions that the step calls, up to their first `await`. It excludes the statements of an instance script that precede its first step, and the whole instance script when it has no top-level suspending await expression (and so is not evaluated in steps).

- [[req:async.derived.in-step]] Evaluating a `$derived` declaration with a suspending await in a function called synchronously by a step of an instance script, for example a function of a `.svelte.js` module called as `await create(...)`, before that function's first `await`, MUST create the async derived as if it were declared in the script.
- [[req:async.derived.orphan]] On the client, evaluating a `$derived` declaration with a suspending await at any other time MUST throw a runtime error with code `async_derived_orphan`. This includes: inside an async function called from an event handler; at the top level of a `.svelte.js`/`.svelte.ts` module; and in a function called by an instance script that has no top-level suspending await expression.
- [[req:async.derived.server-module]] On the server, a `$derived` declaration with a suspending await at the top level of a `.svelte.js`/`.svelte.ts` module MUST NOT throw: the module awaits the expression, and the derived holds its fulfillment value.

## Runtime semantics: warnings {#sec-async-derived-warnings}

- [[req:async.warn.waterfall]] In development mode, when an async derived declared in an instance script obtains a new value and that value is not read before a timer task (as scheduled by `setTimeout` with no delay) runs, the runtime MUST emit the runtime warning `await_waterfall`. This is the case, for example, when two async deriveds that do not depend on each other are declared one after the other and the second one is still pending after the first has resolved.

> NOTE: Since version 5.58.1, the reference implementation does not emit `await_waterfall` in the ordinary case: it compares the new value with the current one only after it has stored the new value, so the check always finds them equal. This is a regression of sveltejs/svelte#19030 (commit dd3f1c2ad). The comparison was added by sveltejs/svelte#18297 (commit c01e598ff), before the value was stored, only to avoid the warning when an async derived resolves to the value that it already has; version 5.58.0 emits the warning. The same reordering was reported in the review of sveltejs/svelte#19240 as suppressing the warning and corrected there (commit 6c8e86517), but that pull request was closed unmerged. The documentation of `await_waterfall` still describes the ordinary case as the one that causes the warning. The value is not stored at once, and the warning is emitted, when the async derived re-resolves inside a fork ([[ref:sec-async-fork]]) or when a later batch has also written the derived.

> NOTE: The `await_waterfall` warning points at an avoidable waterfall: create the promises first (with plain `const` declarations, which are evaluated immediately) and await them afterwards. Deriveds that hold promises do not help, since a synchronous derived is evaluated only when it is first read.
