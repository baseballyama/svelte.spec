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
- [[req:async.derived.equal]] If a run of an async derived resolves to a value equal to the derived's current value, reactions that depend only on the derived MUST NOT be re-run.
- [[req:async.derived.independent]] Once created, async deriveds are independent: a change that affects several of them evaluates all of them at once, without waiting for one to settle before evaluating the next, even if they were declared one after the other and were therefore created sequentially.
- [[req:async.derived.orphan]] An async derived can only be created while an instance script, or a declaration tag ([[ref:sec-declaration-tag]]), is being evaluated. Evaluating a `$derived` declaration with a suspending await at any other time, for example inside an async function called from an event handler or in a module, MUST throw a runtime error with code `async_derived_orphan`.

## Runtime semantics: warnings {#sec-async-derived-warnings}

- [[req:async.warn.waterfall]] In development mode, when an async derived declared in an instance script obtains a new value and that value is not read before a timer task (as scheduled by `setTimeout` with no delay) runs, the runtime MUST emit the runtime warning `await_waterfall`. This is the case, for example, when two async deriveds that do not depend on each other are declared one after the other and the second one is still pending after the first has resolved.

> NOTE: The reference implementation computes the condition for `await_waterfall` after it has already stored the new value, so the warning is never emitted in version 5.59.2. The test of this requirement is a proposed expected failure.

> NOTE: The `await_waterfall` warning points at an avoidable waterfall: create the promises first (with plain `const` declarations, which are evaluated immediately) and await them afterwards. Deriveds that hold promises do not help, since a synchronous derived is evaluated only when it is first read.
