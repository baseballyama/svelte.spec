---
id: sec-derived-effects
title: Derived state and effects
---

This chapter specifies the runes that build on the reactivity model of [[ref:sec-reactivity]]:

- `$derived` and `$derived.by`, which declare **derived variables** and **derived class fields** whose values are computed from other reactive values ([[ref:sec-derived]]);
- `$effect` and `$effect.pre`, which run side effects when the reactive values they read change ([[ref:sec-effects]]);
- `$effect.root`, which creates an effect tree that is not owned by the current component ([[ref:sec-effect-root]]);
- `$effect.tracking`, which tells whether code runs in a tracking context ([[ref:sec-effect-tracking]]);
- `$effect.pending`, which reports pending asynchronous work ([[ref:sec-effect-pending]]).

The general rules for rune calls (rune names, arguments, spread arguments, renamed and removed runes) are specified by [[ref:sec-runes]]. The placement rules shared by all state creation runes, including `$derived` and `$derived.by`, are specified by [[ref:sec-state-placement]]. Asynchronous deriveds (`$derived` with an `await` expression) are specified by [[ref:sec-async]].

## Vocabulary {#sec-derived-effects-vocabulary}

This chapter uses the shared vocabulary of [[ref:sec-reactivity]]: a **source** (`CreateSource(v)`), a **derived** (`CreateDerived(fn)`), the operations `Get(signal)`, `Set(source, value)` and `Untrack(fn)`, effects created with `CreateEffect(kind, fn)` where kind is one of `user`, `pre`, `render`, `block`, `branch` or `root`, `DestroyEffect(effect)`, `PauseEffect(effect)`, **batches** and `Flush()`, `InstantiateComponent(component, props, anchor)` and `CurrentComponentContext()`.

In addition, this chapter uses the following terms.

- The **current effect** is the effect whose function is being executed, or, while a derived is being evaluated, the owner of that derived (see [[ref:sec-evaluatederived]]); it is null when neither applies, for example in an event handler or a timer callback.
- The **active reaction** is the derived being evaluated or the effect of kind `user`, `pre`, `render` or `block` whose function is being executed, if that evaluation is the innermost one in progress; it is null otherwise. While the function of an effect of kind `branch` or `root` is being executed, and while a teardown function is being called, the active reaction is null. A read performed while the active reaction is not null and the read is not inside `Untrack` is a **tracked read**: it makes the read signal a dependency of the active reaction.
- The **owner** of a derived is the current effect at the time the derived was created, or null.
- The **effect tree** is the tree formed by effects and their child effects. An effect created while another effect is the current effect is a **child** of that effect and is appended after its existing children. **Tree order** is a pre-order depth-first traversal of the effect tree in which children are visited in the order they were appended.

> NOTE: Effects of kind `render`, `block` and `branch` are created by the compiled template ([[ref:sec-reactivity]]). They are not observable directly, but they determine the effect tree, and thereby the order in which user effects run.

## Overview {#sec-derived-effects-overview}

A derived is **lazy**: its function runs only when its value is read, and its value is memoized until one of its dependencies changes. An effect is **eager**: when one of its dependencies changes it is scheduled, and it runs at the next flush, after the DOM has been updated.

> EXAMPLE
>
> ```svelte
> <script>
> 	let count = $state(0);
> 	let doubled = $derived(count * 2);
>
> 	$effect(() => {
> 		console.log(`${count} doubled is ${doubled}`);
> 		return () => console.log('teardown');
> 	});
> </script>
>
> <button onclick={() => count++}>{doubled}</button>
> ```
>
> After a click, the button text is updated, then `teardown` is logged, then `1 doubled is 2`.
