---
id: sec-state
title: State
---

This chapter specifies runes in general (how the compiler recognizes them and where they are rejected), and the runes that create and inspect reactive state: `$state`, `$state.raw`, `$state.snapshot` and `$state.eager`. It defines the deeply reactive **state proxy** (`CreateStateProxy`), state fields of classes, state declared in Svelte modules, and the development-mode diagnostics related to state.

The reactivity model that state participates in (sources, deriveds, effects, batches and flushing) is specified by [[ref:sec-reactivity]]. This chapter uses its vocabulary: `CreateSource(v)`, `Get(signal)`, `Set(source, value)` and `Untrack(fn)`. Derived state is specified by [[ref:sec-derived]], props by [[ref:sec-props-rune]], and the rules that decide whether a component is in runes mode by [[ref:sec-mode-determination]].

## Overview {#sec-state-overview}

Runes are not values. A rune is written with ECMAScript call syntax and is recognized and translated by the compiler; there is no grammar production for runes, because every rune call is an ECMAScript `CallExpression` (matched by `@Program` or `@Expression`) and the restrictions on runes are early errors ([[ref:sec-runes]]).

A variable declared with `$state` or `$state.raw` is a **state variable**. Every read of a state variable reads a source and every assignment writes it ([[ref:sec-state-declarations]]). The initial value of a `$state` variable, and every value assigned to it, is passed through `CreateStateProxy` ([[ref:sec-state-proxies]]), so that plain objects and arrays become deeply reactive. `$state.raw` stores values as they are.

> EXAMPLE
>
> ```svelte
> <script>
> 	let count = $state(0);
> 	let todos = $state([{ done: false, text: 'write the spec' }]);
> 	let big = $state.raw({ rows: [] });
> </script>
>
> <button onclick={() => count++}>{count}</button>
> <input type="checkbox" bind:checked={todos[0].done} />
> <button onclick={() => (big = { rows: [...big.rows, 1] })}>{big.rows.length}</button>
> ```
