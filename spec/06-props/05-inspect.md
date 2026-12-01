---
id: sec-inspect-rune
title: The `$inspect` rune
---

## Syntax {#sec-inspect-rune-syntax}

`$inspect` has two forms:

- `$inspect(v1, v2, ...)`, a call with rune name `$inspect`;
- `$inspect(v1, v2, ...).with(callback)`, a call with rune name `$inspect().with`, whose callee is a member expression `with` on an `$inspect` call.

```svelte
<script>
	let count = $state(0);

	$inspect(count);
	$inspect(count).with((type, value) => {
		if (type === 'update') console.trace(value);
	});
</script>
```

The arguments of the `$inspect` call are the **inspected expressions**. In the second form, the argument of `with` is the **callback expression**. Any other member access on an `$inspect` call (such as `$inspect(x).foo()`) is not a rune call of this clause; only its inner `$inspect(x)` is.

## Static semantics: early errors {#sec-inspect-rune-early-errors}

- [[req:inspect.early.arguments]] It is a compile error with code `rune_invalid_arguments_length` if an `$inspect` call has no argument (including in the `.with` form). Spread arguments are allowed in the `$inspect` call. There is no restriction on where an `$inspect` call may appear.
- [[req:inspect.with.early.arguments]] It is a compile error with code `rune_invalid_arguments_length` if the `with` call does not have exactly one argument, and with code `rune_invalid_spread` if its argument is a `SpreadElement`.

## Runtime semantics: client {#sec-inspect-rune-client}

The value of both forms is undefined ([[ref:inspect.value]]).

- [[req:inspect.production]] In production mode, evaluating either form evaluates neither the inspected expressions nor the callback expression, and has no other effect.

In development mode, evaluating `$inspect(...)` performs EvaluateInspect(*thunk*, *inspector*, false), where *thunk* is a function that evaluates the inspected expressions in order (with spread arguments expanded) and returns the list of their values, and *inspector* is an implementation-defined function that writes the values to the console. Evaluating `$inspect(...).with(callback)` evaluates the callback expression to *callback* and performs EvaluateInspect(*thunk*, *callback*, true).

### EvaluateInspect ( thunk, inspector, withType ) {#sec-evaluateinspect}

```algorithm
EvaluateInspect(thunk, inspector, withType)
1. Perform ? ValidateEffectCreation() (see [[ref:sec-validateeffectcreation]]): if there is no active effect, throw a runtime error with code `effect_orphan` when there is also no active reaction, and with code `effect_in_unowned_derived` otherwise; if an effect is being destroyed, throw a runtime error with code `effect_in_teardown`.
2. Let initial be true.
3. Perform CreateEagerEffect(fn), where fn is an abstract closure with no parameters that performs:
   a. Let result be Completion(Call(thunk, undefined)).
   b. If result is an abrupt completion, then
      i. Optionally report result.[[Value]] by implementation-defined means.
      ii. Return unused.
   c. Let values be a new List containing Snapshot(v, false) (see [[ref:sec-snapshot]]) for each element v of result.[[Value]], in order.
   d. Perform Untrack(() => InvokeInspector(inspector, withType, initial, values)).
   e. Set initial to false.
   f. Return unused.
4. Return undefined.
```

InvokeInspector(*inspector*, *withType*, *initial*, *values*): if *withType* is true, perform ? Call(*inspector*, undefined, « *type* » followed by *values*), where *type* is `"init"` if *initial* is true and `"update"` otherwise; otherwise perform ? Call(*inspector*, undefined, *values*), which produces implementation-defined console output.

CreateEagerEffect(*fn*) creates an effect owned by the current effect that runs *fn* immediately, tracking the signals it reads, and runs it again **synchronously** whenever one of those signals changes, as part of the `Set` that changed it ([[ref:sec-set]]), rather than when the batch is flushed. It is destroyed with its owner. Because Snapshot reads every property of a state proxy recursively, the effect depends on every signal reachable from the inspected values.

- [[req:inspect.with.init]] In development mode, the callback of the `.with` form is called with `"init"` followed by the inspected values when the `$inspect` expression is evaluated, before evaluation continues with the next statement.
- [[req:inspect.with.update]] In development mode, whenever a signal read by the inspected expressions (or reachable from their values) changes, the callback is called with `"update"` followed by the new values synchronously, before the statement that changed the signal completes and before any flush.
- [[req:inspect.deep]] A change to any state reachable from an inspected state proxy, at any depth, causes an `"update"` call.
- [[req:inspect.unchanged]] A write that does not change a signal ([[ref:sec-set]]) does not cause an `"update"` call.
- [[req:inspect.snapshot]] The values passed to the callback are snapshots ([[ref:sec-state-snapshot]]): a state proxy is passed as a deep non-reactive copy, so the callback cannot observe or modify the state through them.
- [[req:inspect.orphan]] In development mode, evaluating `$inspect` when there is no active effect and no active reaction (for example in an event handler, or at the top level of a module outside `$effect.root`) throws a runtime error with code `effect_orphan`. Component initialization runs inside the component's effect, so `$inspect` at the top level of the instance script is valid.
- [[req:inspect.destroy]] After the component or effect in which `$inspect` was evaluated is destroyed, its callback is no longer called.
- [[req:inspect.exception]] If evaluating the inspected expressions throws, the exception does not propagate to the code that changed the signal, and the callback is not called for that evaluation. A later evaluation that does not throw calls the callback normally.
- [[req:inspect.value]] The value of an `$inspect(...)` or `$inspect(...).with(...)` expression is undefined, in development and in production mode, wherever the expression appears.

> NOTE: In production mode, the reference implementation replaces the expression with nothing, which yields a syntactically invalid program when the expression is not an expression statement (for example `const x = $inspect(a);` or a template expression `{$inspect(a)}`), and in server-side development mode it evaluates `const y = $inspect(a).with(cb)` to `cb` without calling it. These are defects; [[ref:inspect.value]] states the intended behavior. Using `$inspect` as an expression statement avoids both.

## Runtime semantics: server {#sec-inspect-rune-server}

- [[req:inspect.server.with]] During server rendering in development mode, evaluating the `.with` form calls the callback once with `"init"` followed by the values of the inspected expressions (not snapshotted), and evaluating the plain form writes the values to the console by implementation-defined means. In production mode, neither form evaluates anything ([[ref:inspect.production]]).
