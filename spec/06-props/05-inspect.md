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

In development mode, evaluating `$inspect(...)` performs EvaluateInspect(*thunk*, *inspector*, false), where *thunk* is a function that evaluates the inspected expressions in order (with spread arguments expanded) and returns the list of their values, and *inspector* is an implementation-defined function that writes the values to the console. Evaluating `$inspect(...).with(callback)` performs EvaluateInspect(*thunk*, *callbackThunk*, true), where *callbackThunk* is a function that evaluates the callback expression and returns its value.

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
   c. Let values be InspectSnapshot(result.[[Value]]).
   d. Perform Untrack(() => InvokeInspector(inspector, withType, initial, values)).
   e. Set initial to false.
   f. Return unused.
4. Return undefined.
```

InvokeInspector(*inspector*, *withType*, *initial*, *values*): if *withType* is true, let *callback* be ? Call(*inspector*, undefined, « ») (the callback expression is evaluated at this point, on every invocation) and perform ? Call(*callback*, undefined, « *type* » followed by *values*), where *type* is `"init"` if *initial* is true and `"update"` otherwise; otherwise perform ? Call(*inspector*, undefined, *values*), which produces implementation-defined console output.

InspectSnapshot(*list*) returns the List of the elements of Clone(*A*, a new empty Map, "", a new empty List, null) ([[ref:sec-snapshot-clone]]), where *A* is a new Array whose elements are the elements of *list*, with one difference: step 1.g of Clone (the `toJSON` step) is skipped, so an object with a callable `toJSON` property is copied like any other object (a plain object keeps its `toJSON` property; an instance of a class is structured-cloned). Because a single Map is used for all the values, the same array or plain object passed several times yields the same copy each time; Clone adds only arrays and plain objects to the Map (steps 1.d.ii and 1.e.ii), so another object passed several times, such as a `Map`, a `Set`, a `Date` or an instance of a class (which is structured-cloned), is copied again for each occurrence. No `state_snapshot_uncloneable` warning is emitted.

An implementation MAY evaluate the inspected expressions additional times, outside of *fn* and without invoking the inspector; how many times is implementation-defined (Annex E).

CreateEagerEffect(*fn*) creates an effect owned by the current effect that runs *fn* immediately, tracking the signals it reads, and runs it again **synchronously** whenever one of those signals changes, as part of the `Set` that changed it ([[ref:sec-set]]), rather than when the batch is flushed. It is destroyed with its owner. Because InspectSnapshot copies state proxies recursively, the effect depends on every signal that Clone reads ([[ref:inspect.deep]]). When one change affects several such effects, the order in which they run is implementation-defined (Annex E).

- [[req:inspect.with.init]] In development mode, the callback of the `.with` form is called with `"init"` followed by the inspected values when the `$inspect` expression is evaluated, before evaluation continues with the next statement.
- [[req:inspect.with.update]] In development mode, whenever a signal read by the inspected expressions or by the snapshot of their values ([[ref:inspect.deep]]) changes, the callback is called with `"update"` followed by the new values synchronously, before the statement that changed the signal completes and before any flush.
- [[req:inspect.deep]] A change to any state that Clone ([[ref:sec-snapshot-clone]]) reads when it copies an inspected value, at any depth, causes an `"update"` call: the enumerable String-keyed properties of plain objects, the length and elements of arrays, what iterating over a `Map` or `Set` reads, and what the `getTime` method of a `Date` reads. State in the fields of a class instance, state inside an entry of a `Map` or `Set`, and properties of an array other than its elements are not read, so changing them causes no call.
- [[req:inspect.array-method]] The changes that one call of a mutating Array method (such as `push`, `splice` or `sort`) on a state proxy makes, including the changes that functions called by the method make to other state, MUST cause one `"update"` call, made after the method has returned or thrown: the inspected expressions never see an intermediate array. Later changes cause `"update"` calls as usual, also after a method that threw.
- [[req:inspect.unchanged]] A write that does not change a signal ([[ref:sec-set]]) does not cause an `"update"` call.
- [[req:inspect.fork]] A write made while a fork's function runs ([[ref:sec-fork]]) does not change the signal outside the fork, so it does not cause an `"update"` call, neither when the fork is created nor when it is discarded, nor when an unrelated write is flushed while the fork is pending. Committing the fork applies its writes, which causes one `"update"` call if they change a signal that the inspected expressions read, and none otherwise ([[ref:inspect.unchanged]]): for example when the state already has the value written in the fork, or when a batch created after the fork wrote the state ([[ref:async.fork.commit-order]]).
> NOTE: The reference implementation also calls the callback when a committed fork writes the value that the state already has. This is a defect ([[ref:sec-annex-f-inspect-fork-same-value]]); the test `06-props/inspect-fork-same-value` is an expected failure.

- [[req:inspect.snapshot]] The values passed to the callback are snapshots ([[ref:sec-state-snapshot]]): a state proxy is passed as a deep non-reactive copy, so the callback cannot observe or modify the state through the copied arrays and plain objects. What Clone does not copy is passed as it is: the entries of a `Map` or `Set` ([[ref:state.snapshot.map-set]]), an `EventTarget`, and a value that cannot be cloned.
- [[req:inspect.snapshot.no-tojson]] The snapshot does not call `toJSON` ([[ref:sec-evaluateinspect]], InspectSnapshot): an instance of a class with a `toJSON` method is passed as its structured clone, not as the result of `toJSON`, and the same array or plain object passed several times in one `$inspect` call is passed as the same copy (another object, such as an instance of a class, is passed as a new copy for each occurrence).
- [[req:inspect.with.callback-evaluation]] In development mode on the client, the callback expression is evaluated each time the callback is invoked (for `"init"` and for every `"update"`), after the inspected expressions, untracked; it is not evaluated once in advance.
- [[req:inspect.unsafe-mutation]] In development mode, the inspected expressions and the callback run inside the eager effect of [[ref:sec-evaluateinspect]] (Untrack does not change the running reaction). Assigning state that was not created during that run, from within the callback or the inspected expressions, therefore throws a runtime error with code `state_unsafe_mutation` ([[ref:sec-checkmutation]]).
- [[req:inspect.no-referenced-locally]] A read of a prop or of a reassigned state variable in an argument of an `$inspect` call at the top level of the instance script does not cause the warning `state_referenced_locally` ([[ref:props.warn.referenced-locally-inspect]]): the arguments are analyzed as if they were inside a function.
- [[req:inspect.orphan]] In development mode, evaluating `$inspect` when there is no active effect and no active reaction (for example in an event handler, or at the top level of a module outside `$effect.root`) throws a runtime error with code `effect_orphan`. Component initialization runs inside the component's effect, so `$inspect` at the top level of the instance script is valid.
- [[req:inspect.destroy]] After the component or effect in which `$inspect` was evaluated is destroyed, its callback is no longer called. This does not apply to an `$inspect` evaluated when that effect is already destroyed (for example in an effect function, after a call that destroyed the effect): whether its callback is called for later changes is implementation-defined (Annex E).
- [[req:inspect.exception]] If evaluating the inspected expressions throws, the exception does not propagate to the code that changed the signal, and the callback is not called for that evaluation. A later evaluation that does not throw calls the callback normally: with `"init"` if no evaluation has completed before, and with `"update"` otherwise ([[ref:sec-evaluateinspect]], step 3.e).
- [[req:inspect.value]] The value of an `$inspect(...)` or `$inspect(...).with(...)` expression is undefined, in development and in production mode, wherever the expression appears.

> NOTE: In production mode, the reference implementation replaces the expression with an empty statement, which yields a syntactically invalid program when the expression is not a whole statement (for example `const x = $inspect(a);`, `() => $inspect(a)`, or a template expression `{$inspect(a)}`). It used to emit `void 0`; a refactoring that does not mention the change introduced the empty statement (sveltejs/svelte#12780, 57a7b0cd4), and two builds broken by it at the top level after an `await` were fixed as bugs (sveltejs/svelte#17407, b1f44c46c; sveltejs/svelte#17943, b472171de). Also, the variable declaration visitors have `$inspect` in their list of runes to keep, but not the `$inspect(...).with(...)` form added by sveltejs/svelte#9838 (df5105ef2): on the client, the declarator of `const y = $inspect(a).with(cb);` is removed, so the callback is never called and `y` is not declared, and on the server (in both modes) `y` is `cb`, which is not called. The same omission for `$host` was reported as sveltejs/svelte#13121 and fixed by sveltejs/svelte#13127 (2d37826ee). The defects are present at svelte 5.59.2 and unchanged on main at b3d8f3e68. [[ref:inspect.value]] and [[ref:inspect.with.init]] state the intended behavior. Using `$inspect` as an expression statement avoids them. The empty statement also breaks a member access on the call (`$inspect(x).foo();` becomes `;.foo();`), which the syntax section above defines as a call of `foo` on the value undefined, a `TypeError` at runtime; the test `06-props/inspect-member-call-production` is an expected failure, while `06-props/inspect-member-call-dev` passes.

## Runtime semantics: server {#sec-inspect-rune-server}

- [[req:inspect.server.with]] During server rendering in development mode, evaluating the `.with` form evaluates the callback expression, then the inspected expressions, and calls the callback once with `"init"` followed by the values of the inspected expressions (not snapshotted), and evaluating the plain form writes the values to the console by implementation-defined means. In production mode, neither form evaluates anything ([[ref:inspect.production]]).
