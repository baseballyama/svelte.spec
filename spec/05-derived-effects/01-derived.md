---
id: sec-derived
title: Derived state
---

The runes `$derived` and `$derived.by` declare values that are computed from other reactive values. `$derived(expression)` is equivalent to `$derived.by(() => expression)`, except where this clause says otherwise.

## Syntax {#sec-derived-syntax}

A derived declaration has no grammar of its own. It is written with ECMAScript syntax and is matched by `@Program` ([[ref:sec-runes]]). The following forms are **derived declarations**:

- a `VariableDeclarator` whose initializer is a rune call of `$derived` or `$derived.by` (a **derived declarator**); its pattern may be an `Identifier`, an `ObjectPattern` or an `ArrayPattern`;
- a class field (`PropertyDefinition`) whose value is such a rune call, or an assignment `this.name = $derived(...)` that is an expression statement at the top level of a constructor body (a **derived field**, see [[ref:sec-derived-fields]]).

The single argument of `$derived` is the **derived expression**. The single argument of `$derived.by` is the **derived function**; it is evaluated once, when the declaration is evaluated, and must evaluate to a function.

> EXAMPLE
>
> ```svelte
> <script>
> 	let numbers = $state([1, 2, 3]);
> 	let total = $derived(numbers.reduce((a, b) => a + b, 0));
> 	let stats = $derived.by(() => {
> 		let max = -Infinity;
> 		for (const n of numbers) max = Math.max(max, n);
> 		return { max, count: numbers.length };
> 	});
> 	let { max, count } = $derived(stats);
> </script>
> ```

## Static semantics: early errors {#sec-derived-early-errors}

The rules of [[ref:sec-runes-early-errors]] apply to rune calls of `$derived` and `$derived.by`. In particular:

- [[req:derived.arguments]] It is a compile error with code `rune_invalid_arguments_length` if a rune call of `$derived` or `$derived.by` does not have exactly one argument.
- [[req:derived.placement.invalid]] It is a compile error with code `state_invalid_placement` if `IsValidStateRunePlacement(call)` ([[ref:sec-isvalidstateruneplacement]]) is false for a rune call `call` of `$derived` or `$derived.by`. Examples: an expression statement `$derived(1);`, an argument `f($derived(1))`, an assignment to a variable `x = $derived(1)`, a static or computed class field, an assignment to a member of `this` outside the top level of a constructor body, and the declaration of a `{@const}` tag.
- [[req:derived.placement.valid]] A rune call of `$derived` or `$derived.by` for which `IsValidStateRunePlacement(call)` is true MUST be accepted. This includes `let`, `const` and `var` declarations, declarations with destructuring patterns, declarations inside nested functions, public and private class fields, and constructor assignments to `this.name` or `this.#name`.
- [[req:derived.export]] It is a compile error with code `derived_invalid_export` if a binding introduced by a derived declarator is exported, by an `export` declaration (`export const d = $derived(...)`, also `export let` in a component instance script), by an export specifier (`export { d }`) or by `export default d`. This applies to Svelte modules and to the instance and module scripts of components.
- [[req:derived.override.const]] It is a compile error with code `constant_assignment` if a binding introduced by a derived declarator of a `const` declaration is the target of an assignment or the operand of an update expression ([[ref:sec-scoping]]).

> NOTE: When an exported binding is both a derived variable and declared with `export let` in a component instance script, the reference reports `derived_invalid_export` rather than `legacy_export_invalid`. Which code is reported when several rules apply is otherwise implementation-defined ([[ref:sec-annex-e-04-state]]).

## Static semantics: warnings {#sec-derived-warnings}

- [[req:derived.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` for each read of a derived variable `v` (a reference that is not the left operand of an assignment nor the operand of an update expression) whose closest enclosing function is the closest enclosing function of the declaration of `v` (the top level of the script counts as one function), and that is not inside the argument of a `$derived` rune call. A reference inside a nested function (including the function passed to `$derived.by` or `$effect`), inside the derived expression of another derived declaration, or in the template outside any function MUST NOT cause the warning.

> NOTE: A read at the same function depth only sees the value at that moment; it does not track later changes. [[ref:state.warn.referenced-locally]] states the same rule for state variables.

## Static semantics: derived variables {#sec-derived-variables}

Every identifier bound by the pattern of a derived declarator is a **derived variable**. When the pattern is an `Identifier`, the variable is backed by one derived whose function is the derived function (or, for `$derived`, a function that evaluates the derived expression). When the pattern is a destructuring pattern, the declaration is treated as if it were rewritten by the following operation.

### DesugarDerivedDestructuring ( declarator ) {#sec-desugarderiveddestructuring}

```algorithm
DesugarDerivedDestructuring(declarator)
1. Let pattern be declarator.id and let call be declarator.init.
2. Let whole be a new derived whose function evaluates the derived expression of call (for $derived) or calls the derived function of call (for $derived.by).
3. For each identifier id bound by pattern, in source order, do
   a. Let path be the sequence of property accesses, iteration steps, rest collections and default values that pattern applies to obtain the value bound to id.
   b. Bind id to a new derived whose function performs Get(whole) and applies path to the result, as ECMAScript destructuring would.
4. Return unused.
```

- [[req:derived.destructure]] Each derived variable introduced by a destructuring derived declarator MUST be reactive: when the value of the derived expression changes, each variable has the value that ECMAScript destructuring of the new value would bind to it. Object and array patterns, nested patterns, default values and rest elements are supported. The derived expression (or derived function) is evaluated at most once per change of its dependencies, however many variables the pattern binds.
- [[req:derived.destructure.override]] A derived variable introduced by a destructuring declarator declared with `let` can be assigned ([[ref:sec-derived-override]]); the assignment affects only that variable.

> NOTE: When the derived expression of `$derived` is an `Identifier`, the reference creates no intermediate derived and each variable reads the identifier directly. The difference is not observable.

## Runtime semantics: client {#sec-derived-runtime-client}

### InitializeDerivedDeclarator ( declarator ) {#sec-initializederiveddeclarator}

```algorithm
InitializeDerivedDeclarator(declarator)
1. Let call be declarator.init.
2. If call is a rune call of $derived.by, then
   a. Let fn be ? Evaluate(call.arguments[0]).
3. Else,
   a. Let fn be a new function that, when called, returns ? Evaluate(call.arguments[0]) in the lexical environment of the declaration.
4. If declarator.id is an Identifier, then
   a. Let d be CreateDerived(fn).
   b. Bind declarator.id to d.
5. Else,
   a. Perform DesugarDerivedDestructuring(declarator), using fn as the function of whole.
6. Return unused.
```

A derived created by `CreateDerived` records its owner (the current effect, or null) and the current component context; the derived function is always called with that component context as the current one ([[ref:sec-reactivity]]).

- [[req:derived.lazy]] Creating a derived MUST NOT call its function. The function is called the first time the derived is read. A derived that is never read is never evaluated.

Evaluating a reference to a derived variable `v` backed by derived `d` performs `Get(d)` and returns its result. `Get(d)` brings `d` up to date as follows.

### EvaluateDerived ( d ) {#sec-evaluatederived}

```algorithm
EvaluateDerived(d)
1. If the owner of d is not null, the owner has been destroyed or is inert (paused, see PauseEffect), and d has been evaluated before, then
   a. Emit a runtime warning with code derived_inert.
   b. Return the current value of d.
2. If d is being evaluated (EvaluateDerived(d) is already on the execution stack), then
   a. In development mode, throw a runtime error with code derived_references_self.
   b. Otherwise, the behavior is implementation-defined, except that an exception MUST be thrown.
3. Destroy every effect that was created by the previous evaluation of d (see [[ref:sec-effects-in-deriveds]]).
4. Let previous be the current effect and set the current effect to the owner of d.
5. Make d the active reaction, with an empty list of new dependencies.
6. Let result be Call(d's function, undefined).
7. Restore the previous active reaction, and set the current effect to previous.
8. Replace the dependencies of d with the signals read by tracked reads during step 6, in the order of their first read.
9. If result is an abrupt completion, then
   a. Store result.[[Value]] as the error of d.
   b. Return unused.
10. If d has no current value, or IsStrictlyEqual(current value of d, result.[[Value]]) is false, then
   a. Set the value of d to result.[[Value]] and mark d as changed, so that reactions that depend on d are considered dirty.
11. Return unused.
```

`Get(d)` performs `EvaluateDerived(d)` if `d` has never been evaluated, or if at least one of its dependencies has changed since its last evaluation (checking dependencies that are themselves deriveds first brings them up to date, recursively). Otherwise it uses the memoized value. Then, if `d` holds an error, `Get(d)` throws that error; otherwise it returns the value of `d`.

- [[req:derived.memo]] A derived read several times without a change of any of its dependencies in between MUST be evaluated at most once.
- [[req:derived.lazy.recompute]] When a dependency of a derived changes, the derived MUST NOT be re-evaluated at the time of the write. It is re-evaluated when it is next read: by a reaction that runs during a flush, or by any other code.
- [[req:derived.read.current]] Reading a derived after writing one of its dependencies MUST return the value computed from the new values, even before any flush has happened.
- [[req:derived.deps.sync]] The dependencies of a derived are the reactive values (sources and deriveds) read synchronously during its most recent evaluation, including reads performed by functions that the derived function calls.
- [[req:derived.deps.dynamic]] A value that was read by an earlier evaluation of a derived but not by its most recent one MUST NOT be a dependency of the derived.
- [[req:derived.deps.untrack]] Values read inside `Untrack(fn)` (the `untrack` function of the `svelte` module) during the evaluation of a derived MUST NOT be dependencies of the derived.
- [[req:derived.deps.created-in-reaction]] When the component or module is compiled without `experimental.async` ([[ref:sec-async]]), a derived created during the execution of a reaction is not a dependency of that reaction, even if the reaction reads it. With `experimental.async`, reading it is a tracked read like any other.
- [[req:derived.equality]] When a derived is re-evaluated and its new value is strictly equal (IsStrictlyEqual) to its previous value, the derived MUST NOT be considered changed: reactions and deriveds that depend only on it are not re-run or re-evaluated. Consequently a derived whose value is `NaN` is changed on every re-evaluation, a new object is a change even if it is structurally equal to the previous one, and `+0` and `-0` are equal.
- [[req:derived.consistency]] A reaction that runs during a flush MUST observe values of all deriveds it reads that are consistent with the current values of their sources. A reaction that depends on several deriveds of the same source runs at most once per flush for one change of that source.
- [[req:derived.no-proxy]] The value of a derived MUST NOT be passed to `CreateStateProxy`. Mutating a plain object that a derived returned is not reactive; mutating a state proxy that a derived returned is reactive as specified by [[ref:sec-state-proxies]].
- [[req:derived.error]] If the function of a derived throws, reading the derived MUST throw the same value. The derived is not re-evaluated by later reads until one of the dependencies read before the exception changes.
- [[req:derived.self-reference]] A derived that reads itself, directly or through other deriveds, during its own evaluation MUST cause the read to throw. In development mode the thrown error MUST be a runtime error with code `derived_references_self`; otherwise the exception is implementation-defined.
- [[req:derived.inert]] Reading a derived whose owner has been destroyed, after the derived has been evaluated at least once, MUST return its last value without evaluating its function and MUST emit a runtime warning with code `derived_inert`.

> NOTE: The reference also emits `derived_inert` when the owner is not destroyed but paused while an outro transition runs, and the derived would have to be re-evaluated. Reading such a derived returns its stale value.

### Writes during the evaluation of a derived {#sec-derived-unsafe-mutation}

Every write performed while a derived is the active reaction is checked by `CheckStateMutation` ([[ref:sec-checkstatemutation]]).

- [[req:derived.unsafe-mutation]] Writing to a state variable, a state proxy or a derived that was not created during the current evaluation of a derived, while that derived is being evaluated, MUST throw a runtime error with code `state_unsafe_mutation`. This applies when the write is performed by a function that the derived function calls, and regardless of whether the derived is read by an effect, the template or other code.
- [[req:derived.unsafe-mutation.exceptions]] A write performed inside `Untrack(fn)` during the evaluation of a derived, and a write to state created during that evaluation, MUST NOT throw.

> NOTE: The rule only applies in runes mode. In a component in legacy mode, writes during the evaluation of a derived (for example a `$:` statement) are not checked ([[ref:sec-annex-b-legacy]]).

### Overriding a derived {#sec-derived-override}

A derived variable declared with `let` (and a derived field) can be assigned. An assignment `v = w` to a derived variable backed by `d` performs `AssignDerived(d, w)` and evaluates to `w`. A compound assignment or an update expression computes the new value from `Get(d)` as ECMAScript does and performs `AssignDerived(d, newValue)`.

### AssignDerived ( d, value ) {#sec-assignderived}

```algorithm
AssignDerived(d, value)
1. Perform CheckStateMutation(d).
2. If IsStrictlyEqual(value, current value of d) is true and d does not hold an error, return unused.
3. If d needs to be evaluated (it was never evaluated, or a dependency changed since its last evaluation), perform EvaluateDerived(d), so that its dependencies are known.
4. Set the value of d to value and mark d as changed.
5. Return unused.
```

The assigned value holds until a dependency of `d` (as determined by its most recent evaluation) changes; `d` is then re-evaluated at its next read, as for any change.

- [[req:derived.override]] Assigning a value to a derived variable declared with `let`, or to a derived field, MUST set the value of the derived to the assigned value, and reactions that depend on the derived MUST be notified as for a change. Assigning a value strictly equal to the current one notifies nothing.
- [[req:derived.override.reset]] After an assignment, the derived MUST be re-evaluated (discarding the assigned value) once one of its dependencies changes. This holds even if the derived had never been evaluated before the assignment.
- [[req:derived.override.update]] An update expression on a derived variable evaluates like an update expression on an ordinary variable holding the derived's value (postfix returns the old value, prefix the new one, BigInt values are incremented by `1n`) and assigns the new value with `AssignDerived`.

> EXAMPLE Optimistic UI
>
> ```svelte
> <script>
> 	let { post, like } = $props();
> 	let likes = $derived(post.likes);
>
> 	async function onclick() {
> 		likes += 1;
> 		try {
> 			await like();
> 		} catch {
> 			likes -= 1;
> 		}
> 	}
> </script>
>
> <button {onclick}>{likes}</button>
> ```

### Effects created by a derived {#sec-effects-in-deriveds}

The function of a derived may create effects (for example a class whose constructor calls `$effect`). While a derived is evaluated, the current effect is its owner, so such effects are children of the owner in the effect tree. They are also owned by the derived: they are destroyed when the derived is re-evaluated. If the owner of the derived is null, creating an effect throws `effect_in_unowned_derived` ([[ref:sec-validateeffectcreation]]).

- [[req:effect.owned-derived]] An effect created during the evaluation of a derived whose owner is not null MUST be created; it MUST be destroyed (its teardown function called) before the next evaluation of that derived.

### Derived fields {#sec-derived-fields}

A class field whose value is a rune call of `$derived` or `$derived.by`, or a constructor assignment `this.name = $derived(...)`, declares a **derived field** ([[ref:sec-state-fields]]). Each instance has its own derived, created when the field initializer (or constructor statement) is evaluated; for `$derived`, the derived expression is evaluated with `this` bound to the instance. Reading the field performs `Get` on the instance's derived; assigning it performs `AssignDerived`.

- [[req:derived.class-field]] Public and private derived fields, and derived fields declared by constructor assignment, MUST behave as derived variables of the instance: lazy, memoized, and reactive to the dependencies their expression reads.
- [[req:derived.class-field.override]] Assigning to a derived field MUST override its value as specified by [[ref:sec-derived-override]].

### Deriveds in Svelte modules {#sec-derived-modules}

- [[req:derived.module]] A derived declared in a Svelte module (`.svelte.js`, `.svelte.ts`) MUST behave as specified by this clause: lazy, memoized, and re-evaluated after its dependencies change. Its owner is the current effect when the declaration is evaluated (null for a declaration at the top level of the module).

## Runtime semantics: server {#sec-derived-runtime-server}

During server rendering there are no effects and no flushes. A derived declaration evaluates the derived function (or wraps the derived expression in a function) as on the client, and reading a derived variable returns the value its expression has at the time of the read.

- [[req:derived.server]] On the server, the value read from a derived variable or derived field MUST be the value that the client would read at the same point of component initialization: the value of the derived expression computed from the current values of the state it reads, unless a value has been assigned to the derived and none of its dependencies has been written since. In particular, the rendered HTML MUST be the same as the HTML the client renders initially. During the server rendering of a component, a derived whose dependencies were not written since its last evaluation is evaluated at most once.

> NOTE: The reference implementation deviates from this requirement in three ways. On the server, a derived created during rendering is evaluated at most once even if a state it reads is written afterwards (test `05-derived-effects/derived-read-then-dependency-write`); a derived that was assigned is never re-evaluated (test `derived-override-then-dependency-write`, acknowledged by a TODO comment in the server compiler); and assigning `undefined` or `null` to a derived is ignored (test `derived-override-undefined`). The client follows this document in all three cases, so the server HTML differs from the client HTML and hydration produces a mismatch. These tests are proposed expected failures.

> NOTE: A derived created on the server outside a component render (for example at the top level of a Svelte module) is re-evaluated at each read in the reference implementation. How many times the derived function is called on the server outside a render is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
