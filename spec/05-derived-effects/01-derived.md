---
id: sec-derived
title: Derived state
---

The runes `$derived` and `$derived.by` declare values that are computed from other reactive values. `$derived(expression)` is equivalent to `$derived.by(() => expression)`, except where this clause says otherwise.

## Syntax {#sec-derived-syntax}

A derived declaration has no grammar of its own. It is written with ECMAScript syntax and is matched by `@Program` ([[ref:sec-runes]]). The following forms are **derived declarations**:

- a `VariableDeclarator` whose initializer is a rune call of `$derived` or `$derived.by` (a **derived declarator**); its pattern may be an `Identifier`, an `ObjectPattern` or an `ArrayPattern`;
- a class field (`PropertyDefinition`) whose value is such a rune call, or an assignment `this.name = $derived(...)`, `this.#name = $derived(...)` or `this[literal] = $derived(...)` (a computed key that is a literal) that is an expression statement at the top level of a constructor body (a **derived field**, see [[ref:sec-derived-fields]]). The exact rule is `IsValidStateRunePlacement` ([[ref:sec-isvalidstateruneplacement]]).

The single argument of `$derived` is the **derived expression**. The single argument of `$derived.by` is the **derived function**; it is evaluated once, when the declaration is evaluated. It is not checked to be callable at that time ([[ref:derived.not-callable]]).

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
- [[req:derived.placement.invalid]] It is a compile error with code `state_invalid_placement` if `IsValidStateRunePlacement(call)` ([[ref:sec-isvalidstateruneplacement]]) is false for a rune call `call` of `$derived` or `$derived.by`. Examples: an expression statement `$derived(1);`, an argument `f($derived(1))`, an assignment to a variable `x = $derived(1)`, a static or computed class field, an assignment to a member of `this` outside the top level of a constructor body, a constructor assignment whose computed key is not a literal (for example a template literal, ``this[`t`] = $derived(1)``), and the declaration of a `{@const}` tag.
- [[req:derived.placement.valid]] A rune call of `$derived` or `$derived.by` for which `IsValidStateRunePlacement(call)` is true MUST be accepted. This includes `let`, `const` and `var` declarations, declarations with destructuring patterns, declarations inside nested functions, public and private class fields, and constructor assignments to `this.name`, `this.#name` or `this[literal]` (for example `this['x']` or `this[0]`).
- [[req:derived.export]] It is a compile error with code `derived_invalid_export` if a binding introduced by a derived declarator is exported by an `export` declaration (`export const d = $derived(...)`), in a Svelte module or in the instance or module script of a component (in a component instance script also `export let`), or by an export specifier (`export { d }`, `export { d as e }`) in a Svelte module or in the module script of a component. In a Svelte module, `export default d` is also a compile error with code `derived_invalid_export`. In a component, `export default d` is rejected with code `module_illegal_default_export` ([[ref:source.export.default-declaration]]), whatever the kind of `d`. The order of the export and the declaration in the source text makes no difference.
- [[req:derived.export.instance-specifier]] An export specifier of the instance script of a component whose local name is a derived variable, and whose exported name is not `default`, MUST be accepted. It defines a component export ([[ref:sec-components]]) whose value, each time it is read, is the current value of the derived (as by `Get`).
- [[req:derived.override.const]] It is a compile error with code `constant_assignment` if a binding introduced by a derived declarator of a `const` declaration is the target of an assignment or the operand of an update expression ([[ref:sec-scoping]]).
- [[req:derived.override.const-binding]] It is a compile error with code `constant_binding` if the expression of a `bind:` directive is a binding introduced by a derived declarator of a `const` declaration ([[ref:scope.assign.binding-const]]). A `bind:` directive whose expression is a derived variable declared with `let` (including one bound by a destructuring pattern) is accepted.

> NOTE: When an exported binding is both a derived variable and declared with `export let` in a component instance script, the reference reports `derived_invalid_export` rather than `legacy_export_invalid`. Likewise, `export { d as default }` in the module script of a component, where `d` is a derived variable, violates both this rule and [[ref:source.export.default-specifier]]; the reference reports `derived_invalid_export`. In the instance script, `export { d as default }` only violates [[ref:source.export.default-specifier]] and is rejected with `module_illegal_default_export`. Which code is reported when several rules apply is otherwise implementation-defined ([[ref:sec-annex-e-04-state]]).

> NOTE: The reference implementation (`svelte` 5.59.2) accepts a constructor assignment `return this.x = $derived(...)` (and `throw this.x = $derived(...)`), which `IsValidStateRunePlacement` rejects; see the note on [[ref:state.placement.constructor-return]]. This is a bug: the comment in the placement check names an `ExpressionStatement` as the parent of the assignment but the check does not test it, the class analysis registers only expression statements, and the internal signal object becomes the value of `this.x`. Both were introduced by sveltejs/svelte#15820 (commit d103adff9c). The test `05-derived-effects/derived-placement-constructor-return` is an expected failure of the reference implementation.

## Static semantics: warnings {#sec-derived-warnings}

- [[req:derived.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` for each read of a derived variable `v` (a reference that is not the left operand of an assignment nor the operand of an update expression) whose closest enclosing function is the closest enclosing function of the declaration of `v` (the top level of the script counts as one function; a class field initializer and a class static block are not functions for this purpose), and that is not inside the argument of a `$derived` or `$inspect` rune call. A reference inside a nested function (including the function passed to `$derived.by` or `$effect`), inside the derived expression of another derived declaration, inside the arguments of `$inspect(...)` ([[ref:sec-inspect-rune]]), inside the fallback value of a property in the destructuring pattern of a `$props()` declaration (as for state, [[ref:state.warn.referenced-locally-props-fallback]]), or in the template outside any function MUST NOT cause the warning, except as [[ref:decl.warn.referenced-locally]] says for the initializers of declaration tags and const tags. The local name of an export specifier is not a read. Whether a read that precedes the declaration of `v` in source order causes the warning is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]). Any other read at the same function depth warns, including reads of a variable bound by a destructuring derived declarator, reads in a class field initializer, and reads in the argument of another rune such as `$state(...)`, `$state.snapshot(...)` or `$effect.root(...)`.

> NOTE: The reference implementation does not warn for a derived that is declared and read in a function in the default value of a parameter (Annex F). It also accepts an export specifier or default export that precedes the declaration of the derived ([[ref:derived.export]]; Annex F). These are defects.

> NOTE: A read at the same function depth only sees the value at that moment; it does not track later changes. [[ref:state.warn.referenced-locally]] states the same rule for state variables.

## Static semantics: derived variables {#sec-derived-variables}

Every identifier bound by the pattern of a derived declarator is a **derived variable**. When the pattern is an `Identifier`, the variable is backed by one derived whose function is the derived function (or, for `$derived`, a function that evaluates the derived expression). When the pattern is a destructuring pattern, the declaration is treated as if it were rewritten by the following operation.

### DesugarDerivedDestructuring ( declarator ) {#sec-desugarderiveddestructuring}

```algorithm
DesugarDerivedDestructuring(declarator)
1. Let pattern be declarator.id and let call be declarator.init.
2. Let whole be a new derived whose function evaluates the derived expression of call (for $derived) or calls the derived function of call (for $derived.by).
3. Perform BindDerivedPattern(pattern, whole).
4. Return unused.
```

```algorithm
BindDerivedPattern(pattern, source)
1. If pattern is an ArrayPattern, then
   a. Let list be a new derived whose function performs Get(source) and returns either the value itself, if it is an Array, or a new list of the values that ECMAScript array destructuring obtains from it with pattern: it gets an iterator from the value once and performs as many iteration steps as pattern has elements, or iterates until the iterator is done if pattern has a rest element, then closes the iterator if it is not done.
   b. For each element e of pattern, at index i, do
      i. If e is a RestElement, let f be a function that performs Get(list) and returns a new array of the values at index i and after.
      ii. Otherwise, let f be a function that performs Get(list) and returns the value at index i, replaced by the default value of e (evaluated when f is called) if that value is undefined and e has a default value.
      iii. If the target of e is an Identifier id, bind id to a new derived whose function is f.
      iv. Else, perform BindDerivedPattern(target of e, a new derived whose function is f).
2. Else (pattern is an ObjectPattern),
   a. For each property or rest element p of pattern, in source order, do
      i. Let f be a function that performs Get(source) and applies p to the result as ECMAScript object destructuring would (a property access with its default value, or the collection of the remaining own enumerable properties for a rest element).
      ii. If the target of p is an Identifier id, bind id to a new derived whose function is f.
      iii. Else, perform BindDerivedPattern(target of p, a new derived whose function is f).
3. Return unused.
```

- [[req:derived.destructure]] Each derived variable introduced by a destructuring derived declarator MUST be reactive: when the value of the derived expression changes, each variable has the value that ECMAScript destructuring of the new value would bind to it. Object and array patterns, nested patterns, default values and rest elements are supported. The derived expression (or derived function) is evaluated at most once per change of its dependencies, however many variables the pattern binds. So is the default value of a nested pattern, and a rest element does not read the values of the properties that the pattern names.
- [[req:derived.destructure.iterable]] For an array pattern, the value of the derived expression MUST be iterated at most once per evaluation, however many variables the pattern binds, and is not iterated again after an evaluation that returns the same object: with a one-shot iterator such as a generator object, the variables receive consecutive values produced by that iterator.
- [[req:derived.destructure.override]] A derived variable introduced by a destructuring declarator declared with `let` can be assigned ([[ref:sec-derived-override]]); the assignment affects only that variable and the variables whose default values read it (`b` in `let { a, b = a + 1 } = $derived(o)`, while `o.b` is `undefined`).

> NOTE: The reference implementation evaluates the default value of a nested object pattern once for every variable of that pattern, so the variables can come from different objects. For the rest element of an object pattern, it reads all properties of a state proxy, also those that the pattern names, so a write to one of them makes a new rest object and runs the effects that read it. Both are defects ([[ref:sec-annex-f-destructure-nested-default]], [[ref:sec-annex-f-destructure-rest-excluded]]).

> NOTE: The reference implementation reads the elements of an `Array` value directly instead of iterating it, and accepts a non-iterable array-like value (an object with a `length` property), which ECMAScript array destructuring rejects with a `TypeError`. The result of destructuring a non-iterable value with an array pattern is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).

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
   b. If experimental async mode is off, ActiveReaction is not null, and ActiveReaction is a derived or is running, append d to the owned sources of the running reaction ([[ref:sec-reactivity-owned-sources]]).
   c. Bind declarator.id to d.
5. Else,
   a. Perform DesugarDerivedDestructuring(declarator), using fn as the function of whole.
6. Return unused.
```

A derived created by `CreateDerived` records its owner (the current effect, or null) and the current component context; the derived function is always called with that component context as the current one ([[ref:sec-reactivity]]).

- [[req:derived.component-context]] The derived function of a derived created during the initialization of a component MUST be called with the context of that component as the current component context, whenever the derived is evaluated: `getContext` in the derived function returns the value set by an ancestor component, even when the derived is first evaluated in an event handler after initialization.
- [[req:derived.lazy.expression]] The derived expression of `$derived` (all of it, including the callee of a call expression) MUST be evaluated only when the derived function is called, in the lexical environment of the declaration, as if it were the body of an arrow function created at the declaration (step 3 of InitializeDerivedDeclarator). In particular, `let d = $derived(f())` calls the function that `f` refers to when `d` is evaluated, not the one it referred to when the declaration was evaluated, and does not throw a `ReferenceError` when `f` is a `let` or `const` binding that is initialized after the declaration but before the first read.

> NOTE: The reference implementation (`svelte` 5.59.2) compiles `$derived(f())`, where `f` is an identifier and the call has no arguments, to `CreateDerived(f)`: the value of `f` is read when the declaration is evaluated, on the client and on the server. A later reassignment of `f` is ignored, and when `f` is declared later with `let` or `const` the declaration throws a `ReferenceError`. The same holds for derived fields (`x = $derived(f())` and constructor assignments): the evaluation of the field initializer reads `f`. This is a bug: the compiler's `unthunk` optimization, which turns `() => f()` into `f`, changes the semantics of the thunk when the binding of `f` can change or is not yet initialized. The same optimization caused sveltejs/svelte#17404 for template expressions, which sveltejs/svelte#17938 (commit 32a48ed17) fixed by no longer using it there; derived declarations (client `VariableDeclaration.js` and `CallExpression.js`, server `VariableDeclaration.js`, `PropertyDefinition.js` and `CallExpression.js`) still use it. The tests `05-derived-effects/derived-expression-callee-lazy`, `05-derived-effects/derived-expression-callee-tdz` and `05-derived-effects/derived-expression-callee-lazy-class-field` are expected failures of the reference implementation.

- [[req:derived.not-callable]] A `$derived.by` declaration whose argument does not evaluate to a callable value MUST NOT throw. Each evaluation of the derived then completes abruptly with the `TypeError` thrown by Call in step 6 of UpdateReaction ([[ref:sec-updatereaction]]), which is handled as any exception of a derived function ([[ref:derived.error]]).
- [[req:derived.lazy]] Creating a derived MUST NOT call its function. The function is called the first time the derived is read, or assigned if that happens before ([[ref:sec-assignderived]], step 2). A derived that is never read nor assigned is never evaluated.

Evaluating a reference to a derived variable `v` backed by derived `d` performs `Get(d)` and returns its result. `Get(d)` brings `d` up to date as follows.

### Evaluating a derived {#sec-evaluatederived}

A derived is evaluated by ExecuteDerived ([[ref:sec-executederived]]), which the reactivity model performs through Get ([[ref:sec-get]]) and UpdateDerived ([[ref:sec-updatederived]]). In terms of the rune, an evaluation of `d`:

- emits `derived_inert` and returns the current value of `d`, without calling its function, when `d` has been evaluated before and its owner has been destroyed or is inert, unless a teardown function is running (step 2 of ExecuteDerived);
- throws `derived_references_self` in development mode when `d` is read while it is being evaluated (step 3 of ExecuteDerived); outside development mode the behavior is implementation-defined, except that an exception is thrown;
- destroys the effects created by the previous evaluation of `d` ([[ref:sec-effects-in-deriveds]]) and calls the function of `d` with the owner of `d` as the current effect and `d` as the active reaction (UpdateReaction, [[ref:sec-updatereaction]]);
- replaces the dependencies of `d` with the signals read by tracked reads during the call, in the order of their first read (CommitDependencies, [[ref:sec-commitdependencies]]);
- stores the result as the value of `d` if it is not equal to the current value, or stores an exception of the function as the error of `d` unless an error boundary handles it ([[ref:sec-setderivedvalue]], [[ref:reactivity.error.derived-boundary]]).

`Get(d)` evaluates `d` if `d` has never been evaluated, or if at least one of its dependencies has changed since its last evaluation (checking dependencies that are themselves deriveds first brings them up to date, recursively). Otherwise it uses the memoized value. Then, if `d` holds an error, `Get(d)` throws that error; otherwise it returns the value of `d`.

- [[req:derived.memo]] A derived read several times without a change of any of its dependencies in between MUST be evaluated at most once, except for the evaluations that [[ref:reactivity.derived.memo]] excepts: those of a teardown that sees earlier values, and the one that follows a disconnection that aborted the signal of a run of the derived.
- [[req:derived.lazy.recompute]] When a dependency of a derived changes, the derived MUST NOT be re-evaluated at the time of the write. It is re-evaluated when it is next read: by a reaction that runs during a flush, or by any other code.
- [[req:derived.read.current]] Reading a derived after writing one of its dependencies MUST return the value computed from the new values, even before any flush has happened. When that value is strictly equal to the previous value but not the same value (`-0` for `+0`, or the reverse), the read returns the previous value ([[ref:derived.equality]], [[ref:reactivity.equality.signed-zero-derived]]). If bringing a dependency up to date to check it throws (step 4.a.i of [[ref:sec-isdirty]]: the dependency is a derived with an owner, no error boundary handles its exception, and no earlier dependency has changed), the read throws that exception without evaluating the function, even if the function would catch it; the next read evaluates the function.
- [[req:derived.deps.sync]] The dependencies of a derived are the reactive values (sources and deriveds) read synchronously during its most recent evaluation, including reads performed by functions that the derived function calls.
- [[req:derived.deps.dynamic]] A value that was read by an earlier evaluation of a derived but not by its most recent one MUST NOT be a dependency of the derived.
- [[req:derived.deps.untrack]] Values read inside `Untrack(fn)` (the `untrack` function of the `svelte` module) during the evaluation of a derived MUST NOT be dependencies of the derived.
- [[req:derived.deps.created-in-reaction]] When the component or module is compiled without `experimental.async` ([[ref:sec-async]]), a derived created during the execution of a reaction is not a dependency of that reaction, even if the reaction reads it. With `experimental.async`, reading it is a tracked read like any other. Whether that holds for a module compiled with the option in a program that has loaded no component compiled with it is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
- [[req:derived.equality]] When a derived is re-evaluated and its new value is strictly equal (IsStrictlyEqual) to its previous value, the derived MUST NOT be considered changed: reactions and deriveds that depend only on it are not re-run or re-evaluated. Consequently a derived whose value is `NaN` is changed on every re-evaluation, a new object is a change even if it is structurally equal to the previous one, and `+0` and `-0` are equal.
- [[req:derived.consistency]] A reaction that runs during a flush MUST observe values of all deriveds it reads that are consistent with the current values of their sources. A reaction that depends on several deriveds of the same source runs at most once per flush for one change of that source; changes that effects and teardown functions make during the flush are further changes ([[ref:effect.self-invalidation]], [[ref:effect.order.rounds]]).
- [[req:derived.no-proxy]] The value of a derived MUST NOT be passed to `CreateStateProxy`. Mutating a plain object that a derived returned is not reactive; mutating a state proxy that a derived returned is reactive as specified by [[ref:sec-state-proxies]].
- [[req:derived.error]] If the function of a derived throws, and the exception is not handled by an error boundary ([[ref:derived.error.boundary]]), reading the derived MUST throw the same value. The derived is not re-evaluated by later reads until one of the dependencies read before the exception changes.
- [[req:derived.error.boundary]] If the function of a derived throws, the owner of the derived is not null and has completed its first run or is a user effect (step 3 of [[ref:sec-handleerror]]), and an error boundary among the ancestors of the owner handles the exception ([[ref:reactivity.error.derived-boundary]]), the read that caused the evaluation MUST NOT throw; it returns `undefined`, which becomes the value of the derived. This holds even when the reader catches exceptions, for example in an event handler. If the owner is null (for example for a derived declared at the top level of a Svelte module), or has not completed its first run and is not a user effect (for example when the derived is read during the initialization of the component that declares it), the exception is not passed to a boundary and the read MUST throw it ([[ref:derived.error]]), even when the reader is inside an error boundary.
- [[req:derived.self-reference]] A derived that reads itself, directly or through other deriveds, during its own evaluation MUST cause the read to throw, except when the evaluation has destroyed the owner of the derived and the derived had been evaluated before: the read then returns the last value and emits `derived_inert` ([[ref:derived.inert]]). In development mode on the client the thrown error MUST be a runtime error with code `derived_references_self` ([[ref:reactivity.derived.self-reference]]); otherwise (outside development mode, and on the server) the exception is implementation-defined, and so is which of the nested reads throws it if the function catches exceptions. What later reads of a derived return or throw after its function caught the exception of its own read is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
- [[req:derived.inert]] Reading a derived whose owner has been destroyed, after the derived has been evaluated at least once (a derived first evaluated after the destruction is covered by [[ref:derived.inert.unevaluated]]), when one of its dependencies has changed since its last evaluation, MUST return its last value without evaluating its function and MUST emit a runtime warning with code `derived_inert` ([[ref:reactivity.derived.inert]]). While an effect depends on the derived, only the first read (or check by a flush) after each write to a source on which the derived depends emits the warning (step 2.b of [[ref:sec-executederived]]). If bringing a dependency up to date to check it throws, the read throws that exception instead ([[ref:derived.read.current]]). A read with no such change returns the memoized value and MUST NOT emit the warning, except when a disconnection aborted the signal of the last run of the derived ([[ref:reactivity.abort.disconnect]]): the derived then needs a new evaluation, so a read returns the last value and emits the warning ([[ref:reactivity.derived.inert]]).
- [[req:derived.inert.unevaluated]] A derived that is read for the first time after its owner has been destroyed MUST be evaluated by that read. (A read by a teardown function stores nothing, [[ref:sec-teardownvalue]]: it is not counted as the first read here.) The reads performed by that evaluation are not tracked, so the derived has no dependencies: later reads return the value of that evaluation without evaluating the function again and without emitting `derived_inert`, even after a write to a value the function read.
- [[req:derived.inert.paused]] The rule of [[ref:derived.inert]] also applies while the owner of the derived is paused by an outro transition ([[ref:sec-transitions]]) and not yet destroyed: a read, after a dependency changed, returns the last value without evaluating the function and emits `derived_inert`; a read with no such change returns the memoized value without the warning.
- [[req:derived.inert.teardown]] While a teardown function is being called ([[ref:sec-runteardown]]), a derived whose owner has been destroyed is brought up to date like any other derived: its function is evaluated if a dependency changed, and no `derived_inert` warning is emitted.

> NOTE: In the reference implementation, a derived whose first evaluation happened outside any reaction and threw is not subscribed to its dependencies when an effect reads it later, so its exception stays. The same holds for a derived that was evaluated outside any reaction and throws when an effect first reads it. These are defects, corrected on main ([[ref:sec-annex-f-derived-error-connect]]).

### Writes during the evaluation of a derived {#sec-derived-unsafe-mutation}

Every write performed while a derived is the active reaction is checked by `CheckMutation` ([[ref:sec-checkmutation]]).

- [[req:derived.unsafe-mutation]] Writing to a state variable, a state proxy or a derived that was not created during the current evaluation of a derived, while that derived is the active reaction, MUST throw a runtime error with code `state_unsafe_mutation`. This applies when the write is performed by a function that the derived function calls, and regardless of whether the derived is read by an effect, the template or other code.
- [[req:derived.unsafe-mutation.exceptions]] A write performed inside `Untrack(fn)` during the evaluation of a derived, and a write to state created during that evaluation, MUST NOT throw. Neither does a write performed while an effect created during the evaluation is running synchronously (the function of a `$effect.pre`, or the function of a `$effect.root`, during which the derived is not the active reaction).

> NOTE: The rule only applies in runes mode. In a component in legacy mode, writes during the evaluation of a derived (for example a `$:` statement) are not checked ([[ref:sec-annex-b-legacy]]).

### Overriding a derived {#sec-derived-override}

A derived variable declared with `let` (and a derived field) can be assigned. An assignment `v = w` to a derived variable backed by `d` performs `AssignDerived(d, w)` and evaluates to `w`. A compound assignment or an update expression computes the new value from `Get(d)` as ECMAScript does and performs `AssignDerived(d, newValue)`.

### AssignDerived ( d, value ) {#sec-assignderived}

```algorithm
AssignDerived(d, value)
1. Perform CheckMutation(d).
2. If d needs to be evaluated (it was never evaluated, or a dependency changed since its last evaluation), evaluate d ([[ref:sec-evaluatederived]]), so that its dependencies are known and its value is up to date. An exception of this evaluation becomes the error that d holds ([[ref:reactivity.derived.error-value]]); neither it nor an exception thrown while a dependency is brought up to date leaves this step.
3. If IsStrictlyEqual(value, current value of d) is true and d does not hold an error, return unused.
4. Set the value of d to value and mark d as changed.
5. Return unused.
```

- [[req:derived.override.stale]] Assigning a value to a derived one of whose dependencies has changed since its last evaluation MUST override it with the assigned value, even when that value is strictly equal to the value the derived had before the change.

> NOTE: The reference implementation (`svelte` 5.59.2) performs step 3 before step 2: it compares the assigned value with the stale memoized value. When they are equal, the assignment is discarded and the next read re-evaluates the derived and returns the computed value instead of the assigned one (for `let d = $derived(n)` with `n` equal to 5, `n = 6; d = 5;` then reads 6). This is a bug: the evaluation of a dirty derived on assignment, introduced by sveltejs/svelte#15592 (commit 966ccfbe74) so that assignments hold, is placed after the equality check. It is reported in sveltejs/svelte#19057, with a proposed fix in sveltejs/svelte#19059. The test `05-derived-effects/derived-override-stale-equal` is an expected failure of the reference implementation.

The assigned value holds until a dependency of `d` (as determined by its most recent evaluation) changes; `d` is then re-evaluated at its next read, as for any change.

- [[req:derived.override]] Assigning a value to a derived variable declared with `let`, or to a derived field, MUST set the value of the derived to the assigned value, and reactions that depend on the derived MUST be notified as for a change. Assigning a value strictly equal to the current (up-to-date) one notifies nothing. When the derived has to be evaluated for the assignment (step 2 of [[ref:sec-assignderived]]) and this evaluation throws, the assignment MUST NOT throw that exception, and MUST set the value. An assignment with the operator `&&=`, `||=` or `??=` evaluates its right operand only when ECMAScript would, and performs `AssignDerived` also when it short-circuits, as [[ref:state.decl.logical-assignment]] specifies for a state variable: the value assigned is then the current one, which is a change only if it is `NaN`, and CheckMutation is still performed.
- [[req:derived.override.binding]] A write performed by a `bind:` directive whose expression is a derived variable declared with `let` performs `AssignDerived` ([[ref:sec-bind-directive]]): the bound value overrides the derived until one of its dependencies changes, and the binding then reflects the re-evaluated value.
- [[req:derived.override.reset]] After an assignment, the derived MUST be re-evaluated (discarding the assigned value) once one of its dependencies changes. This holds even if the derived had never been evaluated before the assignment.
- [[req:derived.override.update]] An update expression on a derived variable evaluates like an update expression on an ordinary variable holding the derived's value (postfix returns the old value, prefix the new one, BigInt values are incremented by `1n`) and assigns the new value with `AssignDerived`.

> NOTE: The reference implementation performs step 2 of AssignDerived only for a derived marked as dirty that holds no assigned value. A derived that no reaction depends on, whose change came through another derived, or that was assigned before keeps the dependencies of its old evaluation, and a change of a dependency that it has now does not reset the value. This is a defect (Annex F).

> NOTE: In the reference implementation, an exception of the evaluation in step 2 leaves the assignment, and the assigned value is lost, if the derived has an owner. This is a defect ([[ref:sec-annex-f-derived-override-throws]]); the test `05-derived-effects/derived-override-evaluation-throws` is an expected failure.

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

The function of a derived may create effects (for example a class whose constructor calls `$effect`). While a derived is evaluated, the current effect is its owner, so such effects are children of the owner in the effect tree. Effects of kind `user` and `pre` created this way are also owned by the derived: they are destroyed when the derived is re-evaluated. If the owner of the derived is null, creating such an effect throws `effect_in_unowned_derived` ([[ref:sec-validateeffectcreation]]). Effect roots are excluded from both rules ([[ref:effect.root.in-derived]]).

- [[req:effect.owned-derived]] An effect created during the evaluation of a derived whose owner is not null MUST be created; it MUST be destroyed (its teardown function called) before the next evaluation of that derived.

A derived that no reaction reads any more is **disconnected** ([[ref:sec-reactivity-connection]]); it is connected again when a reaction reads it. The effects owned by a derived follow these transitions:

- [[req:effect.owned-derived.disconnect]] When a derived that owns effects becomes disconnected, each owned effect that has a teardown function MUST have that teardown function called and its child effects destroyed, and it MUST stop tracking its dependencies: it does not run while the derived stays disconnected, whatever is written. The effect remains owned by the derived. The order in which the teardown function of the owned effect and the teardown functions of its child effects are called is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
- [[req:effect.owned-derived.disconnect.no-teardown]] An owned effect that has no teardown function MUST be left unchanged when its derived becomes disconnected: it keeps its dependencies and runs again (in a flush) when one of them changes, while the derived is disconnected.
- [[req:effect.owned-derived.reconnect]] When such a derived is connected again and does not need to be re-evaluated, each owned effect whose teardown function was called on disconnection MUST run its effect function again (as by RunEffect, [[ref:sec-runeffect]]), without the derived function being called. That run tracks its dependencies as any run of an effect: a later change of a value it read re-runs the effect, calling the teardown function it returned. If the derived needs to be re-evaluated, the owned effects are destroyed (their teardown functions, already called on disconnection, are not called again) and new ones are created by the evaluation, as for any re-evaluation.

> NOTE: The reference implementation (`svelte` 5.59.2) does not track the dependencies of the run of an owned effect performed on reconnection when that run reads the same values, in the same order, as the run before the disconnection: `freeze_derived_effects` removes the effect from the reactions of its dependencies but keeps its list of dependencies, and the run on reconnection (`unfreeze_derived_effects`, which calls `update_effect`) takes the fast path of `update_dependencies` that re-registers only new dependencies. The effect then never runs again when those values change. This was introduced with the freezing of owned effects by sveltejs/svelte#17682 (commit 4eee2f7c9) and is still present on `main` (b3d8f3e68). The test `05-derived-effects/effect-owned-derived-reconnect-tracks` is an expected failure of the reference implementation.

> NOTE: The reference implementation also violates these rules in three less common cases ([[ref:sec-annex-f-owned-effect-same-flush]], [[ref:sec-annex-f-owned-effect-resume-all]], [[ref:sec-annex-f-owned-effect-nested-evaluation]]): an owned effect that is already scheduled when its derived is disconnected still runs in that flush; connecting a derived also runs owned effects with a teardown function that were not suspended; and the effects of an evaluation that is nested in the destruction of the owned effects are not destroyed before the next evaluation.

### Derived fields {#sec-derived-fields}

A class field whose value is a rune call of `$derived` or `$derived.by`, or a constructor assignment `this.name = $derived(...)`, declares a **derived field** ([[ref:sec-state-fields]]). Each instance has its own derived, created when the field initializer (or constructor statement) is evaluated; for `$derived`, the derived expression is evaluated with `this` bound to the instance. Reading the field performs `Get` on the instance's derived; assigning it performs `AssignDerived`.

- [[req:derived.class-field]] Public and private derived fields, and derived fields declared by constructor assignment, MUST behave as derived variables of the instance: lazy, memoized, and reactive to the dependencies their expression reads.
- [[req:derived.class-field.override]] Assigning to a derived field MUST override its value as specified by [[ref:sec-derived-override]].

### Deriveds in Svelte modules {#sec-derived-modules}

- [[req:derived.module]] A derived declared in a Svelte module (`.svelte.js`, `.svelte.ts`) MUST behave as specified by this clause: lazy, memoized, and re-evaluated after its dependencies change. Its owner is the current effect when the declaration is evaluated (null for a declaration at the top level of the module).

## Runtime semantics: server {#sec-derived-runtime-server}

During server rendering there are no effects, no flushes and no dependency tracking. A derived declaration evaluates the derived function (or wraps the derived expression in a function) as on the client. The requirements of [[ref:sec-derived-runtime-client]] about changes of dependencies, including [[ref:derived.lazy.recompute]], [[ref:derived.read.current]] and [[ref:derived.override.reset]], do not apply to the server; this clause applies instead.

- [[req:derived.server]] On the server, the first read of a derived variable or derived field to which no value has been assigned MUST evaluate the derived expression (or derived function) with the values that the state it reads has at that time, and return the result. A derived that is never read is not evaluated.
- [[req:derived.server.memo]] A derived created during the server rendering of a component MUST be evaluated at most once: after an evaluation that completes normally, later reads return the same value, even if a state that the derived reads has been written since.
- [[req:derived.server.error]] On the server, if the function of a derived throws, the read that evaluated it MUST throw the same value, and later reads that are not preceded by an assignment MUST throw as well while the values the function reads are unchanged. Whether the function is called again by later reads is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
- [[req:derived.server.override]] Assigning a value, including `undefined` or `null`, to a derived created during the server rendering of a component MUST set the value returned by later reads of that derived, until it is assigned again. Writing a state that the derived reads does not discard the assigned value.
- [[req:derived.server.outside-render]] On the server, reading a derived that was created outside the rendering of a component (for example at the top level of a Svelte module), and to which no value has been assigned, MUST return the value of its expression computed from the current values of the state it reads.

> NOTE: On the server, the reference implementation does not transform a derived in a default value of a snippet parameter or of the context pattern of an each block, so the value is an internal function there. This is a defect ([[ref:sec-annex-f-server-pattern-defaults]]).

> NOTE: The server does not track dependencies by design; the values that a derived reads are not expected to change during a render (sveltejs/svelte#15964, sveltejs/svelte#17674). A component that writes a dependency of a derived after reading or assigning the derived during its initialization can therefore render different values on the server and on the client. For an assigned derived created outside a render, the reference implementation has the same limitation, which a TODO comment in its server compiler acknowledges; see [[ref:sec-annex-e-05-derived-effects]].

> NOTE: The reference implementation (`svelte` 5.59.2) ignores an assignment of `undefined` or `null` to a derived on the server: the read is compiled to `updated_value ?? get_value()`. This is a bug, introduced for variables by sveltejs/svelte#17674 (commit 09c4cb5084), which states that it preserves the previous behavior of deriveds as ordinary variables; before it, the assignment was effective. For class fields it dates from sveltejs/svelte#15964 (commit ac046df40). The tests `05-derived-effects/derived-override-undefined` and `05-derived-effects/derived-override-null` are expected failures of the reference implementation on the server.

> NOTE: On the server, the reference implementation compiles a derived field declared by a constructor assignment with a literal key (`this['x'] = $derived(...)`) into an accessor pair backed by a private field, but leaves the constructor assignment unchanged, so the assignment calls the setter, which calls the still undefined private field and throws a `TypeError`. The client handles this form correctly. This is a bug in `svelte` 5.59.2: literal keys are supported by sveltejs/svelte#15820 (commit d103adff9c), and the server transform handled them until sveltejs/svelte#16051 (commit b5fcd112c6) excluded computed members, which made the remaining handling of literal keys unreachable. The test `05-derived-effects/derived-field-literal-key-server` is an expected failure of the reference implementation.

> NOTE: A derived created on the server outside a component render is re-evaluated at each read in the reference implementation (sveltejs/svelte#17674). How many times the derived function is called on the server outside a render, and whether a value assigned to such a derived survives a later write to a state it reads, are implementation-defined ([[ref:sec-annex-e-05-derived-effects]]).
