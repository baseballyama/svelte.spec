---
id: sec-state-declarations
title: The $state and $state.raw runes
---

`$state(initial)` and `$state.raw(initial)` declare reactive state. They may be used as the initializer of a variable declaration, and as the value of a class field ([[ref:sec-state-fields]]). This clause specifies their placement, state variables, and the warnings related to state variables.

## Static semantics: placement {#sec-state-placement}

The rules of this sub-clause apply to every rune call of a state creation rune (`$state`, `$state.raw`, `$derived`, `$derived.by`) in a component in runes mode or in a Svelte module. Let `call` be the rune call and `parent` its parent node, after removal of TypeScript-only syntax.

### IsValidStateRunePlacement ( call ) {#sec-isvalidstateruneplacement}

```algorithm
IsValidStateRunePlacement(call)
1. Let parent be the parent node of call.
2. If parent is a VariableDeclarator whose init is call, then
   a. If the VariableDeclaration containing parent is the declaration of a `{@const}` tag, return false.
   b. Return true.
3. If parent is a PropertyDefinition (a class field) whose value is call, then
   a. If parent is static, return false.
   b. If parent is computed, return false.
   c. Return true.
4. If parent is an AssignmentExpression whose right is call, then
   a. If parent.operator is not "=", return false.
   b. Let left be parent.left.
   c. If left is not a MemberExpression whose object is a ThisExpression, return false.
   d. If left.property is not a non-computed Identifier, a PrivateIdentifier, or a computed Literal, return false.
   e. If parent is not the expression of an ExpressionStatement that is an element of the body of the FunctionExpression of a MethodDefinition whose kind is "constructor", return false.
   f. Return true.
5. Return false.
```

- [[req:state.placement.valid]] A rune call of `$state` or `$state.raw` for which `IsValidStateRunePlacement(call)` is true MUST be accepted. This includes `let`, `const` and `var` declarations, declarations with a destructuring pattern, declarations in nested functions and blocks, and the initializer of a `for` statement.
- [[req:state.placement.invalid]] It is a compile error with code `state_invalid_placement` if `IsValidStateRunePlacement(call)` is false for a rune call of `$state` or `$state.raw`. Examples: an expression statement `$state(0);`, an argument `f($state(0))`, an operand `c ? $state(0) : 1`, a property value `{ a: $state(0) }`, an assignment to a variable `x = $state(0)`, a default value `function f(a = $state(0)) {}`, an element of an array literal, and a template expression `{$state(0)}`.
- [[req:state.placement.const-tag]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the initializer of the declaration of a `{@const}` tag ([[ref:sec-const-tag]]).
- [[req:state.placement.optional-call]] An optional call `$state?.(0)` is not a rune call; when used as a variable initializer it is a compile error with code `state_invalid_placement`.
- [[req:state.placement.constructor-return]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the right operand of an assignment to a member of `this` in a constructor, and that assignment is not the expression of an expression statement of the constructor body (for example `return this.x = $state(0);`, or `this.x = $state(0), this.y = 1;`).

> NOTE: The reference implementation accepts `return this.x = $state(0);` in a constructor: its placement check looks only at the depth of the assignment in the constructor, not at the kind of the enclosing statement, while the class analysis only registers state fields declared by expression statements. The field is then not a state field and the internal source object leaks into the program as the value of `this.x`. This document requires the compile error; the test `04-state/placement-constructor-return` is an expected failure of the reference implementation.

The placement rules for class fields and constructor assignments are further specified in [[ref:sec-state-fields]].

## Static semantics: state variables {#sec-state-variables}

Let `d` be a `VariableDeclarator` whose init is a rune call of `$state` or `$state.raw`. Every identifier bound by the pattern of `d` ([[ref:sec-scoping]]) is a **state variable**. If the rune is `$state.raw`, it is a **raw state variable**. Each state variable is backed by its own source.

The **initial argument** of `d` is the first argument of the rune call, or `undefined` if there is none.

## Static semantics: warnings {#sec-state-warnings}

### IsStaticallyNonProxyable ( expression, scope ) {#sec-isstaticallynonproxyable}

```algorithm
IsStaticallyNonProxyable(expression, scope)
1. If expression is absent, return true.
2. If expression is a Literal, a TemplateLiteral, an ArrowFunctionExpression, a FunctionExpression, a UnaryExpression or a BinaryExpression, return true.
3. If expression is the Identifier `undefined`, return true.
4. If expression is an Identifier and scope is not null, then
   a. Let binding be the binding of expression in scope, or null.
   b. If binding is not null, binding is never reassigned, and the initial value of binding is an expression (not a function declaration, class declaration, import, each block item or snippet), return IsStaticallyNonProxyable(that expression, null).
5. Return false.
```

A state variable `v` declared with `$state` is **locally referenceable** if it is reassigned anywhere, or if its rune call has exactly one argument, that argument is not a spread element, and `IsStaticallyNonProxyable(argument, scope)` is true. A raw state variable is always locally referenceable.

- [[req:state.warn.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` for each reference to a locally referenceable state variable `v` that reads `v` (it is not the left operand of an assignment nor the operand of an update expression), that is not the declaration of `v` itself, and whose closest enclosing function is the same as the closest enclosing function of the declaration of `v` (the top level of the script counts as one function). Examples: `let count = $state(0); console.log(count);`, `let a = $state(0); let b = $state(a);`.
- [[req:state.warn.referenced-locally-closure]] A reference inside a nested function (including an arrow function in the template, an event handler, or the function passed to `$derived.by` or `$effect`), and a reference in the template outside any function, MUST NOT cause `state_referenced_locally`.
- [[req:state.warn.referenced-locally-object]] A reference to a state variable that is never reassigned and whose argument is not statically non-proxyable (for example `$state({})`, `$state([])`, `$state(f())`), or whose rune call has no argument, MUST NOT cause `state_referenced_locally`.

The same warning applies to references to deriveds and props ([[ref:sec-derived]], [[ref:sec-props-rune]]). A reference that is the argument of `$derived(...)` is treated as inside a nested function.

A **plain variable** is a variable that is declared with `let` or `var` without a rune and is not a prop, an import, a function, a class or a template declaration.

- [[req:state.warn.non-reactive-update]] In a component in runes mode, the compiler MUST emit a warning with code `non_reactive_update` for a plain variable declared at the top level of the instance script or of the module script that is reassigned somewhere and is referenced in the template outside any function. The warning is emitted at most once per variable.
- [[req:state.warn.non-reactive-update-bind-this]] A reference that is the target of `bind:this` MUST NOT cause `non_reactive_update`, unless the element or component with that directive is inside an `{#if}`, `{#each}`, `{#await}` or `{#key}` block.
- [[req:state.warn.non-reactive-update-handler]] A plain variable that is reassigned and referenced only inside functions (for example inside an event handler) MUST NOT cause `non_reactive_update`.

## Runtime semantics: client {#sec-state-runtime-client}

### InitializeStateDeclarator ( d ) {#sec-initializestatedeclarator}

```algorithm
InitializeStateDeclarator(d)
1. Let rune be the rune of the init of d ($state or $state.raw).
2. Let value be ? Evaluate(the initial argument of d).
3. If d.id is an Identifier, then
   a. Perform InitializeStateVariable(d.id, value, rune).
4. Else,
   a. Perform the ECMAScript destructuring of value by the pattern d.id (BindingInitialization), except that, instead of initializing each bound identifier id with a value v, perform InitializeStateVariable(id, v, rune).
5. Return unused.
```

### InitializeStateVariable ( id, value, rune ) {#sec-initializestatevariable}

```algorithm
InitializeStateVariable(id, value, rune)
1. If rune is $state, set value to CreateStateProxy(value).
2. Let s be CreateSource(value).
3. Bind id to s.
4. Return unused.
```

- [[req:state.decl.initial-value]] The value of a state variable is its initial argument, or `undefined` when the rune call has no argument.
- [[req:state.decl.read]] Evaluating a reference to a state variable performs `Get(s)` on its source `s`, so that a reaction that reads a state variable depends on it.
- [[req:state.decl.write]] An assignment to a state variable `v` with the operator `=`, `&&=`, `||=` or `??=` that assigns a value `w` performs `Set(s, CreateStateProxy(w))` if `v` is declared with `$state`, and `Set(s, w)` if `v` is a raw state variable.
- [[req:state.decl.assignment-value]] The value of an assignment expression whose target is a state variable is the value stored in its source: for a `$state` variable assigned a plain object or array, the state proxy, not the assigned object.

> NOTE: This differs from an assignment to a property of a state proxy, whose value is the right operand as in ECMAScript ([[ref:sec-state-proxies]], [[ref:sec-state-dev-assignment-value-stale]]).
- [[req:state.decl.compound]] An assignment with another compound operator (`+=`, `-=`, ...) or an update expression (`++`, `--`) computes the new value as ECMAScript does from the current value of the state variable, and performs `Set(s, newValue)`. The value of an update expression is as in ECMAScript (the old numeric value for postfix, the new one for prefix).
- [[req:state.decl.destructuring]] When the pattern of a state declaration is a destructuring pattern, each bound identifier is a separate state variable initialized with its destructured value (proxied for `$state`); the object or array that was destructured is not otherwise retained.
- [[req:state.decl.const]] A state variable declared with `const` cannot be reassigned (compile error `constant_assignment`, [[ref:sec-scoping]]), but the properties of the state proxy it holds can be changed.

### State equality {#sec-state-equality}

- [[req:state.equality.strict]] `Set(s, v)` on the source of a state variable, or of a property of a state proxy, is a change (and schedules the reactions that depend on `s`) if and only if `IsStrictlyEqual(currentValue, v)` is false. In particular, setting `NaN` when the current value is `NaN` is a change, and setting `-0` when the current value is `+0` is not.

### Raw state {#sec-state-raw}

- [[req:state.raw.no-proxy]] The value of a raw state variable is never passed to `CreateStateProxy`: reading it returns exactly the value assigned.
- [[req:state.raw.mutation-not-reactive]] Mutating the value of a raw state variable (assigning a property of it, or calling a mutating method such as `push`) MUST NOT schedule reactions that read the raw state variable; only reassigning the variable does.
- [[req:state.raw.contains-proxy]] A raw state variable can hold a state proxy (for example an array of proxies); changes to that proxy are reactive as specified by [[ref:sec-state-proxies]].

### Unsafe mutation {#sec-state-unsafe-mutation}

### CheckStateMutation ( source ) {#sec-checkstatemutation}

```algorithm
CheckStateMutation(source)
1. Let reaction be the currently running reaction, or null.
2. If reaction is null, return unused.
3. If reaction is a derived, or an effect of kind block, or an eager effect used by $state.eager or $inspect, then
   a. If source was created during the current execution of reaction (including the version and property sources of a state proxy created during that execution), return unused.
   b. Throw a runtime error with code state_unsafe_mutation.
4. Return unused.
```

`Set` on the source of a state variable, and every write performed by a state proxy trap, first performs `CheckStateMutation` on the affected source (for a state proxy: on its version source).

- [[req:state.unsafe-mutation.derived]] Assigning a state variable that was not created during the current evaluation of a derived, from inside that evaluation, MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.proxy]] Assigning or deleting a property of a state proxy that was not created during the current evaluation of a derived, from inside that evaluation, MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.template]] Assigning state that was not created during the evaluation while evaluating a template expression (the condition of an `{#if}` block, or an expression tag whose expression calls a function) MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.local]] State created during the evaluation of a derived (a state variable or a state proxy declared inside the function of `$derived.by`) MAY be written during that evaluation without error.

## Runtime semantics: server {#sec-state-runtime-server}

During server rendering there are no reactions.

- [[req:state.server.value]] On the server, `$state(v)` and `$state.raw(v)` evaluate to `v`, and a state variable behaves as an ordinary variable. Every template expression is evaluated once, with the current values of the state it reads.
- [[req:state.server.mutation-before-render]] On the server, a change made to state by the instance script before the template is rendered (for example a property assignment after the declaration) is reflected in the rendered HTML.

Whether `$state` returns a proxy on the server is implementation-defined ([[ref:sec-annex-e-04-state]]); the reference implementation returns the value itself.
