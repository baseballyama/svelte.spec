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

- [[req:state.placement.valid]] A rune call of `$state` or `$state.raw` for which `IsValidStateRunePlacement(call)` is true MUST be accepted. This includes `let`, `const` and `var` declarations, declarations with a destructuring pattern, declarations in nested functions, blocks and class static blocks (`static { let x = $state(0); }`), and the initializer of a `for` statement.
- [[req:state.placement.invalid]] It is a compile error with code `state_invalid_placement` if `IsValidStateRunePlacement(call)` is false for a rune call of `$state` or `$state.raw`. Examples: an expression statement `$state(0);`, an argument `f($state(0))`, an operand `c ? $state(0) : 1`, a property value `{ a: $state(0) }`, an assignment to a variable `x = $state(0)`, a default value `function f(a = $state(0)) {}`, an element of an array literal, and a template expression `{$state(0)}`.
- [[req:state.placement.const-tag]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the initializer of the declaration of a `{@const}` tag ([[ref:sec-const-tag]]).
- [[req:state.placement.optional-call]] An optional rune call `$state?.(0)` or `$state.raw?.(0)` is a rune call whose parent is a `ChainExpression` ([[ref:sec-getrunename]]), so `IsValidStateRunePlacement` is false for it: `let x = $state?.(0)` is a compile error with code `state_invalid_placement`.
- [[req:state.placement.constructor-return]] It is a compile error with code `state_invalid_placement` if a rune call of `$state` or `$state.raw` is the right operand of an assignment to a member of `this` in a constructor, and that assignment is not the expression of an expression statement of the constructor body (for example `return this.x = $state(0);`, or `this.x = $state(0), this.y = 1;`).

> NOTE: The reference implementation accepts `return this.x = $state(0);` in a constructor. Its placement check, added by sveltejs/svelte#15820 (d103adff9), documents the path `MethodDefinition -> FunctionExpression -> BlockStatement -> ExpressionStatement -> AssignmentExpression` in a comment but tests only the depth of the assignment, not that the enclosing statement is an `ExpressionStatement`; the class analysis of the same commit does register only state fields declared by expression statements. The field is then not a state field and the internal source object leaks into the program as the value of `this.x` (the output is `return this.x = $.state(0)`; `if (this.x = $state(0)) {}` is affected in the same way). The test `04-state/placement-constructor-return` is an expected failure of the reference implementation.

The placement rules for class fields and constructor assignments are further specified in [[ref:sec-state-fields]].

## Static semantics: state variables {#sec-state-variables}

Let `d` be a `VariableDeclarator` whose init is a rune call of `$state` or `$state.raw`. Every identifier bound by the pattern of `d` ([[ref:sec-scoping]]) is a **state variable**. If the rune is `$state.raw`, it is a **raw state variable**. Each state variable is backed by its own source.

The **initial argument** of `d` is the first argument of the rune call, or `undefined` if there is none.

A binding is **reassigned** if it is the target of an assignment expression or an update expression whose target is the binding itself (not a member of it, including as an element of a destructuring assignment pattern), or of a `bind:` directive whose expression is the binding itself, anywhere in the component or module. In addition, in the instance script of a component in runes mode, a binding named by an export specifier (`export { x }`, `export { x as y }`) is also reassigned, whether or not it is assigned anywhere. Whether a binding that is the target of the head of a `for`-`in` or `for`-`of` statement ([[ref:state.decl.for-head]]), and is not otherwise reassigned, counts as reassigned for the errors and warnings of this chapter is implementation-defined ([[ref:sec-annex-e-04-state]]).

- [[req:state.variable.reassigned-export-specifier]] In the instance script of a component in runes mode, a binding named by an export specifier MUST be treated as reassigned by the rules of [[ref:sec-state-warnings]]: `let x = 1; export { x };` with `{x}` in the template emits `non_reactive_update`, and `let x = $state({}); export { x }; console.log(x);` emits `state_referenced_locally`.

For `state_referenced_locally`, whether a reference that precedes the export specifier in source order sees the binding as reassigned is implementation-defined ([[ref:sec-annex-e-04-state]]); the reference implementation marks the binding while it analyzes the instance script in source order, so only the references that follow the specifier see it.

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

- [[req:state.warn.referenced-locally]] The compiler MUST emit a warning with code `state_referenced_locally` for each reference to a locally referenceable state variable `v` that reads `v`, that is not the declaration of `v` itself, and whose closest enclosing function is the same as the closest enclosing function of the declaration of `v` (the top level of the script counts as one function; a class field initializer and a class static block are not functions for this purpose). A reference reads `v` unless it is the whole left operand of an assignment (`v = 1`, `v += 1`), the operand of an update expression, or an export specifier (`export { v }`). An identifier inside a destructuring assignment pattern or the left side of a `for...of` or `for...in` statement (`[v] = [1]`, `for (v of xs) {}`) reads `v` for this purpose. Examples: `let count = $state(0); console.log(count);`, `let a = $state(0); let b = $state(a);`.

> NOTE: The reference implementation does not count an arrow function that is the getter or the setter of a `bind:` directive as a function, so it does not warn for a state or derived variable that is declared and read in one. This is a defect (Annex F).

Whether a reference that precedes the declaration of `v` in source order causes the warning is implementation-defined ([[ref:sec-annex-e-04-state]]): such a read does not capture the initial value; it is undefined or throws a `ReferenceError`.

> NOTE: The reference implementation does not warn for a variable that is declared and read in a function in the default value of a parameter (`function f(a = () => { let w = $state(1); return w; }) {}`) or in the expression body of an arrow function (`() => g(() => { let w = $state(1); return w; })`). This is a defect ([[ref:sec-annex-f-parameter-default-depth]]). It also warns for the name in the first of two `var` declarators of one variable, and for the exported name of `export * as v from`, which are no references ([[ref:sec-annex-f-var-redeclared-warning]], [[ref:sec-annex-f-namespace-export-reference]]).

- [[req:state.warn.referenced-locally-closure]] A reference inside a nested function (including an arrow function in the template, an event handler, or the function passed to `$derived.by` or `$effect`), and a reference in the template outside any function (except as [[ref:decl.warn.referenced-locally]] says for declaration tags and const tags), MUST NOT cause `state_referenced_locally`.
- [[req:state.warn.referenced-locally-object]] A reference to a state variable that is never reassigned and whose argument is not statically non-proxyable (for example `$state({})`, `$state([])`, `$state(f())`), or whose rune call has no argument, MUST NOT cause `state_referenced_locally`.
- [[req:state.warn.referenced-locally-props-fallback]] A reference inside the fallback value of a property in the destructuring pattern of a `$props()` declaration (`let { b = v } = $props()`) MUST NOT cause `state_referenced_locally`. The same fallback in the destructuring of any other value does cause it.

The same warning applies to references to deriveds and props ([[ref:sec-derived]], [[ref:sec-props-rune]]). A reference inside the argument of `$derived(...)` or inside the arguments of `$inspect(...)` (including the `$inspect(...)` of `$inspect(...).with(fn)`) is treated as inside a nested function.

- [[req:state.warn.referenced-locally-inspect]] A reference to a locally referenceable state variable inside the arguments of `$inspect(...)` MUST NOT cause `state_referenced_locally`.

> NOTE: The reference implementation emits no `state_referenced_locally` for a state or derived variable that is declared and read in the same class static block (`class C { static { let x = $state(0); console.log(x); } }` in a Svelte module), although it does for a read of a top-level variable in a static block. sveltejs/svelte#19335 (ed33e3f7e, first released in 5.59.2) gave a static block a scope of its own whose function depth is one more than that of the enclosing scope, while the check compares it with the function depth of the analysis, which a static block does not change. This is a defect of the reference ([[ref:sec-annex-f-static-block-local]]); the generated tests `90-formal-static-int/*--static-block` are expected failures.

A **plain variable** is a variable that is declared with `let` or `var` and is not a state variable, a derived variable, a prop, the binding of `$props.id()`, an import, a function, a class or a template declaration. A variable initialized with a rune that creates no state (`$state.snapshot`, `$state.eager`, `$effect.tracking` or `$effect.root`) is a plain variable.

- [[req:state.warn.non-reactive-update]] In a component in runes mode, the compiler MUST emit a warning with code `non_reactive_update` for a plain variable declared at the top level of the instance script or of the module script that is reassigned somewhere and is referenced in the template outside any function. The warning is emitted at most once per variable. Whether it is emitted for a reassigned snippet declared at the top level of the template, and for a constant, an import, a function or a class of the scripts that is reassigned or named by an export specifier, is implementation-defined (Annex E).
- [[req:state.warn.non-reactive-update-bind-this]] A reference in the expression of a `bind:this` directive (`x` in `bind:this={x}`, `bind:this={x.y}` and `bind:this={o[x]}`) MUST NOT cause `non_reactive_update`, unless the element or component with that directive is inside an `{#if}`, `{#each}`, `{#await}` or `{#key}` block.
- [[req:state.warn.non-reactive-update-handler]] A plain variable that is reassigned and referenced only inside functions (for example inside an event handler) MUST NOT cause `non_reactive_update`. Whether a reference in the getter or setter function of a `bind:this` directive that is inside a block of [[ref:state.warn.non-reactive-update-bind-this]] causes it is implementation-defined (Annex E).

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
- [[req:state.decl.var-hoisting]] A state variable declared with `var` is hoisted as in ECMAScript ([VariableStatement](https://tc39.es/ecma262/#sec-variable-statement)): it has no source until `InitializeStateDeclarator` has run for its declarator. Evaluating a reference that reads it before that point, including from a function called before that point, MUST evaluate to `undefined` and MUST NOT throw. From that point on, reads and writes behave as specified by [[ref:state.decl.read]] and [[ref:state.decl.write]], including the reads made later by functions that were created before that point. The same holds for a `var` state declaration inside a function, for each call of that function.
- [[req:state.decl.write]] An assignment to a state variable `v` with the operator `=` that assigns a value `w` performs `Set(s, CreateStateProxy(w))` if `v` is declared with `$state`, and `Set(s, w)` if `v` is a raw state variable.
- [[req:state.decl.logical-assignment]] An assignment to a state variable `v` with the operator `&&=`, `||=` or `??=` evaluates the right operand only when ECMAScript would (when `v` is truthy, falsy, or nullish respectively), computes `w` as the value of `v && right`, `v || right` or `v ?? right`, and then always performs the `Set` of [[ref:state.decl.write]] with `w`, also when the operator short-circuits. When it short-circuits, `w` is the current value, so `Set` is not a change unless that value is `NaN` ([[ref:state.equality.strict]]), but [[ref:sec-checkmutation]] is still performed: `flag ||= false` with a truthy `flag` inside a derived throws `state_unsafe_mutation`.
- [[req:state.decl.destructuring-assignment]] When a state variable `v` is a target of a destructuring assignment pattern (`({ a } = obj)`, `[b] = arr`), the value `w` that the pattern assigns to `v` is stored as by [[ref:state.decl.write]]: `Set(s, CreateStateProxy(w))` for `$state`. The object or array being destructured is not modified.
- [[req:state.decl.for-head]] When a state variable is the target of the head of a `for`-`in` or `for`-`of` statement (`for (v of list)`), each value that the statement assigns to it MUST be stored as by an assignment with the operator `=`.

> NOTE: The reference implementation does not treat the head of a `for`-`in` or `for`-`of` statement as an assignment (`Scope` records only assignment expressions, update expressions and `bind:` directives as updates): a state variable that is not assigned elsewhere is compiled to an ordinary variable, and nothing is updated. This is a defect related to that of [[ref:store.sub.assign-pattern]], which needs a change of the client transform only, while this one also needs one of the analysis (Annex F, [[ref:sec-annex-f-for-heads]]); the test `04-state/assign-for-of-head` is an expected failure.

> NOTE: The reference implementation accepts a `$state` or `$state.raw` call as the initializer of a declaration in the head of a `for` statement ([[ref:state.placement.valid]]) and marks the bound variables as state, but its client transform never installs the read and write transformations for the bindings of that scope: it installs them for programs, block statements, class static blocks and declaration tags only (`add_state_transformers`), and a `for` statement has a scope of its own that is none of these. The output of `for (let i = $state(0); i < 2; i++) out += i;` is `for (let i = $.state(0); i < 2; i++) out += i;`, so the loop compares and increments the internal source object instead of performing [[ref:state.decl.read]] and [[ref:state.decl.write]], and the body never runs (`i < 2` is false for an object). The server output is an ordinary `let i = 0` and is correct. This is a defect: the declaration is accepted, and nothing in the documentation or the history of the client transform restricts state variables to declarations outside a `for` head. No upstream issue was found. The same happens to a state variable declared directly in a `case` of a `switch` statement, and to deriveds in both places ([[ref:sec-annex-f-state-for-init]]). The tests `04-state/placement-for-init-ok`, `04-state/placement-for-init-dev`, `04-state/placement-switch-case-ok`, `05-derived-effects/derived-placement-for-init` and `05-derived-effects/derived-placement-switch-case` are expected failures of the reference implementation in client and hydrate modes.

- [[req:state.decl.assignment-value]] The value of an assignment expression whose target is a state variable is the value given to `Set`, which is also the value stored in its source except when they are zeros of different signs ([[ref:state.equality.strict]]): for a `$state` variable assigned a plain object or array, the state proxy, not the assigned object.

> NOTE: This differs from an assignment to a property of a state proxy, whose value is the right operand as in ECMAScript ([[ref:sec-state-proxies]], [[ref:sec-state-dev-assignment-value-stale]]).
- [[req:state.decl.compound]] An assignment with another compound operator (`+=`, `-=`, ...) or an update expression (`++`, `--`) computes the new value as ECMAScript does from the current value of the state variable, and performs `Set(s, newValue)`. The value of an update expression is as in ECMAScript (the old numeric value for postfix, the new one for prefix).
- [[req:state.decl.destructuring]] When the pattern of a state declaration is a destructuring pattern, each bound identifier is a separate state variable initialized with its destructured value (proxied for `$state`); the object or array that was destructured is not otherwise retained. As in ECMAScript, a default value in the pattern is evaluated at most once, however many identifiers the nested pattern that it belongs to binds.

> NOTE: The reference implementation evaluates the default value of a nested object pattern once for every identifier of that pattern, as it does in derived declarations ([[ref:derived.destructure]]). This is a defect ([[ref:sec-annex-f-destructure-nested-default]]).

- [[req:state.decl.const]] A state variable declared with `const` cannot be reassigned (compile error `constant_assignment`, [[ref:sec-scoping]]), but the properties of the state proxy it holds can be changed.

### State equality {#sec-state-equality}

- [[req:state.equality.strict]] `Set(s, v)` on the source of a state variable, or of a property of a state proxy, is a change (and schedules the reactions that depend on `s`) if and only if `IsStrictlyEqual(currentValue, v)` is false. In particular, setting `NaN` when the current value is `NaN` is a change, and setting `-0` when the current value is `+0` is not.

### Raw state {#sec-state-raw}

- [[req:state.raw.no-proxy]] The value of a raw state variable is never passed to `CreateStateProxy`: reading it returns exactly the value assigned (or the current zero, when a zero of the other sign was assigned, [[ref:state.equality.strict]]).
- [[req:state.raw.mutation-not-reactive]] Mutating the value of a raw state variable (assigning a property of it, or calling a mutating method such as `push`) MUST NOT schedule reactions that read the raw state variable; only assigning the variable a value that is not strictly equal to its current value does ([[ref:state.equality.strict]]). In particular `list.push(2); list = list;` does not update.
- [[req:state.raw.contains-proxy]] A raw state variable can hold a state proxy (for example an array of proxies); changes to that proxy are reactive as specified by [[ref:sec-state-proxies]].

### Unsafe mutation {#sec-state-unsafe-mutation}

`Set` on the source of a state variable or of a state field, and every write performed by a state proxy trap (`StateProxySet`, `StateProxyDelete`, [[ref:sec-state-proxies]]), first performs `CheckMutation` ([[ref:sec-checkmutation]]) on the affected source (for a state proxy: on its `[[Version]]` source). `CheckMutation` throws `state_unsafe_mutation` when the running reaction is a derived, a block effect, an async reaction or an eager effect and the source is not owned by it, except for writes made inside `Untrack(fn)` ([[ref:sec-untrack]]) by a reaction that is not an eager effect. The sources of a state variable or a state proxy created during the evaluation of a derived (including the version and property sources of such a proxy) are owned by that derived.

The following requirements apply to reactions in runes mode ([[ref:state.unsafe-mutation.mode]]).

- [[req:state.unsafe-mutation.derived]] Assigning a state variable that was not created during the current evaluation of a derived, from inside that evaluation and outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.proxy]] Assigning or deleting a property of a state proxy that was not created during the current evaluation of a derived, from inside that evaluation and outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.template]] Assigning state that was not created during the evaluation while evaluating a template expression (the condition of an `{#if}` block, or an expression tag whose expression calls a function), outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.local]] State created during the evaluation of a derived (a state variable or a state proxy declared inside the function of `$derived.by`) MAY be written during that evaluation without error.
- [[req:state.unsafe-mutation.effect-ok]] Writing state from a user effect (`$effect`, `$effect.pre`), from an event handler, or from code that runs outside every reaction MUST NOT throw `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.untrack]] Assigning a state variable, or assigning or deleting a property of a state proxy, inside `untrack(fn)` called during the evaluation of a derived or of a template expression MUST NOT throw `state_unsafe_mutation`.
- [[req:state.unsafe-mutation.eager]] Writing state that was not created during the evaluation while the argument of `$state.eager(...)` is evaluated, or while the callback of `$inspect(...).with(fn)` runs (in development mode), MUST throw a runtime error with code `state_unsafe_mutation`, also when the write is made inside `untrack`.
- [[req:state.unsafe-mutation.mode]] For a reaction created while a component instance is initialized, whether the check applies depends only on the mode of that component: a write in a derived of a runes-mode component MUST throw `state_unsafe_mutation` even when legacy-mode components are loaded in the same application.

A derived created by a function of a Svelte module is governed by the component whose initialization called the function; it is not checked if that component is in legacy mode. Whether the check applies to a reaction created outside the initialization of every component, in an application in which a legacy-mode component is loaded, is implementation-defined ([[ref:sec-annex-e-04-state]]).

> NOTE: In the reference implementation, the runes flag is taken from the current component context. In production mode, a runes-mode component that needs no component context of its own (no effects, no props, no context API calls) runs in the context of its caller, so once any legacy-mode component has been loaded the runtime can treat its code as legacy-mode code and skip the check. This is a bug of the reference implementation: the same component always throws in development mode, where a context is always created; the check was introduced for every runes-mode component (fe8a9ce31) and lost for components without a context by the output-size optimization sveltejs/svelte#11319 (f1986da75), which kept the context for components with effects precisely because the runtime uses it to know "whether we're in runes mode"; sveltejs/svelte#14180 (f1aeaf19e) restored it for applications without legacy-mode components only. That the check does not apply to module code run by a legacy-mode component is intended (a maintainer explains it in sveltejs/svelte#16211). The tests of this clause give the component a context (an empty `$effect`) so that they do not depend on this; the test `04-state/unsafe-mutation-legacy-loaded` exercises the case directly and is an expected failure of the reference implementation.

## Runtime semantics: server {#sec-state-runtime-server}

During server rendering there are no reactions.

- [[req:state.server.value]] On the server, `$state(v)` and `$state.raw(v)` evaluate to `v`, and a state variable behaves as an ordinary variable. Every template expression is evaluated once, with the current values of the state it reads.
- [[req:state.server.mutation-before-render]] On the server, a change made to state by the instance script before the template is rendered (for example a property assignment after the declaration) is reflected in the rendered HTML.

Whether `$state` returns a proxy on the server is implementation-defined ([[ref:sec-annex-e-04-state]]); the reference implementation returns the value itself.
