---
id: sec-mode-determination
title: Runes mode and legacy mode
---

Every component is compiled in exactly one of two modes, **runes mode** or **legacy mode** ([[ref:sec-term-runes-mode]], [[ref:sec-term-legacy-mode]]). The mode is a static property of the component, decided once at compile time by [[ref:sec-determinecomponentmode]]; it is not a property of individual statements. A Svelte module is always in runes mode ([[ref:sec-svelte-modules]]).

The body of this document specifies runes mode. Legacy mode is specified in Annex B; the mode also decides which constructs are early errors (below, and in the clauses of the individual constructs).

## Static semantics {#sec-mode-determination-static-semantics}

### DetermineComponentMode ( component, effective ) {#sec-determinecomponentmode}

*effective* is the result of ResolveComponentOptions ([[ref:sec-resolvecomponentoptions]]).

```algorithm
DetermineComponentMode(component, effective)
1. Let option be effective.runes.
2. If option is true, return ~runes~.
3. If option is false, return ~legacy~.
4. Assert: option is undefined.
5. If ContainsTopLevelAwait(the instance script of component) is true, return ~runes~.
6. If ContainsTopLevelAwait(the template of component) is true, return ~runes~.
7. For each identifier reference r in the module script, the instance script and the template of component, do
   a. If r is a FreeRuneReference(r, component), return ~runes~.
8. Return ~legacy~.
```

- [[req:mode.option-true]] A component whose effective `runes` option is `true` MUST be compiled in runes mode, whatever its content.
- [[req:mode.option-false]] A component whose effective `runes` option is `false` MUST be compiled in legacy mode, whatever its content; in particular, a reference to a rune name is then not a rune ([[ref:sec-store-subscriptions]]).
- [[req:mode.option-function]] When the `runes` compile option is a function, it MUST be called with `{ filename }` and its result used as the option.
- [[req:mode.option-function-element]] When the component's `<svelte:options>` has a `runes` attribute, the `runes` compile option MUST NOT be called if it is a function (step 4 of [[ref:sec-resolvecomponentoptions]]).
- [[req:mode.default-legacy]] A component with no `runes` option, no top-level `await` and no free rune reference MUST be compiled in legacy mode.

> NOTE: Step 5 and 6 come before the `experimental_async` check ([[ref:sec-script-top-level-await-early-errors]]): a component that uses top-level `await` without `experimental.async` is in runes mode and is rejected with `experimental_async`.

### ContainsTopLevelAwait ( part ) {#sec-containstoplevelawait}

ContainsTopLevelAwait(*part*) is true if *part* (a script, or the template including every expression in it) contains an `AwaitExpression` that is not inside a function declaration, function expression or arrow function (including methods, getters, setters and constructors, whose bodies are function expressions) of that part. It is false otherwise and for an absent part.

- [[req:mode.await-instance]] An `await` expression at the top level of the instance script (including inside a block or a control-flow statement, but not inside a function) MUST put a component with no `runes` option in runes mode.
- [[req:mode.await-template]] An `await` expression in an expression of the template that is not inside a function MUST put a component with no `runes` option in runes mode.
- [[req:mode.await-in-function]] An `await` expression inside a function (for example an `async` arrow function used as an event handler) MUST NOT affect the mode.
- [[req:mode.await-module-script]] An `await` expression at the top level of the module script MUST NOT affect the mode.
- [[req:mode.for-await]] A `for await` statement (an `await` that is part of a `ForOfStatement`, not an `AwaitExpression`) MUST NOT by itself affect the mode, wherever it occurs. A component whose only top-level `await` is a `for await` statement at the top level of the instance script and that has no `runes` option and no free rune reference is therefore in legacy mode, and is rejected with `experimental_async` or `legacy_await_invalid` ([[ref:source.tla.for-await]]).

### FreeRuneReference ( r, component ) {#sec-freerunereference}

The **rune names** are the identifiers `$state`, `$derived`, `$effect`, `$props`, `$bindable`, `$inspect` and `$host` (the identifiers that begin the runes listed in [[ref:sec-term-rune]]).

```algorithm
FreeRuneReference(r, component)
1. Let n be the name of r.
2. If n is not a rune name, return false.
3. If r resolves to a binding of a scope of component (a parameter, variable, function, class or import of any scope, [[ref:sec-scoping]]), return false.
4. If IsStoreSubscriptionCandidate(n, component) is true, return false.
5. Return true.
```

An identifier reference is an occurrence of an identifier in a position where ECMA-262 evaluates it as a reference (for example `$state` in `$state(0)`, in `$state.raw(0)` and in `typeof $state`), not as a property name or a declared name. It may occur anywhere in the three parts, including inside functions. The name of a class expression that starts with `$` and does not resolve to a binding also counts as an identifier reference here ([[ref:scope.dollar.class-expression]]).

### IsStoreSubscriptionCandidate ( n, component ) {#sec-isstoresubscriptioncandidate}

```algorithm
IsStoreSubscriptionCandidate(n, component)
1. Let s be n without its leading "$".
2. Let d be the binding named s of the instance scope or, if there is none, of the module scope of component ([[ref:sec-scope-tree]]). If there is no such binding, return false.
3. If n is "$derived", d is an import binding, and the module specifier of its import declaration is "svelte/store", return false.
4. Let init be the initializer of the declaration of d (the expression after `=` for a variable, or none). If several `var` declarators declare d, that is the last of them in source order.
5. If init is a call of a rune (for example `$state(0)` or `$derived.by(fn)`), then
   a. If that rune is `$props` and s is not "props", return true.
   b. Return false.
6. Return true.
```

A `var` declaration that is nested in a block or in a control-flow statement declares a binding of the instance or module scope like one at the top level: `if (c) { var state = $state(0); }` is a declaration of `state` that is initialized by a rune call. A `var` declaration inside a reactive statement (Annex B) does not: its binding belongs to the scope of that statement ([[ref:sec-scope-tree]]).

> NOTE: The reference implementation loses the initializer of a `var` declaration in a nested block (`Scope.declare` in `scope.js` passes the declaration to the enclosing scope without it), so it takes `state` in the example for a store. This is a defect (Annex F).

When IsStoreSubscriptionCandidate is true, the reference `$s` is a store subscription to the binding `s` ([[ref:sec-store-subscriptions]]) and is not a rune.

- [[req:mode.rune-reference]] A free reference to a rune name in the instance script, the module script or the template (inside a function or not) MUST put a component with no `runes` option in runes mode.
- [[req:mode.shadowed]] A reference to a rune name that resolves to a declared binding (for example a parameter named `$state`) MUST NOT affect the mode.
- [[req:mode.store-candidate]] A reference `$s` to a rune name where a top-level binding `s` exists that is not initialized by a rune call is a store subscription candidate and MUST NOT put the component in runes mode.
- [[req:mode.derived-store-import]] A reference to `$derived` MUST put the component in runes mode even when `derived` is imported from `svelte/store`.
- [[req:mode.other-dollar-names]] A reference to a `$`-prefixed name that is not a rune name (for example `$count` for a store `count`, or `$Foo`) MUST NOT affect the mode.

### Unmarked legacy components {#sec-unmarked-legacy}

A component in legacy mode is **unmarked** if all of the following hold, and **marked** otherwise:

1. its effective `runes` option is undefined (it was not forced into legacy mode);
2. no identifier reference in the component is a free reference to `$$props` or `$$restProps`;
3. the top level of the instance script contains no labeled statement (with any label);
4. the top level of the instance script contains no exported `let` declaration, and no export specifier, in a declaration without a `from` clause, whose local name is a binding declared with `let` (in the instance script or the module script).

An unmarked legacy component uses no syntax that only legacy mode gives a meaning to. It is compiled in legacy mode, but the constructs that this document permits only in runes mode for that reason are permitted in it:

- [[req:mode.unmarked.declaration-tag]] A declaration tag ([[ref:sec-declaration-tag]]) MUST be accepted in an unmarked legacy component. In a marked legacy component it is a compile error with code `declaration_tag_no_legacy_mode`.

> NOTE: The reference implementation also considers the specifiers of a declaration with a `from` clause (`export { x } from './y.js'`), although they do not refer to local bindings ([[ref:source.export.reexport-not-local]]). This is a defect (Annex F).

The other differences between unmarked and marked legacy components (the reactivity of template expressions) are specified in Annex B.

## Static semantics: early errors {#sec-mode-early-errors}

The following legacy constructs are early errors in runes mode. Their meaning in legacy mode is specified in Annex B.

- [[req:mode.runes.props-invalid]] In runes mode, it is a compile error with code `legacy_props_invalid` if the component contains a free reference to `$$props`.
- [[req:mode.runes.rest-props-invalid]] In runes mode, it is a compile error with code `legacy_rest_props_invalid` if the component contains a free reference to `$$restProps`.
- [[req:mode.runes.reactive-statement]] In runes mode, it is a compile error with code `legacy_reactive_statement_invalid` if the top level of the instance script contains a statement labeled `$`.
- In runes mode, `export let` in the instance script is an error ([[ref:sec-script-exports-early-errors]]).

Only a statement labeled `$` at the top level of the instance script is a legacy construct. Every other labelled statement is an ordinary ECMAScript `LabelledStatement` ([ECMA-262 §14.13](https://tc39.es/ecma262/#sec-labelled-statements)) in runes mode:

- [[req:mode.runes.other-labels]] In runes mode, a statement at the top level of the instance script labeled with an identifier other than `$` MUST be accepted. It is evaluated once, when the instance script is evaluated, as ECMAScript specifies; it is not a reactive statement and MUST NOT be evaluated again when the state it reads changes.
- [[req:mode.runes.nested-dollar-label]] In runes mode, a statement labeled `$` that is not at the top level of the instance script (for example inside a block or a function) MUST be accepted; it is an ordinary labelled statement.

Other constructs that are errors in one mode and not in the other are specified with the constructs (for example `on:` directives together with event attributes, slots, `beforeUpdate`, and top-level `await`).
