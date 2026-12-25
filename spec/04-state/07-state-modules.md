---
id: sec-state-modules
title: State in modules and across functions
---

State is a property of variables, not of values: a state variable is a binding of the compiled module or component, and the compiler translates each reference to it. This clause specifies the consequences for state declared in Svelte modules and in the module script of a component, and for state passed to functions.

## Static semantics: exports {#sec-state-exports}

A state variable is **exported** if its name is exported by an `ExportNamedDeclaration` with a declaration (`export let x = $state(0)`), by an export specifier (`export { x }`, `export { x as y }`), or by `export default x` where `x` is an identifier.

- [[req:state.export.reassigned]] In a Svelte module, it is a compile error with code `state_invalid_export` if an exported state variable (declared with `$state` or `$state.raw`) is reassigned anywhere in the module, including by an update expression in a function.
- [[req:state.export.reassigned-specifier]] The error `state_invalid_export` applies equally to state variables exported by an export specifier, with or without renaming, and by `export default`.
- [[req:state.export.module-script]] The error `state_invalid_export` applies equally to state variables declared and exported in the module script (`<script module>`) of a component.
- [[req:state.export.instance-script]] In the instance script of a component, it is a compile error with code `state_invalid_export` if a state variable declared by an exported variable declaration (`export var x = $state(0)`) is the target of an assignment expression, an update expression or a `bind:` directive anywhere in the component (being named by an export specifier does not count). An exported state variable of the instance script that is never reassigned (`export const x = $state({})`) MUST be accepted. (`export let` is rejected in runes mode by [[ref:source.export.let-runes]]; when it declares a reassigned state variable, the reference implementation reports `state_invalid_export`, which of the two codes is reported being implementation-defined.) Export specifiers of the instance script do not cause `state_invalid_export`; they define the exports of the component ([[ref:sec-components]]).
- [[req:state.export.not-reassigned]] Exporting a state variable that is never reassigned MUST be accepted, whether it holds a state proxy whose properties are changed or a primitive.

These rules do not depend on the order of the export and the declaration in the source text.

> NOTE: The reference implementation checks exports while it walks a script in source order. An export specifier or default export that precedes the declaration of the state variable is accepted (and an export specifier then generates an invalid module), and an export specifier of the instance script that precedes the exported declaration of the same variable is taken for a reassignment, so `export { x as y }; export const x = $state({});` is rejected. These are defects (Annex F).

> NOTE: Another module that imports a state variable receives the value stored in it when it was declared. For a state proxy that value is the proxy itself, so property changes are reactive in every module. A reassignment could not be observed by importers, which is why it is rejected.

Exports of deriveds are specified by [[ref:sec-derived]] (`derived_invalid_export`).

An exported state variable declared with `const` that is assigned violates both this rule and the rule that rejects assignments to constants (`constant_assignment`, [[ref:state.decl.const]]). Which of the two codes is reported is implementation-defined ([[ref:sec-annex-e-04-state]]); in the reference implementation it depends on the source order of the export and the assignment.

## Runtime semantics {#sec-state-modules-runtime}

- [[req:state.module.declarations]] A Svelte module MAY declare state variables at its top level and in functions, and classes with state fields; they behave as in a component.
- [[req:state.module.shared]] A state variable declared at the top level of a Svelte module or of a component's module script is created once per module evaluation and shared by every component instance that reads it: a change made by one instance re-runs the reactions of all instances that read it.
- [[req:state.module.import-reactive]] Reading, in a component, a property of a state proxy exported by a Svelte module makes the reading reaction depend on that property, and changing the property in either module re-runs it.

## Passing state to functions {#sec-state-passing}

A reference to a state variable evaluates to its current value, as for any ECMAScript variable. A function that receives that value does not see later changes of the variable.

- [[req:state.passing.value]] Passing a state variable whose value is a primitive as an argument passes the current value: the callee does not observe later assignments.
- [[req:state.passing.proxy]] Passing a state variable whose value is a state proxy passes the proxy: reading its properties later, in a reaction, observes changes made to them.
- [[req:state.passing.accessor]] A getter that reads a state variable (a function, or an accessor property of an object or class) returns the current value each time it is called, and reading it in a reaction makes the reaction depend on the state variable.
