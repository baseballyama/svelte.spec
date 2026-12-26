---
id: sec-legacy-props
title: Legacy props
---

A legacy component declares its props with `export` in the instance script instead of `$props()` ([[ref:sec-props-rune]]). The props object that the component receives is the same as in runes mode ([[ref:sec-component-props-object]]).

## Static semantics: prop declarations {#sec-legacy-props-declarations}

In a legacy component, each `ExportNamedDeclaration` at the top level of the instance script is classified as follows:

1. `export let` and `export var` declarations: every identifier bound by the declarator patterns is a **declared prop**, whose **prop name** is the identifier. For a destructuring pattern, the props are the identifiers of the pattern (its leaves), not the property keys.
2. Export specifiers without a `from` clause (`export { local }`, `export { local as name }`) whose local binding is declared by a `let` or `var` variable declaration in the instance script: the local binding is a declared prop whose prop name is the exported name.
3. `export const` declarations, `export function` and `export class` declarations, and export specifiers whose local binding is not declared by a `let` or `var` variable declaration (including a binding declared by a class or function declaration): each exported name is an **export** of the component, not a prop.

A binding is a single prop with a single prop name. If export specifiers name it (rule 2), the prop name is the exported name of the last of them in source order, also when the binding is declared with `export let` or `export var` and wherever that declaration is. The other names, including the identifier of the declaration, are not prop names: a value passed under one of them does not reach the binding, and `$$restProps` contains it.

The exported name of a specifier can be an identifier or a String literal (`export { local as 'b-c' }`); the classification is the same. Whether an export specifier whose local binding is implicitly declared by a reactive statement ([[ref:sec-legacy-reactive-implicit]]), as in `$: foo = 1; export { foo };`, makes the binding a declared prop or an export is implementation-defined (Annex E), and so is whether `export_let_unused` is emitted for it. In both cases the binding stays reactive and has the value that the statement assigns ([[ref:legacy.reactive.implicit-declaration]]).

> NOTE: The reference implementation ignores a specifier whose exported name is a String literal in a legacy component: the binding is neither a prop nor an export, and `export_let_unused` is not emitted. In runes mode the same specifier works. For a specifier of an implicitly declared binding it generates a call of a prop accessor that it does not declare, so the component throws a `ReferenceError`. These are defects; the tests `91-legacy/props-specifier-string-name`, `91-legacy/export-let-unused-specifier-string` and `91-legacy/reactive-implicit-exported` are expected failures.

> NOTE: The reference implementation (svelte 5.59.2) treats `class Foo {} export { Foo }` as the declaration of a prop `Foo`, which is a bug: every read of `Foo` becomes a call of a prop accessor that does not exist, so the class is called without `new` and the component throws a `TypeError` when it is instantiated on the client; the server renders it. The Svelte documentation (legacy mode, `export let`) says that an exported `const`, `class` or `function` declaration is not a prop, `export class Foo {}` behaves that way, and so did Svelte 4 and Svelte 5 up to 5.0.0-next.141. The regression came from sveltejs/svelte#11794 (commit 5fb017df9, "allow classes to be reassigned"), which changed the declaration kind of a class from `const` to `let` for another purpose, while the analysis of export specifiers treats every `let` binding as a prop. This specification follows rule 3 ([[ref:legacy.props.specifier-class]]).

- [[req:legacy.props.declare]] Each declared prop MUST take its value from the property of the props object named by its prop name.
- [[req:legacy.props.specifier]] `export { local as name }` MUST make `local` the prop named `name`; the component reads and writes the prop through `local`. `export var` declarations and export specifiers of `var` bindings declare props like `let`. When several specifiers name one binding, or a specifier names a binding declared with `export let` or `export var`, only the exported name of the last specifier MUST be the prop name.
- [[req:legacy.props.destructuring]] In `export let pattern = initializer`, each identifier of the pattern MUST be a prop named by that identifier, whose default value ([[ref:sec-legacy-prop-defaults]]) is the value destructured from the initializer.
- [[req:legacy.props.specifier-class]] An export specifier whose local binding is declared by a class declaration MUST make the class an export of the component, not a prop: reading the binding in the component yields the class. (The reference implementation fails this requirement; see the NOTE above.)
- [[req:legacy.props.exports]] Exported `const`, function and class declarations, and export specifiers of other bindings, MUST be properties of the instance exports object ([[ref:sec-component-instance-exports]]) under their exported names, and MUST NOT be props: a value passed by the parent under such a name does not change them. Declared props are not properties of the instance exports object unless accessors are enabled ([[ref:sec-legacy-accessors]]).
- [[req:legacy.props.exports-bind]] In a legacy component, a parent MAY bind to an export of the child (`bind:name={x}` where `name` is an export): the parent's binding receives the value of the export.
- [[req:legacy.props.exports-bind.destroy]] When the child instance whose export a parent binds to with `bind:` is destroyed, the runtime MUST assign null to the parent's binding.

In runes mode, `export let` in the instance script is a compile error with code `legacy_export_invalid` ([[ref:source.export.let-runes]]), and a free reference to `$$props` or `$$restProps` is a compile error with code `legacy_props_invalid` or `legacy_rest_props_invalid` ([[ref:mode.runes.props-invalid]], [[ref:mode.runes.rest-props-invalid]]).

- [[req:legacy.props.runes-invalid]] In runes mode, an export specifier of a `let` binding MUST NOT be an error; it is an export.

## Static semantics: warnings {#sec-legacy-props-warnings}

- [[req:legacy.props.unused]] In legacy mode, the compiler MUST emit the warning `export_let_unused` for each declared prop that has no reference in the component other than its declaration and its export specifier, unless the component references the store subscription `$name` of the prop. Exports (`export const`, functions, classes) are not warned about. Every declaration of a prop that is declared more than once with `var` is a declaration, not a reference.

> NOTE: The reference implementation counts the first declaration of `export var a; var a = 1;` as a reference and does not emit the warning. This is a defect; the test `91-legacy/export-let-unused-var-redeclared` is an expected failure.

## Runtime semantics: prop values {#sec-legacy-prop-values}

A declared prop is read through a **prop accessor** created when its declaration is evaluated. Let *props* be the props object, *key* the prop name and *fallback* the initializer of the declaration (or absent).

### Defaults {#sec-legacy-prop-defaults}

#### CreateLegacyProp ( props, key, fallback ) {#sec-createlegacyprop}

```algorithm
CreateLegacyProp(props, key, fallback)
1. Let initial be ? Get(props, key).
2. Let fallbackValue be undefined.
3. If initial is undefined and fallback is present, then
   a. Set fallbackValue to the result of evaluating fallback with Untrack ([[ref:sec-untrack]]).
   b. Set initial to fallbackValue.
   c. If props has a setter for key (the parent used bind: on this prop, [[ref:sec-bind-component-props]]), call it with fallbackValue.
4. Let get be a new abstract closure that performs:
   a. Let v be ? Get(props, key).
   b. If v is not undefined, set fallbackValue to undefined and return v.
   c. Return fallbackValue.
5. From now on until the component instance is destroyed, at the end of each flush ([[ref:sec-flush]]), if ? Get(props, key) is not undefined, set fallbackValue to undefined, whether or not the component reads the prop.
6. Return a prop whose current value is a derived ([[ref:sec-createderived]]) of get, with the equality function SafeEquals ([[ref:sec-safeequals]]), or StrictEquals if the component is immutable ([[ref:sec-legacy-immutable]]).
```

Step 6 describes a prop that the parent did not bind. For a prop that the parent bound with `bind:`, each read performs *get* ([[ref:bind.component.get]]), and whether the readers of the prop run again when a signal that the bound expression reads changed but the new value equals the old one by the equality function of step 6 is implementation-defined (Annex E).

An assignment to a prop that the parent bound calls the setter of *props* ([[ref:legacy.props.bind]]). An assignment to a prop that the parent did not bind performs AssignDerived ([[ref:sec-assignderived]]) on the derived of step 6, with the equality function of step 6 in place of IsStrictlyEqual. In a component that is not immutable, assigning the object that the prop holds already, as a mutation does ([[ref:legacy.props.mutation-unbound]]), is therefore a change.

The fallback expression is not evaluated when the prop is provided, and it is evaluated at most once.

- [[req:legacy.props.default]] When the parent does not pass a prop (or passes undefined) at initialization, the prop MUST have the value of the initializer of its declaration.
- [[req:legacy.props.default-lazy]] The initializer of a declared prop MUST be evaluated at most once, during initialization, and only if the prop is undefined at that time.
- [[req:legacy.props.default-not-restored]] After the parent has passed a value other than undefined for a prop (at initialization or later; with `bind:`, this includes the default value written back by step 3.c of CreateLegacyProp), the prop MUST become undefined (not the default value) when the parent passes undefined. While the parent has passed only undefined, the prop keeps its default value. The parent has passed a value when the props object has it at the end of a flush or when the component reads the prop (steps 4.b and 5), so it does not matter whether the component read the prop while it had the value; a value that is replaced by undefined before a flush and before any read has not been passed.

> NOTE: The reference implementation (svelte 5.59.2) clears the default value only when the prop is read (step 4.b), and does not perform step 5. When the parent passes undefined, then a value, then undefined, while the only read of the prop is in a branch that is not shown, the prop has its default value when the branch is shown. This is a defect: the documentation of legacy mode says that "if the parent component changes a prop from a defined value to `undefined`, it does not revert to the initial value", and the comment in `prop` (`client/reactivity/props.js`) gives the same intent and calls the assignment in the getter the easiest way to model it. The test `props-default-not-restored-unread` checks the intended behavior.

### Updates {#sec-legacy-prop-updates}

- [[req:legacy.props.update]] When the value that the parent passes changes, the prop MUST take the new value, and every part of the template, reactive statement and lifecycle callback of the child that depends on it MUST be updated.
- [[req:legacy.props.equality]] A prop that the parent did not bind MUST be considered unchanged when the new value is the same primitive value as the old one (or, in a component that is not immutable, both are NaN); expressions of the child that depend only on it are not re-evaluated.
- [[req:legacy.props.object-change]] In a component that is not immutable, a prop whose value is an object MUST be considered changed whenever the expression that the parent passes is re-evaluated, even when it yields the same object (for example after the parent mutated it).
- [[req:legacy.props.local-assignment]] Assigning a declared prop in the child (when the parent did not bind it) MUST change its value in the child only; the value is replaced again by the parent's value when the parent passes a new value. Whether the assigned value stays when the expression that the parent passes is evaluated again with an unchanged result, undefined included, is implementation-defined (Annex E).
- [[req:legacy.props.bind]] Every declared prop is bindable: when the parent binds it with `bind:` ([[ref:sec-bind-component-props]]), an assignment to the prop in the child MUST write the parent's bound expression.
- [[req:legacy.props.bind-default]] When a bound prop is undefined at initialization and the declaration has an initializer, the default value MUST be written to the parent's bound expression.
- [[req:legacy.props.mutation]] Mutating a bound prop in the child (an assignment whose target is a member expression rooted at the prop) MUST invalidate the parent's bound binding as well as the prop, unless the parent is an immutable legacy component ([[ref:legacy.immutable.equality]]).
- [[req:legacy.props.mutation-unbound]] In a component that is not immutable, mutating a prop in the child (an assignment or update expression whose target is a member expression rooted at the prop) when the parent did not bind it MUST invalidate the prop as a whole, so that every expression, reactive statement and lifecycle callback of the child that depends on the prop is updated. It MUST NOT invalidate the bindings of the parent from which the value was passed: the parent's expressions that read the mutated object are updated only when they are invalidated for another reason.
- [[req:legacy.props.each-item]] Assigning or mutating an item of an each block whose collection expression references a prop of the component (step 3 of [[ref:sec-legacyeachitemassign]]) MUST invalidate the prop, as for [[ref:legacy.props.mutation-unbound]].
- [[req:legacy.props.bind-runes-child-mutation]] When a legacy component that is not immutable binds (`bind:`) a prop of a child component in runes mode, and the child mutates the bound value (an assignment whose target is a member expression rooted at the `$bindable` prop), the parent's bound binding MUST be invalidated, so that the parent's expressions that read it are updated. Without `bind:`, such a mutation in a runes-mode child does not invalidate the legacy parent ([[ref:sec-props-rune]]).

## `$$props` and `$$restProps` {#sec-legacy-dollar-props}

In a legacy component, the identifiers `$$props` and `$$restProps` (when not shadowed) refer to two objects provided by the runtime:

- `$$props` is a view of the props object without the implementation-reserved properties (those that represent slots, event listeners and the `children` content, [[ref:sec-props-conventions]]).
- `$$restProps` is a view of `$$props` without the properties named by the prop names of the declared props and the exported names of the exports.

- [[req:legacy.props.dollar-props-scope]] In a legacy component, `$$props` and `$$restProps` MUST be bindings of the instance scope ([[ref:sec-scope-tree]]): a reference to them in the instance script or the template that no other binding shadows resolves to that binding ([[ref:sec-resolvebinding]]). In particular, a snippet block that references them is not exportable ([[ref:sec-isexportablesnippet]] step 3.f): `<script module>export { s };</script>` with `{#snippet s()}{$$props.a}{/snippet}` is rejected with `snippet_invalid_export` ([[ref:snippet.export.invalid]]).

> NOTE: The reference implementation takes every reference named `$$props` for the props of the instance. The context of an each block and the parameter of a snippet with this name do not shadow it: the reference reads the props, or throws a `ReferenceError` in a snippet that is hoisted to the module. This is a defect; the tests `91-legacy/dollar-props-shadowed-each` and `91-legacy/dollar-props-shadowed-snippet` are expected failures.

Both views are reactive as a whole: a reactive statement or a template expression that reads any property of one of them depends on every prop that the view contains. Both views list their own keys in the order in which the props object lists them ([[ref:component.props.order]]), leaving out the excluded keys.

- [[req:legacy.props.dollar-props]] `$$props` MUST contain every prop passed by the parent (declared or not), with its current value; its keys MUST NOT include the props that represent slot content, the `children` content or component event listeners.
- [[req:legacy.props.rest-props]] `$$restProps` MUST contain the props of `$$props` whose names are neither prop names of declared props nor names of exports, and MUST reflect the current values passed by the parent. Its own keys MUST be in the order of the own keys of the props object.

Both views can also be written, for compatibility with Svelte 4:

- [[req:legacy.props.dollar-props-write]] Assigning a property *k* of `$$props` or of `$$restProps` (with `=`, a compound assignment operator or an update expression, also from a reactive statement) MUST set a local override of *k* in that view: reading *k* through the view yields the assigned value until the parent passes a new value for *k*, after which it yields the parent's value again. The assignment MUST invalidate every reader of that view (every expression or statement that reads any property of it). Assigning a key that the view leaves out (for example `$$restProps.a` when `a` is a declared prop) has no effect on later reads: the key still reads as undefined. An assignment to a property of `$$restProps` MUST NOT change `$$props`; whether an assignment to a property of `$$props`, or its deletion, also changes `$$restProps` is implementation-defined (Annex E).
- [[req:legacy.props.rest-props-delete]] `delete $$restProps.k` (or `delete $$props.k`) MUST remove *k* from that view permanently: it is no longer an own key of the view and reading it yields undefined, also after the parent passes new values. This holds also for a key that the parent has not passed yet: it stays absent when the parent passes it later. Deleting a key that the view leaves out or that was deleted before has no further effect. The deletion invalidates every reader of the view. Assigning the deleted key afterwards ([[ref:legacy.props.dollar-props-write]]) does not restore it: it stays absent from the view and reads as undefined.

## Accessors {#sec-legacy-accessors}

A legacy component has **accessors** when its `svelte:options` element has the attribute `accessors` with the value `true` (or no value), when it has no such attribute and the `accessors` compile option is `true` (the attribute takes precedence over the option, [[ref:options.combine.element-wins]]), or, whatever the attribute and the option, when `compatibility.componentApi` is `4` ([[ref:sec-legacy-component-api]]). Custom element components always have accessors ([[ref:ce.compile.accessors]]).

- [[req:legacy.accessors.option]] When a legacy component has accessors, the instance exports object MUST have, for each declared prop, an accessor property named by its prop name, whose getter returns the current value of the prop and whose setter sets the prop and then performs Flush ([[ref:sec-flush]]), so that the DOM is updated when the setter returns.
- [[req:legacy.accessors.svelte-options]] `<svelte:options accessors />` MUST have the same effect as the `accessors` compile option, and `<svelte:options accessors={false} />` MUST remove the accessors that the compile option would add.
- [[req:legacy.accessors.runes]] In runes mode, the `accessors` option and attribute MUST NOT add accessors (except for custom elements).
- [[req:legacy.accessors.deprecated]] The compiler MUST emit the warning `options_deprecated_accessors` when the `accessors` attribute of `svelte:options` is present in a component in runes mode. A `svelte-ignore` comment before the `svelte:options` element does not suppress the warning, because the element is not a node of the root fragment ([[ref:sec-svelte-ignore-scope]]). (The `accessors` compile option itself is warned about by option validation, [[ref:sec-compile-options]].)
