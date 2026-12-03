---
id: sec-legacy-dynamic-components
title: svelte:component and svelte:self
---

In runes mode, a component element whose name refers to reactive state or is a member expression is re-created when the value changes ([[ref:sec-isdynamiccomponentelement]]). In legacy mode, component elements are static: the component is read once, when the element is instantiated. Dynamic components are written with `svelte:component`; recursive components with `svelte:self`. The syntax of both elements is specified by [[ref:sec-special-elements-legacy]].

- [[req:legacy.svelte-component.static-elements]] In a legacy component, a component element whose name is a variable MUST instantiate the component that is the value of the variable when the element is instantiated; a later assignment of the variable MUST NOT replace the instance.

## svelte:component {#sec-legacy-svelte-component}

The **component expression** of a `svelte:component` element is the expression of its `this` attribute. Its other attributes, directives and content are those of a component element ([[ref:sec-component-elements]], [[ref:sec-component-props-object]]).

### Static semantics: early errors {#sec-legacy-svelte-component-early-errors}

- [[req:legacy.svelte-component.early.missing-this]] It is a compile error with code `svelte_component_missing_this` if a `svelte:component` element has no attribute named `this`.
- [[req:legacy.svelte-component.early.invalid-this]] It is a compile error with code `svelte_component_invalid_this` if the `this` attribute has no value, or a value that is not a single expression (an unquoted or quoted text, or several chunks). A quoted value consisting of one expression tag (`this="{C}"`) is accepted.
- [[req:legacy.svelte-component.early.directive]] The directives allowed on `svelte:component` are those allowed on a component element; any other directive is a compile error with code `component_invalid_directive` ([[ref:component.directive.invalid]]), and modifiers of `on:` directives follow [[ref:legacy.on.early.component-modifier]].

### Static semantics: warnings {#sec-legacy-svelte-component-warnings}

- [[req:legacy.svelte-component.deprecated]] In runes mode, the compiler MUST emit the warning `svelte_component_deprecated` for each `svelte:component` element.

### Runtime semantics {#sec-legacy-svelte-component-runtime}

A `svelte:component` element is instantiated as a block effect ([[ref:sec-createeffect]]) that evaluates the component expression, and whenever its value changes (by SameValue):

1. if the new value is truthy (ToBoolean), creates an instance of it with the props of the element, as InstantiateComponentElement does ([[ref:sec-instantiatecomponentelement]]), before the anchor;
2. destroys the previous instance, if any, as for a branch that is no longer shown (outro transitions of the previous content are played, [[ref:sec-transitions]]).

The new instance is created before the previous one is destroyed. On the server, the value is read once; if it is falsy nothing is rendered.

- [[req:legacy.svelte-component.render]] `svelte:component` MUST render an instance of the component that is the value of its component expression, with the props given by its attributes.
- [[req:legacy.svelte-component.switch]] When the value of the component expression changes to a different component, a new instance MUST be created and then the previous instance destroyed; assigning the same component again MUST NOT re-create the instance.
- [[req:legacy.svelte-component.falsy]] When the value of the component expression is falsy (for example null, undefined, `0`, `false` or the empty string), nothing is rendered, on the client and on the server.

## svelte:self {#sec-legacy-svelte-self}

A `svelte:self` element is a component element that refers to the component that contains it.

- [[req:legacy.svelte-self.early.placement]] It is a compile error with code `svelte_self_invalid_placement` if a `svelte:self` element has no ancestor that is an if block, an each block, a snippet block or a component element (the content of a component). A key block, an await block, `svelte:boundary` or a regular element alone does not make the placement valid.
- [[req:legacy.svelte-self.deprecated]] In runes mode, the compiler MUST emit the warning `svelte_self_deprecated` for each `svelte:self` element.
- [[req:legacy.svelte-self.render]] `svelte:self` MUST instantiate the component that contains it, with the props given by its attributes, like a component element whose name refers to that component.
