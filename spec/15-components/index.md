---
id: sec-components
title: Components
---

A **component** is the value that a component module exports as its default export ([[ref:sec-component-interface]]). A **component instance** is created when a component is instantiated: by a component element in the template of another component, by `mount` or `hydrate` on the client, or by `render` on the server. Each instance has its own state, its own component context and its own effects.

This chapter specifies:

- the syntax of component elements and how the component they refer to is determined, including dynamic components in runes mode ([[ref:sec-component-elements]]);
- how the attributes, spread attributes, snippet blocks and content of a component element become the props object of the child instance ([[ref:sec-component-props-object]]);
- the creation, the component context and the destruction of component instances, and the contract of the component value ([[ref:sec-component-instantiation]]);
- the context API: `setContext`, `getContext`, `hasContext`, `getAllContexts` and `createContext` ([[ref:sec-context]]);
- the lifecycle functions `onMount` and `onDestroy`, and the behavior of `beforeUpdate` and `afterUpdate` in runes mode ([[ref:sec-lifecycle]]);
- the basic behavior of `mount` and `unmount` ([[ref:sec-component-mount]]).

The following related subjects are specified elsewhere:

- the props declared by a component with `$props()` and `$bindable()` ([[ref:sec-props-rune]], [[ref:sec-bindable-rune]]);
- `bind:` directives on component elements ([[ref:sec-bind-component-props]]) and `bind:this` ([[ref:sec-bind-this]]);
- attachments on component elements ([[ref:sec-attach-component]]) and callback props ([[ref:sec-event-callback-props]]);
- CSS custom properties passed to components ([[ref:sec-component-custom-properties]]);
- the instance exports object ([[ref:sec-component-instance-exports]]);
- `svelte:component` and `svelte:self` ([[ref:sec-special-elements]]);
- `hydrate`, `render` and the complete options of the imperative component API ([[ref:sec-ssr-hydration]]);
- legacy component features (`export let` props, `let:` directives, the `slot` attribute, `on:` directives on components, `beforeUpdate` and `afterUpdate` in legacy mode, the `events` option of `mount`, class components): Annex B ([[ref:sec-annex-b-legacy]]).

## Conventions {#sec-components-conventions}

In this chapter, **development mode** and **production mode** have the meaning of [[ref:sec-props-conventions]]. A **parent** instance is the instance whose template contains the component element that created a **child** instance. The **current component context** is the value returned by CurrentComponentContext() ([[ref:sec-currentcomponentcontext]]).

Unless a requirement says otherwise, the runtime semantics of this chapter apply to components in runes mode ([[ref:sec-mode-determination]]). Where legacy mode behaves differently, the difference is stated and specified in Annex B.
