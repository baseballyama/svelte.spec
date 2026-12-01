---
id: sec-bindings
title: Bindings (bind:)
---

A **binding** connects a property of an element, of a special element or of a component instance to an assignable place in the component that contains it, so that data flows in both directions: the element is updated when the bound value changes, and the bound value is assigned when the element changes. Bindings are written with the `bind:` directive.

This chapter specifies:

- the syntax of directives in a start tag and of the `bind:` directive, and the early errors that apply to every binding ([[ref:sec-bind-directive]]);
- which binding names are valid on which elements, and the early errors of invalid targets ([[ref:sec-bind-targets]]);
- the runtime model shared by all bindings: binding accessors, update timing, read-only and two-way bindings ([[ref:sec-bind-runtime]]);
- the bindings of form controls: `value`, `checked`, `indeterminate`, `group` and `files` ([[ref:sec-bind-form-controls]]), and of `select` ([[ref:sec-bind-select]]);
- the content bindings of `contenteditable` elements ([[ref:sec-bind-contenteditable]]);
- media bindings of `audio` and `video` and the size bindings of `img` and `video` ([[ref:sec-bind-media]]);
- dimension bindings ([[ref:sec-bind-dimensions]]) and the other element bindings `open` and `focused` ([[ref:sec-bind-other]]);
- `bind:this` ([[ref:sec-bind-this]]);
- bindings to component props ([[ref:sec-bind-component-props]]);
- server rendering and hydration of bindings ([[ref:sec-bind-server]]).

The bindings of `svelte:window` and `svelte:document` are listed in [[ref:sec-bind-targets]] and validated by this chapter; their runtime semantics are specified with those special elements ([[ref:sec-svelte-window]], [[ref:sec-svelte-document]]). Bindings are not available with custom renderers ([[ref:sec-custom-renderers]]). The `$bindable` rune, which a component uses to declare that a prop may be bound, is specified in [[ref:sec-bindable-rune]].

## Terms {#sec-bindings-terms}

- The **binding name** of a `bind:` directive is the property it binds (`value` in `bind:value`).
- The **binding expression** of a `bind:` directive is the expression whose value is the **bound value**.
- A **function binding** is a `bind:` directive whose binding expression is a getter/setter pair ([[ref:sec-bind-directive-static-semantics]]).
- A **two-way** binding writes the bound value to the element when it changes and assigns the bound value when the element changes. A **read-only** binding only assigns the bound value; the element is never written. Which bindings are read-only is given by [[ref:sec-bind-targets-table]].
- The **bound element** of a binding is the element, special element or component on whose start tag the directive appears.
