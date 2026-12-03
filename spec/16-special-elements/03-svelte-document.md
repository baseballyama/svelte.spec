---
id: sec-svelte-document
title: The svelte:document element
---

The `<svelte:document>` element adds event listeners, bindings, actions and attachments to the `document` object for as long as the component instance that contains it exists. It is a root-only, childless special element ([[ref:sec-special-elements-syntax]]).

```svelte
<svelte:document onvisibilitychange={handle} bind:activeElement={focused} />
```

## Static semantics: early errors {#sec-svelte-document-early-errors}

The placement, uniqueness and content rules are those of [[ref:sec-special-elements-early-errors]].

- [[req:svelte-document.attributes]] It is a compile error with code `illegal_element_attribute` if a `svelte:document` element has a spread attribute or an attribute that is not an event attribute ([[ref:sec-iseventattribute]]).
- [[req:svelte-document.directives-allowed]] Event attributes, `bind:` directives (subject to [[ref:sec-bindings]]), `use:` directives, attachments and legacy `on:` directives MUST be accepted on `svelte:document`.

The bindings that are valid on `svelte:document` are `activeElement`, `fullscreenElement`, `pointerLockElement` and `visibilityState`, together with the bindings that are valid on every element target such as `bind:this` ([[ref:sec-bindings]]). As on `svelte:window`, `class:` and `style:` directives are accepted and have no effect ([[ref:svelte-window.class-directive-ignored]]).

The warning `attribute_global_event_reference` applies to its event attributes ([[ref:event.warn.global-reference]]).

## Runtime semantics: client {#sec-svelte-document-client}

### InstantiateDocumentElement ( element ) {#sec-instantiatedocumentelement}

InstantiateDocumentElement is InstantiateWindowElement ([[ref:sec-instantiatewindowelement]]) with the `document` object as target, and with CreateDocumentBinding in place of CreateWindowBinding.

- [[req:svelte-document.event]] An event attribute of `svelte:document` MUST add a listener for its event type to the `document` object (never delegated): dispatching that event on `document`, or an event that bubbles to `document`, calls the handler.
- [[req:svelte-document.event.teardown]] When the component instance is destroyed, the listeners of `svelte:document` MUST be removed.
- [[req:svelte-document.action]] A `use:` action or an attachment on `svelte:document` MUST be called with the `document` object as its node, and its cleanup MUST run when the component instance is destroyed.

### CreateDocumentBinding ( name, binding ) {#sec-createdocumentbinding}

All bindings of `svelte:document` other than `this` are read-only bindings: they write values from `document` to the bound expression and never write to `document`.

| Binding | Value | Updated on |
|---|---|---|
| `activeElement` | `document.activeElement` | `focusin` events on `document`, and `focusout` events on `document` whose `relatedTarget` is null |
| `fullscreenElement` | `document.fullscreenElement` | `fullscreenchange` events on `document` |
| `pointerLockElement` | `document.pointerLockElement` | `pointerlockchange` events on `document` |
| `visibilityState` | `document.visibilityState` | `visibilitychange` events on `document` |

```algorithm
CreateDocumentBinding(name, binding)
1. If name is `this`, perform the `bind:this` semantics of [[ref:sec-bindings]] with the `document` object and return unused.
2. Let update be a function that, with ActiveReaction and ActiveEffect set to null, assigns the value given by the table above for name to the bound expression of binding.
3. Call update() now.
4. Add a listener on `document` for each event type of the table row of name that calls update() (for `activeElement`, ignoring `focusout` events whose `relatedTarget` is not null).
5. Return unused.
```

The listeners are removed when the component instance is destroyed.

- [[req:svelte-document.bind-this]] `bind:this` on `svelte:document` MUST set its bound expression to the `document` object.
- [[req:svelte-document.bind.active-element]] `bind:activeElement` MUST set the bound expression to `document.activeElement` when the element is instantiated, and again when focus moves (after a `focusin` event, and after a `focusout` event whose `relatedTarget` is null, so that removing focus updates the value to `document.activeElement`, typically the `body` element).

> NOTE: When the focused element is removed from the document, HTML's focusing steps run the focus fixup, which fires neither `blur` nor `focusout`, so the bound value keeps the removed element until focus moves again.
- [[req:svelte-document.bind.fullscreen-element]] `bind:fullscreenElement` MUST set the bound expression to `document.fullscreenElement` when the element is instantiated and after every `fullscreenchange` event on `document`.
- [[req:svelte-document.bind.pointer-lock-element]] `bind:pointerLockElement` MUST set the bound expression to `document.pointerLockElement` when the element is instantiated and after every `pointerlockchange` event on `document`.
- [[req:svelte-document.bind.visibility-state]] `bind:visibilityState` MUST set the bound expression to `document.visibilityState` when the element is instantiated and after every `visibilitychange` event on `document`.
- [[req:svelte-document.bind.readonly]] Assigning to the bound expression of a `svelte:document` binding MUST NOT change `document` and MUST NOT throw.
- [[req:svelte-document.bind.teardown]] After the component instance is destroyed, events on `document` MUST NOT update the bound expressions any more.

## Runtime semantics: server {#sec-svelte-document-server}

- [[req:svelte-document.server]] Server rendering MUST output nothing for `svelte:document` and MUST NOT evaluate the expressions of its attributes and directives.

## Runtime semantics: hydration {#sec-svelte-document-hydration}

Hydration performs InstantiateDocumentElement ([[ref:sec-instantiatedocumentelement]]) as on the client.
