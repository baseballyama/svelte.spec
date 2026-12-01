---
id: sec-svelte-body
title: The svelte:body element
---

The `<svelte:body>` element adds event listeners, actions and attachments to the `body` element of the document (`document.body`) for as long as the component instance that contains it exists. It is a root-only, childless special element ([[ref:sec-special-elements-syntax]]).

```svelte
<svelte:body onmouseenter={enter} use:someAction />
```

## Static semantics: early errors {#sec-svelte-body-early-errors}

The placement, uniqueness and content rules are those of [[ref:sec-special-elements-early-errors]].

- [[req:svelte-body.attributes]] It is a compile error with code `svelte_body_illegal_attribute` if a `svelte:body` element has a spread attribute or an attribute that is not an event attribute ([[ref:sec-iseventattribute]]).
- [[req:svelte-body.directives-allowed]] Event attributes, `use:` directives, attachments, `bind:` directives (subject to [[ref:sec-bindings]]) and legacy `on:` directives MUST be accepted on `svelte:body`.

The bindings of `svelte:window` and `svelte:document` are not valid on `svelte:body` ([[ref:sec-bindings]]). As on `svelte:window`, `class:` and `style:` directives are accepted and have no effect ([[ref:svelte-window.class-directive-ignored]]).

The warning `attribute_global_event_reference` applies to its event attributes ([[ref:event.warn.global-reference]]).

## Runtime semantics: client {#sec-svelte-body-client}

### InstantiateBodyElement ( element ) {#sec-instantiatebodyelement}

InstantiateBodyElement is InstantiateWindowElement ([[ref:sec-instantiatewindowelement]]) with `document.body` (the value at the time the element is instantiated) as target. Bindings of `svelte:body` are those of an element ([[ref:sec-bindings]]) with `document.body` as the element.

- [[req:svelte-body.bind-this]] `bind:this` on `svelte:body` MUST set its bound expression to `document.body`.
- [[req:svelte-body.event]] An event attribute of `svelte:body` MUST add a listener for its event type to `document.body` (never delegated): dispatching that event on the body element, or an event that bubbles to it, calls the handler.
- [[req:svelte-body.event.non-bubbling]] Because the listener is on the body element itself, events that do not bubble, such as `mouseenter` and `mouseleave` dispatched on the body element, MUST reach the handler.
- [[req:svelte-body.event.teardown]] When the component instance is destroyed, the listeners of `svelte:body` MUST be removed.
- [[req:svelte-body.action]] A `use:` action or an attachment on `svelte:body` MUST be called with `document.body` as its node, and its cleanup MUST run when the component instance is destroyed.

## Runtime semantics: server {#sec-svelte-body-server}

- [[req:svelte-body.server]] Server rendering MUST output nothing for `svelte:body`, MUST NOT add attributes to any body element, and MUST NOT evaluate the expressions of its attributes and directives.

## Runtime semantics: hydration {#sec-svelte-body-hydration}

Hydration performs InstantiateBodyElement ([[ref:sec-instantiatebodyelement]]) as on the client.
