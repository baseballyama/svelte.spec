---
id: sec-events
title: Event handling
---

A component listens to DOM events by giving an element an **event attribute**: an attribute whose name starts with `on` and whose value is an expression, such as `onclick={handler}`. Event attributes are ordinary attributes syntactically ([[ref:sec-attributes]]); this chapter specifies which attributes are event attributes, how their values are turned into listeners, and the order in which listeners run.

This chapter specifies:

- event attributes on regular elements: their classification, the event type and phase they listen to, the early errors and warnings that apply to them, and how the handler value is evaluated and called ([[ref:sec-event-attributes]]);
- **event delegation**, by which handlers for common event types are run by a listener at the root of the application rather than by a listener on each element, and the order of delegated handlers relative to other listeners ([[ref:sec-event-delegation]]);
- event handlers in spread attributes ([[ref:sec-event-spread]]);
- event attributes on components (callback props) and on other kinds of elements ([[ref:sec-event-other-elements]]);
- the replay, during hydration, of `load` and `error` events that fired before the component was hydrated ([[ref:sec-event-replay]]).

The `on` function of the `svelte/events` module adds a listener that takes part in the ordering of delegated handlers; this chapter defines the operation it performs ([[ref:sec-addmanagedlistener]]) and the module is specified by [[ref:sec-svelte-events]]. Event attributes on `svelte:window`, `svelte:document` and `svelte:body` are specified by [[ref:sec-special-elements]]. The legacy `on:` directive is specified in Annex B; this chapter specifies only the error for mixing it with event attributes ([[ref:event.early.mixed]]).
