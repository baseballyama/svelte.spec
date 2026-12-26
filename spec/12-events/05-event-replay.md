---
id: sec-event-replay
title: Replay of load and error events during hydration
---

Some elements fire `load` or `error` events as soon as the browser has parsed them, which can happen before the component is hydrated and its listeners exist. The implementation captures such events in the server-rendered HTML and dispatches them again after hydration.

The **load/error elements** are the regular elements named `body`, `embed`, `iframe`, `img`, `link`, `object`, `script`, `style` and `track`. A load/error element **may receive load events** when it has an event attribute named exactly `onload` or `onerror` (an attribute with the `capture` suffix, such as `onloadcapture`, does not count), a spread attribute, or a `use:` directive ([[ref:sec-use-directive]]). The **replayed types** of such an element are `load` and `error` when it has a spread attribute or a `use:` directive; otherwise they are `load` if it has an `onload` event attribute, and `error` if it has an `onerror` event attribute. An attach tag ([[ref:sec-attach-tag]]) does not make an element one that may receive load events, and a `svelte:element` is never a load/error element.

A load/error element that may receive load events and that also has an attribute whose name is an ASCII case-insensitive match for `onload` or `onerror` without being exactly `onload` or `onerror` (for example `ONLOAD="..."`, which is an ordinary attribute, [[ref:event.early.invalid-handler]]) is a **conflicting load/error element**. The requirements of this clause do not apply to conflicting load/error elements: how they are server-rendered and hydrated is implementation-defined ([[ref:sec-annex-e-events]]).

> NOTE: For a conflicting load/error element, the reference implementation serializes the user's attribute, lowercased, before its own recording attribute of the same name. The HTML parser keeps only the first of two attributes with the same name, so the event is not recorded and not replayed. On hydration the reference removes the attributes `onload` and `onerror` unconditionally, which also removes the user's attribute, so the hydrated element differs from the element that client rendering creates.

## Runtime semantics: server {#sec-event-replay-server}

- [[req:event.replay.server]] Server rendering of a load/error element that may receive load events MAY add attributes to the element that record a `load` or `error` event received before hydration. These attributes, and their text, are implementation-defined. Server rendering MUST NOT add them to other elements; in particular an element that is not a load/error element (for example `video`), or a load/error element with none of the attributes and directives above, has no such attributes.

## Runtime semantics: hydration {#sec-event-replay-hydration}

When a load/error element that may receive load events is hydrated:

1. The attributes added by server rendering under [[ref:event.replay.server]] are removed from the element.
2. If the element received an event of one of its replayed types after it was parsed and before it was hydrated, the most recent such event object is dispatched again on the element in a microtask after the element's listeners have been attached, provided that the element is still connected at that time.

- [[req:event.replay.attributes-removed]] After hydration, a load/error element that is not a conflicting load/error element MUST NOT have the attributes that server rendering added under [[ref:event.replay.server]]; its attributes are those that client rendering would give it, except that an attribute covered by [[ref:attr.runtime.hydration-src]] (such as the `src` of an `img`) keeps its server-rendered value if it differs from the client value.
- [[req:event.replay.dispatch]] When a load/error element that may receive load events, and that is not a conflicting load/error element, received an event of one of its replayed types between the parsing of the server-rendered HTML (with the host running inline event handler attributes and inline scripts, as a browser does) and its hydration, the runtime MUST dispatch that event object again on the element in a microtask after hydration, so that the element's `onload` or `onerror` handler, its spread event handlers, and listeners added by its actions, are called.
- [[req:event.replay.most-recent]] When the element received several such events before hydration, only the most recent one MUST be dispatched again.
- [[req:event.replay.disconnected]] The runtime MUST NOT dispatch the event again if the element is no longer connected when the microtask runs.

Whether an event of a type that is not a replayed type of the element (for example an `error` event received by an `img` that has only an `onload` attribute) is dispatched again is implementation-defined; the reference does not record it.

> NOTE: A host that does not run inline event handler attributes (for example a DOM implementation with scripting disabled) never records such events, and nothing is replayed.
