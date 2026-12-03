---
id: sec-custom-element-slots
title: Slots
---

The children of a host (its light DOM) are not rendered by the component. Instead, the `slot` elements of the component's template ([[ref:sec-special-elements-legacy]]) are rendered as native HTML [`slot` elements](https://html.spec.whatwg.org/multipage/scripting.html#the-slot-element), to which the browser assigns the children of the host. Slotted content is therefore always created, whether or not the component renders a `slot` for it, and it is never rendered more than once.

## Instantiating a slot element in a hosted instance {#sec-custom-element-slot-instantiation}

When a `slot` element of the template is instantiated in a component instance whose `$host()` value is a host, InstantiateHostedSlot replaces the legacy slot semantics.

### InstantiateHostedSlot ( slot, host, anchor ) {#sec-instantiatehostedslot}

```algorithm
InstantiateHostedSlot(slot, host, anchor)
1. Let name be the slot name of slot ("default" if it has no name attribute).
2. If host.[[ShadowRoot]] is not null, then
   a. Let element be a new HTML `slot` element. If name is not "default", set its `name` attribute to name.
   b. Insert element before anchor.
   c. If slot has fallback content (children), instantiate that content inside element.
   d. Return.
3. Otherwise, use the legacy slot semantics with the slots passed by connectedCallback ([[ref:sec-host-connected]]): if a slot snippet was passed for name (because the host had a child for that slot when the instance was created), call it, which inserts CreateSlotSnippet(name)'s `slot` element; otherwise instantiate the fallback content, if any, in place.
```

### CreateSlotSnippet ( name ) {#sec-createslotsnippet}

CreateSlotSnippet(*name*) returns a snippet-like function that, when rendered at an anchor, inserts a new empty HTML `slot` element before the anchor, with its `name` attribute set to *name* unless *name* is `"default"`.

- [[req:ce.slot.native]] With a shadow root, each `slot` element of the template MUST be rendered as a native `slot` element in the shadow root (with the same `name` attribute, and none for the default slot), whether or not the host has children for it; the children of the host are assigned to it by the HTML slot assignment algorithm.
- [[req:ce.slot.fallback]] With a shadow root, the fallback content of a `slot` element of the template MUST be rendered as the children of the native `slot` element, where the browser shows it when no node is assigned to the slot.
- [[req:ce.slot.children]] When the host has, at the time the instance is created, a child node for the default slot (any child node that is not an element with a non-empty `slot` attribute, including text and comment nodes), the component's template has a default `slot` element, and no truthy `children` value is stored for the host, the instance MUST receive a `children` prop that renders an empty native default `slot` element. In runes mode `{@render children()}` therefore renders a `slot` element. In legacy mode the value reaches a declared `children` prop (`export let children`), but `$$props` does not contain it ([[ref:ce.lifecycle.reserved]]). That `children` value is stored with the other prop values of the host (step 7 of [[ref:sec-host-connected]]): it replaces a falsy value stored under `children` (for example null set through a `children` property), and it is also passed to instances created on later connections, even if the host no longer has children then. Otherwise the `children` prop is not provided.
- [[req:ce.slot.slots-object]] In legacy mode, `$$slots` in a hosted instance MUST contain, with a truthy value, exactly the slot names of the component for which the host had a child (an element whose `slot` attribute is that name, or for `default` any other child node) at the time the instance was created, and `default` when the instance receives a truthy `children` prop ([[ref:ce.slot.children]]), which an instance created on a later connection receives even if the host no longer has children.
- [[req:ce.slot.no-shadow]] With `shadow: "none"`, a `slot` element of the template for which the host had a child when the instance was created MUST be rendered as an empty native `slot` element; for any other `slot` element, its fallback content MUST be rendered in place, without a `slot` element.
- [[req:ce.slot.regular-instance]] When a custom element component is instantiated as an ordinary component (with `mount`, `hydrate`, `render` or as a child component), its `slot` elements MUST behave as in a component that is not a custom element component: no native `slot` element is created, and the content passed by the parent, or else the fallback content, is rendered in place ([[ref:sec-special-elements-legacy]]).

> NOTE: Because slotted content belongs to the host, `let:` directives have no effect on it, and a slot inside an `{#each}` block does not duplicate the slotted content. Which children are assigned to a native `slot` is defined by HTML and can change after the instance is created, but `$$slots` reflects only the children present when the instance was created, and the `children` prop only the children present when an instance of the host was first created with a default-slot child ([[ref:ce.slot.children]]).
