---
id: sec-custom-element-lifecycle
title: Lifecycle of a hosted instance
---

An element of a custom element class does not contain a component instance when it is constructed. The instance is created after the element is connected, and destroyed after it is disconnected; in both cases one microtask later, so that a synchronous move of the element within the document (a disconnection followed by a connection) does not recreate the instance, and so that child nodes inserted together with the element exist when the instance is created.

## connectedCallback ( ) {#sec-host-connected}

```algorithm
connectedCallback(), called on host
1. Set host.[[Connected]] to true.
2. If host.[[Instance]] is not empty, return.
3. Wait until a microtask queued now runs (the rest of these steps run in that microtask).
4. If host.[[Connected]] is false or host.[[Instance]] is not empty, return.
5. Let existing be the set containing, for each child node n of host (of any node type, including text and comment nodes), the value of n's `slot` attribute if n is an element with a non-empty `slot` attribute, and "default" otherwise.
6. Let slots be a new empty Record.
7. For each name of host.[[SlotNames]], if existing contains name, do
   a. If name is "default" and host.[[Data]] has no entry "children" or ToBoolean(host.[[Data]]["children"]) is false, set host.[[Data]]["children"] to CreateSlotSnippet("default") and set slots.default to true.
   b. Otherwise set slots[name] to CreateSlotSnippet(name) ([[ref:sec-custom-element-slots]]).
8. For each attribute a of host, in order, do
   a. Let name be PropNameForAttribute(host, a's local name) ([[ref:sec-propnameforattribute]]).
   b. If host.[[Data]] has no entry name, set host.[[Data]][name] to ? ConvertHostValue(the Record of host.[[Definition]] named name or empty, a's value, toProp).
9. For each d of host.[[Definition]], do
   a. If host.[[Data]] has no entry d.[[Name]] and Get(host, d.[[Name]]) is not undefined, then
      i. Set host.[[Data]][d.[[Name]]] to Get(host, d.[[Name]]) (not converted).
      ii. Delete the own property d.[[Name]] of host.
10. Let target be host.[[ShadowRoot]] if it is not null, otherwise host.
11. Let props be a new props record whose properties are the entries of host.[[Data]], plus the implementation-reserved entries that carry slots and the value of `$host()` (host). The reserved entries are not observable by the component: they are not part of a rest element or identifier of `$props()`, of `$$props` or of `$$restProps`.
12. Let result be the result of mounting host.[[Component]] in target with props, without context, without intro transitions, and without performing a flush afterwards ([[ref:sec-mount]]).
13. If result is an abrupt completion, report it as an exception thrown by this microtask (in the reference implementation, a rejection of the promise returned by `connectedCallback`, which is unhandled) and return; host.[[Instance]] stays empty.
14. Set host.[[Instance]] to result.[[Value]].
15. Set host.[[ReflectEffect]] to CreateReflectEffect(host) ([[ref:sec-createreflecteffect]]).
16. For each type → listeners of host.[[PendingListeners]], for each listener of listeners, perform AddComponentEventListener(host, type, listener) ([[ref:sec-addcomponenteventlistener]]).
17. Set host.[[PendingListeners]] to a new empty map.
```

Step 9 handles properties that were set on an element before its class was defined: such an assignment creates an own data property, which shadows the accessor of the prototype after the upgrade. The value is taken as the prop's initial value and the own property is removed, so that the accessor takes effect.

> NOTE: When step 9 skips a prop because a value was already stored, it does not remove the own property either. In the reference implementation the own property then keeps shadowing the accessor, so later assignments to that property do not reach the instance. Whether this is intended is an open question (the property may have been written after the attribute, whereas on a defined element the later of a property assignment and an attribute change determines the stored value, [[ref:ce.attr.change-before]]), so the suite does not test what happens to the own property in that case.

- [[req:ce.lifecycle.deferred]] Connecting an element MUST NOT create the component instance synchronously: immediately after the element is inserted into a document, its shadow root (or, with `shadow: "none"`, its content) contains nothing from the component. The instance MUST be created in a microtask queued by `connectedCallback`, so that after one `await` of a resolved promise the content of the instance is in place.
- [[req:ce.lifecycle.not-connected]] If the element is no longer connected when that microtask runs, the instance MUST NOT be created.
- [[req:ce.lifecycle.attributes]] When the instance is created, each attribute of the element MUST be passed as a prop: under the name given by PropNameForAttribute and converted with ConvertHostValue, unless host.[[Data]] already has a value for that prop name: one stored by a property assignment, by `attributeChangedCallback` ([[ref:sec-host-attribute-changed]]), by an earlier creation or an earlier attribute with the same prop name, or by step 7 of [[ref:sec-host-connected]] (`children`).
- [[req:ce.lifecycle.unknown-attributes]] An attribute whose name does not correspond to any prop of the props definition (such as `id` or `data-x`) MUST also be passed as a prop, under the attribute name and without conversion. A rest element of `$props()`, or `$$restProps` in legacy mode, therefore contains it. Later changes of such attributes are not observed ([[ref:ce.attr.unobserved]]).
- [[req:ce.lifecycle.upgrade]] A prop property set on an element before its class was defined (an own property of the element) MUST be used as the initial value of that prop, without conversion, when the instance is created, and the own property MUST be removed so that later assignments go through the accessor of the class. This does not apply when a value for that prop was already stored when the instance is created (step 9a), for example by `attributeChangedCallback` for an observed attribute that the element had when it was upgraded: the stored value is then the initial value, whichever of the attribute and the property was written last.
- [[req:ce.lifecycle.target]] The instance MUST be created with the shadow root of the element as its target when the element has one ([[ref:sec-createcustomelementclass]]), and with the element itself otherwise; in the latter case its nodes are appended after the existing children of the element.
- [[req:ce.lifecycle.no-context]] The instance MUST be created without a parent component context: `getContext` in the hosted component does not see the contexts of a component whose template contains the element ([[ref:sec-getcontext]]).
- [[req:ce.lifecycle.no-flush]] Creating the instance MUST NOT flush: the instance script and the template are evaluated when the instance is created, but the effects of the instance (including `$effect` and `onMount` callbacks) run at the next flush (a later microtask, or an explicit `flushSync()`).
- [[req:ce.lifecycle.reserved]] The entries that connectedCallback adds to the props to carry slots and the host MUST NOT be observable as props: a rest element or identifier of `$props()` contains the attributes, the stored prop values and the `children` prop ([[ref:ce.slot.children]]), and in legacy mode `$$props` and `$$restProps` contain the attributes and the stored prop values but not `children` ([[ref:legacy.props.dollar-props]]); none of them contains a reserved entry.
- [[req:ce.lifecycle.no-intro]] Creating the instance MUST NOT run the intro transitions of the content rendered when it is created, including global ones (`in:fn|global`, [[ref:sec-transition-directive]]); content created later by the instance (for example by an `{#if}` block whose condition becomes true) runs its intro transitions as usual.
- [[req:ce.lifecycle.creation-error]] If evaluating the instance script or the template throws while the instance is created, the exception MUST be reported as uncaught (it is not thrown to the code that connected the element, which has already returned), and the element MUST be left without an instance, so that it renders nothing and a later connection (after a disconnection) attempts to create the instance again. As for `mount` ([[ref:api.mount.throw]]), whether an empty text node remains in the target is implementation-defined (Annex E); in an element without a shadow root, such a node is a child node of the element, so a later connection counts it as content for the default slot (step 5 of [[ref:sec-host-connected]], [[ref:ce.slot.children]]).
- [[req:ce.lifecycle.host]] Within the hosted instance, `$host()` MUST return the element ([[ref:host.value]]).

## disconnectedCallback ( ) {#sec-host-disconnected}

```algorithm
disconnectedCallback(), called on host
1. Set host.[[Connected]] to false.
2. Queue a microtask to perform the following steps:
   a. If host.[[Connected]] is false and host.[[Instance]] is not empty, then
      i. Unmount host.[[Instance]] ([[ref:sec-unmount]]).
      ii. Destroy host.[[ReflectEffect]].
      iii. Set host.[[Instance]] to empty.
```

- [[req:ce.lifecycle.destroy]] When an element with an instance is disconnected and is still disconnected one microtask later, the instance MUST be destroyed: its teardown functions and `onDestroy` callbacks run and the nodes it rendered are removed from the target.
- [[req:ce.lifecycle.move]] When an element is disconnected and connected again before that microtask runs (for example when it is moved to another parent with `append`), the instance MUST NOT be destroyed or recreated: its internal state is preserved.
- [[req:ce.lifecycle.reconnect]] When an element whose instance was destroyed is connected again, a new instance MUST be created as for the first connection. The stored prop values (the last values set through properties, attributes or reflection) are passed to it; the internal state of the destroyed instance is not.

Whether style elements added to the shadow root by the instance ([[ref:ce.compile.css-injected]]) are removed when the instance is destroyed is implementation-defined (Annex E).
