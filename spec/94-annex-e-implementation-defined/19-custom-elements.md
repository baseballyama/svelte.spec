---
id: sec-annex-e-custom-elements
title: Custom elements
---

## Implementation-defined aspects of custom elements {#sec-annex-e-custom-elements-list}

- The names, enumerability and number of the own and inherited properties that a host uses to hold its internal slots, and the `name` of the custom element class ([[ref:sec-createcustomelementclass]]).
- The behavior when the tag of the custom element configuration is the empty String (the reference implementation calls `customElements.define("", ...)`, which throws when the module is evaluated) ([[ref:sec-definecomponentelement]]).
- The behavior for a configured `attribute` that contains ASCII uppercase letters (the reference implementation lowercases it in `observedAttributes` and for reflection, but compares it case-sensitively in PropNameForAttribute, so that the attribute does not set the prop) ([[ref:sec-propnameforattribute]]).
- The behavior when the value of an attribute of a prop of type `"Array"` or `"Object"` is not valid JSON ([[ref:sec-host-attribute-changed]]).
- The order in which the attributes of several reflected props are written ([[ref:sec-createreflecteffect]]).
- Whether an empty text node remains in the target of a host when the creation of its instance throws (the reference leaves the one that `mount` appended as an anchor), and therefore whether a host without a shadow root and without child nodes of its own receives a `children` prop when it is connected again ([[ref:ce.lifecycle.creation-error]], [[ref:ce.slot.children]]).
- Whether style elements that an instance added to the shadow root of its host are removed when the instance is destroyed (the reference implementation keeps them) ([[ref:sec-host-disconnected]]).
- The this value with which a listener added to a host with `addEventListener` is called for a component event (the reference implementation passes an internal object, not the host; for DOM events the this value is defined by DOM) ([[ref:sec-addcomponenteventlistener]]).
- The behavior when the `props` configuration lists a name that is also an export name of the component (the reference implementation defines the prop accessors as non-configurable, so defining the export accessor throws a TypeError when the module is evaluated, and the tag is not defined) ([[ref:sec-createcustomelementclass]]).
- The position, in the props definition and therefore in `observedAttributes`, of prop names that are array indices (the reference implementation holds the props definition in an ordinary object, so such names come first, in ascending numeric order, as in OrdinaryOwnPropertyKeys) ([[ref:sec-createcustomelementclass]]).
- The number of component event registrations kept when the same listener is added to a host more than once for the same type, and how many of them `removeEventListener` removes (the reference implementation registers the listener once per call, so that it is called once per call for each component event, and keeps only the last registration per listener for removal) ([[ref:sec-addcomponenteventlistener]]).
- The behavior of a component event dispatch when a listener added with `addEventListener` is not callable, for example an object with a `handleEvent` method (the reference implementation throws a TypeError from the call of the dispatcher, and the listeners after it are not called) ([[ref:sec-addcomponenteventlistener]]).
- Which listeners of component events are registered on a new instance created when a host is connected again after its previous instance was destroyed, including listeners removed with `removeEventListener` while an earlier instance existed ([[ref:sec-host-event-listeners]], [[ref:ce.event.remove]]).
- The behavior of a prop listed in the `props` configuration under a local name that differs from the name under which the prop is passed (for example `props: { baz: ... }` for `let { 'b-az': baz } = $props()`) ([[ref:sec-props-definition]]).
- Whether SetterNames is computed per element or once per custom element name, and therefore whether setters defined on individual elements of a class are taken into account ([[ref:sec-setcustomelementdata]]).
- The wording of the messages of `options_missing_custom_element`, `custom_element_props_identifier`, `svelte_options_invalid_customelement`, `svelte_options_invalid_customelement_props`, `svelte_options_invalid_customelement_shadow`, `svelte_options_invalid_tagname` and `svelte_options_reserved_tagname`.
