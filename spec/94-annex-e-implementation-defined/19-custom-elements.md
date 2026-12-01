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
- Whether style elements that an instance added to the shadow root of its host are removed when the instance is destroyed (the reference implementation keeps them) ([[ref:sec-host-disconnected]]).
- Which listeners of component events are registered on a new instance created when a host is connected again after its previous instance was destroyed ([[ref:sec-host-event-listeners]]).
- The behavior of a prop listed in the `props` configuration under a local name that differs from the name under which the prop is passed (for example `props: { baz: ... }` for `let { 'b-az': baz } = $props()`) ([[ref:sec-props-definition]]).
- Whether SetterNames is computed per element or once per custom element name, and therefore whether setters defined on individual elements of a class are taken into account ([[ref:sec-setcustomelementdata]]).
- The wording of the messages of `options_missing_custom_element`, `custom_element_props_identifier`, `svelte_options_invalid_customelement`, `svelte_options_invalid_customelement_props`, `svelte_options_invalid_customelement_shadow`, `svelte_options_invalid_tagname` and `svelte_options_reserved_tagname`.
