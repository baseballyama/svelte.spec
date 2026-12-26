---
id: sec-custom-element-data
title: Custom elements in templates
---

This clause specifies how the template of any component (whether or not it is a custom element component) applies attributes to a **custom element** that it renders: a regular element whose name contains `-`, or a regular element with an `is` attribute ([[ref:sec-attribute-runtime]]). The element may be an element of a class created by this chapter, of any other custom element class, or of no class at all (not yet defined). Spread attributes on custom elements are specified in [[ref:sec-applyspreadattributes]], event attributes in [[ref:sec-event-custom-elements]], and the `class` and `style` attributes in [[ref:sec-class-and-style-attributes]].

## Runtime semantics: client {#sec-custom-element-data-client}

Every attribute of a custom element other than an event attribute, `class`, `style` and `autofocus` (including attributes whose value is static text, and attributes without a value, whose value is true) is applied with SetCustomElementData when the element is created; an attribute whose value depends on reactive state is applied again, in a `render` effect, whenever its value changes. The attribute name is used exactly as written in the source (its case is preserved).

### SetCustomElementData ( el, name, value ) {#sec-setcustomelementdata}

```algorithm
SetCustomElementData(el, name, value)
1. Perform the remaining steps with no active reaction or effect: reads of reactive state made by code they call (such as a property setter of el) are not tracked ([[ref:sec-effect-tracking]]).
2. Let key be the value of el's `is` attribute if it has one whose value is not the empty String, otherwise el's local name.
3. If customElements.get(key) is not undefined, or a previous SetCustomElementData for an element with the same key found it defined, then
   a. Let setters be SetterNames(el) ([[ref:sec-setternames]]).
   b. Let useProperty be true if setters contains name, false otherwise.
4. Else let useProperty be true if value is an Object that does not have a [[Call]] internal method (`typeof value` is `"object"`, and value is not null), false otherwise. A function value is therefore not assigned as a property.
5. If useProperty is true, set the property name of el to value.
6. Else if value is undefined or null, remove the attribute name of el if present, and forget the value this algorithm last set for the attribute name of el.
7. Else, if ToString(value) differs from the value this algorithm last set for the attribute name of el, call el.setAttribute(name, ToString(value)).
8. Return unused.
```

### SetterNames ( el ) {#sec-setternames}

SetterNames(*el*) is the set of the names of the properties that have a setter on *el* or on an object of its prototype chain before `Element.prototype`, excluding `innerHTML`, `textContent` and `innerText`. The implementation MAY compute it once per key (the first time an element with that key is seen while the key is defined) and reuse the result for other elements with the same key.

- [[req:ce.data.setter]] When the custom element is defined (registered in `customElements` under its name or `is` value) and has a property setter named like the attribute, the value MUST be assigned to that property, unchanged (not converted to a String).
- [[req:ce.data.defined-no-setter]] When the custom element is defined and has no such setter, the value MUST be set as an attribute, converted to a String (an object becomes `"[object Object]"`).
- [[req:ce.data.undefined-object]] When the custom element is not defined, a value that is an object (including an array, but not a function) MUST be assigned to the property of the same name.
- [[req:ce.data.undefined-primitive]] When the custom element is not defined, a value that is not an object, or is a function, MUST be set as an attribute converted to a String (true becomes `"true"`, including for an attribute written without a value), and undefined or null MUST remove the attribute.
- [[req:ce.data.case]] The property name MUST be the attribute name as written in the source, with its case preserved (for example `camelCase={value}` assigns the property `camelCase`).
- [[req:ce.data.update]] When the value of a dynamic attribute changes, SetCustomElementData MUST be performed again with the new value.
- [[req:ce.data.is-attribute]] A regular element with an `is` attribute MUST be treated as a custom element whose key is the value of `is`, or its local name when that value is undefined, null or the empty String (an element with an ordinary local name is then a custom element that is not defined).
- [[req:ce.data.untracked]] Code run by the assignment (such as a setter of the element) MUST run outside of any reaction: `$effect.tracking()` returns false in it, and reactive state it reads does not become a dependency of the template effect.
- [[req:ce.data.event-attribute]] An attribute of a custom element for which IsEventAttribute is true ([[ref:sec-iseventattribute]]) MUST be handled as an event attribute ([[ref:event.custom-element]]), whether or not the element is defined, and even when SetterNames of the element contains its name (whether the setter is declared by the element class, such as a setter `onfoo`, or inherited, such as `onclick` of `HTMLElement.prototype`): it adds a listener (or a delegated handler), and SetCustomElementData is not performed for it, so that the setter is not called, no property is assigned and no attribute is set.
- [[req:ce.data.svelte-element]] A Svelte custom element (of a class created by [[ref:sec-createcustomelementclass]]) rendered in a template MUST receive its declared props as property assignments, so that values of any type, including objects, arrays, Booleans and functions, reach the hosted instance unchanged.

### Spread attributes on custom elements {#sec-custom-element-data-spread}

Spread attributes are not applied with SetCustomElementData but with ApplySpreadAttributes ([[ref:sec-applyspreadattributes]]), which treats custom elements differently:

- [[req:ce.data.spread]] A property of a spread attribute on a custom element MUST be applied as follows, whether or not the element is defined: when the element has a property setter with that name (SetterNames of the element), the value is assigned to the property, unchanged, whatever its type (including a String); otherwise, undefined or null removes the attribute (it is not assigned as a property), a function value is not applied at all, and any other value, including an object on an element that is not defined, is set as an attribute converted to a String (an object becomes `"[object Object]"`). The name is the name of the property as written, in any case: a spread of `{ fooBar: v }` uses the setter `fooBar`, or the attribute `fooBar`. As for any spread property (step 6.c of [[ref:sec-applyspreadattributes]]), a property whose value is undefined and was undefined in the previous merged object, including when the element is created, is not applied, unless the element still has the attribute: a setter is not called with undefined at mount, but hydration removes an attribute that the server rendered and whose value on the client is undefined ([[ref:hydrate.attribute.repair]]). The names `defaultValue` and `defaultChecked` are excepted: their value, null for a property that disappeared included, MUST be assigned to the property of that name, whether or not the element has a setter for it (step 6.l).

When several properties disappear in one update, the order in which null is applied for them is implementation-defined, and so is whether null is applied for a property that disappears and whose value in the previous merged object was undefined (Annex E).

## Runtime semantics: hydration {#sec-custom-element-data-hydration}

- [[req:ce.data.hydration]] When hydrating, SetCustomElementData MUST be performed for every attribute it applies to, as on the client, regardless of the attributes rendered by the server: in particular, property setters of a defined custom element are called with the values of the client, and an attribute that is not assigned to a setter and whose client value is undefined or null is removed.

> NOTE: The reference implementation removes the attribute when the client value is null but keeps the one that the server rendered when it is undefined, also for an attribute that comes from a spread attribute. This is a defect (Annex F).

## Runtime semantics: server {#sec-custom-element-data-server}

Server rendering serializes the attributes of a custom element like those of other regular elements ([[ref:sec-attribute-runtime-server]]), with this difference:

- [[req:ce.data.server-spread-case]] The names of attributes that come from a spread attribute on a custom element MUST be rendered with their case preserved (a spread of `{ fooBar: 1 }` renders `fooBar="1"`), whereas they are lowercased on other HTML elements.

> NOTE: On the server there is no custom element registry, so values that the client would assign as properties (for example objects) are serialized as attribute values by the general rules, and an attribute without a value is rendered with the empty String as value although the client sets it to `"true"` on an element that is not defined.
