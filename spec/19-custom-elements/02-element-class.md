---
id: sec-custom-element-class
title: The custom element class
---

## Creating the class {#sec-custom-element-class-creation}

### CreateCustomElementClass ( component, definition, slotNames, exportNames, shadowInit, extend ) {#sec-createcustomelementclass}

```algorithm
CreateCustomElementClass(component, definition, slotNames, exportNames, shadowInit, extend)
1. Let C be a new class that extends HTMLElement, whose constructor, when called (by the custom element construction or upgrade steps of HTML), performs:
   a. Perform ? super() (the HTMLElement constructor). Let host be the this value.
   b. Initialize the internal slots of host as listed in [[ref:sec-custom-elements-conventions]]: host.[[Component]] is component, host.[[Definition]] is definition, host.[[SlotNames]] is slotNames.
   c. If shadowInit is not empty, set host.[[ShadowRoot]] to ? host.attachShadow(shadowInit) (calling the attachShadow method found on host).
2. Define on C a static getter `observedAttributes` that returns a new Array containing, for each d of definition in order, the result of String.prototype.toLowerCase (full Unicode default case conversion, not only ASCII) applied to d.[[Attribute]] if it is not empty, otherwise to d.[[Name]].
3. Define on C.prototype the methods `connectedCallback` ([[ref:sec-host-connected]]), `disconnectedCallback` ([[ref:sec-host-disconnected]]), `attributeChangedCallback` ([[ref:sec-host-attribute-changed]]), `addEventListener` and `removeEventListener` ([[ref:sec-host-event-listeners]]).
4. For each d of definition, define on C.prototype an accessor property named d.[[Name]] with get HostPropGet(d.[[Name]]) and set HostPropSet(d.[[Name]]) ([[ref:sec-hostpropget]], [[ref:sec-hostpropset]]).
5. For each name of exportNames, do
   a. If definition contains a Record whose [[Name]] is name (which happens when the `props` configuration lists an export name), the behavior is implementation-defined (Annex E).
   b. Define on C.prototype an accessor property named name with no setter, whose getter, called on host, returns host.[[Instance]][name] if host.[[Instance]] is not empty, and undefined otherwise.
6. If extend is not empty and ToBoolean(extend) is true, set C to ? Call(extend, undefined, « C »).
7. Set component.element to C.
8. Return C.
```

The internal methods and properties that the implementation uses to hold the internal slots MAY be observable as own or inherited properties of the host (Annex E); their names are implementation-defined and conforming programs do not use them.

- [[req:ce.class.shadow-default]] When the configuration has no `shadow` property, or `shadow: "open"`, the constructor MUST attach an open shadow root to the element: `element.shadowRoot` is a ShadowRoot whose mode is `"open"` as soon as the element is constructed, before it is connected and before the component instance exists.
- [[req:ce.class.shadow-none]] With `shadow: "none"`, the constructor MUST NOT attach a shadow root: `element.shadowRoot` stays null, and the component instance renders into the element itself ([[ref:sec-host-connected]]).
- [[req:ce.class.shadow-init]] With a `shadow` object literal, the constructor MUST call `attachShadow` with the value of that object literal (for example `{ mode: "closed" }`), and render into the shadow root it returns even when that shadow root is closed (and `element.shadowRoot` is therefore null).
- [[req:ce.class.observed-attributes]] The `observedAttributes` of the class MUST be the attribute names of the props definition, lowercased with String.prototype.toLowerCase (so that, for example, `Äb` becomes `äb`), in the order of the props definition: the `attribute` of a prop when configured, otherwise the prop name.

The position in that order of prop names that are array indices (for example `'1'` in `let { '1': one } = $props()`) is implementation-defined (Annex E).
- [[req:ce.class.exports]] For each export name, the element MUST have a getter-only property that returns the current value of that export of the hosted instance, and undefined while there is no hosted instance (before the instance is created, and after it is destroyed).
- [[req:ce.class.extend]] When the configuration has an `extend` function, it MUST be called once, when the module is evaluated, with the class C as its only argument, and the class it returns MUST be the one defined for the tag and stored as `Component.element`. Members added by the returned class (methods, fields, static properties such as `formAssociated`) are available on every element, including before the component instance exists.

An `extend` expression whose value is falsy (for example `extend: DEV && mixin`) has no effect; any other value that is not callable makes the evaluation of the module throw a TypeError.

> NOTE: Because the constructor calls `attachShadow` on the element, a class returned by `extend` can override `attachShadow`. Prop accessors are defined on the prototype of C; a prop whose name is also the name of a property of `HTMLElement` (for example `title` or `hidden`) therefore replaces that property on the elements of the class.

## Property accessors {#sec-host-prop-accessors}

### ConvertHostValue ( d, value, direction ) {#sec-converthostvalue}

*d* is a PropDefinition Record or empty; *direction* is `toProp`, `toAttribute` or `none`.

```algorithm
ConvertHostValue(d, value, direction)
1. If d is not empty, d.[[Type]] is "Boolean" and value is not a Boolean, set value to (value is neither undefined nor null).
2. If d is empty or direction is none, return value.
3. If direction is toAttribute, then
   a. If d.[[Type]] is "Object" or "Array": if value is undefined or null, return null; otherwise return ? JSON.stringify(value).
   b. If d.[[Type]] is "Boolean": if value is true, return the empty String; otherwise return null.
   c. If d.[[Type]] is "Number": if value is undefined or null, return null; otherwise return value.
   d. Return value.
4. Assert: direction is toProp.
5. If d.[[Type]] is "Object" or "Array": if value is falsy (null, or the empty String), return value; otherwise return ? JSON.parse(value).
6. If d.[[Type]] is "Number": if value is undefined or null, return value; otherwise return ToNumber(value).
7. Return value.
```

### HostPropGet ( name ) {#sec-hostpropget}

```algorithm
HostPropGet(name), called on host
1. Let instance be host.[[Instance]].
2. If instance is not empty and instance has a property name, return instance[name].
3. Return host.[[Data]][name] (undefined if absent).
```

### HostPropSet ( name ) {#sec-hostpropset}

```algorithm
HostPropSet(name), called on host with argument value
1. Let d be the Record of host.[[Definition]] whose [[Name]] is name.
2. Set value to ConvertHostValue(d, value, none).
3. Set host.[[Data]][name] to value.
4. Let instance be host.[[Instance]].
5. If instance is empty, return.
6. If instance has an accessor property name ([[ref:ce.compile.accessors]]), set instance[name] to value.
7. Else perform SetInstanceProp(instance, name, value) ([[ref:sec-setinstanceprop]]).
```

- [[req:ce.prop.get]] Reading a prop property of an element MUST return the current value of the prop in the hosted instance when the prop is a declared prop and an instance exists; otherwise it returns the value last stored for that name by a property assignment, an attribute, the creation of the instance (steps 7 to 9 of [[ref:sec-host-connected]]: the `children` value of the default slot, the initial attributes, and properties set before the class was defined) or reflection ([[ref:sec-createreflecteffect]], step b.ii: the value of a reflected prop in the instance, unconverted) (or undefined).
- [[req:ce.prop.set-before]] Setting a prop property before the instance is created MUST store the value, and the instance MUST be created with that value as the prop ([[ref:sec-host-connected]]), except that a falsy value of `children` can be replaced by the content of the default slot ([[ref:ce.slot.children]]).
- [[req:ce.prop.set-sync]] Setting the property of a declared prop while an instance exists MUST update the prop synchronously, through the accessor of the instance: when the assignment returns, the DOM of the instance and its effects have been updated ([[ref:ce.compile.accessor-sync]]), and in runes mode undefined selects the fallback value ([[ref:ce.compile.accessor-fallback]]), unless the type of the prop is `"Boolean"`, for which undefined is converted to false first ([[ref:ce.prop.set-boolean]]).
- [[req:ce.prop.set-undeclared]] Setting the property of a prop that is in the props definition but is not a declared prop (it is only listed in the `props` configuration) while an instance exists MUST update the props of the instance at the next flush, not synchronously.
- [[req:ce.prop.set-boolean]] Setting the property of a prop of type `"Boolean"` to a value that is not a Boolean MUST store, and pass to the instance, true if the value is neither undefined nor null and false otherwise.
- [[req:ce.prop.set-no-conversion]] Setting the property of a prop of any other type (or no type) MUST pass the value unchanged: for example, a String assigned to a prop of type `"Number"` stays a String. The assignment of the prop then follows [[ref:sec-writepropreference]], so a prop declared with `$bindable()` that is not bound holds a state proxy of an array or a plain object ([[ref:bindable.assign.proxy]]).
- [[req:ce.prop.expando]] Setting a property whose name is neither in the props definition nor an export name MUST create an ordinary own property of the element and MUST NOT affect the props of the instance.
