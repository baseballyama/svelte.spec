---
id: sec-custom-elements
title: Custom elements
---

A component can be compiled as a **custom element component**. Such a component remains an ordinary component (it can be mounted, hydrated, server-rendered and used as a child component), and in addition its client module defines a **custom element class**: a subclass of `HTMLElement` that, once registered with a [custom element registry](https://html.spec.whatwg.org/multipage/custom-elements.html#customelementregistry), creates an instance of the component inside each element of that class. Custom element components belong to the custom-elements conformance profile ([[ref:sec-conformance-profiles]]).

```svelte
<svelte:options customElement="my-greeting" />

<script>
	let { name = 'world' } = $props();
</script>

<h1>Hello {name}!</h1>
<slot />
```

This chapter specifies:

- when a component is a custom element component, and what that changes in the compiled component itself ([[ref:sec-custom-element-compilation]]);
- the custom element class: its definition, constructor, shadow root, property accessors and `extend` hook ([[ref:sec-custom-element-class]]);
- the lifecycle of the component instance that an element of that class hosts ([[ref:sec-custom-element-lifecycle]]);
- how attributes and properties of the element are converted to props, and how props are reflected back to attributes ([[ref:sec-custom-element-attributes]]);
- slots ([[ref:sec-custom-element-slots]]) and events ([[ref:sec-custom-element-events]]);
- how the template of any component sets attributes on custom elements that it renders, whether or not they were written with Svelte ([[ref:sec-custom-element-data]]);
- server rendering ([[ref:sec-custom-element-server]]).

The syntax and validation of the `customElement` attribute of `<svelte:options>` are specified in [[ref:sec-svelte-options-custom-element]], the `customElement` compile option in [[ref:sec-compile-options]], and the `$host()` rune in [[ref:sec-host-rune]]. The warnings `options_missing_custom_element` ([[ref:options.element.missing-custom-element]]) and `custom_element_props_identifier` ([[ref:props.warn.custom-element]]) are specified with those constructs.

## Conventions {#sec-custom-elements-conventions}

In this chapter, *host* is an element whose class is a custom element class created by CreateCustomElementClass ([[ref:sec-createcustomelementclass]]). A host has the following internal slots, which are not observable except through the behavior specified here:

| Slot | Meaning |
|---|---|
| [[Component]] | the component the class was created for |
| [[Definition]] | the props definition of the class (a list of PropDefinition Records, [[ref:sec-props-definition]]) |
| [[SlotNames]] | the slot names of the component ([[ref:sec-custom-element-compilation]]) |
| [[ShadowRoot]] | the shadow root created by the constructor, or null |
| [[Instance]] | the hosted component instance, or empty |
| [[Connected]] | a Boolean, initially false |
| [[Data]] | an ordered map from prop names to values, initially empty |
| [[Reflecting]] | a Boolean, initially false |
| [[ReflectEffect]] | the root effect that reflects props to attributes, or empty |
| [[PendingListeners]] | an ordered map from event types to lists of listeners, initially empty |

The hosted component instance is created with the legacy component interface ([[ref:sec-annex-b-legacy]]): its props are held in a **props record** whose properties are individually reactive.

### SetInstanceProp ( instance, name, value ) {#sec-setinstanceprop}

```algorithm
SetInstanceProp(instance, name, value)
1. Set the property name of the props record of instance to value, as an assignment to a source with SafeEquals does ([[ref:sec-safeequals]]; each property of the props record is held in such a source, step 1 of [[ref:sec-createclasscomponent]]): if value is not SafeEquals to the current value of the property (undefined if the record has no such property), whatever depends on that prop is scheduled to update ([[ref:sec-scheduleeffect]]); otherwise nothing changes and nothing is scheduled.
2. Return unused.
```

The update is not applied synchronously: it is applied at the next flush, which happens in a microtask or at the next `flushSync()` ([[ref:sec-microtask-flush]]).

The props record holds the values that the host has given to the instance, and is the props object of the instance:

- [[req:ce.prop.record]] When the component assigns a declared prop, or the accessor of the instance sets it, the props record MUST be written when the prop is bindable (as every prop of a legacy component is) and the record had a property for it when the instance was created (step 2 of [[ref:sec-initializeprop]]), as for a state proxy ([[ref:props.bound.state-proxy]]). Otherwise the assignment is a local assignment ([[ref:props.reassign.local]]), and the props record keeps its value.

The custom element class is only created by client code. Custom elements are defined by [HTML](https://html.spec.whatwg.org/multipage/custom-elements.html); the terms *connected*, *upgrade*, `connectedCallback`, `disconnectedCallback`, `attributeChangedCallback` and `observedAttributes` have their HTML meaning.
