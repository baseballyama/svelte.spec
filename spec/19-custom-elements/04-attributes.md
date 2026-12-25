---
id: sec-custom-element-attributes
title: Attributes and reflection
---

## PropNameForAttribute ( host, attributeName ) {#sec-propnameforattribute}

```algorithm
PropNameForAttribute(host, attributeName)
1. For each d of host.[[Definition]], in order, do
   a. If d.[[Attribute]] is not empty and d.[[Attribute]] is attributeName, return d.[[Name]].
   b. If d.[[Attribute]] is empty and the result of String.prototype.toLowerCase applied to d.[[Name]] is attributeName, return d.[[Name]].
2. Return attributeName.
```

- [[req:ce.attr.name-default]] An attribute whose name is the lowercased name (String.prototype.toLowerCase, which also lowercases non-ASCII letters) of a prop without a configured `attribute` MUST set that prop (when several props correspond to the attribute, the first one of the props definition): the attribute `camelprop` (and, in an HTML document, `camelProp` written in markup) sets the prop `camelProp`, and the attribute `äb` sets the prop `Äb`.
- [[req:ce.attr.name-configured]] An attribute whose name is the configured `attribute` of a prop MUST set that prop (when several props correspond to the attribute, the first one of the props definition). Changes of an attribute with the prop's own name are then not observed, unless that name is itself an observed attribute.

The comparison with a configured `attribute` is case-sensitive, whereas `observedAttributes` are lowercased and attribute names in HTML documents are lowercase; the behavior for a configured `attribute` that contains ASCII uppercase letters is implementation-defined (Annex E).

## attributeChangedCallback ( attributeName, oldValue, newValue ) {#sec-host-attribute-changed}

This callback is called by HTML for the attributes listed in `observedAttributes` ([[ref:ce.class.observed-attributes]]), including for the attributes present when the element is created or upgraded.

```algorithm
attributeChangedCallback(attributeName, oldValue, newValue), called on host
1. If host.[[Reflecting]] is true, return.
2. Let name be PropNameForAttribute(host, attributeName).
3. Set host.[[Data]][name] to ? ConvertHostValue(the Record of host.[[Definition]] named name or empty, newValue, toProp).
4. If host.[[Instance]] is not empty, perform SetInstanceProp(host.[[Instance]], name, host.[[Data]][name]) ([[ref:sec-setinstanceprop]]).
```

- [[req:ce.attr.change]] Setting, changing or removing an observed attribute while the instance exists MUST update the corresponding prop at the next flush, except as [[ref:ce.attr.change-same]] states: after `setAttribute` returns, the DOM of the instance is unchanged until the next flush (a microtask, or `flushSync()`), after which it reflects the new value. Removing the attribute sets the prop to the converted value of null (null for a prop of type `"String"`, `"Number"`, `"Array"`, `"Object"` or no type), not to its fallback value.
- [[req:ce.attr.change-same]] When the converted value is SafeEquals to the value that the props record holds for the prop (step 1 of [[ref:sec-setinstanceprop]]), the change of the attribute MUST NOT change the prop, even when the prop has another value because of a local assignment ([[ref:ce.prop.record]]). For example, when the attribute `n` of a prop of type `"Number"` that is not bindable was `7` and the component has assigned 8, setting the attribute to `007` leaves the prop at 8.
- [[req:ce.attr.change-before]] Setting an observed attribute before the instance is created MUST store the converted value, which is then the initial value of the prop.
- [[req:ce.attr.unobserved]] Changing an attribute that is not observed while the instance exists MUST NOT change any prop.

The conversion of an attribute value (a String, or null when the attribute is removed) to a prop value is ConvertHostValue with direction `toProp` ([[ref:sec-converthostvalue]]):

- [[req:ce.attr.type-string]] For a prop with no type or the type `"String"`, the prop value MUST be the attribute value unchanged (null after removal).
- [[req:ce.attr.type-number]] For a prop of type `"Number"`, the prop value MUST be ToNumber of the attribute value, or null after removal.
- [[req:ce.attr.type-boolean]] For a prop of type `"Boolean"`, the prop value MUST be true when the attribute is present (whatever its value, including `"false"` and the empty String) and false after it is removed. An attribute that is absent when the instance is created provides no value: the prop then has its fallback value (or undefined).
- [[req:ce.attr.type-json]] For a prop of type `"Array"` or `"Object"`, the prop value MUST be the result of JSON.parse applied to the attribute value, or null after removal. An attribute whose value is the empty String gives the empty String, without JSON.parse.

What happens when the value of an `"Array"` or `"Object"` attribute is not valid JSON (the reference implementation throws the SyntaxError of JSON.parse from the callback) is implementation-defined (Annex E).

## Reflection {#sec-custom-element-reflection}

A prop whose PropDefinition Record has [[Reflect]] true is a **reflected prop**: its value in the instance is written back to the attribute of the element.

### CreateReflectEffect ( host ) {#sec-createreflecteffect}

```algorithm
CreateReflectEffect(host)
1. Return a root effect ([[ref:sec-createeffectroot]]) containing a `render` effect whose function, run once immediately and again whenever one of the values it read changes, performs:
   a. Set host.[[Reflecting]] to true.
   b. For each accessor property name of host.[[Instance]] (the declared props and the export names, [[ref:ce.compile.accessors]]), do
      i. Let d be the Record of host.[[Definition]] named name. If there is none, or d.[[Reflect]] is false, continue.
      ii. Set host.[[Data]][name] to host.[[Instance]][name].
      iii. Let v be ? ConvertHostValue(d, host.[[Data]][name], toAttribute).
      iv. Let attributeName be d.[[Attribute]] if it is not empty, otherwise name.
      v. If v is undefined or null, remove the attribute attributeName of host. Otherwise call host.setAttribute(attributeName, v).
   c. Set host.[[Reflecting]] to false.
```

- [[req:ce.reflect.initial]] When the instance is created, the current value of each reflected declared prop (including a fallback value that no attribute or property provided) MUST be written to its attribute before the creating microtask ends.
- [[req:ce.reflect.update]] When a reflected declared prop changes in the instance (for example because the component assigns to it, or because its observed attribute was set), its attribute MUST be updated when the change is flushed; it is not updated before the flush. Setting the observed attribute of a reflected prop to a value whose conversion changes the prop therefore rewrites the attribute at the next flush with the value converted back from the prop value: when the prop was false or undefined, `"false"` becomes the empty String for a prop of type `"Boolean"`, and when the prop was 8, `"007"` becomes `"7"` for a prop of type `"Number"`.
- [[req:ce.reflect.same-value]] When a newly set observed attribute of a reflected prop does not change the value of the prop, the attribute MUST NOT be rewritten because of it: it stays until the reflect effect runs because another reflected prop has changed, which writes the attribute of every reflected prop (step b of [[ref:sec-createreflecteffect]]). The value does not change when the converted value is SafeEquals to the value that the props record holds ([[ref:ce.attr.change-same]]), and, for a prop whose assignments do not write the props record ([[ref:ce.prop.record]]), when the new value of the prop is IsStrictlyEqual (SafeEquals in a legacy component, [[ref:sec-createlegacyprop]]) to its current value. So `"false"` stays for a prop of type `"Boolean"` that is true, `"007"` for a prop of type `"Number"` that is 7, and any non-numeric String for a prop of type `"Number"` whose value NaN is held by the props record, for example because it came from an attribute (SafeEquals treats NaN as equal to NaN). When NaN came from a local assignment and the props record holds another value, the prop changes from NaN to NaN, which are not IsStrictlyEqual, and the attribute is rewritten to `"NaN"`. A prop whose assignments write the props record is read from the record, so every change of the record is a change of the prop: when the record holds undefined and the prop has its fallback value 7, setting the attribute to `"007"` rewrites it to `"7"`.
- [[req:ce.reflect.attribute-name]] The attribute written for a reflected prop MUST be its configured `attribute` when there is one, and its name otherwise.
- [[req:ce.reflect.remove]] When the converted value is undefined or null, the attribute MUST be removed.
- [[req:ce.reflect.boolean]] For a reflected prop of type `"Boolean"`, the attribute MUST be present with the empty String as value when the prop value is true, or is not a Boolean and is neither undefined nor null (so `0`, the empty String and NaN, which the instance may assign, give a present attribute), and removed when the value is false, undefined or null ([[ref:sec-converthostvalue]], steps 1 and 3.b).
- [[req:ce.reflect.json]] For a reflected prop of type `"Array"` or `"Object"`, the attribute value MUST be JSON.stringify of the prop value.
- [[req:ce.reflect.plain]] For a reflected prop of type `"Number"`, `"String"` or no type, the attribute value MUST be the prop value converted to a String by `setAttribute`.
- [[req:ce.reflect.declared-only]] A prop that is in the props definition only because it is listed in the `props` configuration, and is not a declared prop, MUST NOT be reflected, even when `reflect` is true.
- [[req:ce.reflect.no-feedback]] Writing a reflected attribute MUST NOT cause the attribute to be converted back to a prop value: the prop keeps the value from which the attribute was produced (for example, the same object for a prop of type `"Object"`).

The order in which several reflected props are written is implementation-defined (Annex E).
