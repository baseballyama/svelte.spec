---
id: sec-bind-contenteditable
title: Content bindings
---

The bindings `innerHTML`, `innerText` and `textContent` bind the content of an element that has a static `contenteditable` attribute ([[ref:bind.target.contenteditable]]). They are two-way.

### BindContent ( property, element, accessors ) {#sec-bindcontent}

```algorithm
BindContent(property, element, accessors)
1. Add a listener for `input` to element that performs ? accessors.[[Set]](? Get(element, property)).
2. Create a binding effect that performs the following steps:
   a. Let value be ? accessors.[[Get]]().
   b. Let current be ? Get(element, property).
   c. If current is value, return.
   d. If value is undefined or null, perform ? accessors.[[Set]](current).
   e. Else, perform ? Set(element, property, ? ToString(? ToPrimitive(value)), true).
3. Return unused.
```

- [[req:bind.content.set]] When the binding is set up and whenever the bound value changes, if the bound value is neither `undefined` nor `null` and differs from the current property value, the property (`innerHTML`, `innerText` or `textContent`) MUST be set to the bound value converted to a String as by the expression `value + ""`, that is ToString(ToPrimitive(value)) with no preferred type, so that the `valueOf` method of an object is tried before its `toString` method; this replaces the children of the element. For `innerHTML` the String is parsed as HTML; for the other two it is inserted as text.
- [[req:bind.content.nullish]] If the bound value is `undefined` or `null`, the element MUST NOT be changed, and the binding MUST assign the current property value (for example the text or HTML of the children written in the template).
- [[req:bind.content.input-event]] After an `input` event on the element, the binding MUST assign the current property value.

> NOTE: The values are compared with strict equality before conversion, so a number bound to `textContent` is written again each time the binding effect runs. `innerText` depends on layout in browsers; its exact value is defined by the HTML standard ([the `innerText` getter](https://html.spec.whatwg.org/multipage/dom.html#the-innertext-idl-attribute)).
