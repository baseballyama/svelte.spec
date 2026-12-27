---
id: sec-class-and-style-attributes
title: The class and style attributes
---

The `class:` and `style:` directives, which combine with these attributes, are defined in [[ref:sec-class-directive]] and [[ref:sec-style-directive]]. The scoping class added by component styles is defined in [[ref:sec-styling]].

## The class attribute {#sec-class-attribute}

### ToClassValue ( value ) {#sec-toclassvalue}

```algorithm
ToClassValue(value)
1. If Type(value) is Object (including arrays, and excluding functions), return Clsx(value).
2. If value is undefined or null, return the empty String.
3. Return value.
```

Clsx(value) is the function of the `clsx` package, version 2:

```algorithm
Clsx(value)
1. If value is a String or a Number, return ? ToString(value).
2. If value is an Array, then
   a. Let parts be a new empty List.
   b. For each element x of value, in order, if x is truthy, let s be Clsx(x); if s is not the empty String, append s to parts.
   c. Return the elements of parts joined with " ".
3. If Type(value) is Object, then
   a. Let s be the empty String.
   b. For each String-keyed property key k enumerated by a `for-in` statement over value, in order, if value[k] is truthy, then
      i. If s is not the empty String, append " " to s.
      ii. Append k to s.
   c. Return s.
4. Return the empty String.
```

### ToClassAttribute ( value ) {#sec-toclassattribute}

```algorithm
ToClassAttribute(value)
1. If value is undefined or null, let s be the empty String; otherwise let s be ? ToString(? ToPrimitive(value)) (the default hint, as `'' + value`).
2. If s is the empty String, return null (no attribute).
3. Return s.
```

The value of a `class` attribute whose value is an unquoted expression value is ToClassValue(the expression's value), unless the expression is a literal, a template literal or a binary expression, in which case it is the value itself. The value of a quoted `class` value that consists of a single expression chunk (`class="{x}"`) is the expression's value itself, without ToClassValue. A value with several chunks is the concatenation of [[ref:sec-evaluateattributevalue]]. The class String is ToClassAttribute of that value, on the client and on the server. On an element with spread attributes and on a `svelte:element`, every `class` value is a property of the merged object and is converted with ToClassValue, also when it is quoted (step 4 of [[ref:sec-applyspreadattributes]]).

- [[req:attr.class.quoted-expression]] On a regular element without spread attributes, a quoted `class` value consisting of a single expression chunk MUST NOT be converted with Clsx: an array or object value is converted to a String with ToClassAttribute (for example `class="{['a', { b: true }]}"` gives the class `a,[object Object]`, while `class={['a', { b: true }]}` gives `a b`).

- [[req:attr.class.string]] A `class` attribute whose value is a String MUST set the element's class attribute to that String.
- [[req:attr.class.static-empty]] A `class` attribute with a static empty value (`class=""`) MUST NOT produce a class attribute, on the client and on the server; a `class` attribute without a value, on an element without a spread attribute, MUST produce an empty class attribute. On an element with a spread attribute, an attribute without a value has the value `true` ([[ref:attr.spread.merge]]), so `<p class {...o}>` gets the class `true` ([[ref:attr.class.falsy-primitive]]).
- [[req:attr.class.nullish]] A `class` attribute whose computed class String (ToClassAttribute) is null MUST NOT be present on an element created or hydrated by the client; when it becomes null on update, it MUST be removed. For the output of server rendering, see [[ref:attr.class.server]].
- [[req:attr.class.object]] An object value, other than that of an expression that is a regular expression literal, MUST be converted with Clsx: the class String consists of the keys whose values are truthy, in property order, separated by single spaces (an empty key before the first other key adds no space).
- [[req:attr.class.array]] An array value MUST be converted with Clsx: truthy elements are converted recursively (strings and numbers as themselves, arrays and objects as above), and falsy elements are skipped.
- [[req:attr.class.falsy-primitive]] A primitive value other than `undefined` and `null` MUST be converted with ToString, so `false` gives the class `false` and `0` gives the class `0`.
- [[req:attr.class.update]] When the value changes, the class attribute MUST be recomputed from the new value.
- [[req:attr.class.svg]] On SVG and MathML elements the class MUST be set as the `class` attribute (the `className` property of an SVG element is not a String).
- [[req:attr.class.server]] Server rendering MUST output the same class String as the client, escaped as an attribute value. When it is null, server rendering MUST NOT output a class attribute, not even an empty one, in every form of the value: a string literal (`class={''}`), chunks whose expressions are known at compile time, an expression, and a `class` property of a spread attribute (`{...{ class: '' }}`).
- [[req:attr.class.spread]] A `class` property of a spread object MUST be converted with ToClassValue when it is truthy.

> NOTE: The reference server renderer outputs `class=""` for `class={''}` (a string literal, or several chunks that are folded to one, is inlined into the output) and for an element with a spread attribute whose class is empty, for example `{...{ class: '' }}` or `class="" {...rest}` (the rule that omitted an empty class there was removed by sveltejs/svelte#15418, commit 30562b878). On the client these produce no class attribute, and hydration removes the server-rendered one. A Svelte maintainer decided that this is a defect: the server must match the client ([[ref:sec-annex-f-class-empty]]). The same decision was not made for `style` ([[ref:attr.style.server]]).

> NOTE: In the reference, a `class` attribute without a value contributes the class name `true` when the element has a scoping class (server rendering) or a `class:` directive. This is a defect ([[ref:sec-annex-f-class-no-value]]); the test `02-markup/class-no-value-scoped` is an expected failure.

> NOTE: Server rendering may collapse runs of white space in a static `class` or `style` value to single spaces and trim it (Annex E). The set of class names is unaffected.

## The style attribute {#sec-style-attribute}

- [[req:attr.style.string]] A `style` attribute MUST set the element's inline style to its value converted to a String, by setting the `cssText` of the element's style (so the browser parses and normalizes it).
- [[req:attr.style.nullish]] A `style` attribute whose value is `undefined` or `null` MUST NOT be present, and MUST be removed when the value becomes `undefined` or `null`.
- [[req:attr.style.update]] When the value changes, the inline style MUST be replaced by the new value.
- [[req:attr.style.server]] Server rendering MUST output a dynamic `style` value converted to a String and escaped as an attribute value, and MUST omit it when it is `undefined`, `null` or the empty String, except that the omission for the empty String is implementation-defined (Annex E) when the element has a spread attribute, or when the expressions of the value are known at compile time and the element has no `style:` directive.

> NOTE: A `style` attribute only accepts a String (or a value converted to one). Objects are not converted to declarations; use `style:` directives for individual properties.
