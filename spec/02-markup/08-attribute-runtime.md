---
id: sec-attribute-runtime
title: Runtime semantics of attributes
---

This clause defines how the attributes and spread attributes of a regular element are applied to the DOM element on the client, and how they are serialized by server rendering. The `class` and `style` attributes have additional rules ([[ref:sec-class-attribute]], [[ref:sec-style-attribute]]). Event handler attributes (`on`*name*) are defined in [[ref:sec-event-attributes]] and attributes of custom elements in [[ref:sec-custom-elements]]; this clause only states that they are not applied as attributes.

## Attribute value evaluation {#sec-attribute-value-evaluation}

### EvaluateAttributeValue ( value ) {#sec-evaluateattributevalue}

```algorithm
EvaluateAttributeValue(value)
1. If value is true, return true.
2. If value is an expression value, or a list of exactly one expression chunk, return ? Evaluate(the expression).
3. If value is a list of exactly one text chunk, return the decoded text of the chunk.
4. Let result be the empty String.
5. For each chunk c of value, in order, do
   a. If c is a text chunk, append its decoded text to result.
   b. Else, let v be ? Evaluate(c.expression), and append ? StringifyTextValue(v) to result ([[ref:sec-stringifytextvalue]]).
6. Return result.
```

- [[req:attr.eval.single-expression]] An attribute value that is a single expression, quoted or not, MUST evaluate to the value of the expression without conversion to a String.
- [[req:attr.eval.concatenation]] An attribute value with several chunks MUST evaluate to the concatenation of the decoded text chunks and the stringified expression values, where `undefined` and `null` contribute the empty String.
> NOTE: The client converts the expression chunks of a value with several chunks with ToString (the String hint), as StringifyTextValue does. The reference server renderer converts them with the default hint (`value + ''`), so an object whose `valueOf` and `toString` return different values gives different attribute values on the client and on the server. Which hint is used for an object with a `Symbol.toPrimitive` method or with differing `valueOf` and `toString` methods, in an attribute value with several chunks, is implementation-defined (Annex E). A value that is a single expression is not converted by EvaluateAttributeValue; its conversion is that of the attribute ([[ref:sec-applyattribute]], [[ref:sec-serializeattribute]], [[ref:sec-toclassattribute]]).
- [[req:attr.eval.text]] A text-only value MUST evaluate to its decoded text ([[ref:text.charref.attribute-without-semicolon]]).

The **attribute name** used at runtime is the name as written, except that for an element that is neither an SVG nor a MathML element ([[ref:sec-namespaces]]) it is ASCII-lowercased and then mapped through this alias table, which names the DOM property to use:

| lowercased name | property |
|---|---|
| `formnovalidate` | `formNoValidate` |
| `ismap` | `isMap` |
| `nomodule` | `noModule` |
| `playsinline` | `playsInline` |
| `readonly` | `readOnly` |
| `defaultvalue` | `defaultValue` |
| `defaultchecked` | `defaultChecked` |
| `srcobject` | `srcObject` |
| `novalidate` | `noValidate` |
| `allowfullscreen` | `allowFullscreen` |
| `disablepictureinpicture` | `disablePictureInPicture` |
| `disableremoteplayback` | `disableRemotePlayback` |

The **boolean attribute names** are `allowfullscreen`, `async`, `autofocus`, `autoplay`, `checked`, `controls`, `default`, `defer`, `disabled`, `disablepictureinpicture`, `disableremoteplayback`, `formnovalidate`, `indeterminate`, `inert`, `ismap`, `loop`, `multiple`, `muted`, `nomodule`, `novalidate`, `open`, `playsinline`, `readonly`, `required`, `reversed`, `seamless`, `selected` and `webkitdirectory`. The **property attribute names** are the boolean attribute names, the property names of the alias table, `value` and `volume`.

## Runtime semantics: client {#sec-attribute-runtime-client}

The attributes of a regular element without spread attributes are applied one by one with ApplyAttribute, in source order, when the element is created; an attribute whose value depends on reactive state is re-applied in a `render` effect whenever its value changes.

An attribute with a text-only value or no value (a **static attribute**) of an element that is not a custom element is set as a content attribute, with its name as written (which the HTML parser lowercases for an element in the HTML namespace) and its decoded text (or the empty String) as value, without ApplyAttribute, except for `class` and `style` attributes, a `value` attribute of a `textarea`, an attribute of a `select` whose name is an ASCII case-insensitive match for `defaultValue` (so `defaultvalue` too; [[ref:html.select.default-value]]), and attributes whose name is written exactly `autofocus`, `muted`, `defaultValue` or `defaultChecked`. Those are applied with ApplyAttribute. In particular, the alias table is not applied to other spellings of a static attribute: `defaultvalue="x"` creates a content attribute named `defaultvalue` (except on a `select`, as said above).

- [[req:attr.runtime.static-name-exact]] A static attribute MUST be applied through the `autofocus`, `muted`, `defaultValue` or `defaultChecked` special cases only when its name is written exactly in that case; a static attribute with another spelling of these names (for example `defaultvalue="x"`) MUST be set as a content attribute of that name. The exception is a `select` element, on which a static attribute whose name is an ASCII case-insensitive match for `defaultValue` MUST be applied as a `defaultValue` attribute ([[ref:html.select.default-value]]) and not set as a content attribute. A regular element with at least one spread attribute is handled by ApplySpreadAttributes ([[ref:sec-spread-attributes]]).

### ApplyAttribute ( el, element, name, value ) {#sec-applyattribute}

```algorithm
ApplyAttribute(el, element, name, value)
1. If name is `class` or `style`, apply it as defined in [[ref:sec-class-attribute]] or [[ref:sec-style-attribute]] and return.
2. If the name of the attribute as written in the source (before normalization) starts with `on` (case-sensitively, the name `on` itself included), and value is an expression value, it is an event attribute ([[ref:sec-iseventattribute]]); return.
3. If element is a custom element, perform SetCustomElementData ([[ref:sec-custom-elements]]) and return.
4. If name is `autofocus` and value is truthy, set el.autofocus to true and, in a microtask, call el.focus() if the document's active element is the body element. Return.
5. If name is `muted`, set el.muted to value and return.
6. If name is `value`, then
   a. If el is a `select` element, update its selection as defined in [[ref:sec-select-option-value]] ([[ref:html.select.value]], [[ref:html.select.multiple-value]], [[ref:html.select.multiple-nullish]], [[ref:html.select.multiple-invalid]]) and return; the `value` property of el is not set otherwise.
   b. If value is undefined or null and ApplyAttribute has not been performed for this attribute of el before, return: the default value of el applies. (When el is hydrated and the server rendered another value, [[ref:hydrate.attribute.repair]] applies.)
   c. Set el.value to value, or to the empty String if value is undefined or null (see also [[ref:sec-element-special-cases]] for `option` and `textarea`). Return.
7. If name is `checked`, set el.checked to value and return.
8. If name is `selected`, then if value is truthy, add the attribute `selected` with the empty String as value if it is absent; otherwise remove the attribute `selected`. Return.
9. If name is `defaultValue` or `defaultChecked`, then
   a. If name is `defaultValue` and element has an attribute written `value` whose value is text-only, or element is a `textarea` with non-empty content, or if name is `defaultChecked` and element has an attribute written `checked` without a value, set the `defaultValue` (`defaultChecked`) property of el to value while keeping the current `value` (`checked`) property unchanged.
   b. Else, set the `defaultValue` (`defaultChecked`) property of el to value. (By the HTML standard, this also changes the current value or checkedness of a control whose value or checkedness has not been changed since it was created.)
   c. Return. (For a `select` element, see [[ref:html.select.default-value]].)
10. If name is a property attribute name, set the property name of el to value and return.
11. If value is undefined or null, remove the attribute name and return.
12. If name starts with `xlink:`, call el.setAttributeNS("http://www.w3.org/1999/xlink", name, value) and return.
13. If value is not a String and el has a property setter named name on its prototype chain below `Element.prototype` (other than `innerHTML`, `textContent` and `innerText`), set that property to value and return.
14. Call el.setAttribute(name, value) (which converts value to a String).
```

- [[req:attr.runtime.static]] An attribute with a text-only value or no value, of an element that is not a custom element (for those see [[ref:sec-custom-elements]]), MUST result in a DOM attribute with that name and the decoded text (or the empty String) as its value, except as specified for `class`, `autofocus`, `value`, `muted`, `defaultValue` and `defaultChecked`.
- [[req:attr.runtime.nullish-removed]] An attribute whose value is `undefined` or `null` MUST NOT be present on the element; when the value changes to `undefined` or `null`, the attribute MUST be removed. A `value` attribute follows step 6 of ApplyAttribute instead: a value that changes to `undefined` or `null` is applied as the empty String.
- [[req:attr.runtime.stringified]] An attribute whose value is not a String and that is not applied through a property MUST be set to the value converted to a String (for example `false` becomes `"false"` and `0` becomes `"0"`).
- [[req:attr.runtime.boolean]] An attribute whose value is not text-only and whose name is a boolean attribute name other than `autofocus`, `muted`, `checked` and `selected` (which steps 4, 5, 7 and 8 of ApplyAttribute handle), on an HTML element that is not a custom element and has no spread attribute, MUST be applied through the property of that name (ApplyAttribute, step 10); when that property of the element reflects the attribute as a boolean attribute (for example `disabled` of a `button`), the attribute MUST thereby be present if and only if its value is truthy. In particular, `required={''}` produces no attribute, while the text-only `required=""` produces one ([[ref:attr.runtime.static]]). For an element with a spread attribute, see [[ref:attr.spread.boolean]] and [[ref:attr.spread.boolean-string]].

On an element whose property of that name does not reflect the attribute (for example `disabled={v}` on a `div`), setting the property creates no attribute on the client, while server rendering outputs the attribute as for any element ([[ref:attr.server.boolean]]). The attributes of such an element after hydration are implementation-defined (Annex E).

> NOTE: The reference keeps the server-rendered attribute during hydration, so `<div disabled={v}>` with a truthy `v` has a `disabled` attribute after hydration and none after `mount`. Svelte 4 set the attribute with `setAttribute` on elements to which the attribute does not apply. Whether the client is to set the attribute on such elements is an open question ([[ref:sec-annex-f-unclear]]).

For an element with a `dir` attribute whose value is not exactly `ltr`, `rtl` or `auto`, it is implementation-defined (Annex E) whether the content attribute is the one that the requirements above ask for, or the value that the [`dir` property](https://html.spec.whatwg.org/multipage/dom.html#dom-dir) has for it (`rtl` for `RTL`, and the empty String for an unknown or an absent value). The two have the same meaning.

- [[req:attr.runtime.property]] For an attribute whose name has a property setter on the element (for example `hidden`, `title`, `translate`, `draggable`, `spellcheck`) and whose value is not a String, the corresponding DOM property MUST be set to the value, so that the attribute reflects the property (for example `translate={false}` produces `translate="no"` and `hidden={false}` produces no attribute).
- [[req:attr.runtime.case]] On an element that is neither an SVG nor a MathML element, attribute names MUST be ASCII-lowercased; on SVG and MathML elements the case MUST be preserved (`viewBox`). For letters that are not ASCII see [[ref:attr.server.serialize]].
> NOTE: The HTML parser adjusts the case of some attribute names of SVG and MathML elements (for example `viewbox` becomes `viewBox`). Which name an attribute gets when it is written in another case than the adjusted one is implementation-defined (Annex E); conformance tests use the adjusted case.

- [[req:attr.runtime.xlink]] An attribute whose name starts with `xlink:` and whose value is not text-only, or a spread property with such a name, MUST be set in the XLink namespace. A static attribute is in the namespace in which the HTML parser puts it ([adjust foreign attributes](https://html.spec.whatwg.org/multipage/parsing.html#adjust-foreign-attributes)): `xlink:href` is in the XLink namespace on an SVG or MathML element, and in no namespace on an HTML element; a name that is not in the table of the HTML standard, such as `xlink:foo`, is in no namespace.
- [[req:attr.runtime.update]] When the value of a reactive attribute changes, the attribute (or property) MUST be updated in the next `render` effect execution; an attribute whose evaluated value is unchanged (SameValue for the previous evaluated value) is not re-applied, except that re-applying `NaN` is allowed ([[ref:sec-annex-e-markup]]). The effect of a change of the value of an `autofocus` attribute after the element has been created is implementation-defined (Annex E).
- [[req:attr.runtime.value-property]] The `value` attribute of an `input` element MUST be applied to the `value` property, also when it is the empty String; a static `value` attribute sets the `value` content attribute, and thereby the default value. An `undefined` or `null` value leaves the property unchanged when the element is created, so that the element shows its default value (the empty String without a `defaultValue` attribute), and sets it to the empty String on an update (whether a change from one of these two values to the other is such an update is implementation-defined, Annex E). A `value` attribute whose value is an expression MUST NOT set the `value` content attribute, so the `defaultValue` property is left unchanged; this does not hold for an `input` element whose `value` property **reflects the content attribute**, that is, whose type has the [value mode](https://html.spec.whatwg.org/multipage/input.html#dom-input-value) default or default/on (`hidden`, `submit`, `image`, `reset`, `button`, `checkbox` and `radio`): there, assigning the property sets the attribute.
- [[req:attr.runtime.value-progress]] A `value` attribute (or spread property) of a `progress`, `meter` or `li` element MUST be applied to the `value` property also when it is 0, so that the element has a `value` content attribute (and a `progress` element is determinate: it does not match `:indeterminate`); server rendering outputs `value="0"`.
- [[req:attr.runtime.checked-property]] The `checked` attribute of an `input` element MUST be applied to the `checked` property when its value is an expression; it then MUST NOT set the `checked` content attribute, so the `defaultChecked` property is left unchanged.
- [[req:attr.runtime.selected]] The `selected` attribute of an `option` element MUST add or remove the `selected` content attribute according to the truthiness of the value.
- [[req:attr.runtime.default-value]] An attribute named `defaultValue` (or `defaultChecked`) of an element that also has a static `value` attribute (or a `checked` attribute without a value), or of a `textarea` with content, MUST set the `defaultValue` (or `defaultChecked`) property of the element without changing its current `value` (or `checked`) property. On an `input` element whose `value` property reflects the content attribute ([[ref:attr.runtime.value-property]]), both properties are that attribute, and it keeps the current value.
- [[req:attr.runtime.default-value-plain]] An attribute named `defaultValue` (or `defaultChecked`) of an `input` or `textarea` without such an attribute or content MUST be applied by assigning the `defaultValue` (or `defaultChecked`) property, so that the value (checkedness) of a control follows it, at creation and on update, as long as neither the user nor a `value` (`checked`) attribute has set the `value` (`checked`) property.
- [[req:attr.runtime.autofocus]] An element with an `autofocus` attribute whose value is truthy when the element is created MUST have its `autofocus` property set and MUST be focused after mounting, unless another element already has focus.
- [[req:attr.runtime.muted]] The `muted` attribute of a media element MUST set the `muted` property.
- [[req:attr.runtime.event-not-attribute]] An attribute (not a spread property) whose name as written starts with `on` (case-sensitively, the name `on` itself included, [[ref:event.attr.empty-type]]), and whose value is an expression, MUST NOT be set as a DOM attribute on the client nor serialized on the server; it is an event attribute ([[ref:sec-event-attributes]]). A spread property whose name starts with `on` (case-sensitively, [[ref:event.spread.handler]]) MUST NOT be set on the client either, and a spread property whose name has more than two code points and starts with `on` case-insensitively MUST NOT be set or serialized ([[ref:event.spread.other-case]]); the keys `On`, `ON` and `oN` are set as attributes.
- [[req:attr.runtime.event-uppercase]] An attribute whose name starts with `on` in another case (for example `ONCLICK={f}`) is an ordinary attribute: on the client it is applied with ApplyAttribute under its lowercased name (so a function value is assigned to the `onclick` property through step 13, and acts as the element's event handler), or under its name as written on an SVG or MathML element ([[ref:attr.runtime.case]]; no property has the name `ONCLICK`, so the function is converted to a String there), and on the server it is serialized with SerializeAttribute (a function value is converted with ToString).

> NOTE: The documentation says that a boolean attribute is included if its value is truthy and excluded if it is falsy, and the reference client and, before 5.57.0, the reference server do so for `required={''}`. Since sveltejs/svelte#18721 (commit 7c6f36aa9), which was meant for attribute objects (spread attributes) only, the reference server outputs `required=""` for an expression that evaluates to the empty String, so the attribute is present until hydration removes it. This is a defect of the reference server ([[ref:attr.server.boolean]]); sveltejs/svelte#19071 (open) corrects it for expressions that are not literals.

> NOTE: The reference client deviates from this clause in the following cases, which Annex F describes as defects. It does not assign a `value` that equals the current `value` property, so with `value={''}` an input shows its default value ([[ref:attr.runtime.value-property]]), and `value={0}` creates no attribute on an `li` or `meter` element ([[ref:attr.runtime.value-progress]]; corrected in svelte 5.60.2). In development mode, hydration throws for a changed `src`, `srcset` or `href` that is not a valid URL, and for a changed `srcset` on an element without a property of that name, and then mounts the component anew ([[ref:attr.runtime.hydration-src]]). It sets an `xlink:` attribute whose value is `null` or `undefined` to the text of the value ([[ref:attr.runtime.nullish-removed]]; corrected after svelte 5.61.1). It loses a static `defaultvalue` in lower case on a `select` that has no other dynamic part, and can throw ([[ref:attr.runtime.static-name-exact]]). On hydration it removes a `checked` attribute without a value ([[ref:attr.runtime.hydration-remove-defaults]]).

### Hydration {#sec-attribute-runtime-hydration}

- [[req:attr.runtime.hydration-remove-defaults]] When an `input` element without `defaultValue` and `defaultChecked` attributes has a `value` or `checked` attribute whose value is an expression or has several chunks, or a spread attribute, the `value` and `checked` content attributes rendered by the server MUST be removed after hydration, keeping the current `value` and `checked` properties (so the `value` attribute stays where the `value` property reflects it, [[ref:attr.runtime.value-property]]), so that the element's default value and checkedness match a client-side mount. Likewise, the child text rendered by the server for a `textarea` with a `value` attribute whose value is not text-only, or with a spread attribute, MUST be removed after hydration, keeping the current `value` property. A `checked` attribute without a value is a static attribute ([[ref:attr.runtime.static]]): on an element without the attributes above, it MUST stay. The removal happens no later than when a form reset handler of the element runs; its exact time is implementation-defined, as for [[ref:bind.hydrate.remove-defaults]].

- [[req:attr.runtime.hydration-src]] During hydration, an attribute named `src` or `srcset`, or `href` on a `link` element, MUST NOT be re-applied when the server-rendered value differs, so that the resource is not requested again.

> NOTE: When hydration keeps such a server-rendered value, the attribute and its client value differ until the client value changes. Whether a later run of the element's `render` effect in which the client value is unchanged applies it is implementation-defined (Annex E): [[ref:attr.runtime.update]] compares with the previous evaluated value, while the reference compares with the server-rendered value, so it applies the client value at the next run of the effect, for example when another attribute of the element changes. It assumes that the two values are equal ([[ref:attr.runtime.hydration-src-warning]] reports when they are not).

- [[req:attr.runtime.hydration-src-warning]] In dev mode, when such a value differs (after resolving both values as URLs against the document base URL, and comparing `srcset` candidates individually), the runtime MUST emit the warning `hydration_attribute_changed` (two different values of which at least one cannot be resolved as a URL differ), unless the element is covered by a `svelte-ignore hydration_attribute_changed` comment ([[ref:sec-svelte-ignore]]).

## Spread attributes {#sec-spread-attributes}

An element with spread attributes merges all its attributes (and spread objects) into one object on every update, in source order, so that later attributes override earlier ones with the same name.

### ApplySpreadAttributes ( el, element, previous ) {#sec-applyspreadattributes}

```algorithm
ApplySpreadAttributes(el, element, previous)
1. Let next be a new empty object.
2. For each attribute or spread attribute a of element, in source order, do
   a. If a is a spread attribute, copy the own enumerable properties of ? Evaluate(a.expression) into next, in order (as by object spread).
   b. Else set next[a.name] to ? EvaluateAttributeValue(a.value).
3. For each key k of previous that is not a key of next and does not start with `$$`, in an implementation-defined order, set next[k] to null. If previous[k] is undefined, it is implementation-defined whether this is done ([[ref:ce.data.spread]]).
4. If next.class is truthy, set next.class to ToClassValue(next.class) ([[ref:sec-class-attribute]]).
5. If el is an `input` element and next has both a `type` key and a `value` key, then before the other keys: if next.type is not SameValue to previous.type (or it is undefined while el has a `type` attribute), apply it as in steps 6.k to 6.m below, and skip the key `type` in step 6.
6. For each key k of next, in order, do
   a. Let v be next[k]. If v is a function, k is a String that does not start with `on`, and el is not a custom element, continue ([[ref:attr.spread.skipped]]).
   b. If k is `class` or `style`, apply it as in [[ref:sec-class-attribute]] / [[ref:sec-style-attribute]] and continue.
   c. If v is SameValue to previous[k], and either v is not undefined, or el does not have the attribute k, or previous has the key k and k is `value` or `checked`, continue.
   d. If k starts with `$$`, continue.
   e. If k starts with exactly `on` (the key `on` itself included), it is an event handler ([[ref:sec-event-attributes]], [[ref:event.spread.handler]]); continue. If k is longer than two code points and its first two code points are `On`, `ON` or `oN`, continue ([[ref:event.spread.other-case]]).
   f. If k is `autofocus`, apply it as in step 4 of ApplyAttribute (when v is truthy or the empty String ([[ref:attr.spread.boolean-string]]), set el.autofocus to true and focus the element in a microtask if the document's active element is the body element) and continue.
   g. If el is not a custom element and k is `value` and v is not undefined or null, set el.value to v (if it differs) and continue. For a `select` element, the selection is then determined by [[ref:html.select.spread]], which replaces the effect of this step.
   h. If el is an `option` element and k is `selected`, apply it as in step 8 of ApplyAttribute, where the empty String counts as truthy ([[ref:attr.spread.boolean-string]]), and continue.
   i. Let name be k, normalized as described above if el is in the HTML namespace and is not a custom element (the case of a name is kept on a custom element, [[ref:ce.data.spread]]).
   j. If el is an `option` element, k is `value` and v is undefined or null, set el.value to the empty String, remember the empty String as the option's value ([[ref:html.option.value]]), and continue. (This step is performed even when v is SameValue to previous[k].)
   k. If v is undefined or null, name is neither `defaultValue` nor `defaultChecked` (step l sets these properties, also to undefined or null, as ApplyAttribute does), and el is not a custom element or has no property setter named name, then
      i. If el is an `input` element and k is `value` (`checked`), or el is a `textarea` element and k is `value`, remove the content attribute k while keeping the `defaultValue` (`defaultChecked`) property unchanged; then, if previous[k] is undefined, set the `value` (`checked`) property of el to its `defaultValue` (`defaultChecked`), and otherwise set it to the empty String (false).
      ii. Else remove the attribute k.
      iii. Continue.
   l. If name is `defaultValue` or `defaultChecked`, or if (el is a custom element or v is not a String) and el has a property setter named name, set the property name of el to v and continue.
   m. If v is not a function, perform steps 12 and 14 of ApplyAttribute with name and v.
7. Return next.
```

- [[req:attr.spread.merge]] The properties of a spread object MUST be applied as attributes; when several attributes or spread properties have the same name, the one that comes last in source order MUST win. An attribute without a value has the value `true` there (step 2.b), which steps 4 to 6 apply like that of a spread property (`<p data-x {...o}>` has `data-x="true"`).
- [[req:attr.spread.removed]] When a property disappears from the merged object on update, the corresponding attribute MUST be removed, also when its name is `value` and the element is not a form control (for example a `progress`, `li` or `button` element). For `value` and `checked` of an `input` and `value` of a `textarea` see [[ref:attr.spread.input-clear]], and for `value` of an `option` [[ref:html.option.value]]; `defaultValue` and `defaultChecked` are set to null instead (step 6.l), and the effect for `autofocus` is implementation-defined (Annex E).
- [[req:attr.spread.input-clear]] On an `input` element with a spread attribute (and, for `value`, on a `textarea` element), a `value` (`checked`) property of the merged object that is `undefined` or `null` MUST leave the `defaultValue` (`defaultChecked`) property unchanged, and MUST set the `value` property to the empty String (the `checked` property to false) when the previous merged object had a value for it that was not `undefined`, and to the default value (default checkedness) otherwise (step 6.k). When both merged objects have the property and its value is unchanged, it MUST NOT be applied again, so what the user has entered stays when another property changes (step 6.c). On an `input` element whose `value` property reflects the content attribute ([[ref:attr.runtime.value-property]]), `value` and `defaultValue` are that attribute, and the value that is set last remains.
- [[req:attr.spread.input-type-first]] On an `input` element with a spread attribute, when the merged object has both a `type` property and a `value` property, the `type` MUST be applied before the `value`, whatever their order in the merged object, so that the value is not sanitized according to the previous type (for example, a value with line feeds is kept when the type becomes `hidden`).
- [[req:attr.spread.update]] When a spread expression depends on reactive state, the merged object MUST be recomputed and re-applied when that state changes.
- [[req:attr.spread.boolean]] A spread property whose name is a boolean attribute name and whose value is a non-String MUST, on an element that has a property of that name, be applied through the property (so that `false` removes the attribute and `true` adds it). Without such a property, step 6.m applies.
- [[req:attr.spread.boolean-string]] On an element with a spread attribute, a property of the merged object whose name is a boolean attribute name and whose value is a String, including the empty String, MUST make the attribute present; server rendering MUST output it as `name=""` when its value is the empty String. This also applies to the attributes of the element that are not spread attributes (for example `disabled=""`).
- [[req:attr.spread.skipped]] Spread properties whose value is a function, and properties whose names start with `$$`, MUST NOT be set as attributes. On an element that is not a custom element, a function MUST NOT be applied through a property either, whatever the name (for example `title`, `class` or `value`); event handlers are the exception ([[ref:event.spread.handler]]).
- [[req:attr.spread.value]] A spread `value` property MUST set the `value` property of the element rather than the `value` attribute.

> NOTE: The reference client deviates from this clause for elements with a spread attribute in the following cases, which Annex F describes as defects: it converts a function value of `class`, `style` or `value`, and of a name with a property such as `title`, to a String ([[ref:sec-annex-f-spread-function]]); it applies the empty String of `selected` and `autofocus` as a falsy value ([[ref:sec-annex-f-spread-empty-boolean]]); it leaves a `value` attribute behind on elements such as `progress`, `li` and `button` ([[ref:sec-annex-f-spread-value-removed]]); and it clears an input whose `value` or `checked` is or becomes nullish ([[ref:sec-annex-f-spread-input-default]]).

> NOTE: A spread property whose name is not a valid DOM attribute name (for example `"a b"`) makes `setAttribute` throw on the client, while server rendering omits it. This is implementation-defined (Annex E).

## Runtime semantics: server {#sec-attribute-runtime-server}

### SerializeAttribute ( name, value, isBoolean ) {#sec-serializeattribute}

```algorithm
SerializeAttribute(name, value, isBoolean)
1. If name is `hidden` and value is not `until-found`, set isBoolean to true.
2. If value is undefined or null, return the empty String.
3. If isBoolean is true and value is falsy and value is not the empty String, return the empty String.
4. If name is `translate` and value is true, set value to `yes`; if name is `translate` and value is false, set value to `no`.
5. If isBoolean is true, return the String " " + name + `=""`.
6. Return " " + name + `="` + EscapeAttribute(? ToString(value)) + `"`, where EscapeAttribute replaces `&` by `&amp;`, `"` by `&quot;` and `<` by `&lt;`.
```

isBoolean is true when the element is in the HTML namespace and the name is a boolean attribute name.

> NOTE: EscapeAttribute does not escape U+000D. The HTML parser reads U+000D, and U+000D followed by U+000A, in an attribute value as U+000A, so the value parsed from the server output differs from the client value until hydration applies the client value ([[ref:hydrate.attribute.repair]]).

SerializeAttribute is not performed for a static attribute (a text-only value or no value) of an element without spread attributes: it is output as its name and its decoded text, or the empty String, escaped with EscapeAttribute, also when the name is `hidden` or a boolean attribute name (`<p hidden="x">` gives `hidden="x"`), as on the client ([[ref:attr.runtime.static]]). The value with which such a name is output is implementation-defined (Annex E) on an `option` element, on a `select` element with a `value` or `defaultValue`, and on an `input` element with a `defaultValue` or `defaultChecked` attribute; the attribute is present there too. Exceptions are the attributes that have a requirement of their own, such as `class`, `style`, `defaultValue` and `defaultChecked`, and `value` of a `textarea` or a `select`.

Before SerializeAttribute is performed for an attribute covered by [[ref:attr.runtime.boolean]] (a value that is not text-only, on an HTML element that is not a custom element and has no spread attribute), a value that is the empty String is replaced by null.

- [[req:attr.server.serialize]] Server rendering MUST serialize each attribute with SerializeAttribute, or as its text if it is a static attribute of an element without spread attributes (see above), using the attribute name ASCII-lowercased for elements that are neither SVG nor MathML elements. Whether letters of the name that are not ASCII are converted to lower case too is implementation-defined (Annex E).
- [[req:attr.server.boolean]] On an element that is not a custom element, a boolean attribute whose value is not a literal MUST be serialized as `name=""` when its value makes the attribute present on the client, or would make it present if the property of the element reflected it ([[ref:attr.runtime.boolean]], [[ref:attr.spread.boolean-string]]), and omitted otherwise. When the value is a literal, the attribute MUST be omitted when the literal is falsy and present otherwise; the serialized value of a present attribute is then unspecified. An exception is the literal empty String on an element with a spread attribute, which makes the attribute present ([[ref:attr.spread.boolean-string]]). (A text-only value such as `disabled=""` is not a literal here, but static text.) On a custom element, SerializeAttribute applies as it is: a falsy value other than the empty String is omitted, although the client sets the attribute of an element that is not defined to the text `false` ([[ref:ce.data.undefined-primitive]]).
- [[req:attr.server.nullish]] An attribute whose value is `undefined` or `null` MUST be omitted.
- [[req:attr.server.escape]] Attribute values MUST be escaped so that `"`, `&` and `<` cannot break out of the value.
- [[req:attr.server.spread]] For spread attributes, the server MUST serialize the merged object, omitting functions, names starting with `$$`, event handler names (names of more than two code points that start with `on`, ASCII case-insensitively, [[ref:event.spread.server]], which also describes the name `on` itself), the empty name and names containing a white space code point, `"`, `'`, `>`, `/`, `=` or a [noncharacter](https://infra.spec.whatwg.org/#noncharacter). Whether a name that contains another control character, such as U+0001, is serialized is implementation-defined (Annex E).
- [[req:attr.server.default-value]] On an `input` element, server rendering MUST serialize a `defaultValue` attribute as a `value` attribute and a `defaultChecked` attribute as a `checked` attribute (a boolean attribute), unless the element also has a `value` (respectively `checked`) attribute whose value is neither `undefined` nor `null`, in which case the `defaultValue` (`defaultChecked`) attribute is omitted. On other elements, `defaultValue` and `defaultChecked` MUST NOT be serialized as attributes, also when they come from a spread attribute; for `textarea` and `select`, see [[ref:html.textarea.server-default-value]] and [[ref:html.select.default-value]]. How they are serialized on a custom element, including an `input` with an `is` attribute, is implementation-defined (Annex E), because their effect on the client depends on whether the element is defined.
- [[req:attr.server.hidden]] A `hidden` attribute that is not a static attribute, and whose value is the String `until-found`, MUST be serialized as `hidden="until-found"`; any other value is serialized as a boolean attribute (step 1 of SerializeAttribute).
- [[req:attr.runtime.alias-case]] On an element in the HTML namespace, an attribute whose value is an expression and whose name is a mixed-case or uppercase spelling of a boolean attribute name or of a name of the alias table (for example `READONLY={true}`) MUST be applied as that attribute (through its property on the client), and serialized under the lowercased name on the server. `defaultValue` and `defaultChecked`, written exactly so, are serialized as [[ref:attr.server.default-value]] requires instead; another spelling of them (such as `DEFAULTVALUE`) is serialized under its lowercased name.
- [[req:attr.server.translate]] `translate={true}` and `translate={false}` MUST be serialized as `translate="yes"` and `translate="no"`.
