---
id: sec-svelte-options
title: The svelte:options element
---

The `<svelte:options>` element sets compile options for the component that contains it. Its attributes are read at compile time; it renders nothing.

```svelte
<svelte:options runes namespace="svg" />
```

## Syntax {#sec-svelte-options-syntax}

```grammar
SvelteOptionsElement ::= "<svelte:options" !ComponentTagNameChar StartTag
    ("/>" / ">" Fragment "</svelte:options" _ ">")
```

The start tag of `<svelte:options>` has the attribute syntax of every element (`StartTag`, [[ref:sec-attributes]]): attributes, directives, spread attributes and attachments are all matched by the grammar, and JavaScript comments may appear between them. The restrictions on which attributes are allowed are early errors. `SvelteOptionsElement` is one of the alternatives of `Element` ([[ref:sec-markup]]).

- [[req:options.element.unclosed]] A `<svelte:options>` start tag that is not self-closing and that is not followed by a matching `</svelte:options>` end tag before the end of [[Source]] ([[ref:sec-preprocesscomponentsource]]) is a syntax error with code `block_unclosed`. Any content after the start tag is content of the element, so the code is the same whether content follows or not (for example `<svelte:options runes>` and `<svelte:options runes><p></p>`), unless the content or an end tag after it has a syntax error of its own, whose code is then that of the component (for example `element_unclosed` for `<svelte:options runes><p>`).
- [[req:options.element.eof]] If [[Source]] ends inside the start tag of a `<svelte:options>` element (for example `<svelte:options runes`), it is a syntax error with code `unexpected_eof`, or with the more specific code that [[ref:markup.error.unexpected-eof]] requires (for example `expected_token` for `<svelte:options {a` and `<svelte:options /`).

## Static semantics: early errors {#sec-svelte-options-early-errors}

- [[req:options.element.duplicate]] It is a compile error with code `svelte_meta_duplicate` if a component contains more than one `<svelte:options>` element.
- [[req:options.element.placement]] It is a compile error with code `svelte_meta_invalid_placement` if a `<svelte:options>` element is not at the top level of the component (for example inside an element, a block or `<svelte:head>`).
- [[req:options.element.content]] It is a compile error with code `svelte_meta_invalid_content` if a `<svelte:options>` element has any content: any node, including white space text and comments. `<svelte:options></svelte:options>` is permitted.
- [[req:options.element.attribute-kind]] It is a compile error with code `svelte_options_invalid_attribute` if the start tag has a directive, a spread attribute or an attachment.
- [[req:options.element.unknown-attribute]] It is a compile error with code `svelte_options_unknown_attribute` if the start tag has an attribute whose name is not one of `runes`, `namespace`, `css`, `customElement`, `customRenderer`, `immutable`, `accessors`, `preserveWhitespace` or `tag`.
- [[req:options.element.tag]] It is a compile error with code `svelte_options_deprecated_tag` if the start tag has a `tag` attribute (the Svelte 4 spelling of `customElement`).
- [[req:options.element.boolean]] It is a compile error with code `svelte_options_invalid_attribute_value` if the StaticOptionValue ([[ref:sec-staticoptionvalue]]) of a `runes`, `immutable`, `accessors` or `preserveWhitespace` attribute is not a Boolean.
- [[req:options.element.namespace-value]] It is a compile error with code `svelte_options_invalid_attribute_value` if the StaticOptionValue of a `namespace` attribute is not one of the strings `"html"`, `"svg"`, `"mathml"`, `"http://www.w3.org/2000/svg"` or `"http://www.w3.org/1998/Math/MathML"`.
- [[req:options.element.css-value]] It is a compile error with code `svelte_options_invalid_attribute_value` if the StaticOptionValue of a `css` attribute is not the string `"injected"`.
- [[req:options.element.custom-renderer-value]] It is a compile error with code `svelte_options_invalid_attribute_value` if a `customRenderer` attribute is a boolean attribute, or its value is not a single text or a single expression tag whose expression, without any parentheses that enclose it, is a string literal or `null`.
- [[req:options.element.custom-renderer-disabled]] It is a compile error with code `svelte_options_customrenderer_disabled` if the start tag has a `customRenderer` attribute and the `experimental.customRenderer` compile option is not set ([[ref:sec-custom-renderers]]). The option is **set** if its value is truthy (ToBoolean); an absent option and the empty string `""` (which the option validation accepts, [[ref:options.compile.custom-renderer-value]]) are not set.
- The value of a `customElement` attribute is validated by [[ref:sec-svelte-options-custom-element]].

- [[req:options.element.check-order]] *Level: reference.* The attributes MUST be checked in source order, each attribute completely before the next one (its kind, then its name, then its value), and content MUST be checked after the attributes ([[ref:sec-svelteoptionsrecord]]). For example, `<svelte:options foo on:click={f} />` is rejected with `svelte_options_unknown_attribute`, `<svelte:options on:click={f} foo />` with `svelte_options_invalid_attribute`, and `<svelte:options foo>x</svelte:options>` with `svelte_options_unknown_attribute`. Below the reference level, which of these errors is reported is implementation-defined ([[ref:sec-conformance-compiler]]).

Duplicate attribute names are an error of the markup ([[ref:sec-markup]], code `attribute_duplicate`).

## Static semantics: warnings {#sec-svelte-options-warnings}

- [[req:options.element.accessors-runes]] The compiler MUST emit a warning with code `options_deprecated_accessors` if the component is in runes mode and its `<svelte:options>` has an `accessors` attribute, whatever its value.
- [[req:options.element.immutable-runes]] The compiler MUST emit a warning with code `options_deprecated_immutable` if the component is in runes mode and its `<svelte:options>` has an `immutable` attribute, whatever its value.
- [[req:options.element.missing-custom-element]] The compiler MUST emit a warning with code `options_missing_custom_element` if `<svelte:options>` has a `customElement` attribute (with any accepted value, including `null`) and the effective `customElement` compile option ([[ref:sec-compile-options]]) is `false`.

## Static semantics {#sec-svelte-options-static-semantics}

### StaticOptionValue ( attribute ) {#sec-staticoptionvalue}

```algorithm
StaticOptionValue(attribute)
1. If attribute has no value (a boolean attribute), return true.
2. Let chunks be the list of texts and expression tags of the value of attribute (a value written as `{expr}`, `"{expr}"` or `'{expr}'` is a list of one expression tag).
3. If chunks is empty, return true.
4. If chunks has more than one element, return null.
5. Let c be the only element of chunks.
6. If c is a text, return its data (with character references decoded).
7. If the expression of c, without any parentheses that enclose it, is a literal (a string, number, Boolean, null, BigInt or regular expression literal), return the value of that literal.
8. Return null.
```

> NOTE: `runes`, `runes={true}` and `runes="{true}"` all have the value true; `runes="true"` has the string value `"true"` and is an error. A quoted value with nothing between the quotes is a single empty text ([[ref:sec-attributes]]), so `runes=""` has the value `""` and is an error too. An identifier, even one bound to a Boolean, is not a static value: `<svelte:options {runes} />` is an error. Parentheses do not matter: `runes={(true)}` has the value true.

### SvelteOptionsRecord ( element ) {#sec-svelteoptionsrecord}

The **options record** of a component is a Record whose fields are each either absent or a value. It is computed from the component's `<svelte:options>` element, if any; a component without one has an options record with every field absent.

```algorithm
SvelteOptionsRecord(element)
1. Let record be a new Record with every field absent.
2. For each attribute a of the start tag of element, in source order, do
   a. If a is not a plain attribute, throw a compile error with code `svelte_options_invalid_attribute`.
   b. Let v be StaticOptionValue(a).
   c. If the name of a is "runes", "immutable", "accessors" or "preserveWhitespace", then
      i. If v is not a Boolean, throw a compile error with code `svelte_options_invalid_attribute_value`.
      ii. Set the field of record named [[Runes]], [[Immutable]], [[Accessors]] or [[PreserveWhitespace]] respectively to v.
   d. Else if the name of a is "namespace", then
      i. If v is "http://www.w3.org/2000/svg", set v to "svg".
      ii. If v is "http://www.w3.org/1998/Math/MathML", set v to "mathml".
      iii. If v is not "html", "svg" or "mathml", throw a compile error with code `svelte_options_invalid_attribute_value`.
      iv. Set record.[[Namespace]] to v.
   e. Else if the name of a is "css", then
      i. If v is not "injected", throw a compile error with code `svelte_options_invalid_attribute_value`.
      ii. Set record.[[Css]] to "injected".
   f. Else if the name of a is "customElement", set record.[[CustomElement]] to ReadCustomElementOption(a) and record.[[HasCustomElement]] to true.
   g. Else if the name of a is "customRenderer", set record.[[CustomRenderer]] to the string or null value of a, or throw a compile error with code `svelte_options_invalid_attribute_value` ([[ref:sec-custom-renderers]]).
   h. Else if the name of a is "tag", throw a compile error with code `svelte_options_deprecated_tag`.
   i. Else, throw a compile error with code `svelte_options_unknown_attribute`.
3. If element has content, throw a compile error with code `svelte_meta_invalid_content`.
4. Return record.
```

How the fields of the options record combine with the compile options is specified by [[ref:sec-resolvecomponentoptions]]. Their meaning:

- [[Runes]]: [[ref:sec-mode-determination]].
- [[Namespace]], [[Css]], [[PreserveWhitespace]]: [[ref:sec-compile-options-semantics]].
- [[CustomElement]]: [[ref:sec-custom-elements]].
- [[CustomRenderer]]: [[ref:sec-custom-renderers]].
- [[Immutable]], [[Accessors]]: legacy mode only (Annex B). In runes mode they have no effect.

- [[req:options.element.no-output]] A `<svelte:options>` element MUST NOT render anything: it is removed from the template before the template is analyzed ([[ref:sec-component-structure]]).
- [[req:options.element.namespace-uri]] The namespace URIs `http://www.w3.org/2000/svg` and `http://www.w3.org/1998/Math/MathML` MUST be accepted as values of `namespace` and have the same meaning as `svg` and `mathml`.

## The customElement option {#sec-svelte-options-custom-element}

The value of the `customElement` attribute configures the component as a custom element ([[ref:sec-custom-elements]], which specifies the meaning of each field). This sub-clause specifies which values are accepted.

### ReadCustomElementOption ( attribute ) {#sec-readcustomelementoption}

```algorithm
ReadCustomElementOption(attribute)
1. If attribute has no value, throw a compile error with code `svelte_options_invalid_customelement`.
2. Let c be the first text or expression tag of the value of attribute.
3. If c is a text, then
   a. Let tag be StaticOptionValue(attribute).
   b. Perform ValidateCustomElementTagName(tag).
   c. Return the Record { [[Tag]]: tag }.
4. Let e be the expression of c, without any parentheses that enclose it.
5. If e is the literal null, return empty (no custom element configuration).
6. If e is not an object literal, throw a compile error with code `svelte_options_invalid_customelement`.
7. If some property definition of e is not of the form `name: value` or a method, getter, setter or shorthand with a non-computed identifier key (for example a spread element, or a computed key), throw a compile error with code `svelte_options_invalid_customelement`.
8. Let config be a new empty Record. In the following steps, the property `k` of e is the first property definition of e with the key `k`, and the value of a property is its expression without any parentheses that enclose it.
9. If e has a property `tag`, then
   a. If its value is not a string literal, throw a compile error with code `svelte_options_invalid_tagname`.
   b. Perform ValidateCustomElementTagName(the value of that literal) and set config.[[Tag]] to it.
10. If e has a property `props`, then
   a. If its value is not an object literal, throw a compile error with code `svelte_options_invalid_customelement_props`.
   b. For each property p of that object literal: if p does not have a non-computed identifier key, or its value is not an object literal, throw a compile error with code `svelte_options_invalid_customelement_props`. For each property q of the value of p: if q does not have a non-computed identifier key or its value is not a literal, or the key is not `type`, `reflect` or `attribute`, or the key is `type` and the value is not one of the strings "String", "Number", "Boolean", "Array", "Object", or the key is `reflect` and the value is not a Boolean, or the key is `attribute` and the value is not a string, throw a compile error with code `svelte_options_invalid_customelement_props`.
   c. Set config.[[Props]] accordingly.
11. If e has a property `shadow`, then
   a. If its value is the string literal "open" or "none", or an object literal, set config.[[Shadow]] to it.
   b. Otherwise throw a compile error with code `svelte_options_invalid_customelement_shadow`.
12. If e has a property `extend`, set config.[[Extend]] to its value (any expression).
13. Properties with other keys are ignored.
14. Return config.
```

### ValidateCustomElementTagName ( tag ) {#sec-validatecustomelementtagname}

```algorithm
ValidateCustomElementTagName(tag)
1. If tag is not a String, throw a compile error with code `svelte_options_invalid_tagname`.
2. If tag is the empty String, return unused (no tag name is defined, [[ref:sec-custom-elements]]).
3. If tag is not matched in full by the regular expression TagNameRegExp below, throw a compile error with code `svelte_options_invalid_tagname`.
4. If tag is one of "annotation-xml", "color-profile", "font-face", "font-face-src", "font-face-uri", "font-face-format", "font-face-name", "missing-glyph", throw a compile error with code `svelte_options_reserved_tagname`.
5. Return unused.
```

TagNameRegExp is `^[a-z]C*-C*$` with the `u` flag, where `C` is the character class `[a-z0-9_.\xB7\xC0-\xD6\xD8-\xF6\xF8-ͽͿ-῿‌-‍‿-⁀⁰-↏Ⰰ-⿯、-퟿豈-﷏ﷰ-�\u{10000}-\u{EFFFF}-]`. This is the *valid custom element name* production of [HTML](https://html.spec.whatwg.org/multipage/custom-elements.html#valid-custom-element-name), except that the reserved names are reported with their own code.

- [[req:options.ce.boolean]] A `customElement` attribute without a value MUST be rejected with `svelte_options_invalid_customelement`.
- [[req:options.ce.non-object]] A `customElement` attribute whose value is, or starts with, an expression tag whose expression is neither `null` nor an object literal (for example a string literal in braces, `customElement={"my-el"}`, or `customElement="{b}-a"`) MUST be rejected with `svelte_options_invalid_customelement`.
- [[req:options.ce.object-shape]] An object literal value with a spread element or a computed key MUST be rejected with `svelte_options_invalid_customelement`.
- [[req:options.ce.null]] `customElement={null}` MUST be accepted and configure nothing.
- [[req:options.ce.tagname]] A tag name that is not a valid custom element name (for example `myel`, `My-el` or `1a-b`), and a `tag` property whose value is not a string literal, MUST be rejected with `svelte_options_invalid_tagname`.
- [[req:options.ce.tagname-text-with-expression]] A value that starts with a text and also contains an expression tag (`customElement="a-{b}"`) has no static value and MUST be rejected with `svelte_options_invalid_tagname`. When the value starts with an expression tag, only that expression counts (steps 2 and 4 to 14 of [[ref:sec-readcustomelementoption]]).
- [[req:options.ce.reserved]] A reserved tag name MUST be rejected with `svelte_options_reserved_tagname`.
- [[req:options.ce.props]] An invalid `props` value MUST be rejected with `svelte_options_invalid_customelement_props`.
- [[req:options.ce.shadow]] An invalid `shadow` value MUST be rejected with `svelte_options_invalid_customelement_shadow`.
- [[req:options.ce.empty-tag]] An empty tag name, `customElement=""` or `customElement={{ tag: "" }}`, MUST be accepted (step 2 of ValidateCustomElementTagName).
- [[req:options.ce.valid-object]] An object literal value with valid `tag`, `props`, `shadow` and `extend` properties, and any properties with other identifier keys, MUST be accepted.
