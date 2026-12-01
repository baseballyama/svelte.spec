---
id: sec-annex-e-markup
title: 'Implementation-defined aspects: markup'
---

## Markup {#sec-annex-e-markup-list}

- The named character reference table: the reference uses only the first code point of the few named character references whose replacement consists of two code points, and maps surrogates and code points outside the ranges of ValidateCharacterReference ([[ref:sec-validatecharacterreference]]) to U+0000 where the HTML standard uses U+FFFD.
- The result of a numeric character reference with value 0, a surrogate value, a value outside the ranges of ValidateCharacterReference, or (in text) value 10, in static text and in static `textarea` content ([[ref:sec-validatecharacterreference]]).
- The Unicode version of the `ID_Start`, `ID_Continue` and `Lu` properties used by IsComponentName ([[ref:sec-iscomponentname]]).
- The conversion of an expression tag value that is an object with a `Symbol.toPrimitive` method or with `valueOf` and `toString` methods returning different values (ToString or the default hint); the reference uses ToString on the client and the default hint on the server ([[ref:sec-expression-tag-server]]).
- Whether server rendering collapses and trims white space inside static `class` and `style` attribute values ([[ref:sec-class-attribute]]).
- The rendering of a `!doctype` element inside a component ([[ref:sec-elements-server]]).
- The rendering of HTML elements (other than through `foreignObject`) written directly inside SVG or MathML elements, and of elements whose content the HTML parser would restructure in ways not covered by [[ref:sec-content-restrictions]] ([[ref:sec-namespaces]]).
- The behavior of a spread attribute property whose name is not a valid DOM attribute name: the reference throws on the client and omits it on the server ([[ref:sec-spread-attributes]]).
- The exact message, location format and head `script` element used to report `node_invalid_placement_ssr` during dev-mode server rendering ([[ref:html.placement.ssr-dev]]), and whether each distinct message is reported once per process.
- The namespace, after hydration, of elements that the namespace inference places in the SVG namespace without an enclosing `svg` element ([[ref:sec-namespaces]]).
- How the host's support for rich content in `option` elements is detected ([[ref:sec-customizable-select]]).
- Whether a fragment that consists of a single preserved comment (`preserveComments: true`) produces that comment or an empty comment on the client.
- Whether a non-reactive expression in an expression tag or attribute is evaluated once or on every update of the enclosing effect.
