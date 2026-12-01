---
id: sec-annex-e-markup
title: 'Implementation-defined aspects: markup'
---

## Markup {#sec-annex-e-markup-list}

- The named character reference table: the reference uses only the first code point of the few named character references whose replacement consists of two code points, and maps surrogates and code points outside the ranges of ValidateCharacterReference ([[ref:sec-validatecharacterreference]]) to U+0000 where the HTML standard uses U+FFFD.
- The result of a numeric character reference with value 0, a surrogate value, a value outside the ranges of ValidateCharacterReference, or (in text) value 10, in static text and in static `textarea` content ([[ref:sec-validatecharacterreference]]).
- The Unicode version of the `ID_Start`, `ID_Continue` and `Lu` properties used by IsComponentName ([[ref:sec-iscomponentname]]).
- The conversion of an expression chunk value in an attribute value with several chunks that is an object with a `Symbol.toPrimitive` method or with `valueOf` and `toString` methods returning different values (ToString or the default hint); the reference uses ToString on the client and the default hint on the server ([[ref:attr.eval.concatenation]]).
- The server rendering of a Symbol value in a text run, which ToString rejects with a `TypeError`; the reference throws on the client and renders the Symbol's descriptive string on the server ([[ref:sec-expression-tag-server]]).
- Whether server rendering collapses and trims white space inside static `class` and `style` attribute values ([[ref:sec-class-attribute]]).
- Whether server rendering outputs an empty `class` or `style` attribute, or no attribute, for a value that is the empty String, on an element with a spread attribute or when the value is not text-only, its expressions are known at compile time and the element has no `class:` (respectively `style:`) directive; the reference outputs the empty attribute for a spread attribute, a string literal and several chunks that it folds to a string literal, and omits it for a template literal ([[ref:attr.class.server]], [[ref:attr.style.server]]).
- The rendering of a `!doctype` element inside a component ([[ref:sec-elements-server]]).
- The rendering of HTML elements (other than through `foreignObject`) written directly inside SVG or MathML elements, and of elements whose content the HTML parser would restructure in ways not covered by [[ref:sec-content-restrictions]] ([[ref:sec-namespaces]]).
- The behavior of a spread attribute property whose name is not a valid DOM attribute name: the reference throws on the client and omits it on the server ([[ref:sec-spread-attributes]]).
- The wording and location format of the message that reports `node_invalid_placement_ssr` during dev-mode server rendering ([[ref:html.placement.ssr-dev]]), how it is reported on the server, and whether a message identical to one already reported in the same process is reported again.
- The namespace of an `svg` or `math` element at the top level of a block branch, component children, snippet body or component root that is rendered inside SVG or MathML content ([[ref:sec-elementnamespace]]); on the client the reference uses the namespace inferred for that fragment, while the HTML parser applied to server output uses the namespace of the enclosing foreign content.
- The number of times the warnings `unknown_code` and `legacy_code` are emitted for a `svelte-ignore` comment whose codes are evaluated more than once ([[ref:sec-svelte-ignore-evaluation]]).
- The namespace, after hydration, of elements that the namespace inference places in the SVG namespace without an enclosing `svg` element ([[ref:sec-namespaces]]).
- How the host's support for rich content in `option` elements is detected ([[ref:sec-customizable-select]]).
- Whether a fragment that consists of a single preserved comment (`preserveComments: true`) produces that comment or an empty comment on the client.
- Whether a non-reactive expression in an expression tag or attribute is evaluated once or on every update of the enclosing effect.
- Whether a regular element with an `is` attribute whose value is an expression, or with an `is` property of a spread attribute, is created as a customized built-in element on the client; the reference creates it without the `is` option and sets the attribute afterwards, so it is not one, except that it treats an expression whose value it determines at compile time to be a String like a text-only value ([[ref:markup.element.is-static]]).
- Whether, and when, a `script` element created on the client from the template (a nested `script` element, one inside `svelte:head`, or one created by `svelte:element`) is executed, and whether a server-rendered `script` element is executed again during hydration; the reference executes each such element once after it is inserted on client mount, by replacing it with a freshly created copy, and does not execute it again during hydration ([[ref:markup.element.script]]).
- The value of an `option` without a `value` attribute whose content is neither text only nor a single expression tag (for example text and an expression tag, elements or blocks) when server rendering matches it against the value of its `select` ([[ref:html.select.server-compare]]); the reference compares the rendered HTML of the content, including escaped characters and hydration markers.
