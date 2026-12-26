---
id: sec-component-structure
title: Component structure
---

A component consists of at most one **instance script**, at most one **module script**, at most one **style sheet**, at most one `<svelte:options>` element, and a **template**: every other top-level node, in source order. All parts are optional, and they may appear in any order and be interleaved with template nodes.

```svelte
<script module>
	export const answer = 42;
</script>

<script>
	let count = $state(0);
</script>

<button onclick={() => count++}>{count}</button>

<style>
	button { font-weight: bold; }
</style>
```

## Syntax {#sec-component-syntax}

```grammar
Component ::= (ScriptElement / StyleElement / !ComponentRawTextStart Node)*
ComponentRawTextStart ::= "<" ("script" / "style") !ComponentTagNameChar
ComponentTagNameChar ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>]
```

`Component` is the goal symbol ([[ref:sec-grammar-notation-goal]]). A `script` or `style` start tag at the top level of the component (that is, not inside an element, a block or another construct) always begins a `ScriptElement` or a `StyleElement`. The negative lookahead `!ComponentRawTextStart` guarantees that such a start tag never falls back to an ordinary element ([[ref:sec-markup]]): if it is not a well-formed `ScriptElement` or `StyleElement`, the component is not matched. A tag name is read up to white space, `/` or `>` ([[ref:sec-markup]]); therefore `<scripts>` or `<style-x>` are ordinary elements, and, since the comparison is case-sensitive, `<sCRIPT>` is an ordinary element and `<SCRIPT>`, whose name begins with a capital letter, is a component element.

`script` and `style` elements that are not at the top level (for example inside a `<div>` or `<svelte:head>`, or inside a block) are ordinary elements with raw text content ([[ref:sec-markup]]); they are not scripts or style sheets of the component.

- [[req:source.structure.nested-script]] A `script` element that is not at the top level MUST be treated as an element of the template, not as a script of the component. It does not count towards the limit on instance scripts.
- [[req:source.structure.nested-style]] A `style` element that is not at the top level MUST be treated as an element of the template, not as the style sheet of the component. It does not count towards the limit on style sheets.
- [[req:source.structure.case-sensitive]] The names `script` and `style` are matched case-sensitively: a top-level `<SCRIPT>` or `<sCRIPT>` element is an element of the template (a component element and a regular element, respectively).

### Script element {#sec-script-element}

```grammar
ScriptElement ::= "<script" !ComponentTagNameChar _ (ComponentStaticAttribute _)* ">" @Program "</script" _ ">"
ComponentStaticAttribute ::= ComponentStaticAttributeName ("=" _ ComponentStaticAttributeValue)? !["']
ComponentStaticAttributeName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=]+
ComponentStaticAttributeValue ::= "\"" [^"]* "\"" / "'" [^']* "'"
    / [^>\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

The attributes of a top-level `script` or `style` start tag are **static attributes**: their values are plain text, never expression tags. `{` has no special meaning in them; `<script lang={x}>` has an attribute `lang` whose value is the text `{x}`. The **name** of a static attribute is the text matched by `ComponentStaticAttributeName`. Its **value** is absent when there is no `=` (a boolean attribute). Otherwise, let *v* be the text matched by `ComponentStaticAttributeValue`; if the first code point of *v* is `"` or `'`, remove the first code point and, if any code point remains, the last code point of *v*. The value is *v* with character references decoded as in an attribute value ([[ref:sec-markup]]).

> NOTE: The quote removal depends only on the first code point. For a value matched by one of the quoted alternatives it removes the enclosing quotes. A value matched by the unquoted alternative can also begin with a quote when its quotes do not match: in `<script context="module'>`, followed by no other `"` before the end of [[Source]], `ComponentStaticAttributeValue` matches `"module'` and the value is `module`.

- [[req:source.static-attribute.value-quotes]] The value of a static attribute MUST be computed as above: `<script context="module'>` (with no later `"` in [[Source]]) has a `context` attribute with value `module` and is a module script.

The **content** of a `ScriptElement` is the text matched by `@Program`: everything up to the first occurrence of `</script` followed by optional white space and `>`, parsed as an ECMAScript *Module* ([[ref:sec-external-nonterminals]]). An occurrence of `</script>` inside a string literal, template literal or comment of the script ends the script all the same.

- [[req:source.script.static-attributes]] The attribute values of a top-level `script` element MUST be read as static text; an expression tag syntax in such a value is not evaluated.
- [[req:source.script.end-tag]] The content of a top-level `script` element MUST end at the first `</script`, followed by optional white space and `>`, regardless of JavaScript syntax.
- [[req:source.script.self-closing]] A top-level `script` element MUST have an end tag: `<script />` is a syntax error with code `expected_token`.
- [[req:source.script.unclosed]] A top-level `script` element whose start tag is followed by at least one code point of [[Source]] ([[ref:sec-preprocesscomponentsource]]) but no `</script` end tag is a syntax error with code `element_unclosed`.
- [[req:source.script.eof]] If [[Source]] ends inside the start tag of a top-level `script` element (for example `<script` or `<script lang="ts"`), or immediately after the `>` of that start tag (for example a component that ends with `<script>` followed only by white space, which is trimmed), it is a syntax error with code `unexpected_eof`, with the exceptions of [[ref:source.static-attribute.eof]].
- [[req:source.script.js-parse-error]] Content of a top-level `script` element that is not a well-formed ECMAScript *Module* (TypeScript-extended when [TS] is true) is a syntax error with code `js_parse_error`.
- [[req:source.static-attribute.quote]] A quote character immediately following a static attribute name or value (for example `<script lang"ts">`) is a syntax error with code `expected_token`.
- [[req:source.static-attribute.missing-value]] An `=` after a static attribute name that is not followed, after optional white space, by a `ComponentStaticAttributeValue` (for example `<script lang=>` or `<style media=>`) is a syntax error with code `expected_attribute_value`.
- [[req:source.static-attribute.space-before-equals]] White space between a static attribute name and `=` is not permitted: in `<script lang ="ts">`, the `=` is neither the start of an attribute name nor `>`, and the start tag is a syntax error with code `expected_token`.
- [[req:source.static-attribute.eof]] If [[Source]] ends inside the start tag of a top-level `script` or `style` element, the code is `unexpected_eof` ([[ref:source.script.eof]], [[ref:source.style.eof]]), with two exceptions: directly after an `=` and optional white space the code is `expected_attribute_value` ([[ref:source.static-attribute.missing-value]]), and a start tag that already has an error before the end of [[Source]] has the code of that error. For example, `<script lang="a =` is rejected with `expected_token`: the quote is not closed, so the value is the unquoted text `"a`, and the `=` after the white space begins no attribute.

### Style element {#sec-style-element}

```grammar
StyleElement ::= "<style" !ComponentTagNameChar _ (ComponentStaticAttribute _)* ">" Css "</style" (_ ">")?
```

The **content** of a `StyleElement` is the style sheet matched by `Css` ([[ref:sec-style-sheet-syntax]]). `Css` cannot match `</style` between two top-level rules, and a `</style` inside a comment, a string or a block is part of the style sheet, so the content ends at the first `</style` before which it is a complete style sheet; this is the text matched by the external nonterminal `@StyleSheet` ([[ref:sec-external-style-sheet]]). The `>` of the end tag may be omitted.

- [[req:source.style.self-closing]] A top-level `style` element MUST have an end tag: `<style />` is a syntax error with code `expected_token`.
- [[req:source.style.unclosed]] A top-level `style` element whose content is a well-formed style sheet up to the end of [[Source]] (including an empty one) and that has no `</style` end tag is a syntax error with code `expected_token`.
- [[req:source.style.unclosed-invalid-content]] If the text after the start tag of a top-level `style` element that has no `</style` end tag is not a well-formed style sheet (for example because markup follows it), the code is that of the style sheet syntax error ([[ref:sec-styling]]); for example `<style>` followed by `<h1>Hello</h1>` is rejected with `css_expected_identifier`.
- [[req:source.style.eof]] If [[Source]] ends inside the start tag of a top-level `style` element (for example `<style`), it is a syntax error with code `unexpected_eof`, with the exceptions of [[ref:source.static-attribute.eof]].
- [[req:source.style.end-tag-gt]] The `>` of the end tag of a top-level `style` element MAY be omitted, at the end of the source text or anywhere else: whatever follows `</style` (after optional white space, when no `>` follows) is template content. For example, in `<p>a</p><style>p{}</stylex` the text `x` is a text node of the template.
- [[req:source.style.attributes]] The attributes of a top-level `style` element are static attributes and are not validated: any names and values are accepted and have no meaning.

## Static semantics: early errors {#sec-component-structure-early-errors}

Let the **instance script** of a component be the `ScriptElement` whose ScriptElementContext ([[ref:sec-scriptelementcontext]]) is ~instance~, and its **module script** the one whose context is ~module~.

- [[req:source.script.duplicate]] It is a compile error with code `script_duplicate` if a component has more than one top-level `script` element whose context is ~instance~, or more than one whose context is ~module~. (`context="module"` and `module` count as the same context.)
- [[req:source.style.duplicate]] It is a compile error with code `style_duplicate` if a component has more than one top-level `style` element.
- [[req:source.script.reserved-attribute]] It is a compile error with code `script_reserved_attribute` if a top-level `script` element has an attribute named `server`, `client`, `worker`, `test` or `default`.
- [[req:source.script.module-value]] It is a compile error with code `script_invalid_attribute_value` if a top-level `script` element has a `module` attribute with a value (even an empty one, or `"true"`). `module` MUST be a boolean attribute.
- [[req:source.script.context-value]] It is a compile error with code `script_invalid_context` if a top-level `script` element has a `context` attribute whose value is absent or is not exactly `module` (after decoding character references).
- [[req:source.static-attribute.duplicate]] It is a compile error with code `attribute_duplicate` if a top-level `script` or `style` element has two attributes with the same name.

- [[req:source.script.attribute-check-order]] *Level: reference.* The checks of a single `script` element MUST be made in attribute order: the error that is reported is the one of the first attribute that violates [[ref:source.script.reserved-attribute]], [[ref:source.script.module-value]] or [[ref:source.script.context-value]] (an attribute violates at most one of them). For example, `<script context="foo" server>` is rejected with `script_invalid_context` and `<script server context="foo">` with `script_reserved_attribute`. Below the reference level, which of these errors is reported is implementation-defined ([[ref:sec-conformance-compiler]]). At every level, so is the order of these checks relative to other errors, such as `attribute_duplicate` ([[ref:source.static-attribute.duplicate]]) or a syntax error in the content of the script.

## Static semantics: warnings {#sec-component-structure-warnings}

- [[req:source.script.unknown-attribute]] The compiler MUST emit a warning with code `script_unknown_attribute` for each attribute of a top-level `script` element whose name is not one of `context`, `generics`, `lang`, `module` (and that is not a reserved name, which is an error).
- [[req:source.script.context-deprecated]] The compiler MUST emit a warning with code `script_context_deprecated` if the component is in runes mode ([[ref:sec-mode-determination]]) and its module script has a `context` attribute. No warning is emitted in legacy mode.

### svelte-ignore comments before a script {#sec-script-svelte-ignore}

An HTML comment of the template can suppress warnings in a top-level script ([[ref:sec-svelte-ignore]]). The comment that applies to a top-level `script` element is found by ScriptIgnoreComment.

#### ScriptIgnoreComment ( script ) {#sec-scriptignorecomment}

```algorithm
ScriptIgnoreComment(script)
1. Let nodes be the list of top-level nodes of the template (including a `<svelte:options>` element, but not the top-level `script` and `style` elements) whose source text precedes the start tag of script, in source order.
2. If nodes is empty, return none.
3. If the last element of nodes does not end immediately before the `<` of the start tag of script, return none.
4. For each element n of nodes, in reverse source order, do
   a. If n is a comment, return n.
   b. If n is not a text node, or its data contains a code point that is not WhiteSpace or LineTerminator, return none.
5. Return none.
```

- [[req:source.script.svelte-ignore]] If ScriptIgnoreComment(*script*) is a `svelte-ignore` comment *c*, the compiler MUST NOT emit, for code of *script* (the instance script or the module script), the warnings of static analysis whose codes are in SvelteIgnoreCodes(*t*, *runes*), where *t* is the code list text of *c* ([[ref:sec-svelteignorecodes]]). This applies to the whole script, whatever the distance between the comment and the code that would cause the warning.
- [[req:source.script.svelte-ignore-scope]] Only the nearest preceding node counts: a comment that is separated from the script by an element, an expression tag, non-white-space text, another comment, or by a top-level `style` element that is not followed by text before the script (step 3), MUST NOT suppress warnings in the script.
- [[req:source.script.svelte-ignore-parse]] A `svelte-ignore` comment before a script MUST NOT suppress the warnings emitted for the start tag of the script, such as `script_unknown_attribute` ([[ref:source.script.unknown-attribute]]).

## Static semantics {#sec-component-structure-static-semantics}

### ScriptElementContext ( script ) {#sec-scriptelementcontext}

```algorithm
ScriptElementContext(script)
1. Let context be ~instance~.
2. For each static attribute a of script, in source order, do
   a. If the name of a is "module", set context to ~module~.
   b. If the name of a is "context" (and its value is "module", see the early errors), set context to ~module~.
3. Return context.
```

The `lang` attribute has no meaning of its own: only [TS] ([[ref:sec-typescript-parameter]]) decides whether TypeScript syntax is accepted. The `generics` attribute declares type parameters for type checking tools; the compiler does not interpret its value and accepts any text in it.

- [[req:source.script.generics]] The value of the `generics` attribute of a top-level `script` element MUST NOT be interpreted by the compiler: any value is accepted, with or without [TS].

The **template** of a component is the sequence of `Node` matches of `Component`, in source order, from which the `SvelteOptionsElement` (if any, [[ref:sec-svelte-options]]) is removed. It is the root fragment of the component ([[ref:sec-markup]]). White space between the top-level script, style and options elements and the rest of the template is text of the template, subject to the whitespace rules of the markup ([[ref:sec-markup]]).

## Runtime semantics {#sec-component-structure-runtime}

The module script, the instance script and the template have the following evaluation semantics. Their bindings and scopes are defined in [[ref:sec-scoping]].

- [[req:source.module-script.once]] The statements of the module script MUST be evaluated once, when the JavaScript module produced by compiling the component is evaluated (ECMA-262 module evaluation), not once per component instance. Its top-level bindings are shared by all instances of the component.
- [[req:source.instance-script.per-instance]] The statements of the instance script MUST be evaluated once for each component instance, in source order, when the instance is created ([[ref:sec-components]]), before the template of that instance is rendered.
- [[req:source.module-script.scope]] Top-level bindings of the module script MUST be visible in the instance script and in the template. Top-level bindings of the instance script are not visible in the module script, except those declared by an import declaration, which are bindings of the module scope ([[ref:scope.import-hoisting]]).
