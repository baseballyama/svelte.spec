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

`Component` is the goal symbol ([[ref:sec-grammar-notation-goal]]). A `script` or `style` start tag at the top level of the component (that is, not inside an element, a block or another construct) always begins a `ScriptElement` or a `StyleElement`. The negative lookahead `!ComponentRawTextStart` guarantees that such a start tag never falls back to an ordinary element ([[ref:sec-markup]]): if it is not a well-formed `ScriptElement` or `StyleElement`, the component is not matched. A tag name is read up to white space, `/` or `>` ([[ref:sec-markup]]); therefore `<scripts>` or `<style-x>` are ordinary elements, and `<SCRIPT>` (the comparison is case-sensitive) is an ordinary element.

`script` and `style` elements that are not at the top level (for example inside a `<div>` or `<svelte:head>`, or inside a block) are ordinary elements with raw text content ([[ref:sec-markup]]); they are not scripts or style sheets of the component.

- [[req:source.structure.nested-script]] A `script` element that is not at the top level MUST be treated as an element of the template, not as a script of the component. It does not count towards the limit on instance scripts.
- [[req:source.structure.nested-style]] A `style` element that is not at the top level MUST be treated as an element of the template, not as the style sheet of the component. It does not count towards the limit on style sheets.
- [[req:source.structure.case-sensitive]] The names `script` and `style` are matched case-sensitively: a top-level `<SCRIPT>` element is an element of the template.

### Script element {#sec-script-element}

```grammar
ScriptElement ::= "<script" !ComponentTagNameChar _ (ComponentStaticAttribute _)* ">" @Program "</script" _ ">"
ComponentStaticAttribute ::= ComponentStaticAttributeName ("=" _ ComponentStaticAttributeValue)? !["']
ComponentStaticAttributeName ::= [^\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}/>"'=]+
ComponentStaticAttributeValue ::= "\"" [^"]* "\"" / "'" [^']* "'"
    / [^>\t\n\u{B}\f\r \u{A0}\u{1680}\u{2000}-\u{200A}\u{2028}\u{2029}\u{202F}\u{205F}\u{3000}\u{FEFF}]+
```

The attributes of a top-level `script` or `style` start tag are **static attributes**: their values are plain text, never expression tags. `{` has no special meaning in them; `<script lang={x}>` has an attribute `lang` whose value is the text `{x}`. The **name** of a static attribute is the text matched by `ComponentStaticAttributeName`. Its **value** is absent when there is no `=` (a boolean attribute); otherwise it is the text matched by `ComponentStaticAttributeValue` without the enclosing quotes, in which character references are decoded as in an attribute value ([[ref:sec-markup]]).

The **content** of a `ScriptElement` is the text matched by `@Program`: everything up to the first occurrence of `</script` followed by optional white space and `>`, parsed as an ECMAScript *Module* ([[ref:sec-external-nonterminals]]). An occurrence of `</script>` inside a string literal, template literal or comment of the script ends the script all the same.

- [[req:source.script.static-attributes]] The attribute values of a top-level `script` element MUST be read as static text; an expression tag syntax in such a value is not evaluated.
- [[req:source.script.end-tag]] The content of a top-level `script` element MUST end at the first `</script`, followed by optional white space and `>`, regardless of JavaScript syntax.
- [[req:source.script.self-closing]] A top-level `script` element MUST have an end tag: `<script />` is a syntax error with code `expected_token`.
- [[req:source.script.unclosed]] A top-level `script` element whose end tag is missing is a syntax error with code `element_unclosed`.
- [[req:source.script.js-parse-error]] Content of a top-level `script` element that is not a well-formed ECMAScript *Module* (TypeScript-extended when [TS] is true) is a syntax error with code `js_parse_error`.
- [[req:source.static-attribute.quote]] A quote character immediately following a static attribute name or value (for example `<script lang"ts">`) is a syntax error with code `expected_token`.

### Style element {#sec-style-element}

```grammar
StyleElement ::= "<style" !ComponentTagNameChar _ (ComponentStaticAttribute _)* ">" @StyleSheet "</style" (_ ">")?
```

The **content** of a `StyleElement` is the style sheet matched by `@StyleSheet` ([[ref:sec-external-nonterminals]], [[ref:sec-styling]]). The `>` of the end tag may be omitted.

- [[req:source.style.self-closing]] A top-level `style` element MUST have an end tag: `<style />` is a syntax error with code `expected_token`.
- [[req:source.style.unclosed]] A top-level `style` element whose end tag is missing is a syntax error with code `expected_token`.
- [[req:source.style.end-tag-gt]] The `>` of the end tag of a top-level `style` element MAY be omitted: `<style>...</style` at the end of the source text is accepted.
- [[req:source.style.attributes]] The attributes of a top-level `style` element are static attributes and are not validated: any names and values are accepted and have no meaning.

## Static semantics: early errors {#sec-component-structure-early-errors}

Let the **instance script** of a component be the `ScriptElement` whose ScriptElementContext ([[ref:sec-scriptelementcontext]]) is ~instance~, and its **module script** the one whose context is ~module~.

- [[req:source.script.duplicate]] It is a compile error with code `script_duplicate` if a component has more than one top-level `script` element whose context is ~instance~, or more than one whose context is ~module~. (`context="module"` and `module` count as the same context.)
- [[req:source.style.duplicate]] It is a compile error with code `style_duplicate` if a component has more than one top-level `style` element.
- [[req:source.script.reserved-attribute]] It is a compile error with code `script_reserved_attribute` if a top-level `script` element has an attribute named `server`, `client`, `worker`, `test` or `default`.
- [[req:source.script.module-value]] It is a compile error with code `script_invalid_attribute_value` if a top-level `script` element has a `module` attribute with a value (even an empty one, or `"true"`). `module` MUST be a boolean attribute.
- [[req:source.script.context-value]] It is a compile error with code `script_invalid_context` if a top-level `script` element has a `context` attribute whose value is absent or is not exactly `module` (after decoding character references).
- [[req:source.static-attribute.duplicate]] It is a compile error with code `attribute_duplicate` if a top-level `script` or `style` element has two attributes with the same name.

The checks of a single `script` element are made in attribute order; for each attribute: `script_reserved_attribute`, then `script_invalid_attribute_value` (for `module`), then `script_invalid_context` (for `context`).

## Static semantics: warnings {#sec-component-structure-warnings}

- [[req:source.script.unknown-attribute]] The compiler MUST emit a warning with code `script_unknown_attribute` for each attribute of a top-level `script` element whose name is not one of `context`, `generics`, `lang`, `module` (and that is not a reserved name, which is an error).
- [[req:source.script.context-deprecated]] The compiler MUST emit a warning with code `script_context_deprecated` if the component is in runes mode ([[ref:sec-mode-determination]]) and its module script has a `context` attribute. No warning is emitted in legacy mode.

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
- [[req:source.module-script.scope]] Top-level bindings of the module script MUST be visible in the instance script and in the template. Top-level bindings of the instance script are not visible in the module script ([[ref:sec-scoping]]).
