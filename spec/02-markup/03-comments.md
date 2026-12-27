---
id: sec-comments
title: Comments
---

## Syntax {#sec-comments-syntax}

```grammar
Comment ::= "<!--" (!"-->" .)* "-->"
```

The **data** of a comment is the text between `<!--` and the first following `-->`. It is not decoded ([[ref:text.charref.no-other-decoding]]).

- [[req:markup.comment.syntax]] A comment MUST end at the first `-->` after its `<!--`. The data may contain `--` and any other code points; `<!---->` is a comment with empty data.
- [[req:markup.comment.unterminated]] A comment without a closing `-->` is a syntax error (compile error `expected_token`; `unexpected_eof` when the source text ends immediately after `<!--`). In particular `<!-->` is not a complete comment. `<!--` always begins a comment, never the name of an element: `<!--a></!--a>` is a syntax error.

## Runtime semantics {#sec-comments-runtime}

- [[req:markup.comment.removed]] When the compile option `preserveComments` ([[ref:sec-compile-options]]) is false (the default), comments MUST NOT produce DOM nodes and MUST NOT appear in server-rendered output, and they are removed before white space processing ([[ref:sec-whitespace]]).
- [[req:markup.comment.preserved]] When `preserveComments` is true, each comment of a fragment that is instantiated as part of an element's content or a fragment MUST produce a DOM `Comment` node with its data, at its position. The content of a `noscript` element is not instantiated on the client ([[ref:markup.element.noscript]]), and for a comment that is the only node of a fragment the data of the node is implementation-defined (Annex E).

> NOTE: The reference does not render preserved comments in server output identically in every position; conformance tests only observe comments on the client.

## svelte-ignore comments {#sec-svelte-ignore}

A comment is a **`svelte-ignore` comment** if its data matches the regular expression `^\s*svelte-ignore\s` (ECMAScript syntax). The text after that match is its **code list text**. The same applies to a JavaScript line or block comment (in the instance or module script, in an expression, in an attribute expression, or in a Svelte module, where *runes* is true in [[ref:sec-svelteignorecodes]]) whose content (the text after `//`, or between `/*` and `*/`) matches the regular expression.

### SvelteIgnoreCodes ( text, runes ) {#sec-svelteignorecodes}

Let *warningCodes* be the set of all compile warning codes (Annex C, [[ref:sec-diagnostic-codes]]) together with the runtime warning codes `await_waterfall`, `await_reactivity_loss`, `state_snapshot_uncloneable`, `binding_property_non_reactive`, `hydration_attribute_changed`, `hydration_html_changed`, `ownership_invalid_binding` and `ownership_invalid_mutation`. Let *legacyCodes* be the table:

| legacy code | code |
|---|---|
| `non-top-level-reactive-declaration` | `reactive_declaration_invalid_placement` |
| `module-script-reactive-declaration` | `reactive_declaration_module_script_dependency` |
| `empty-block` | `block_empty` |
| `avoid-is` | `attribute_avoid_is` |
| `invalid-html-attribute` | `attribute_invalid_property_name` |
| `a11y-structure` | `a11y_figcaption_parent` |
| `illegal-attribute-character` | `attribute_illegal_colon` |
| `invalid-rest-eachblock-binding` | `bind_invalid_each_rest` |
| `unused-export-let` | `export_let_unused` |

The **replacement** of a word *w* is *legacyCodes*[*w*] if present, and otherwise *w* with every `-` replaced by `_`.

```algorithm
SvelteIgnoreCodes(text, runes)
1. Let codes be a new empty List.
2. If runes is true, then
   a. For each successive match m of the regular expression /([\w$-]+)(,)?/g in text, do
      i. Let code be the first capture of m.
      ii. If code is in warningCodes, append code to codes.
      iii. Else if the replacement of code is in warningCodes, emit the warning `legacy_code`.
      iv. Else emit the warning `unknown_code`.
      v. If m has no second capture (no `,` immediately follows code), stop the iteration.
3. Else,
   a. For each successive match m of the regular expression /[\w$-]+/g in text, do
      i. Append m to codes.
      ii. If m is not in warningCodes and the replacement of m is in warningCodes, append the replacement to codes.
4. Return codes.
```

- [[req:markup.ignore.syntax]] A comment whose data starts (after optional white space) with `svelte-ignore` followed by white space MUST be treated as a `svelte-ignore` comment; `svelte-ignore` followed by any other code point (for example `:`) is an ordinary comment.
- [[req:markup.ignore.runes-list]] In runes mode, the codes of a `svelte-ignore` comment are separated by commas; the list ends at the first code that is not immediately followed by `,`, and the rest of the comment is prose.
- [[req:markup.ignore.legacy-list]] In legacy mode, every word of the code list text is a code (separated by any non-word code points), and each word whose replacement is a known code also ignores that replacement.
- [[req:markup.ignore.unknown-code]] In runes mode, when SvelteIgnoreCodes is evaluated for a comment ([[ref:sec-svelte-ignore-evaluation]]), the compiler MUST emit the warning `unknown_code` for each listed word that is neither a warning code nor a legacy code.
- [[req:markup.ignore.legacy-code]] In runes mode, when SvelteIgnoreCodes is evaluated for a comment, the compiler MUST emit the warning `legacy_code` for each listed word that is not a warning code but whose replacement is; the word does not suppress anything.
- [[req:markup.ignore.legacy-table]] A word of the *legacyCodes* table is replaced by the code the table gives, not by the `-` to `_` replacement: in legacy mode, `avoid-is` suppresses `attribute_avoid_is`; in runes mode it is reported with `legacy_code`.

> NOTE: The table of the reference implementation maps `module-script-reactive-declaration` to `reactive_declaration_module_script`, the name of the warning before sveltejs/svelte#12824, so the word suppresses nothing ([[ref:sec-annex-f-ignore-legacy-name]]).

### Scope of a `svelte-ignore` comment {#sec-svelte-ignore-scope}

A `svelte-ignore` comment *c* **applies to** a node *n* of a fragment if *n* is neither a comment nor a text node, *c* precedes *n* in the same fragment, and only comments and text nodes lie between *c* and *n*. A comment applies to at most one node. The `svelte:options` element, like the top-level `script` and `style` elements, is not a node of the root fragment: no comment applies to it, so its own warnings, such as `options_deprecated_accessors`, cannot be suppressed by a `svelte-ignore` comment before it.

For a node *n* of a fragment that is neither a comment nor a text node, the **ignored codes** of *n* are the union of SvelteIgnoreCodes(c, runes) for each `svelte-ignore` comment *c* that precedes *n* in the same fragment with only comments and text nodes between *c* and *n*. For any other node, the ignored codes are those of the JavaScript `svelte-ignore` comments immediately preceding it. A node **inherits** the ignored codes of every enclosing node.

- [[req:markup.ignore.suppress]] The compiler MUST NOT emit a compile warning with code *c* for a node, or for any node nested inside it (its attributes, directives, expressions and content), when *c* is among its ignored or inherited codes.
- [[req:markup.ignore.text-between]] Text nodes (including non-white-space text) and other comments between a `svelte-ignore` comment and the node MUST NOT end the comment's effect; any other node (for example an element or an expression tag) does.
- [[req:markup.ignore.not-siblings]] A `svelte-ignore` comment MUST NOT suppress warnings for nodes that follow the first node it applies to.
- [[req:markup.ignore.script]] A JavaScript `svelte-ignore` comment MUST suppress the listed warnings for the statement, declaration or expression it precedes.
- [[req:markup.ignore.script-trailing]] *Level: reference.* A JavaScript comment that follows the end of a node of the program, with only `,`, `)`, spaces and tabs between the end of that node and the comment, is a trailing comment of that node: it does not precede the node that follows it for [[ref:markup.ignore.script]], and a `svelte-ignore` comment in that position suppresses nothing. For example, in `let x = 1; /* svelte-ignore non_reactive_update */ let count = 0;` and in `let x = 1, /* svelte-ignore non_reactive_update */ count = 0;` the comment does not apply to the declaration of `count`; with a line terminator between `;` and the comment, it does.
- [[req:markup.ignore.runtime]] In dev mode, listing one of the runtime warning codes above MUST suppress that runtime warning for the runtime behavior of the node ([[ref:attr.runtime.hydration-src-warning]] for `hydration_attribute_changed`).
- [[req:markup.ignore.script-element]] A `svelte-ignore` comment that is the last comment before a top-level `script` element (instance or module, [[ref:sec-source-text]]), with only white-space text between the comment and the start tag, MUST suppress the listed warnings for the whole content of that `script` element. Non-white-space text or any other node between them prevents this, and only the last such comment counts (an earlier comment separated from the `script` element by another comment has no effect on it).
- [[req:markup.ignore.parse-warnings]] A `svelte-ignore` comment MUST NOT suppress warnings that the compiler emits while parsing. These are `element_implicitly_closed`, `svelte_element_invalid_this` ([[ref:sec-svelte-element]]) and `script_unknown_attribute` ([[ref:source.script.unknown-attribute]]).

> NOTE: Because the top-level `script` element is not a node of the root fragment, a comment before it also applies to the first node that follows the `script` element if only text lies between them, as in `<!-- svelte-ignore a11y_missing_attribute -->` followed by a `script` element and an `img` element.

> NOTE: The `style` counterpart of [[ref:markup.ignore.script-element]] is [[ref:css.unused.ignore]].

> NOTE: In runes mode, the reference implementation fails with an internal error that has no code ("An impossible situation occurred") when the comment before a top-level `script` element lists a word that is not a warning code (unknown or legacy), instead of emitting `unknown_code` or `legacy_code` ([[ref:markup.ignore.unknown-code]]): the comment is attached to the script without a source position (since sveltejs/svelte#10714, commit 881e84f98), which the warnings of sveltejs/svelte#11549 (commit 5cb432b7b) need. This is a defect of the reference implementation; sveltejs/svelte#19037 (open) corrects it. The test `02-markup/ignore-script-element-unknown-code` is an expected failure.

### Evaluation of the codes of a comment {#sec-svelte-ignore-evaluation}

SvelteIgnoreCodes, and with it the warnings `unknown_code` and `legacy_code`, is evaluated for an HTML `svelte-ignore` comment only in these cases:

- once for the node the comment applies to, if any;
- once when the comment is the comment before a top-level `script` element described in [[ref:markup.ignore.script-element]];
- once when the comment is the comment before the top-level `style` element described in [[ref:css.unused.ignore]];
- once for each text node that follows the comment in the same fragment and whose value contains the code points of [[ref:text.warning.bidi]] ([[ref:text.warning.bidi-ignore]]).

It is evaluated for a JavaScript `svelte-ignore` comment once for the node it precedes.

A JavaScript comment **precedes** a node, for [[ref:markup.ignore.script]] and for this evaluation, when only white space and other comments lie between the end of the comment and the start of the node, and the comment is not a trailing comment of another node ([[ref:markup.ignore.script-trailing]]). Parentheses around an expression are part of it for this purpose: a comment before the `(` precedes the expression (`{/* svelte-ignore x */ (a)}`), as does a comment after it. They are not a node of their own that could have a trailing comment. Whether a comment that is followed by other tokens before the next node (as in `f(/* svelte-ignore x */);`) applies to that node is implementation-defined (Annex E); the reference attaches each comment to the first node that starts after it.

- [[req:markup.ignore.no-node]] A `svelte-ignore` comment for which none of these cases applies (for example a comment at the end of a fragment, or one followed only by text) MUST NOT cause `unknown_code` or `legacy_code` warnings.

> NOTE: The reference implementation deviates in two ways, both defects ([[ref:sec-annex-f-bidi-ignore-evaluation]], [[ref:sec-annex-f-unvisited-nodes]]). For a text node with bidirectional control characters, it stops evaluating the preceding comments at the first one that lists `bidirectional_control_characters`, so an unknown or legacy word of a later comment is not reported. And it ignores a comment directly before a node that its analysis does not visit, such as the call of a render tag or a function of a `bind:` directive with a getter and a setter: such a comment suppresses nothing ([[ref:markup.ignore.script]]), and its unknown words are not reported.

> NOTE: The warnings are therefore emitted more than once for a comment followed by a node and by text with bidirectional control characters. How many times they are emitted in that case is implementation-defined (Annex E), and so is how many times they are emitted for one text node with several runs of these code points: the reference evaluates the comment once for each run.

> NOTE: Text nodes do not receive ignored codes from preceding comments in the general way; the warning `bidirectional_control_characters` of a text node has its own rule ([[ref:text.warning.bidi-ignore]]).
