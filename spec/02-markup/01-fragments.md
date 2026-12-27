---
id: sec-fragments
title: Fragments and nodes
---

## Syntax {#sec-fragments-syntax}

```grammar
Fragment ::= Node*
Node ::= Text / Comment / Element / Block / SpecialTag / ExpressionTag
```

A `Fragment` is the content of the component root, of an element, and of each branch of a block. Its **nodes** are the `Node` matches in source order.

The choice in `Node` is ordered. `Text` never starts with `<` or `{`. `Comment` precedes `Element` so that `<!--` always starts a comment. `Block` and `SpecialTag` precede `ExpressionTag` so that a tag that starts with `{#`, `{@`, or a declaration (`{let`, `{const`) is never read as an expression tag.

> NOTE: A `Node` never starts with `</` or with a block continuation (`{:` or `{/`). A fragment therefore ends in front of an end tag or a block continuation, which the enclosing construct consumes. An end tag that no enclosing construct consumes makes the component fail to parse.

## Static semantics: syntax error codes {#sec-fragments-syntax-errors}

The grammar of this chapter rejects some source texts. The code of the compile error is determined by the reference reading strategy of [[ref:sec-source-text]]; for the constructs of this chapter it is:

- [[req:markup.error.unexpected-eof]] The source text ends inside a start tag, inside an attribute value, inside a `<textarea>` element's content, immediately after `<`, after the `</` of an end tag and optional white space, or immediately after `<!--`: compile error `unexpected_eof`. More specific requirements take precedence inside a start tag, an attribute value or the content of a `<textarea>`: a missing `}` after a complete expression or shorthand identifier, and a missing `>` after `/`, are `expected_token` ([[ref:markup.error.expected-token]]); a missing expression is `js_parse_error`; a missing shorthand identifier is `attribute_empty_shorthand` ([[ref:attr.syntax.shorthand-invalid]]); and missing white space after `@attach` is `expected_whitespace` ([[ref:attach.whitespace]]). When an attribute before the end has an error of its own, which of the codes is reported is implementation-defined.
- [[req:markup.error.expected-token]] A required token is missing: `>` (or `/>`) at the end of a start tag, `>` at the end of an end tag, `-->` at the end of a comment, `}` after the expression of an expression tag or attribute expression, `}` after the identifier of an attribute shorthand ([[ref:sec-attributes-syntax]]), the end tag of a nested `<script>` or `<style>` element, or `=` before a quoted attribute value: compile error `expected_token`. For an expression, the expression is the longest prefix of the text after `{` that parses as an expression (`@Expression`), and the code is `expected_token` when the next code point after it and optional white space is not `}` (for example `<p>{x y}</p>`).
- [[req:markup.error.expression-runs-on]] When the text after `{` has no prefix that parses as an expression because the following markup is read as a continuation of the expression (for example `<p>{x</p>`, where `x</p>` begins a comparison with an unterminated regular expression, or `<div a={x></div>`), the compile error is `js_parse_error`, not `expected_token`. There is one exception, for a missing `}` before the `/>` of a self-closing tag: in the value of an attribute or directive, the compile error is `expected_token` if the parse of the expression fails at a `>` that directly follows a `/` (the `/` is read as a division operator, as in `<C a={x />`), or in a regular expression literal that begins with `/>` and is not well-formed (as in `<C a={ />`).

> NOTE: The exception is intended: the reference parser tests for it in `read_attribute_value` (`1-parse/state/element.js`), with a comment that names the case, and has a test for it (`unclosed-attribute-self-close-tag`). It does not apply to spread attributes, attachments and expression tags: `<div {...x />` and `<div>{x />` give `js_parse_error`.

- [[req:markup.error.element-unclosed]] The source text ends while the innermost open construct is a regular element (its end tag is missing and it is not implicitly closed): compile error `element_unclosed`. When the innermost open construct is a component, a special element, a title element or a slot element ([[ref:sec-classifyelement]]), or a block, the code is `block_unclosed` even if a regular element encloses it ([[ref:component.syntax.unclosed]], [[ref:block.unclosed]]).
- [[req:markup.error.block-close-in-element]] A block close tag (`{/`...`}`) or a block continuation (`{:`...`}`) never closes an open regular element implicitly: when it occurs while the innermost open construct is a regular element, the compile error is `block_unexpected_close` for a close tag ([[ref:block.close-unexpected]]) and `block_invalid_continuation_placement` for a continuation ([[ref:block.continuation-placement]]).

## Static semantics: tree construction {#sec-tree-construction}

The parse tree defined by the grammar is turned into the **component tree** as follows. Each `Fragment` becomes a list of child nodes; each element, block and tag becomes one node. Adjacent `Text` matches never occur (the `Text` production is greedy), so each text node corresponds to one `Text` match.

An element whose content ended without its own end tag (see [[ref:sec-implicitly-closed-elements]]) ends where that content ended; the following start tag or end tag belongs to the enclosing fragment.

## Runtime semantics: client {#sec-fragments-runtime}

### InstantiateFragment ( fragment, parent, anchor ) {#sec-instantiatefragment}

```algorithm
InstantiateFragment(fragment, parent, anchor)
1. Let nodes be CleanFragmentNodes(fragment) (see [[ref:sec-whitespace]]).
2. For each node n of nodes, in order, do
   a. Perform the instantiation of n defined by its construct, inserting the resulting DOM nodes into parent before anchor.
3. Return unused.
```

- [[req:markup.fragment.order]] The DOM nodes produced for the nodes of a fragment MUST appear in the DOM in source order, as children of the DOM node produced for the fragment's parent element (or of the mount target, for the component root).
