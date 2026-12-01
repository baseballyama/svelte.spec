---
id: sec-special-tags
title: Special tags
---

## Syntax {#sec-special-tags-syntax}

```grammar
SpecialTag ::= HtmlTag / RenderTag / ConstTag / DebugTag / DeclarationTag
```

A **special tag** is a tag that starts with `{`, optional white space and `@` immediately followed by a tag name (`html`, `render`, `const` or `debug`), or a declaration tag. The tags are defined by [[ref:sec-html-tag]], [[ref:sec-render-tag]], [[ref:sec-const-tag]], [[ref:sec-debug-tag]] and [[ref:sec-declaration-tag]].

The first four alternatives of `SpecialTag` start with distinct literals after `{` and optional white space, so their order is not significant. `DeclarationTag` is the last alternative; it starts with `let` or `const` (and is tried before `ExpressionTag`, see [[ref:sec-fragments]]).

> NOTE: `{@attach ...}` is not a special tag: it is only allowed in a start tag ([[ref:sec-attach-tag]]).

## Static semantics: syntax error codes {#sec-special-tags-syntax-errors}

- [[req:render.special.unknown-tag]] When `{`, optional white space and `@` are not immediately followed by `html`, `render`, `const` or `debug`, the source text is rejected with the code `expected_tag`. This includes white space after `@` (`{@ html x}`) and a name that is not a tag name (`{@foo x}`, `{@attach x}` in a fragment).
- [[req:render.special.name-whitespace]] When `@html`, `@render` or `@const` is not followed by white space (`{@html}`, `{@htmlx}`, `{@render(x)}`), the source text is rejected with the code `expected_whitespace` ([[ref:notation.syntax-error.expected-whitespace]]). `@debug` needs no white space before its first argument (see [[ref:sec-debug-tag]]).

The other syntax errors of special tags use the defaults of [[ref:sec-grammar-notation-syntax-errors]]: a missing `}` is `expected_token`, and an expression or pattern that the ECMAScript parser rejects is `js_parse_error`.

## Static semantics: early errors {#sec-special-tags-early-errors}

- [[req:render.special.opening-whitespace]] It is a compile error with code `block_unexpected_character` if white space occurs between `{` and `@` in a render tag. The same applies, in runes mode only, to an HTML tag, a const tag and a debug tag; in legacy mode white space is allowed there.

> NOTE: Declaration tags are not subject to this rule: `{ let x = 1}` is accepted in runes mode. The corresponding rule for block opening tags is [[ref:if.opening-whitespace]] and its siblings; for the snippet block it is [[ref:snippet.opening-whitespace]].
