---
id: sec-expression-tag
title: Expression tags
---

## Syntax {#sec-expression-tag-syntax}

```grammar
ExpressionTag ::= "{" _ !ExpressionTagReservedStart @Expression _ "}"
ExpressionTagReservedStart ::= "#" / ":" / "@" / "/" !("/" / "*")
```

The **expression** of an expression tag is the `@Expression` match. White space and JavaScript comments may surround it.

- [[req:markup.expression-tag.syntax]] An expression tag MUST accept any ECMAScript expression, including sequence expressions and expressions that start with a comment, surrounded by optional white space.
- [[req:markup.expression-tag.reserved-start]] A tag whose first code point after `{` and white space is `#`, `:` or `@`, or `/` not followed by `/` or `*`, is never an expression tag; it is a block, a block continuation or a special tag, or it is rejected.

> NOTE: The same `{...}` syntax also occurs in attribute values ([[ref:sec-attribute-values]]) and in `textarea` content. There, the guard does not apply: `{/re/}` is an expression tag whose expression is a regular expression literal, while `{#...}` and `{@...}` are rejected with the codes of [[ref:sec-attribute-values]].

## Static semantics: early errors {#sec-expression-tag-early-errors}

- [[req:markup.expression-tag.empty]] An expression tag without an expression (`{}` or `{ }`) is a syntax error. The compile error code is `js_parse_error`.

An expression tag that is a node of a fragment is subject to the placement rule [[ref:html.text-placement]].

## Static semantics {#sec-expression-tag-static-semantics}

The expression is evaluated in the scope of the enclosing fragment ([[ref:sec-scoping]]).

## Runtime semantics: client {#sec-expression-tag-runtime}

Consecutive text nodes and expression tags of a fragment (after white space processing, [[ref:sec-whitespace]]) form a **text run**. A text run produces a single DOM `Text` node.

### StringifyTextValue ( value ) {#sec-stringifytextvalue}

```algorithm
StringifyTextValue(value)
1. If value is undefined or null, return the empty String.
2. Return ? ToString(value).
```

### EvaluateTextRun ( run ) {#sec-evaluatetextrun}

```algorithm
EvaluateTextRun(run)
1. Let result be the empty String.
2. For each part p of run, in order, do
   a. If p is a text node, append its value to result.
   b. Else, let v be ? Evaluate(p.expression), and append ? StringifyTextValue(v) to result.
3. Return result.
```

- [[req:markup.expression-tag.stringify]] The DOM text of a text run MUST be EvaluateTextRun(run): each expression value is converted with StringifyTextValue.
- [[req:markup.expression-tag.nullish]] The values `undefined` and `null` MUST be rendered as the empty String.
- [[req:markup.expression-tag.no-html]] The result MUST be inserted as text: markup in the String is not parsed (for example `{'<b>x</b>'}` renders the text `<b>x</b>`). Use `{@html}` ([[ref:sec-html-tag]]) to insert markup.
- [[req:markup.expression-tag.update]] The expressions of a text run MUST be evaluated in a `render` effect ([[ref:sec-effects]]). When a dependency of the effect changes, the run MUST be re-evaluated and the data of the DOM `Text` node MUST be set to the new result if it differs. The DOM `Text` node itself is not replaced.
- [[req:markup.expression-tag.static]] When no expression of a text run depends on a reactive value, the run MUST be evaluated at instantiation, and a change of a value that it reads (for example an assignment to a plain variable, [[ref:sec-state-warnings]]) MUST NOT update it. Whether the run is evaluated again when another part of the template is updated, and then shows the current values, is implementation-defined (Annex E).
- [[req:markup.expression-tag.throws]] If evaluating an expression throws, the exception propagates from the instantiation or update ([[ref:sec-svelte-boundary]] can catch it).

> NOTE: The number of evaluations is observable when a non-reactive expression has side effects, or reads a plain variable that has been reassigned. The reference implementation evaluates several text runs of a fragment in one effect: with a plain variable `m` and a state variable `n`, `<p>{m}</p><p>{n}</p>` shows a new value of `m` when `n` changes. The compiler warns about such a variable ([[ref:state.warn.non-reactive-update]]).

## Runtime semantics: server {#sec-expression-tag-server}

- [[req:markup.expression-tag.server]] Server rendering MUST output EvaluateTextRun(run) of each text run, escaped as for text ([[ref:text.server.escape]]).

Text runs are converted with ToString (the String hint) in all modes, so an object whose `valueOf` and `toString` methods return different values renders the result of `toString` on the client and on the server.

> NOTE: For a Symbol value, ToString throws a `TypeError`, which the reference throws on the client. On the server the reference converts with the `String` function, which renders the Symbol's descriptive string (for example `Symbol(q)`). The result of a Symbol value in a text run on the server is implementation-defined (Annex E). The conversion of expression chunks of attribute values differs between client and server in another way; see [[ref:attr.eval.concatenation]].
