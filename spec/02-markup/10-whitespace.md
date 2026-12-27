---
id: sec-whitespace
title: White space
---

The compiler removes and collapses white space in text nodes before a fragment is instantiated or server-rendered. In this clause, **white space** means the code points U+0020 SPACE, U+0009 TAB, U+000D CARRIAGE RETURN and U+000A LINE FEED. Other code points, in particular U+00A0 NO-BREAK SPACE (`&nbsp;`), are not white space for this purpose.

White space processing is **preserved** for a fragment when the compile option `preserveWhitespace` is true ([[ref:sec-compile-options]]), when the fragment is the content of a `pre` or `textarea` element or is nested (at any depth) inside one, or when it is the content of a nested raw text element ([[ref:sec-raw-text-elements]]). As an exception, whether the client keeps white space at the start and at the end of the content of a nested `style` element is implementation-defined (Annex E); server rendering keeps it ([[ref:css.nested-style.server]]).

### CleanFragmentNodes ( fragment ) {#sec-cleanfragmentnodes}

```algorithm
CleanFragmentNodes(fragment)
1. Let nodes be the nodes of fragment, without comments (unless the compile option `preserveComments` is true) and without the nodes that do not render in place: `{@const}` tags, declaration tags, `{@debug}` tags, snippet blocks, `svelte:head`, `svelte:window`, `svelte:document`, `svelte:body` and `title` elements inside `svelte:head`.
2. If white space processing is preserved for fragment, go to step 7.
3. Remove from the start of nodes every text node that consists only of white space; then, if the first node is a text node, remove the white space at its start. Do the same at the end of nodes.
4. Let removable be true if either
   a. the namespace of the fragment is SVG ([[ref:sec-namespaces]]) and neither the parent element of fragment nor any enclosing regular element is a `text` element; or
   b. the parent of fragment is a regular element named `select`, `datalist`, `table`, `tbody`, `thead`, `tfoot`, `tr` or `colgroup`.
5. For each text node t of nodes, in order, with previous node p (if p is a text node, with the value that this step has already given it) and next node n (if any), do
   a. If p is not an expression tag, replace the white space at the start of t's value (if any) by a single U+0020, or by nothing if p is a text node whose value ends with white space.
   b. If n is not an expression tag, replace the white space at the end of t's value (if any) by a single U+0020.
   c. If t's value is now empty, or it is a single U+0020 and removable is true, remove t from the result; t is still the previous node p of the node that follows it.
6. Return nodes.
7. If the parent of fragment is a `pre` or `textarea` element and the first node of nodes is a text node whose value starts with U+000A or with U+000D U+000A, remove that U+000A (with the U+000D before it, if any) from its value, and remove the node from nodes if its value is then empty.
8. Return nodes.
```

- [[req:markup.whitespace.trim-edges]] White space at the start and at the end of every fragment (the component root, element content, block branches, component children) MUST be removed, unless white space is preserved.
- [[req:markup.whitespace.collapse-between]] A run of white space at the boundary between a text node and a node that is neither a text node nor an expression tag (an element, block, component or tag) MUST be collapsed to a single space; a white-space-only text node between two nodes, at least one of which is such a node, becomes a single space. Each text node is collapsed on its own (step 5 of [[ref:sec-cleanfragmentnodes]]): when two or more comments split a run of white space, two spaces can remain, as in `<b>e</b> <!--n--> <!--m--> tail`.
- [[req:markup.whitespace.interior]] White space inside a text node, and white space of a text node next to an expression tag, MUST be preserved unchanged, with these exceptions: white space at an edge of the fragment is removed ([[ref:markup.whitespace.trim-edges]]); a white-space-only text node between an expression tag and a node that is neither a text node nor an expression tag is collapsed or removed ([[ref:markup.whitespace.collapse-between]], [[ref:markup.whitespace.removable]]); and a text node that is a single U+0020 between two expression tags can be removed ([[ref:markup.whitespace.removable]]).
- [[req:markup.whitespace.nbsp]] U+00A0 (including `&nbsp;`) and other code points that are not white space as defined above MUST NOT be removed or collapsed.
- [[req:markup.whitespace.removable]] A white-space-only text node between two nodes, at least one of which is not an expression tag, MUST be removed entirely when its parent is `select`, `datalist`, `table`, `tbody`, `thead`, `tfoot`, `tr` or `colgroup`, or when it is in the SVG namespace outside a `text` element, unless white space is preserved. Between two expression tags, such a text node MUST be removed if it is a single U+0020, and is kept unchanged otherwise (step 5 of [[ref:sec-cleanfragmentnodes]] collapses no white space there, so it is not a single space after that step).
- [[req:markup.whitespace.svg-text]] Inside an SVG `text` element (and its descendants), white-space-only text nodes between nodes MUST be kept, as a single space unless both nodes are expression tags ([[ref:markup.whitespace.interior]]).
- [[req:markup.whitespace.pre]] White space in a `pre` element, and in any element nested inside it, MUST be preserved unchanged.
- [[req:markup.whitespace.pre-newline]] A single line feed (U+000A, optionally preceded by U+000D) at the start of the content of a `pre` or `textarea` element, as written in the source text without the comments that step 1 of [[ref:sec-cleanfragmentnodes]] removes, MUST NOT be part of the content, as in the HTML parser.
- [[req:markup.whitespace.pre-newline-value]] A line feed at the start of the value of an expression tag that starts the content of a `pre` element MUST be part of the content (the HTML parser drops a leading line feed only when it parses markup). For `textarea`, see [[ref:html.textarea.dynamic-content]].
- [[req:markup.whitespace.preserve-option]] When the compile option `preserveWhitespace` is true, white space MUST be preserved in all fragments.
- [[req:markup.whitespace.server]] Server rendering MUST apply the same white space processing as the client, so that hydration finds the same text, except for the content of a nested `style` element, which it outputs unchanged ([[ref:css.nested-style.server]]).

> NOTE: Only the line feed that starts the content as written is removed ([[ref:markup.whitespace.pre-newline]], step 7 of [[ref:sec-cleanfragmentnodes]], after step 1 has removed comments). In `<pre>` followed by a line feed, a comment and another line feed, the second line feed is part of the content. The reference removes the first line feed and the comment, but writes the second line feed as the first character of the `pre` element in its client template and in the server output, where the HTML parser drops it: the client then throws while mounting or hydrating dynamic content of the element, and the server output parses without the line feed. This is a defect ([[ref:sec-annex-f-pre-newline-comment]]); the test `02-markup/ws-pre-newline-after-comment` is an expected failure.

> NOTE: The reference client keeps the leading line feed when the text that starts with it has more characters and is followed by an expression tag, as in `<pre>` followed by a line feed and `a {name}</pre>`; the server output parses without it. This is a defect ([[ref:sec-annex-f-pre-newline-expression]]); the test `02-markup/ws-pre-newline-expression` is an expected failure.
