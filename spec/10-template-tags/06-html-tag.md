---
id: sec-html-tag
title: The HTML tag
---

## Syntax {#sec-html-tag-syntax}

```grammar
HtmlTag ::= "{" _ "@html" __ @Expression _ "}"
```

The **expression** of an HTML tag is the `@Expression`.

- [[req:html-tag.syntax]] An implementation MUST accept every HTML tag matched by `HtmlTag`, subject to the early errors below.

## Static semantics: early errors {#sec-html-tag-early-errors}

- In runes mode, the opening tag is subject to [[ref:render.special.opening-whitespace]].
- [[req:html-tag.custom-renderer]] It is a compile error with code `incompatible_with_custom_renderer` if the component contains an HTML tag and is compiled for a custom renderer module (the `experimental.customRenderer` compile option, or `customRenderer` in `svelte:options`, names a renderer module for the component). When the feature is enabled but the component renders to the DOM (`experimental.customRenderer: true` without a module), HTML tags are accepted.

> NOTE: The content inserted by an HTML tag is not analyzed by the compiler: scoped styles do not apply to it ([[ref:sec-styling]]), and it is not compiled as Svelte markup.

## Runtime semantics: client {#sec-html-tag-runtime}

### RenderHtmlTag ( tag, anchor, namespace ) {#sec-renderhtmltag}

*namespace* is the namespace of the fragment that contains the tag ([[ref:sec-namespaces]]).

An HTML tag is **sole** if, after white space processing ([[ref:sec-whitespace]]), it is the only node of the children of a regular element (not `svelte:element`), and its expression is not asynchronous: it contains no suspending `await` expression ([[ref:sec-issuspendingawait]]), and it does not reference (directly, or inside a function in the expression) a binding whose initialization is asynchronous, that is, a binding of the instance script that depends on a script step ([[ref:sec-async-script-steps]]), or a binding declared by a const tag or a declaration tag that is evaluated asynchronously because of a suspending `await` expression. The last two cases arise only with `experimental.async`. The **parent** of a sole HTML tag is that element.

```algorithm
RenderHtmlTag(tag, anchor, namespace)
1. Let previous be "" and nodes be an empty List.
2. Perform CreateEffect(render, a closure that performs the following steps when run):
   a. Let value be ? Evaluate(the expression of tag). If value is undefined or null, set value to "".
   b. If IsStrictlyEqual(value, previous) is true, return unused.
   c. Set previous to value.
   d. If tag is sole, then
      i. Set the innerHTML of the parent of tag to value. This replaces all children of the parent, and parses value with the [HTML fragment parsing algorithm](https://html.spec.whatwg.org/multipage/parsing.html#parsing-html-fragments) with the parent as the context element (or as XML in the parent's namespace, following the innerHTML setter).
      ii. Set nodes to the children of the parent and return unused.
   e. Remove every node of nodes from the DOM and set nodes to an empty List.
   f. If value is "", return unused.
   g. If namespace is the SVG namespace, let container be a new svg element; if it is the MathML namespace, a new math element; otherwise a new template element.
   h. Set the innerHTML of container to value (which converts value to a String with ToString, unless it is a TrustedHTML object).
   i. Set nodes to the children of container (of its content, for a template element) and insert them, in order, before anchor.
3. Return unused.
```

- [[req:html-tag.insert]] An HTML tag MUST insert the nodes obtained by parsing the String value of its expression as an HTML fragment, at the position of the tag, without escaping (markup in the String becomes elements).
- [[req:html-tag.nullish]] When the expression evaluates to `undefined` or `null`, nothing MUST be inserted.
- [[req:html-tag.tostring]] A value that is not a String, not a Symbol and not nullish MUST be converted with ToString (for example a number, or an object with a `toString` method).
- [[req:html-tag.siblings]] The inserted nodes MUST be siblings of the other nodes of the containing fragment, between the nodes that precede and follow the tag; they are not wrapped in an element.
- [[req:html-tag.update]] When the value of the expression changes, the nodes inserted for the previous value MUST be removed and the nodes for the new value inserted in their place. When the new value is strictly equal (`===`) to the previous one, the DOM is not changed.
- [[req:html-tag.namespace]] When *namespace* is the SVG namespace, as inside an SVG element other than `foreignObject`, the HTML MUST be parsed in the SVG namespace, so that the inserted elements are SVG elements, except the elements that the HTML parser creates in another namespace ([[ref:sec-html-tag-foreign-content]]); likewise in the MathML namespace.
- [[req:html-tag.only-child]] When the HTML tag is sole, its value MUST be parsed with its parent as the fragment parsing context, and an update MUST replace all children of the parent, including nodes that were inserted into the parent other than by the HTML tag (for example by editing a `contenteditable` element). Otherwise the value MUST be parsed in a `template` element (or an `svg` or `math` element in those namespaces). The difference is observable: `<table>{@html '<tr>...</tr>'}</table>` produces an implicit `tbody`, while the same tag followed by a sibling, inside a `svelte:element`, or with an asynchronous expression, inserts the `tr` directly.
- [[req:html-tag.scripts]] `script` elements inserted by an HTML tag MUST NOT be executed.

### HTML elements in SVG and MathML markup {#sec-html-tag-foreign-content}

In an SVG or MathML fragment, the HTML parser decides the namespace of each element of the value ([HTML, the rules for parsing tokens in foreign content](https://html.spec.whatwg.org/multipage/parsing.html#parsing-main-inforeign)). It creates HTML elements in these cases:

1. for a tag that leaves foreign content, such as `<div>` or `<p>` (the names of case 3 of [[ref:sec-namespace-foreign-breakout]]), and for the content of the element that it creates. The parser first closes the SVG and MathML elements of the value that are open, up to an integration point, so in an `svg` element the value `<g><div></div><rect></rect></g>` inserts the siblings `g`, `div` and `rect`, of which only `div` is an HTML element;
2. for the content of an integration point in the value: `foreignObject`, `desc`, `title`, `annotation-xml` with an HTML encoding, and `mi`, `mo`, `mn`, `ms` and `mtext` except for `mglyph` and `malignmark`;
3. for the elements at the top level of the value, if the tag is sole and its parent is such an integration point, because the parent is the parsing context. If the tag is not sole, the context is an `svg` or `math` element, and this case does not apply.

The nodes that hydration adopts were created by the HTML parser from the server output, where the context is always the element around the tag. So these are implementation-defined (Annex E): the namespace, after hydration, of the elements of a tag that is not sole and whose enclosing element is an integration point; and, when a value contains a tag that leaves foreign content (case 1), whether hydration adopts the nodes or creates them again, and where they are placed.

## Runtime semantics: server {#sec-html-tag-server}

- [[req:html-tag.server]] On the server, an HTML tag MUST output the result of ToString of the value of its expression verbatim, without escaping, for a value that is not a Symbol; `undefined` and `null` output nothing.

The result for a Symbol value is implementation-defined (Annex E). On the client, setting `innerHTML` to a Symbol throws a `TypeError`; the reference implementation's server rendering converts the value with `String(value)` and outputs the Symbol's description (`Symbol(s)`) instead.

## Runtime semantics: hydration {#sec-html-tag-hydration}

- [[req:html-tag.hydrate.adopt]] When hydrating, an HTML tag MUST adopt the nodes that server rendering produced for it, without parsing its value again, except in the case that [[ref:sec-html-tag-foreign-content]] leaves implementation-defined.
- [[req:html-tag.hydrate.mismatch]] When the value computed on the client differs from the value rendered on the server and its string value on the client is not empty, the server-rendered nodes MUST be kept (the client value is ignored); the DOM changes only when the value changes after hydration, and then as on the client ([[ref:hydrate.html.kept]], [[ref:hydrate.html.update]]).
- [[req:html-tag.hydrate.warning]] In development mode (both the server rendering and the client), when the client value differs from the server value and its string value on the client is not empty, hydration MUST emit a runtime warning with code `hydration_html_changed`, unless the HTML tag is covered by a `svelte-ignore hydration_html_changed` comment ([[ref:sec-svelte-ignore]]).

When the string value on the client is empty (`undefined`, `null` or `""`) and the server rendered a non-empty value, what hydration does is implementation-defined, as in [[ref:sec-hydration-repairs]] (Annex E). The reference implementation emits `hydration_mismatch`, abandons hydration and renders the component again on the client.

> NOTE: When the server value is empty and the client value is not, the reference implementation keeps the (empty) server content and emits `hydration_html_changed` as required, but it takes ownership of the hydration anchor that follows the tag, so a later change of the value is never inserted. This violates [[ref:html-tag.hydrate.mismatch]] and [[ref:hydrate.html.update]] and is a defect of the reference implementation: commit 5bdf71639 (sveltejs/svelte#12979) handles only matching empty values, and the open pull request sveltejs/svelte#19266 states that a genuinely empty server region must not claim the closing marker, so that later updates cannot remove their own insertion anchor.

> NOTE: The comparison of [[ref:html-tag.hydrate.warning]] uses a hash of the server value that the server embeds in a hydration marker in development mode; the hash function and its collisions are implementation-defined, and carriage return characters are ignored by the reference implementation's hash.

> NOTE: When the value contains an empty comment (`<!---->`) at its top level, the reference implementation takes it for the end of the tag, reports `hydration_mismatch` and renders the component again on the client, although the server output is its own. This violates [[ref:html-tag.hydrate.adopt]] and is a defect ([[ref:sec-annex-f-html-hydrate-empty-comment]]); the tests `10-template-tags/html-tag-hydrate-empty-comment` and `10-template-tags/html-tag-hydrate-empty-comment-sole` are expected failures.
