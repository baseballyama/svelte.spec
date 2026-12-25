---
id: sec-special-elements-syntax
title: Syntax and placement of special elements
---

## Syntax {#sec-special-elements-syntax-grammar}

```grammar
SpecialElement ::= SvelteHead / SvelteWindow / SvelteDocument / SvelteBody / SvelteElement
  / SvelteBoundary / SvelteComponent / SvelteSelf / SvelteFragment / SpecialElementUnknown
SvelteHead ::= &("<svelte:head" ElementNameEnd) SpecialElementTag
SvelteWindow ::= &("<svelte:window" ElementNameEnd) SpecialElementTag
SvelteDocument ::= &("<svelte:document" ElementNameEnd) SpecialElementTag
SvelteBody ::= &("<svelte:body" ElementNameEnd) SpecialElementTag
SvelteElement ::= &("<svelte:element" ElementNameEnd) SpecialElementTag
SvelteBoundary ::= &("<svelte:boundary" ElementNameEnd) SpecialElementTag
SpecialElementUnknown ::= &("<svelte:" !("options" ElementNameEnd)) SpecialElementTag
SpecialElementTag ::= "<" $tag:ElementName StartTag ("/>" / ">" Fragment EndTag)
```

`SpecialElement` is an alternative of `Element` ([[ref:sec-elements]]); it is tried after `SvelteOptionsElement` ([[ref:sec-svelte-options]]) and before components and regular elements. `SvelteComponent`, `SvelteSelf` and `SvelteFragment` are defined in [[ref:sec-special-elements-legacy]].

Every special element has the attribute syntax of all elements (`StartTag`, [[ref:sec-attributes]]): attributes, spread attributes, directives and attachments are matched by the grammar, and the restrictions on which of them a particular special element accepts are early errors. A special element either ends its start tag with `/>`, in which case it has no content, or with `>`, in which case its **content** is the `Fragment` that follows, up to an end tag whose name is exactly (case-sensitively) the tag name of the special element. Special elements are never void and never implicitly closed: unlike a regular element, a special element is not closed by an end tag that names one of its ancestors.

> NOTE: A regular element inside the content of a special element can still be closed implicitly by the end tag of the special element (`<svelte:head><div></svelte:head>` closes the `div`, with the warning `element_implicitly_closed`, [[ref:sec-elements]]). An end tag that does not match any open element, such as `</div>` directly inside `<svelte:head>`, is the compile error `element_invalid_closing_tag`, and an unterminated special element is the compile error `block_unclosed` ([[ref:sec-markup]]).

The tag name of a special element is matched case-sensitively: `<svelte:Head>` is not `<svelte:head>`. A start tag whose name starts with `svelte:` and is not one of the names of [[ref:sec-classifyelement]] is matched by `SpecialElementUnknown` and rejected by the early error [[ref:markup.classify.special]] (code `svelte_meta_invalid_tag`).

- [[req:svelte-head.syntax]] An implementation MUST accept a `svelte:head` element written with a self-closing start tag, or with a start tag, content and an end tag (`<svelte:head>`, content, `</svelte:head>`, with optional white space before the `>` of the end tag), and MUST reject the same element if its end tag does not match its name exactly.
- [[req:svelte-element.syntax]] The same syntax MUST be accepted for `svelte:element`, `svelte:window`, `svelte:document`, `svelte:body` and `svelte:boundary`; the restrictions on their attributes and content are the early errors of their clauses.
- [[req:svelte-boundary.syntax-self-closing]] A self-closing `<svelte:boundary />` MUST be accepted; it has empty content.

## Kinds of special elements {#sec-special-elements-kinds}

The special elements `svelte:head`, `svelte:options`, `svelte:window`, `svelte:document` and `svelte:body` are **root-only special elements**. The others (`svelte:element`, `svelte:boundary`, `svelte:component`, `svelte:self`, `svelte:fragment`) may appear anywhere an element may appear, subject to the rules of their own clauses.

The special elements `svelte:window`, `svelte:document` and `svelte:body` are **childless special elements**.

## Static semantics: early errors {#sec-special-elements-early-errors}

### ValidateRootOnlySpecialElement ( element, seen ) {#sec-validaterootonlyspecialelement}

The compiler performs the following steps for each root-only special element of a component, in source order, where seen is a list of tag names, initially empty, shared by all the elements of the component.

```algorithm
ValidateRootOnlySpecialElement(element, seen)
1. Let name be the tag name of element.
2. If seen contains name, throw a compile error with code `svelte_meta_duplicate`.
3. If the parent of element is not the root fragment of the component, throw a compile error with code `svelte_meta_invalid_placement`.
4. Append name to seen.
5. Return unused.
```

The **parent** of an element is the innermost element, block or snippet block whose content contains it. A root-only special element inside a regular element, a component, another special element (including `svelte:head` and `svelte:boundary`), a block or a snippet block is therefore misplaced. The duplicate check comes first: a second `<svelte:window>` is rejected with `svelte_meta_duplicate` even if it is also misplaced. Because the elements are checked in source order, a misplaced element that comes first is reported before any duplicate of it: `<div><svelte:window /></div><svelte:window />` is rejected with `svelte_meta_invalid_placement`. This order also determines the code when the requirements below give more than one.

- [[req:svelte-window.duplicate]] It is a compile error with code `svelte_meta_duplicate` if a component contains more than one `svelte:window` element, wherever they are.
- [[req:svelte-window.placement]] It is a compile error with code `svelte_meta_invalid_placement` if a `svelte:window` element is not at the top level of the component's template (for example inside an element, a component, a block, a snippet block or a `svelte:boundary`).
- [[req:svelte-document.duplicate]] It is a compile error with code `svelte_meta_duplicate` if a component contains more than one `svelte:document` element.
- [[req:svelte-document.placement]] It is a compile error with code `svelte_meta_invalid_placement` if a `svelte:document` element is not at the top level of the component's template.
- [[req:svelte-body.duplicate]] It is a compile error with code `svelte_meta_duplicate` if a component contains more than one `svelte:body` element.
- [[req:svelte-body.placement]] It is a compile error with code `svelte_meta_invalid_placement` if a `svelte:body` element is not at the top level of the component's template.
- [[req:svelte-head.duplicate]] It is a compile error with code `svelte_meta_duplicate` if a component contains more than one `svelte:head` element, including a `svelte:head` nested in the content of another.
- [[req:svelte-head.placement]] It is a compile error with code `svelte_meta_invalid_placement` if a `svelte:head` element is not at the top level of the component's template.
- [[req:svelte-window.top-level-ok]] Each of the root-only special elements MAY appear once at the top level, in any order and interleaved with other template nodes, scripts and the style sheet.

The same rules for `svelte:options` are [[ref:options.element.duplicate]] and [[ref:options.element.placement]]. The tag names are tracked separately: a component may contain one of each.

### Childless special elements {#sec-special-elements-childless}

- [[req:svelte-window.no-content]] It is a compile error with code `svelte_meta_invalid_content` if a `svelte:window` element has any content: any node, including white space text and comments. `<svelte:window></svelte:window>` (an end tag immediately after the start tag) is permitted.
- [[req:svelte-document.no-content]] It is a compile error with code `svelte_meta_invalid_content` if a `svelte:document` element has any content.
- [[req:svelte-body.no-content]] It is a compile error with code `svelte_meta_invalid_content` if a `svelte:body` element has any content.

## Static semantics: nodes that render nothing in place {#sec-special-elements-in-place}

`svelte:window`, `svelte:document`, `svelte:body` and `svelte:head` produce no DOM nodes at their position in the template and no HTML at their position in server-rendered output; they are ignored by the whitespace rules of [[ref:sec-whitespace]].

- [[req:svelte-window.no-output]] A `svelte:window`, `svelte:document` or `svelte:body` element MUST NOT add any node to the DOM of the component nor any HTML to the server-rendered body.
