---
id: sec-svelte-head
title: The svelte:head element
---

The `<svelte:head>` element inserts its content into the `head` element of the document (`document.head`) for as long as the component instance that contains it exists. In server rendering its content is part of the `head` of the result rather than of the body. It is a root-only special element ([[ref:sec-special-elements-syntax]]).

```svelte
<svelte:head>
	<title>{title}</title>
	<meta name="description" content={description} />
</svelte:head>
```

## Static semantics: early errors {#sec-svelte-head-early-errors}

The placement and uniqueness rules are those of [[ref:sec-special-elements-early-errors]]. The content of `svelte:head` may be any fragment.

- [[req:svelte-head.attributes]] It is a compile error with code `svelte_head_illegal_attribute` if a `svelte:head` element has any attribute, spread attribute, directive or attachment.

## The title element {#sec-svelte-head-title}

An element whose tag name is exactly `title` is a **title element** if the nearest of its ancestors that is a regular element, a component or `svelte:head` is a `svelte:head` element ([[ref:sec-classifyelement]]). Blocks, snippet blocks, and special elements other than `svelte:head` (for example `svelte:boundary` and `svelte:element`) are passed through when looking for that ancestor. A `title` element anywhere else, for example inside an `svg` element in `svelte:head` or outside `svelte:head`, is a regular element.

- [[req:svelte-head.title.attributes]] It is a compile error with code `title_illegal_attribute` if a title element has any attribute, spread attribute, directive or attachment.
- [[req:svelte-head.title.content]] It is a compile error with code `title_invalid_content` if the content of a title element contains a node that is neither text nor an expression tag: an element, a comment, a block, or a special tag such as `{@html}`, `{@const}` or `{@render}`.
- [[req:svelte-head.title.regular-elsewhere]] A `title` element that is not a title element MUST NOT be subject to these two rules; it is a regular element.

The **title text** of a title element is the concatenation, in order, of its text nodes (after character reference decoding) and of the values of its expression tags, each converted with ToString after replacing undefined and null by the empty String.

### Runtime semantics: client {#sec-svelte-head-title-client}

A title element does not create a DOM node itself. Instead, an effect sets the document's title.

#### InstantiateTitleElement ( element ) {#sec-instantiatetitleelement}

```algorithm
InstantiateTitleElement(element)
1. Create an effect (kind `render` if the title text depends on state, otherwise a one-time effect) that, when it runs, computes the title text t of element and performs the assignment `document.title = t`.
2. Return unused.
```

The title elements of a fragment are instantiated after the other nodes of that fragment, in source order, as an exception to step 2 of [[ref:sec-instantiatefragment]]. So the title elements of the blocks and components in a fragment are instantiated before those of the fragment itself.

- [[req:svelte-head.title.client]] On the client, a title element MUST set `document.title` to its title text after the component is mounted, and MUST set it again whenever the title text changes. When evaluating an expression of the title text throws and no error boundary handles the exception, the title element MUST NOT set `document.title`. When an error boundary handles it, whether the title element still sets `document.title`, with the empty String as the contribution of that expression, is implementation-defined (Annex E).
- [[req:svelte-head.title.client-several]] When a mount, a hydration or a flush instantiates several title elements (in one `svelte:head`, in blocks, or in the `svelte:head` of several components), the effects of step 1 MUST first run in the order in which the title elements are instantiated, which follows the hoisting of [[ref:sec-svelte-head-order]]; for a mount or hydration, this holds if no state that a block reads changes before the flush that follows. The order relative to effects of other title elements that this flush runs is that in which its traversal collects them ([[ref:sec-traverseeffecttree]]), and is implementation-defined between different effect trees ([[ref:sec-resolveroots]]). So after `mount` or `hydrate` and the flush that follows, if no other effect of a title element has to run and no state changes in between, `document.title` is the title text of the title element instantiated last, which is the one that server rendering outputs ([[ref:svelte-head.title.server]]). Afterwards the effect of a title element runs again, and assigns `document.title`, whenever its title text changes ([[ref:svelte-head.title.client]]), so `document.title` is the title text of the title element whose effect ran last.
- [[req:svelte-head.title.client-unchanged]] When state that the title text of a title element reads changes and its title text does not, whether the effect of that title element runs again, and so assigns `document.title`, is implementation-defined (Annex E). The effect of a title element MUST NOT run when no state that its title text reads changes.

> NOTE: The reference compiles a title element to an effect that reads the values of its expression tags, either directly or through a derived for each expression that it memoizes (for example a call). The effect runs again whenever one of the signals it reads changes. With `<title>{a % 2}</title><title>{b}</title>`, setting `a` from 1 to 3 does not change the text of the first title, but its effect runs and sets `document.title` to `1`, although the second title was instantiated last.
- [[req:svelte-head.title.nullish]] An expression tag of a title element whose value is undefined or null MUST contribute the empty String to the title text.
- [[req:svelte-head.title.no-reset]] Destroying the component instance that contains a title element MUST NOT change `document.title`.

> NOTE: Assigning `document.title` creates a `title` element in the document's `head` if there is none ([HTML, document.title](https://html.spec.whatwg.org/multipage/dom.html#document.title)); the implementation itself does not insert a `title` element on the client. Reading `document.title` strips and collapses ASCII white space, so the value read can differ from the title text in white space.

### Runtime semantics: server {#sec-svelte-head-title-server}

- [[req:svelte-head.title.server]] Server rendering MUST output a title element as `<title>`, its escaped title text, and `</title>` in the head of the result. If several title elements are rendered, only the one rendered last ([[ref:sec-svelte-head-order]]) MUST be output, and it is placed after all the other head content.

The expression tags of a title element are evaluated after the other nodes of the fragment that contains it, as the client sets the title after it has created the rest of the fragment ([[ref:ssr.single-pass]]).

## Order of head content {#sec-svelte-head-order}

The `svelte:head` element of a component is **hoisted**: it is instantiated (on the client) or rendered (on the server) before the other nodes of the component's template, wherever it appears in the template. The `svelte:window`, `svelte:document` and `svelte:body` elements are hoisted in the same way. Consequently, the head content of a component precedes the head content of the components that its template renders.

- [[req:svelte-head.hoisted]] The content of the `svelte:head` of a component MUST be placed in `document.head` (on the client) and in the `head` of the server result before the head content of any component rendered by its template, even if the `svelte:head` element comes after that component in the source. This includes a component in the content of the `svelte:head` element: with `<svelte:head><meta name="a" /><C /><meta name="b" /></svelte:head>`, the `svelte:head` content of `C` comes after `b`.

> NOTE: In server rendering, the reference implementation places the `svelte:head` content of such a component at the position of the component. This is a defect ([[ref:sec-annex-f-head-nested-server-order]]).

## Runtime semantics: client {#sec-svelte-head-client}

### InstantiateHead ( element ) {#sec-instantiatehead}

```algorithm
InstantiateHead(element)
1. Let anchor be a new node that the implementation uses to mark the position of the content.
2. Append anchor to the children of document.head (after every node that is already there).
3. Create an effect (kind `block`) with a branch that instantiates the content of element before anchor, as InstantiateFragment does ([[ref:sec-markup]]).
4. Return unused.
```

When the component instance is destroyed, the branch is destroyed: its nodes, and anchor, are removed from `document.head`.

- [[req:svelte-head.client.insert]] On the client, the DOM nodes of the content of `svelte:head` MUST be inserted into `document.head`, after the nodes that `document.head` contains when the `svelte:head` element is instantiated, and MUST NOT be inserted into the target of the component.
- [[req:svelte-head.client.order]] When several components with `svelte:head` content are instantiated, the content of each MUST be placed after the content of the components whose `svelte:head` was instantiated before it ([[ref:sec-svelte-head-order]]), and each component's content stays in place when it is updated (for example when a block in it changes branch).
- [[req:svelte-head.client.reactive]] The content of `svelte:head` MUST be updated like any other content of the component: attributes, text and blocks in it react to state changes.
- [[req:svelte-head.client.destroy]] When the component instance is destroyed, the nodes it inserted into `document.head` MUST be removed.

## Runtime semantics: server {#sec-svelte-head-server}

- [[req:svelte-head.server]] Server rendering MUST output the HTML of the content of `svelte:head` in the `head` property of the result of `render` ([[ref:sec-ssr]]), and nothing in the body at the position of the element.
- [[req:svelte-head.server.order]] The head content of the components of a render MUST appear in the `head` in the order in which their `svelte:head` elements are rendered ([[ref:sec-svelte-head-order]]), except for title elements ([[ref:svelte-head.title.server]]).

## Runtime semantics: hydration {#sec-svelte-head-hydration}

When hydrating, the implementation looks in `document.head` for the content that server rendering produced for the component and claims it instead of creating new nodes. Each component's head content is delimited by markers that the implementation chooses (Annex E). If no such content is found, for example because the application did not insert the `head` of the server result into the document, the content is created as on the client ([[ref:sec-instantiatehead]]).

- [[req:svelte-head.hydrate]] When the head HTML produced by server rendering has been inserted into `document.head`, hydration MUST reuse those nodes: after hydration, `document.head` MUST NOT contain a second copy of the content of `svelte:head`, and updates MUST apply to the server-rendered nodes.

> NOTE: When the content of a `svelte:head` has a component that itself has a `svelte:head`, followed by other content (after the component, or nodes of the component itself outside its `svelte:head`), the reference implementation fails to hydrate the application and creates it again; the server-rendered copy of the outer content stays in `document.head`. This is a defect ([[ref:sec-annex-f-head-nested-hydrate]]); the tests `16-special-elements/head-nested-hydrate` and `head-nested-hydrate-own-content` are expected failures.

- [[req:svelte-head.hydrate.missing]] When the server-rendered head content of a component instance is not in `document.head`, hydration MUST NOT fail and MUST NOT emit a warning for it: the content of `svelte:head` MUST be created in `document.head` once, after the nodes that `document.head` contains, as [[ref:svelte-head.client.insert]] specifies, and it is updated and removed like content created on the client. The rest of the component is hydrated as usual. This does not cover a document in which the server-rendered head content of one instance is missing while that of a later instance of the same component is there: which instance claims that content is then implementation-defined (Annex E).

> NOTE: When a component compiled in development mode is hydrated, the reference implementation throws the runtime error `invalid_snippet_arguments` for a render tag that is a direct child of `svelte:head` (test `16-special-elements/head-render-snippet-dev`): while hydrating, the head block passes no anchor node to its content, and the development-mode check of snippet arguments added by sveltejs/svelte#15521 (commit ec1d85c89e345529b9108b770c68cf89b808f3b0, released in 5.26.0) rejects a call whose first argument is not a node. sveltejs/svelte#15753 reported the same error for server rendering, which sveltejs/svelte#15755 (commit fd0bc2997340bb8164e2b77996e81645315b8c5d) fixed; the client hydration path was not changed. Mounting and production builds are not affected; [[ref:svelte-head.hydrate]] specifies the intended behavior.

This holds for every instance of a component, including several instances of the same component (each claims its own server-rendered head content) and the content of blocks, `{@html}` tags and components inside `svelte:head`.

> NOTE: When the items of an each block are instances of a component that renders head content and nothing else in the body, the reference implementation's hydration of the each block finds no server-rendered nodes for the items, assumes that the server rendered fewer items, and stops hydrating: the head content of those instances is created again and the server-rendered copies stay in `document.head`. This is a defect introduced by sveltejs/svelte#12335 (commit 2789a3c0ef55d3bf2ba12cf80617a8336c29b162), which removed the hydration marker that each item had until then: an item with no nodes can no longer be told from a missing item. That server head content is claimed without duplication is asserted by the hydration test `head-meta-hydrate-duplicate` and was the subject of the fix sveltejs/svelte#12475 (sveltejs/svelte#1607 is an older report of duplicates); [[ref:svelte-head.hydrate]] specifies the intended behavior.
