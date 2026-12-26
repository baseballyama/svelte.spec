---
id: sec-css-output
title: Style sheet output and injection
---

The effective style sheet of a component ([[ref:sec-effective-style-sheet]]) reaches the document in one of two ways, selected by the `css` compile option or the `css` attribute of `<svelte:options>` ([[ref:sec-compile-options-semantics]], [[ref:options.css.injected]]).

## External style sheets {#sec-css-output-external}

With `css: "external"` (the default), the compiler returns the effective style sheet as CSS text beside the JavaScript module, for every compilation target. The application is responsible for adding it to the document; the compiled component never adds it, and server rendering does not include it in the `head`.

- [[req:css.output.external]] With `css: "external"`, when the returned CSS is in the document, the component's rules MUST apply as specified by [[ref:sec-scoped-styles]]; the component MUST NOT add a `style` element to the document, and the `head` of server rendering MUST NOT contain the style sheet.

## Injected style sheets {#sec-css-output-injected}

With `css: "injected"`, the compiler does not return CSS; the compiled component adds its effective style sheet to the document itself. On the client, a component compiled as a custom element always behaves as with `css: "injected"`, adding its style sheet to its shadow root ([[ref:sec-custom-elements]]); its server rendering adds no style sheet ([[ref:ce.server.no-css]]).

### Runtime semantics: client {#sec-css-output-injected-client}

```algorithm
AppendStyles(anchor, component)
1. When the first effects of the component instance run ([[ref:sec-effects]]), let root be the root node ([DOM](https://dom.spec.whatwg.org/#concept-tree-root)) of the node at which the instance is inserted.
2. If root is a ShadowRoot, let target be root.
3. Else, if root is a Document, let target be the head element of root.
4. Else (the node is not in a document or shadow tree, for example a detached element or a DocumentFragment), let target be the head element of the node document of root.
5. If target does not contain a style element that the implementation identifies as holding the style sheet of component, then append to target a new style element whose text is the effective style sheet of component.
```

The behavior when the selected document has no head element is implementation-defined (Annex E).

- [[req:css.injected.client]] On the client, mounting a component compiled with `css: "injected"` MUST add a `style` element containing its effective style sheet to the document's `head` when the first effects of the instance run, so that its rules apply. An instance that is destroyed before that adds none.
- [[req:css.injected.once]] Mounting several instances of the same component (in the same document or shadow root) MUST add the style sheet only once.
- [[req:css.injected.per-component]] Each component compiled with `css: "injected"` MUST add its own style sheet, also when the target already contains the style sheet of another component that must have a different scope ([[ref:css.scope.per-component]]), even an identical one. Whether a component adds its style sheet when the target contains that of a component with the same scope is implementation-defined (Annex E).
- [[req:css.injected.persist]] The added `style` element MUST NOT be removed when component instances are destroyed.
- [[req:css.injected.shadow-root]] When the component is mounted inside a shadow tree, the style element MUST be appended to that shadow root instead of the document's `head`.
- [[req:css.injected.detached]] When the component is mounted into a node whose root is neither a Document nor a ShadowRoot (for example an element that is not connected), the style element MUST be appended to the `head` of that node's node document.
- [[req:css.injected.other-document]] When the component is mounted into a node of a document other than the global `document` (for example an `iframe` document or one created by `document.implementation.createHTMLDocument()`), the style element MUST be appended to the `head` of that document, not to the `head` of the global `document`.

> NOTE: The reference takes the root node for a ShadowRoot when it has a truthy property `host`. An `a` or `area` element with an `href` has one too, so a component mounted into such an element that is not connected adds its style element to that element; and in a document with a named element `host`, such as `<form name="host">`, adding the style element throws a `HierarchyRequestError`. This is a defect ([[ref:sec-annex-f-css-root-host]]).

### Runtime semantics: server {#sec-css-output-injected-server}

- [[req:css.injected.server]] Server rendering of a component compiled with `css: "injected"` MUST append to the `head` of the result one `style` element containing the effective style sheet, after the rest of the head content (including `title`), for each such component rendered at least once. This does not apply to a component compiled as a custom element ([[ref:ce.server.no-css]]).
- [[req:css.injected.hydrate]] Hydrating a server-rendered page whose `head` contains the style element of a component MUST NOT add a second copy of it.

The text of the injected style sheet (for example whether it is minified), and the way the implementation identifies an existing copy (the reference uses an `id` attribute equal to the scope class name), are implementation-defined (Annex E).
