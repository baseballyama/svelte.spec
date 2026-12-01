---
id: sec-custom-renderer-snippets
title: Snippets and renderers
---

When the feature is enabled, every snippet value created by a component ([[ref:sec-snippet-values]]) records the renderer of that component (null for a DOM component). This includes snippets declared with `{#snippet}` and the implicit `children` snippet created from the content of a component element ([[ref:sec-snippets-children]]).

- [[req:renderer.snippet.owner]] The content of a snippet MUST belong to the renderer of the component that declared it, wherever it is rendered.
- [[req:renderer.snippet.cross]] When a snippet is rendered while a renderer other than its own is current, its content MUST be rendered across a crossing ([[ref:sec-crossrenderers]]), exactly as a component would be; each render of the snippet has its own crossing.

## Slot content {#sec-custom-renderer-slots}

In legacy mode, the content that a component element passes to the component for its slots ([[ref:sec-legacy-slots]]) is rendered by the `<slot>` elements of the component, like a snippet.

- [[req:renderer.snippet.slots]] The content of a slot, including named slots (elements with a `slot` attribute and `<svelte:fragment slot>`) and default slots with `let:` directives ([[ref:sec-let-directive]]), MUST belong to the renderer of the component that contains the component element, wherever it is rendered: when a `<slot>` element of a component of another renderer renders it, it MUST be rendered across a crossing, as a snippet is ([[ref:renderer.snippet.cross]]).

> NOTE: The reference implementation records a renderer only for the default slot content of a component element that is passed as the `children` snippet, that is without `let:` directives. The content of named slots and of default slots with `let:` directives is rendered with the renderer that is current at the `<slot>` element: DOM slot content rendered by a custom renderer component throws `custom_renderer_unsupported_operation`, and custom renderer slot content rendered by a DOM component is created as DOM elements. This is a reference bug: the documentation of `custom_renderer_unsupported_operation` states that reaching it "indicates a bug in Svelte"; sveltejs/svelte#19309 states the intention that content rendered by a different renderer crosses; and the same slot content does cross when it is passed as the `children` snippet. The `children` function was wrapped in commit cd5e2ee6a of sveltejs/svelte#18042 ("wrap implicit children into `renderer_snippet`"), but the functions in `$$slots` next to it were not; unchanged on main at bb1b2017a. The tests `slot-named-dom-into-custom`, `slot-let-dom-into-custom`, `slot-named-custom-into-dom` and `slot-let-custom-into-dom` check the intended behavior.

## Snippets that do not record a renderer {#sec-custom-renderer-foreign-snippets}

Snippets created with `createRawSnippet` ([[ref:sec-create-raw-snippet]]), snippets of components compiled without the feature, and arbitrary functions do not record a renderer. Their content can only be DOM content.

- [[req:renderer.snippet.mismatch]] When a render tag ([[ref:sec-render-tag]]) in a custom renderer component evaluates to a value that is not nullish and is not a snippet that records a renderer, the implementation MUST throw a runtime error with code `snippet_renderer_mismatch`. This holds whether the expression is a prop, a value computed at runtime, or a function declared in the component. A nullish value with optional chaining (`{@render snippet?.()}`) renders nothing, as in any component. Render tags in DOM components do not perform this check.
- [[req:renderer.snippet.raw]] When a snippet created with `createRawSnippet` is rendered by other means while a custom renderer is current (for example as the `failed` snippet of a `<svelte:boundary>` in a custom renderer component), the implementation MUST throw a runtime error with code `invalid_snippet_in_custom_renderer`. Such a snippet MAY be passed through custom renderer components and rendered by a DOM component.
