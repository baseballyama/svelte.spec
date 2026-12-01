---
id: sec-special-elements
title: Special elements
---

A **special element** is an element whose tag name starts with `svelte:` ([[ref:sec-element-classification]]). Special elements do not create a DOM element with their tag name. Each one has a fixed meaning, specified in this chapter:

| Element | Meaning | Clause |
|---|---|---|
| `<svelte:window>` | event listeners and bindings on the `window` object | [[ref:sec-svelte-window]] |
| `<svelte:document>` | event listeners, bindings, actions and attachments on the `document` object | [[ref:sec-svelte-document]] |
| `<svelte:body>` | event listeners, actions and attachments on the `body` element of the document | [[ref:sec-svelte-body]] |
| `<svelte:head>` | content inserted into the `head` element of the document | [[ref:sec-svelte-head]] |
| `<svelte:element>` | an element whose tag name is computed at runtime | [[ref:sec-svelte-element]] |
| `<svelte:boundary>` | an error boundary, and the boundary of pending async work | [[ref:sec-svelte-boundary]] |
| `<svelte:options>` | compile options of the component | [[ref:sec-svelte-options]] |
| `<svelte:component>`, `<svelte:self>`, `<svelte:fragment>` | legacy component and slot features | [[ref:sec-special-elements-legacy]] |

[[ref:sec-special-elements-syntax]] gives the syntax shared by all special elements and the rules that restrict where they may appear. `<svelte:options>` is matched by its own production and specified in [[ref:sec-svelte-options]]; the requirement prefix `svelte-options.` is reserved for this chapter but is currently unused, since every requirement on `<svelte:options>` is stated there. The semantics of `<svelte:component>`, `<svelte:self>` and `<svelte:fragment>` are specified in Annex B ([[ref:sec-annex-b-legacy]]); only their syntax is specified here.

Related rules specified elsewhere: the event attributes of `svelte:window`, `svelte:document` and `svelte:body` follow [[ref:sec-event-special-elements]]; which bindings are valid on these elements and on `svelte:element` is specified by [[ref:sec-bindings]]; `{@const}` tags directly inside `svelte:boundary` are allowed by [[ref:sec-template-tags]]; the accessibility warnings that apply to `svelte:element` are in Annex C ([[ref:sec-annex-c-diagnostics]]); when the component is compiled for a custom renderer, `svelte:window`, `svelte:document`, `svelte:body` and `svelte:head` are rejected with `incompatible_with_custom_renderer` ([[ref:sec-custom-renderers]]).
