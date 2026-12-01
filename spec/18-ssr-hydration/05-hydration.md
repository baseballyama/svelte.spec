---
id: sec-hydration
title: Hydration
---

**Hydration** instantiates a component on the client over the DOM produced from the `body` of a server output of the same component, reusing its nodes ([[ref:sec-term-hydration]]). The instance is created as by `mount`, with the same order of instance scripts, effects and lifecycle callbacks, but every step that would create a DOM node instead **claims** the next node of the server-rendered DOM.

## Hydration markers {#sec-hydration-markers}

Server rendering adds **hydration markers** to the `body` ([[ref:ssr.output.markers]]): comment nodes that let the client find the start and end of the root instance, of blocks and of the branches they selected, of `{@html}` content, of component instances that use `$props.id()` (together with the value the server produced for them), and of other content whose number of nodes is not known from the template alone. The text, number and position of the markers are implementation-defined (Annex E), but every implementation MUST be able to hydrate the server output that it produces itself. Hydration markers are kept in the DOM after hydration; whether they are removed later is implementation-defined.

> NOTE: Since hydration markers are comments, and since text and comment nodes can be merged or dropped by tools that rewrite HTML (minifiers, proxies, browser extensions), a server output must be inserted into the document without such rewriting for hydration to succeed.

## HydrateRoot ( component, options, start ) {#sec-hydrateroot}

```algorithm
HydrateRoot(component, options, start)
1. Set the hydration cursor to the node after start.
2. Let exports be ? the result of the steps of mount(component, options) ([[ref:sec-mount]]), with these differences:
   a. no anchor node is appended to the target; the node at which the root instance ends is the end marker that matches start;
   b. each step that would create a DOM node and insert it claims the node at the hydration cursor instead, and moves the cursor past it ([[ref:sec-hydration-repairs]]);
   c. each block claims the content of the branch that the server rendered, as specified for each block ([[ref:sec-blocks-hydration]]).
3. If the node at the hydration cursor is not the end marker that matches start, emit a runtime warning with code `hydration_mismatch` and raise a hydration failure.
4. Return exports.
```

## Claiming nodes and repairing differences {#sec-hydration-repairs}

The client does not compare the static parts of the template (element names, static attributes, static text) with the claimed nodes; it trusts that they are equal. Values computed by expressions may differ between the server and the client, for example because they depend on the time, on random numbers, or on browser APIs. For them:

- [[req:hydrate.text.repair]] When the value of an expression tag differs from the text that the server rendered for it, hydration MUST set the claimed text to the client value, without failing and without emitting a warning.
- [[req:hydrate.attribute.repair]] When the client renders a dynamic attribute (an attribute with an expression value, or a key of a spread object, including one whose value is `null` or `undefined`, which removes the attribute) whose value differs from the value that the server rendered for it, or that the server did not render, hydration MUST apply the client value to the claimed element, without failing and without emitting a warning, except for the attributes of [[ref:attr.runtime.hydration-src]], whose server value is kept (with the warning `hydration_attribute_changed` in development mode, [[ref:attr.runtime.hydration-src-warning]]). For attributes that the client sets as properties, such as `value` and `checked` of an `input` element without a binding, the property is set.

An attribute that the server rendered on an element but that the client does not render at all, such as a key that exists in the spread object of the server but not in that of the client, is not covered by [[ref:hydrate.attribute.repair]]: whether hydration removes it is implementation-defined (Annex E). The reference keeps it.
- [[req:hydrate.html.kept]] When the value of an `{@html}` tag differs from the value that the server rendered for it and its string value on the client is not empty, hydration MUST keep the server-rendered content: the claimed nodes are kept, and the client value is not applied.
- [[req:hydrate.html.update]] After hydration, a change of the value of an `{@html}` tag MUST replace its content as on the client.
- [[req:hydrate.html.warning]] In development mode, when the value of an `{@html}` tag differs from the value that the server rendered for it and its string value on the client is not empty, hydration MUST emit a runtime warning with code `hydration_html_changed`, unless the tag is covered by a `svelte-ignore hydration_html_changed` comment ([[ref:sec-svelte-ignore]]).
- [[req:hydrate.html.no-warning]] Hydration MUST NOT emit `hydration_html_changed` when the value of an `{@html}` tag is equal to the value that the server rendered, and MUST NOT emit it in production mode.

When the string value of an `{@html}` tag on the client is empty (including `null` and `undefined`) and the server rendered content for it, what hydration does is implementation-defined (Annex E).

> NOTE: The reference implementation treats this case as a hydration mismatch ([[ref:sec-hydration-mismatch]]): it emits `hydration_mismatch` and `hydrate` recovers by mounting the component again, unlike the case of a non-empty client value, where the server content is kept. This inconsistency is probably unintended.

The repairs of blocks that select a different branch or a different number of items than the server are specified with each block: `{#if}` ([[ref:if.hydrate.mismatch]]), `{#each}` ([[ref:each.hydrate.mismatch]]), `{#await}` ([[ref:await.hydrate.mismatch]]). The hydration of bindings, of `svelte:head` content, of `svelte:element`, of error boundaries and of asynchronous content is specified in [[ref:sec-bind-hydration]], [[ref:sec-svelte-head-hydration]], [[ref:sec-svelte-element-hydration]], [[ref:sec-svelte-boundary-hydration]] and [[ref:sec-async-hydration]].

- [[req:hydrate.effects]] After a successful hydration, effects, `onMount` callbacks, actions and attachments of the instance MUST run as after `mount`: not synchronously during `hydrate`, but at the next flush, and actions and attachments receive the adopted elements.
- [[req:hydrate.props-id]] The value of `$props.id()` of each hydrated instance MUST be the value that the server produced for the corresponding instance of the server output, for every instance of the tree, including nested and sibling instances ([[ref:props.id.hydration]]).

Whether the implementation detects differences in the static parts of the template, such as an element of the server output whose tag name or static attributes differ from the template, and what it does with them, is implementation-defined (Annex E).

> NOTE: A value that legitimately differs between the server and the client should not be rendered by an `{@html}` tag or by the attributes of [[ref:attr.runtime.hydration-src]] during hydration. Assign it in an effect instead, which runs after hydration.

## Hydration mismatches {#sec-hydration-mismatch}

A **hydration mismatch** is a difference between the structure of the claimed DOM and the structure that the component requires ([[ref:sec-term-hydration-mismatch]]) that the implementation detects and cannot repair, for example nodes that remain after the end of the content of the root instance, or a node of the wrong kind where the implementation needs a hydration marker.

- [[req:hydrate.mismatch.warning]] When hydration fails because of a hydration mismatch, the implementation MUST emit a runtime warning with code `hydration_mismatch`, in development mode and in production mode, before `hydrate` recovers or throws ([[ref:sec-api-hydrate]]).
- [[req:hydrate.mismatch.trailing]] Nodes that follow the content of the root instance inside the server output of the root instance (between its last node and its end marker) MUST be detected as a hydration mismatch.

Which other structural differences an implementation detects as a hydration mismatch, which ones it repairs locally, and which ones make the hydration fail with an exception other than a hydration failure (the reference, for example, can fail with a DOM exception when an element is missing, which `hydrate` handles like a user exception, [[ref:api.hydrate.user-exception]]), is implementation-defined, provided that the requirements of the blocks referenced above are met (Annex E).
