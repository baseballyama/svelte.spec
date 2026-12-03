---
id: sec-annex-e-special-elements
title: Special elements
---

## Implementation-defined aspects of special elements {#sec-annex-e-special-elements-list}

- The anchor nodes that the implementation inserts into `document.head` for the content of `svelte:head`, and the markers (comments) around each component's head content in server-rendered HTML, used to find that content during hydration ([[ref:sec-svelte-head-hydration]]).
- How hydration proceeds when the server-rendered head content of a component is not found in `document.head`, beyond the requirement that the content is then created ([[ref:svelte-head.hydrate.missing]]).
- The effect of `transition:`, `in:`, `out:` and `animate:` directives on `svelte:window`, `svelte:document` and `svelte:body` ([[ref:sec-svelte-window-early-errors]]).
- The order in which the event listeners, bindings, actions and attachments of `svelte:window`, `svelte:document` and `svelte:body` are set up relative to each other and to the other content of the component ([[ref:sec-instantiatewindowelement]]).
- Which changes of a value bound with `bind:scrollX` or `bind:scrollY` are ignored because the window is considered to be scrolling, and for how long (at most 500 milliseconds; the reference uses 100 milliseconds after a `scroll` event, after the initial read and after each scroll it performs) ([[ref:svelte-window.bind.scroll-write]]).
- Whether the tag expression of a `svelte:element` is validated (`svelte_element_invalid_this_value`, `dynamic_void_element_content`) again when its value changes after the element was first instantiated, and the behavior in production mode when the tag is truthy and not a String ([[ref:sec-createsvelteelement]]).
- The number of times the tag expression of a `svelte:element` is evaluated when the element is instantiated in development mode, for the validation of step 1 of CreateSvelteElement (the reference evaluates it once more for each validation it performs: twice when the element has content, once otherwise, in addition to the evaluation by the block) ([[ref:sec-createsvelteelement]]).
- The server output, and the result of hydrating it, for a `svelte:element` whose tag is equal to a void element name only when compared ASCII case-insensitively (for example `BR`) and that has content ([[ref:sec-svelte-element-server]]).
- How server rendering serializes the values of expression tags in the content of a `svelte:element` whose tag is `script` or `style`, and therefore the text that parsing the output yields when a value contains `<` or `&` ([[ref:sec-svelte-element-server]]).
- The attribute that remains when a `svelte:element` has more than one attribute named `this` (the reference uses the first as the `this` attribute and treats the others as ordinary attributes) ([[ref:sec-svelte-element-static-semantics]]).
- The behavior of a `svelte:element` whose tag changes while it is hydrating and the server-rendered element has a different tag name.
- The serialization, in server-rendered HTML, of the value that `transformError` returned for a boundary that rendered its `failed` snippet, and how hydration finds it ([[ref:sec-svelte-boundary-hydration]]).
- Whether the read of the `failed` property of a boundary when it takes an exception ([[ref:sec-boundaryhandleerrornow]]) makes the boundary depend on the state that the `failed` attribute expression reads, so that a change of that state (for example by `onerror`) creates the content of the boundary again (the reference does this when the exception was thrown while the content was being created).
- The server output of a boundary whose `pending` attribute value is neither undefined, null nor a snippet, or whose truthy `failed` attribute value is not a snippet ([[ref:sec-svelte-boundary-server]]).
- Whether `onerror` and the `failed` snippet of a boundary run in a microtask or in a task flushed by the next `flushSync()`, beyond [[ref:svelte-boundary.timing]].
- The wording of the messages of `svelte_meta_invalid_tag`, `svelte_meta_duplicate`, `svelte_meta_invalid_placement`, `svelte_meta_invalid_content`, `illegal_element_attribute`, `svelte_body_illegal_attribute`, `svelte_head_illegal_attribute`, `title_illegal_attribute`, `title_invalid_content`, `svelte_element_missing_this`, `svelte_element_invalid_this`, `svelte_boundary_invalid_attribute`, `svelte_boundary_invalid_attribute_value`, `svelte_element_invalid_this_value`, `dynamic_void_element_content`, `dynamic_element_invalid_tag`, `svelte_boundary_reset_noop` and `svelte_boundary_reset_onerror`.
