---
id: sec-create-raw-snippet
title: createRawSnippet
---

The module `svelte` exports a function `createRawSnippet` that creates a snippet from JavaScript, without a snippet block.

## createRawSnippet ( fn ) {#sec-createrawsnippet}

*fn* is a function. It is called with one **getter** per argument of the render tag, and returns an object with:

- `render`: a function with no parameters that returns a String, the HTML of a single element;
- `setup` (optional): a function that receives the element created from that HTML and may return a teardown function.

`createRawSnippet(fn)` returns a snippet *raw*. Rendering *raw* with a render tag ([[ref:sec-renderrendertag]]) is specified below.

### RenderRawSnippet ( fn, anchor, argumentThunks ) {#sec-renderrawsnippet}

On the client, rendering *raw* with the arguments of a render tag performs RenderRawSnippet(*fn*, *anchor*, *argumentThunks*), where *argumentThunks* is as in [[ref:sec-rendersnippet]].

```algorithm
RenderRawSnippet(fn, anchor, argumentThunks)
1. Let getters be a List containing, for each thunk t of argumentThunks, a new function with no parameters that returns t().
2. Let result be ? Call(fn, undefined, getters).
3. If the component is being hydrated, then
   a. Let element be the next node of the server-rendered DOM, which is adopted.
4. Else,
   a. Let html be ? Call(result.render, result), with leading and trailing white space removed (as by String.prototype.trim).
   b. Parse html as an HTML fragment and let element be its first node.
   c. In development mode, if the fragment has more than one node or its first node is not an element, emit a runtime warning with code `invalid_raw_snippet_render`.
   d. Insert element before anchor.
5. Let setup be ? Get(result, "setup"). If setup is neither undefined nor null, let teardown be ? Call(setup, result, « element »), and if teardown is a function, register it as a teardown function of the effect that renders the snippet.
6. Return unused.
```

- [[req:snippet.raw.render]] Rendering a raw snippet MUST insert the element produced by the String that `render` returns (after trimming white space).
- [[req:snippet.raw.getters]] The function passed to `createRawSnippet` MUST receive exactly one function per argument of the render tag (no function is passed for a parameter that has no argument); calling it returns the current value of the argument expression. Reading a getter inside an effect created by `setup` makes the effect depend on the argument.
- [[req:snippet.raw.setup]] When `setup` is neither `undefined` nor `null`, it MUST be called once per render with the inserted element, after the element has been inserted before the anchor (the anchor may itself not yet be connected to the document, for example inside a branch that is being created). Effects created synchronously by `setup` belong to the rendered snippet and are destroyed with it.
> NOTE: The client of the reference implementation violates [[ref:snippet.raw.setup]] when `setup` creates an effect while the component is first rendered and the render tag is inside a block (`{#if show}{@render raw(n)}{/if}`): the effect is deferred to the end of the component's initialization and then created as an effect of the component, not of the rendered snippet, so it keeps running after the snippet is destroyed. This also happens when hydrating. This is a defect of the reference implementation: from sveltejs/svelte#13274 (commit b624380c4) a deferred effect was created with the parent effect that was active when it was declared; commit 8da222f46 ("chore: simplify component pop", sveltejs/svelte#16331, first released in 5.35.6) dropped that parent on the stated assumption that only a top-level `$effect` is ever deferred, which does not hold for `setup` called inside a block. The test `10-template-tags/raw-snippet-setup-effect-destroyed` passes in every mode against svelte 5.35.5 and fails on the client and in hydrate mode against 5.35.6 and later; it is an expected failure ([[ref:sec-annex-f-raw-snippet-effect]]).

> NOTE: The client of the reference implementation also calls `setup` before the insertion when an update adds an item to an each block and the render tag is the only content of the item ([[ref:sec-annex-f-raw-snippet-item]]).

- [[req:snippet.raw.teardown]] When `setup` returns a function, that function MUST be called when the rendered snippet is destroyed.
- [[req:snippet.raw.not-reactive]] `render` is called only once per render of the snippet; changes of the arguments do not call `render` again. Updates after the initial render are the responsibility of `setup`.
- [[req:snippet.raw.single-element]] In development mode, when the trimmed HTML does not consist of exactly one element, the client MUST emit the runtime warning `invalid_raw_snippet_render`. Only the first node of the HTML is inserted.

### Server {#sec-createrawsnippet-server}

- [[req:snippet.raw.server]] On the server, rendering a raw snippet MUST call the function passed to `createRawSnippet` with one getter per argument (returning the argument's value) and output the String returned by `render`, trimmed. `setup` is not called on the server.

### Hydration {#sec-createrawsnippet-hydration}

- [[req:snippet.raw.hydrate]] When hydrating, a raw snippet MUST adopt the element produced by server rendering instead of calling `render`; `setup` is then called with that element.
