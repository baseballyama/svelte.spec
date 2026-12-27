---
id: sec-ssr
title: Server rendering
---

**Server rendering** produces the HTML of a component instance tree as text ([[ref:sec-term-server-rendering]]). It runs the code of components compiled with `generate: "server"` with the server build of the runtime (the `svelte` module resolved without the `browser` export condition). There is no DOM, no reactivity and no scheduling: every instance script runs once, the template is turned into text once, from top to bottom, and the result is final.

## RenderComponent ( component, options, mode ) {#sec-rendercomponent}

*mode* is `sync` or `async`. RenderComponent is performed by the render result ([[ref:sec-render-result]]).

```algorithm
RenderComponent(component, options, mode)
1. If options.idPrefix is a String that contains "--", throw a runtime error with code `invalid_id_prefix`.
2. Let render be a new render record with [[Mode]] mode, [[IdPrefix]] options.idPrefix, [[Csp]] options.csp, [[TransformError]] options.transformError, an empty [[Head]] list, an empty [[Body]] list, an empty [[Title]] String, an empty [[Styles]] list, and a new AbortController [[Controller]].
3. Let ctx be a new component context with [[Parent]] null whose context map is options.context if it is given, and empty otherwise. Set the current component context to ctx.
4. Let props be options.props if it is neither undefined nor null; otherwise a new empty object.
5. Let completion be Completion(RenderInstance(component, props, render)) ([[ref:sec-renderinstance]]).
6. If mode is async, wait until every asynchronous piece of work started by step 5 outside the content of a boundary with a `pending` snippet has settled ([[ref:sec-async-server]]); whether it also waits for work in content that a `failed` snippet has replaced is implementation-defined ([[ref:sec-annex-e-async-list]]). If mode is sync and step 5 reached, outside the content of a boundary with a `pending` snippet, an async expression of a template or template content that depends on a binding of a suspended script step ([[ref:async.ssr.sync-invalid]]), throw a runtime error with code `await_invalid` at that point of step 5: a boundary with a `failed` snippet handles it as any exception of its content when options.transformError is given ([[ref:svelte-boundary.server.failed]]), and otherwise it becomes completion. A suspended script step on which no template content depends is not waited for in mode sync and does not make it fail ([[ref:async.ssr.sync-independent-step]]).
7. If mode is async and completion is normal, set completion to Completion(SerializeHydratables(render)) ([[ref:sec-serializehydratables]]), and if it is normal, let script be completion.[[Value]].
8. Set the current component context to the one that was current before step 3 (null, unless RenderComponent was called during the initialization of a component instance).
9. If completion is a normal completion, then
   a. Let first be none.
   b. For each `onDestroy` callback cb registered during the render, in the order of [[ref:lifecycle.ondestroy.server]], do
      i. Let c be Completion(Call(cb, undefined)).
      ii. If c is a throw completion and first is none, set first to c.
   c. Abort render.[[Controller]] ([[ref:sec-async-abort-signal-server]]).
   d. If first is not none, set completion to first.
10. Else,
   a. Call each `onDestroy` callback registered during the render, in the order of [[ref:lifecycle.ondestroy.server]], ignoring the exceptions they throw, and abort render.[[Controller]]; the relative order of the abort and the callbacks is implementation-defined. In async mode, the implementation may wait for pending asynchronous work to settle after aborting.
11. If completion is a throw completion, throw completion.[[Value]].
12. Let head be the concatenation of script (if any), the strings of render.[[Head]], render.[[Title]] and the strings of render.[[Styles]] ([[ref:sec-ssr-output]]).
13. Let body be the concatenation of the strings of render.[[Body]].
14. Return the record { head, body, hashes: the CSP hashes collected by step 7 }.
```

- [[req:ssr.render.ondestroy-before-abort]] When the render succeeds, the `onDestroy` callbacks MUST run before the abort signal of the render ([[ref:sec-async-abort-signal-server]]) is aborted: a signal obtained during the render is not yet aborted when they run.
- [[req:ssr.render.ondestroy-throw]] When the content of the render has been produced without an exception and an `onDestroy` callback throws, every other callback MUST still run, and the render MUST fail with the first exception thrown by a callback: the synchronous read of the render result throws it, and the awaited render result is rejected with it.
- [[req:ssr.render.ondestroy-throw-failed]] When the render fails, every `onDestroy` callback registered before the failure MUST still run, and the render MUST fail with its own exception, not with an exception thrown by a callback.

> NOTE: The reference implementation loses the callbacks registered by the child components of a component whose template contains a component element with a `bind:` directive when that template throws: the template is rendered into a copy of the output ([[ref:sec-server-bind-rerender]]), which is joined to the output, with its callbacks, only after it has completed. This is a defect; the test `18-ssr-hydration/ssr-ondestroy-failed-binding` is an expected failure.

The `onDestroy` callbacks run after the component context of the render has been removed (step 8): `getContext` called by such a callback throws `lifecycle_outside_component` ([[ref:context.outside]]), as in a callback that the client calls when it destroys the instance.

When the render fails, whether the abort signal is aborted before or after the `onDestroy` callbacks run is implementation-defined (Annex E).

> NOTE: In production mode, the reference implementation does not always perform the wait of step 6: when two sibling components without a component context have asynchronous instance scripts, it waits only for the script of the last one, unless the template of the other depends on its script. The render can complete before the first script does, and an exception of that script is lost. This is a defect; the test `18-ssr-hydration/ssr-async-script-siblings` is an expected failure.

### RenderInstance ( component, props, render ) {#sec-renderinstance}

RenderInstance runs the instance script of *component* with the props object *props*, as specified by [[ref:sec-component-instantiation-server]], and appends the HTML of its template to render.[[Body]], and the HTML of the content of its `svelte:head` elements to render.[[Head]], in document order, as specified for each construct ([[ref:sec-ssr-construct-output]]). The instances of the child components of the template are rendered in the same way, at the position of their component elements, into the same render record. It returns unused, or propagates the exception of an instance script or of the evaluation of an expression that no error boundary handles.

In a render with mode `sync`, such an exception ends the evaluation: nothing that follows it in the server evaluation order ([[ref:sec-ssr-execution]]) is evaluated. In a render with mode `async`, whether the other parts of the component tree are still evaluated after one of them has failed is implementation-defined (Annex E); the render fails in both cases.

## Output {#sec-ssr-output}

The `body` of the server output is the HTML of the template of the root instance, which includes the HTML of every descendant instance at the position of its component element. The `head` is the concatenation, in this order, of:

1. in async mode, the inline `script` element produced by `hydratable` values, if any ([[ref:sec-hydratable-server]]);
2. the HTML of the content of the `svelte:head` elements of the rendered instances, in the order in which they were rendered ([[ref:sec-svelte-head-server]]);
3. the last rendered `title` element of a `svelte:head` element, if any ([[ref:svelte-head.title.server]]);
4. one `style` element per rendered component compiled with `css: "injected"` ([[ref:sec-css-output-injected-server]]).

- [[req:ssr.output.body]] The `body` of the server output MUST be the HTML of the template of the root instance, as specified for each construct ([[ref:sec-ssr-construct-output]]), and MUST NOT contain the content of `svelte:head` elements.
- [[req:ssr.output.head-empty]] When no rendered instance has `svelte:head` content, no component is compiled with `css: "injected"` and no `hydratable` value is serialized, the `head` of the server output MUST contain no element and no text.
- [[req:ssr.output.order]] The parts of the `head` MUST appear in the order given above.
- [[req:ssr.output.markers]] Any information that the implementation adds to the server output for hydration MUST be in comment nodes or in the inline `script` element of `hydratable` values: parsing `body` as HTML and removing its comments MUST yield the HTML specified by this document.

The comments that the implementation adds are the **hydration markers** ([[ref:sec-hydration-markers]]). Their text, number and position are implementation-defined (Annex E).

## What runs on the server {#sec-ssr-execution}

During server rendering:

- each instance script runs once, when its component element is reached ([[ref:sec-component-instantiation-server]]); state variables behave as ordinary variables ([[ref:state.server.value]]), deriveds are computed on demand and, when created during the render, memoized rather than recomputed ([[ref:derived.server]], [[ref:derived.server.memo]]);
- `$effect`, `$effect.pre` and `onMount` callbacks are never called ([[ref:effect.server]], [[ref:lifecycle.onmount.server]]); `onDestroy` callbacks are called after the whole tree has been rendered ([[ref:lifecycle.ondestroy.server]]);
- event attributes and event handlers ([[ref:event.server.omitted]]), actions ([[ref:use.server]]), attachments ([[ref:attach.server]]) and transitions and animations ([[ref:transition.server]]) are not evaluated and produce nothing;
- bindings contribute the current value of the bound expression to the HTML of the element where the binding has a server rendering, and nothing otherwise ([[ref:sec-bind-server]]);
- the scheduling functions of `svelte` have trivial behavior ([[ref:sec-reactivity-server]]).

- [[req:ssr.single-pass]] Each expression tag, attribute value (of an element, of a component element, however often the child reads the prop, or of a `svelte:boundary` element), spread attribute (of an element or of a component element), `class:` and `style:` directive value, `{@html}` expression, argument of a `{@render}` tag (however often the snippet reads its parameter), `this` expression of `svelte:element`, `{@const}` expression (however often it is read) and block expression of a template MUST be evaluated at most once per rendering of the template that contains it, in the **server evaluation order** defined below, and the HTML produced for it MUST NOT change when state (including `$state` variables, deeply reactive state and the dependencies of `$derived` values) is changed afterwards. The expressions of a branch that is not rendered, and the conditions of an `{#if}` block that follow its first true condition, MUST NOT be evaluated. The only case in which a template is rendered more than once is [[ref:sec-server-bind-rerender]].

The **server evaluation order** is document order, with these exceptions:

- the const tags and declaration tags of a fragment are evaluated before its other nodes, in the order of EvaluateConstTags ([[ref:sec-evaluateconsttags]]);
- the content of the `svelte:head` element of a component is evaluated before the other nodes of the template ([[ref:sec-svelte-head-order]]);
- a title element ([[ref:sec-svelte-head-title]]) is evaluated after the other nodes of the fragment that contains it, so the last title to be evaluated is the one that is output ([[ref:svelte-head.title.server]]);
- the `value` attribute of a `textarea` element gives the content of the element ([[ref:html.textarea.server]]) and is evaluated after its other attributes and spread attributes, and so is a binding that gives the content of its element (`bind:value` of a `textarea`, and the bindings of `contenteditable` elements, [[ref:sec-bind-server]]);
- the values of the CSS custom properties of a component element ([[ref:sec-component-custom-properties-server]]) are evaluated, in source order, before its other attributes and spread attributes;
- the bindings of a component element are read after its attributes and spread attributes have been evaluated ([[ref:sec-createcomponentprops]]);
- the order in which the `failed` and `pending` attributes of a `svelte:boundary` element are evaluated relative to each other is implementation-defined (Annex E); they are evaluated after the nodes that precede the element and before its content;
- the place of a debug tag is that of [[ref:debug.server]];
- the order in which the values of the `class:` and `style:` directives of an element are evaluated relative to each other and to the attributes of the same start tag is implementation-defined (Annex E); they are evaluated after the nodes that precede the element and before its content.

> EXAMPLE: `<p>{a()}</p>{#if true}<u>{b()}</u>{@const c = d()}{c}{/if}<svelte:head><title>{e()}</title><meta content={f()} /></svelte:head>` calls `f`, `e`, `a`, `d` and `b`, in this order.

> NOTE: In development mode, the reference implementation evaluates a `this` expression of `svelte:element` that is not an identifier at the start of the fragment that contains the element, before the nodes that precede the element (`SvelteElement.js` of the server transform adds the variable that holds the tag to the initialization of the fragment). In production mode it evaluates the expression at the position of the element. This is a defect; the test `18-ssr-hydration/ssr-single-pass-dynamic-element-dev` is an expected failure.

### Component bindings {#sec-server-bind-rerender}

When the template of an instance contains a component element with a `bind:` directive, a child instance may assign the parent's binding during the render, for example when the parent's value is undefined and the child's bindable prop has a fallback value ([[ref:bindable.server.writeback]]). The HTML that the parent has already produced may then be stale. The implementation therefore renders the template of the parent again until no binding is assigned during a rendering of it, and only the HTML of the last rendering is part of the output. If the value of a binding is still undefined after it has been assigned (for example because the setter of a function binding ignores the value), every rendering would assign it again; it is then implementation-defined whether the template is rendered again, and so whether the render completes (Annex E).

- [[req:ssr.bind.rerender]] When a child instance assigns a binding of its parent during server rendering, the server output of the parent's template MUST be that of a rendering in which the binding already has the assigned value, also for content that precedes the component element, whether the binding is a variable, a member expression or two functions (the reference implementation does not render again for two functions, [[ref:sec-annex-f-function-binding-rerender]]).

How many times the template is rendered, and therefore how many times its expressions and the instance scripts of its child components run, is implementation-defined (Annex E).

## HTML of each construct {#sec-ssr-construct-output}

The server output of each construct is specified in the clause of that construct. Comments that are not hydration markers are not part of the output unless `preserveComments` is set ([[ref:markup.comment.removed]]).

| Construct | Clause |
|---|---|
| text, expression tags (escaping of `&` and `<`) | [[ref:sec-text-server]], [[ref:sec-expression-tag-server]] |
| regular elements, void and raw text elements, namespaces | [[ref:sec-elements-server]], [[ref:sec-namespaces-server]] |
| attributes (escaping, boolean attributes, omission of `undefined` and `null`, spread attributes) | [[ref:sec-attribute-runtime-server]] |
| `class` and `style` attributes, `class:` and `style:` directives | [[ref:attr.class.server]], [[ref:attr.style.server]], [[ref:sec-class-directive-server]], [[ref:sec-style-directive-server]] |
| `textarea` content, `select` and `option` selection | [[ref:html.textarea.server]], [[ref:html.select.server]] |
| bindings (including `contenteditable` bindings) | [[ref:sec-bind-server]] |
| event attributes and spread event handlers | [[ref:sec-event-attributes-server]], [[ref:sec-event-spread-server]] |
| `use:`, attach tags, `transition:`, `in:`, `out:`, `animate:` | [[ref:sec-use-directive-server]], [[ref:sec-attach-tag-server]], [[ref:sec-transition-directive-server]] |
| `{#if}`, `{#each}`, `{#key}`, `{#await}` | [[ref:sec-blocks-server]] |
| `{@html}`, `{@render}`, `{@const}`, `{@debug}`, snippets | [[ref:sec-template-tags]] |
| component elements, CSS custom properties | [[ref:sec-component-instantiation-server]], [[ref:sec-component-custom-properties-server]] |
| `svelte:head`, `title` | [[ref:sec-svelte-head-server]] |
| `svelte:window`, `svelte:document`, `svelte:body` | [[ref:sec-svelte-window-server]], [[ref:sec-svelte-document-server]], [[ref:sec-svelte-body-server]] |
| `svelte:element` | [[ref:sec-svelte-element-server]] |
| `svelte:boundary` | [[ref:sec-svelte-boundary-server]] |
| scoped CSS classes, injected CSS | [[ref:sec-css-output-injected-server]] |
| `await` expressions | [[ref:sec-async-server]] |
| `$props.id()` | [[ref:sec-props-id-server]] |

In development mode, server rendering also reports elements whose placement the HTML parser would repair ([[ref:html.placement.ssr-dev]]).
