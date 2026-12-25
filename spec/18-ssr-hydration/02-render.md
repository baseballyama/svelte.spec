---
id: sec-api-render
title: The render function
---

`render` is exported by the `svelte/server` module. It renders a root instance of a component compiled with `generate: "server"` to HTML.

```js
import { render } from 'svelte/server';
import App from './App.svelte';

const { head, body } = render(App, { props: { name: 'world' } });
// or, when the component contains asynchronous work:
const result = await render(App, { props: { name: 'world' } });
```

## render ( component, options ) {#sec-render}

```algorithm
render(component, options)
1. If options is undefined, set options to a new empty object.
2. If options.csp is an object, ToBoolean(options.csp.hash) is true and ToBoolean(options.csp.nonce) is true, throw a runtime error with code `invalid_csp`.
3. Return a new render result for component and options ([[ref:sec-render-result]]).
```

Rendering itself is performed by RenderComponent ([[ref:sec-rendercomponent]]), either synchronously, when a property of the render result that holds a string is read, or asynchronously, when the render result is awaited.

## Options {#sec-render-options}

| Option | Meaning | Default |
|---|---|---|
| `props` | the props object of the root instance | a new empty object |
| `context` | a `Map` of context entries visible to the root instance and its descendants | none |
| `idPrefix` | a string that starts every value produced by `$props.id()` during the render | none |
| `csp` | an object `{ nonce?: string, hash?: boolean }` that configures the inline scripts of the head ([[ref:sec-hydratable-csp]]) | none |
| `transformError` | a function that transforms an exception caught by an error boundary before it is passed to the `failed` snippet ([[ref:sec-svelte-boundary-server]]) | none: the exception propagates |

- [[req:api.render.props]] The root instance MUST receive the `props` option as its props object.
- [[req:api.render.props-default]] When the `props` option is not given, the root instance MUST receive an empty props object, so that every prop takes its fallback value.
- [[req:api.render.context]] The entries of the `context` option MUST be visible to `getContext`, `hasContext` and `getAllContexts` in the root instance and its descendants ([[ref:sec-context-server]]).
- [[req:api.render.context-copy]] The `Map` given as the `context` option MUST NOT be modified by the render: `setContext` in the root instance adds an entry that is visible to its descendants but not to the given `Map`.
- [[req:api.render.id-prefix]] When the `idPrefix` option is a non-empty string, every value produced by `$props.id()` during the render MUST start with it, and distinct instances MUST still receive distinct values ([[ref:props.id.server-unique]]).
- [[req:api.render.id-prefix-invalid]] When the `idPrefix` option is a string that contains `--`, rendering MUST fail with a runtime error with code `invalid_id_prefix`: it is thrown by the call to `render` or by the synchronous read of the result, and when the result is awaited, it is thrown by the call or rejects the promise.
- [[req:api.render.csp-invalid]] `render` MUST throw a runtime error with code `invalid_csp` when the `csp` option has both a truthy `hash` and a truthy `nonce`. The error is thrown by the call to `render` itself.

> NOTE: The restriction on `--` keeps every id usable inside the comments that the reference implementation uses as hydration markers ([[ref:sec-hydration-markers]]).

## The render result {#sec-render-result}

A **render result** is an object with the following properties:

| Property | Value |
|---|---|
| `head` | the HTML that belongs in the `head` element of the document ([[ref:sec-ssr-output]]) |
| `body` | the HTML that belongs in the `body` element, at the place where the application will be hydrated ([[ref:sec-ssr-output]]) |
| `html` | deprecated: the same string as `body` |
| `hashes` | an object whose `script` property is a list of CSP hash sources ([[ref:sec-hydratable-csp]]) |
| `then` | a method that makes the render result a thenable |

Reading `head`, `body` or `html` renders the component synchronously: the implementation performs RenderComponent(component, options, sync) once and every such property returns a string of its result. Awaiting the render result (with `await`, or by resolving a promise with it, which call its `then` method) renders the component; the promise that awaits it is fulfilled with a plain object that has the properties `head`, `body` and `hashes`.

- [[req:api.render.result]] Reading the `head` and `body` properties of a render result MUST produce strings: the server output of the root instance ([[ref:sec-ssr-output]]). Reading them several times MUST produce the same strings.
- [[req:api.render.html-alias]] The `html` property of a render result read synchronously MUST be equal to its `body`. When the runtime is not in async mode ([[ref:sec-async-enabling]]), the object produced by awaiting a render result also has an `html` property equal to its `body`.
- [[req:api.render.thenable]] A render result MUST be a thenable: awaiting it MUST produce an object whose `head` and `body` properties are the server output, and whose `hashes.script` property is a list.
- [[req:api.render.sync-mode-await]] When a component starts no asynchronous work and reading its render result synchronously does not throw, awaiting the render result MUST produce the same `head` and `body` as reading them synchronously. (A synchronous read can throw where awaiting succeeds: [[ref:api.hydratable.server.context]].)
- [[req:api.render.html-deprecated]] When the runtime is in async mode, reading the `html` property of the object produced by awaiting a render result MUST throw a runtime error with code `html_deprecated`.
- [[req:api.render.hashes]] The `hashes.script` property of a render result MUST be a list of strings: empty when the `csp` option does not have a truthy `hash`, or when no inline script is added to the `head` ([[ref:sec-hydratable-csp]]).
- [[req:api.render.throw]] When the rendering throws an exception that no error boundary handles, the exception MUST propagate to the caller: the synchronous read of `head`, `body` or `html` throws it, and the promise that awaits the render result (`await render(...)`, `Promise.resolve(render(...))`) is rejected with it.
- [[req:api.render.independent]] Each call to `render` MUST render new component instances: instance state created by one render is not visible to another render of the same component.

> NOTE: The reference implementation (svelte 5.59.2) returns an empty String instead of an empty list as `hashes.script` of a render result that is read synchronously (`render(App).hashes.script === ''`), so `hashes.script.map` throws. This is a defect introduced by sveltejs/svelte#17338 (commit c86c4fdca): the first commit of that pull request (6669b9a90) gave `script` the type `string`, its commit 66f3255ac changed the type and every other value to a list of strings but left this literal, and the review of the pull request settled on a list. sveltejs/svelte#18798 (commit a8a9b02e3) carried the literal over unchanged. The type `SyncRenderOutput` (`script: Sha256Source[]`), the documentation of `hydratable` ("`hashes.script` will be an array of strings") and the awaited result, including when the runtime is not in async mode, have a list. This document requires a list.

Asynchronous rendering, and the errors raised when a component that needs it is read synchronously, are specified in [[ref:sec-async-server]].

Whether rendering is performed when `render` is called or when the result is first read or awaited, and whether reading the result and also awaiting it renders the component once or twice, are implementation-defined (Annex E). Code that depends on side effects of rendering should read or await the result exactly once.

When the runtime is not in async mode, what a direct call of the `then` method of a render result does beyond what awaiting it needs is implementation-defined (Annex E): whether it calls its first argument synchronously, whether an exception of the rendering or of that function is thrown by the call or rejects the returned promise, and whether the arguments may be omitted.
