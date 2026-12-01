---
id: sec-async-server
title: Server rendering and hydration
---

Server rendering is specified in [[ref:sec-ssr]]. This clause specifies how components compiled in async mode are rendered on the server, and how the client hydrates the result.

## Runtime semantics: server {#sec-async-server-runtime}

When the runtime is in async mode, `render(component, options)` returns an object that is both a thenable and a synchronous result:

- awaiting it (calling its `then` method) renders the component *asynchronously* and fulfills with the `head` and `body` strings;
- reading its `head` or `body` property renders the component *synchronously*.

In both cases, the server evaluates the template from top to bottom. Every async expression and script step is started when it is reached, without waiting for earlier ones unless it depends on them (as on the client, [[ref:async.expr.concurrent]] and [[ref:sec-runscriptsteps]]). The output of each piece of content is placed at its position in the document regardless of the order in which the work settles.

A `svelte:boundary` with a `pending` snippet is rendered as its `pending` snippet; its content, including any async work in it, is not evaluated on the server ([[ref:sec-svelte-boundary]]).

- [[req:async.ssr.await-render]] Awaiting `render()` MUST produce HTML in which every await expression outside boundaries with a `pending` snippet has been replaced by the rendering of its fulfilled value.
- [[req:async.ssr.script]] During asynchronous server rendering, the instance script MUST be evaluated with its steps in order as on the client ([[ref:sec-async-script]]): top-level awaits and async deriveds are awaited, context functions behave as specified by [[ref:async.script.context-restored]] and [[ref:async.script.set-context]], and the content that depends on them is rendered with their values.
- [[req:async.ssr.pending]] A `svelte:boundary` with a `pending` snippet MUST be rendered as its `pending` snippet, and the server MUST NOT wait for async work inside it.
- [[req:async.ssr.sync-invalid]] If the result of `render()` is read synchronously and the rendering reaches an async expression or a script step outside a boundary with a `pending` snippet, a runtime error with code `await_invalid` MUST be thrown.
- [[req:async.ssr.sync-pending]] Reading the result of `render()` synchronously MUST succeed when all async work of the component is inside boundaries with a `pending` snippet.
- [[req:async.ssr.effect-pending]] During server rendering `$effect.pending()` MUST evaluate to `0`.

> NOTE: An error thrown or a rejection that occurs during asynchronous server rendering rejects the promise of `render()`, unless a boundary that handles errors catches it and the `transformError` option of `render()` turns it into a value; see [[ref:sec-ssr]].

> NOTE: The reference implementation needs the Node.js `AsyncLocalStorage` API for some features of asynchronous server rendering, and throws `async_local_storage_unavailable` when it is missing. Whether and when such an API is needed is implementation-defined.

## Runtime semantics: hydration {#sec-async-hydration}

- [[req:async.hydrate.resolved]] Hydrating HTML produced by awaiting `render()` MUST reuse the server-rendered DOM for content that depends on async expressions: the existing elements are kept, and no hydration mismatch occurs, once the client-side async work has produced the same values.
- [[req:async.hydrate.pending]] When the server rendered the `pending` snippet of a boundary, hydration MUST hydrate that snippet, then create the boundary's content on the client and replace the `pending` snippet with it once its async work has settled.
