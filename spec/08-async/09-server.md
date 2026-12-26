---
id: sec-async-server
title: Server rendering and hydration
---

Server rendering is specified in [[ref:sec-ssr]]. This clause specifies how components compiled in async mode are rendered on the server, and how the client hydrates the result.

## Runtime semantics: server {#sec-async-server-runtime}

When the runtime is in async mode, `render(component, options)` returns an object that is both a thenable and a synchronous result:

- awaiting it (calling its `then` method) renders the component *asynchronously* and fulfills with the `head` and `body` strings;
- reading its `head` or `body` property renders the component *synchronously*.

In both cases, the server evaluates the template from top to bottom.

- [[req:async.ssr.concurrent]] During asynchronous server rendering, every async expression MUST be started when the rendering reaches it, without waiting for earlier async expressions to settle unless it depends on them (as on the client, [[ref:async.expr.concurrent]]; script steps run in order, [[ref:sec-runscriptsteps]]).
- [[req:async.ssr.order]] The output of each piece of content MUST be placed at its position in the document, regardless of the order in which the async work settles.

A `svelte:boundary` with a `pending` snippet is rendered as its `pending` snippet; its content, including any async work in it, is not evaluated on the server ([[ref:sec-svelte-boundary]]).

- [[req:async.ssr.await-render]] Awaiting `render()` MUST produce HTML in which every await expression outside boundaries with a `pending` snippet has been replaced by the rendering of its fulfilled value.
- [[req:async.ssr.script]] During asynchronous server rendering, the instance script MUST be evaluated with its steps in order as on the client ([[ref:sec-async-script]]): top-level awaits and async deriveds are awaited, context functions behave as specified by [[ref:async.script.context-restored]] and [[ref:async.script.set-context]], and the content that depends on them is rendered with their values.
- [[req:async.ssr.pending]] A `svelte:boundary` with a `pending` snippet MUST be rendered as its `pending` snippet, and the server MUST NOT wait for async work inside it.
- [[req:async.ssr.sync-invalid]] If the result of `render()` is read synchronously and the rendering reaches, outside the content of a boundary with a `pending` snippet (the `pending` snippet itself is not part of that content), an async expression in the template, or template content that depends on a binding declared or assigned in a script step ([[ref:sec-async-script-steps]]), a runtime error with code `await_invalid` MUST be thrown at that point of the rendering. It is handled like any exception of the content that is being rendered: when `transformError` is given, the nearest enclosing boundary with a `failed` snippet renders that snippet ([[ref:svelte-boundary.server.failed]]); otherwise the read throws the error.
- [[req:async.ssr.sync-independent-step]] A script step on which no template content depends MUST NOT make a synchronous read of the result of `render()` fail: the result contains the rendered template, and the step's suspension is not waited for.
- [[req:async.ssr.sync-pending]] Reading the result of `render()` synchronously MUST succeed when all async work of the component is inside the content of boundaries with a `pending` snippet.
- [[req:async.ssr.effect-pending]] During server rendering `$effect.pending()` MUST evaluate to `0`.

> NOTE: In development mode, the server output of the reference implementation evaluates the `this` expression of a `svelte:element` before the code that waits for it, so a component in which that expression contains an await expression cannot be loaded, and one in which it reads an async derived throws ([[ref:sec-annex-f-dynamic-element-dev-await]]).

- [[req:async.ssr.error-failed]] During asynchronous server rendering, when an async expression inside a `svelte:boundary` that has a `failed` snippet rejects and the `transformError` option of `render()` is given, the boundary MUST be rendered as its `failed` snippet, called with the value returned by `transformError` for the rejection reason ([[ref:sec-svelte-boundary]]).
- [[req:async.ssr.error-rejects]] During asynchronous server rendering, a rejection that no boundary turns into a `failed` snippet (in particular, any rejection when `transformError` is not given) MUST reject the promise of `render()` with the rejection reason; see [[ref:sec-ssr]].

When several pieces of the content of a boundary, or of the render, fail, which of their exceptions is the one that these requirements use is implementation-defined, and so is whether the render waits for the async work in content that a `failed` snippet has replaced (Annex E).

> NOTE: The reference implementation needs the Node.js `AsyncLocalStorage` API for some features of asynchronous server rendering, and throws `async_local_storage_unavailable` when it is missing. Whether and when such an API is needed is implementation-defined.

## Runtime semantics: hydration {#sec-async-hydration}

- [[req:async.hydrate.resolved]] Hydrating HTML produced by awaiting `render()` MUST reuse the server-rendered DOM for content that depends on async expressions: the existing elements are kept, and no hydration mismatch occurs, once the client-side async work has produced the same values.
- [[req:async.hydrate.pending]] When the server rendered the `pending` snippet of a boundary, hydration MUST hydrate that snippet, then create the boundary's content on the client and replace the `pending` snippet with it once its async work has settled.
