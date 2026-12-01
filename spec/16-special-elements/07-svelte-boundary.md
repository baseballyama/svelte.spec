---
id: sec-svelte-boundary
title: The svelte:boundary element
---

The `<svelte:boundary>` element delimits a part of the template that is protected against errors thrown while it is rendered or updated, and that has its own pending state for async work ([[ref:sec-async-pending]]). It may appear anywhere an element may appear, including inside another boundary.

```svelte
<svelte:boundary onerror={report}>
	<FlakyComponent />

	{#snippet failed(error, reset)}
		<button onclick={reset}>try again</button>
	{/snippet}
</svelte:boundary>
```

## Static semantics {#sec-svelte-boundary-static-semantics}

A boundary has three optional **properties**: `onerror`, `failed` and `pending`. Each is given either by an attribute of the boundary with that name, or, for `failed` and `pending`, by a snippet block with that name that is a direct child of the boundary ([[ref:sec-snippet-block]]). If both an attribute and a snippet block give `failed` (or `pending`), the snippet block is used.

The **content** of a boundary is its fragment without the snippet blocks named `failed` and `pending` that are its direct children. Other snippet blocks among its direct children are ordinary snippet declarations of the content.

- [[req:svelte-boundary.snippet-props]] A snippet block named `failed` or `pending` that is a direct child of a boundary MUST be used as the corresponding property of the boundary and MUST NOT be rendered as part of the content.
- [[req:svelte-boundary.snippet-wins]] When a boundary has both an attribute and a direct child snippet that give the same property (`failed` or `pending`), the snippet MUST be used, on the client and on the server.

> NOTE: In server rendering, the reference implementation uses the `pending` attribute rather than the `pending` snippet when both are present, while it uses the `failed` snippet over the `failed` attribute and the client uses the snippet in both cases. This specification requires the snippet to be used consistently.

## Static semantics: early errors {#sec-svelte-boundary-early-errors}

- [[req:svelte-boundary.invalid-attribute]] It is a compile error with code `svelte_boundary_invalid_attribute` if a boundary has a spread attribute, a directive, an attachment, or an attribute whose name is not exactly `onerror`, `failed` or `pending` (names are case-sensitive: `onError` is invalid).
- [[req:svelte-boundary.invalid-attribute-value]] It is a compile error with code `svelte_boundary_invalid_attribute_value` if an attribute of a boundary has no value, a text value, or a value with more than one chunk. Only a single expression, unquoted or quoted (`onerror={f}`, `onerror="{f}"`, `{onerror}`), is allowed.
- [[req:svelte-boundary.attributes-ok]] A boundary whose attributes are `onerror`, `failed` and `pending`, each with a single expression value, MUST be accepted, as MUST a boundary without attributes.

Two attributes with the same name are rejected with `attribute_duplicate` ([[ref:sec-attributes-early-errors]]); two direct child snippets with the same name are rejected with `declaration_duplicate` ([[ref:sec-snippet-block]]).

## Runtime semantics: client {#sec-svelte-boundary-client}

A boundary is **able to handle errors** if its `onerror` or its `failed` property is not undefined or null at the time an error reaches it. The attribute expressions are evaluated in the scope that encloses the boundary; when they depend on state, the current value is read each time the property is used.

### CreateBoundary ( boundary, anchor ) {#sec-createboundary}

```algorithm
CreateBoundary(boundary, anchor)
1. Let parent be the boundary of the effect that is active, if any.
2. Let b be a new boundary record for boundary, with [[Parent]] parent, whose [[TransformError]] is the `transformError` of the closest enclosing boundary record (for the root boundary created by `mount` or `hydrate`, the `transformError` option, [[ref:sec-ssr]]).
3. Perform CreateEffect(block, a closure that, when first run, performs CreateBoundaryContent(b) ([[ref:sec-createboundarycontent]]); an exception thrown synchronously while the content is created is passed to BoundaryHandleError(b, exception)).
4. Return unused.
```

Every effect created inside the content is a descendant of the boundary's effect, so that InvokeErrorBoundary ([[ref:sec-invokeerrorboundary]]) finds the boundary.

### BoundaryHandleError ( b, error ) {#sec-boundaryhandleerror}

BoundaryHandleError is the operation that InvokeErrorBoundary calls "the boundary handles error". It completes normally if the boundary takes the error, and throws otherwise.

```algorithm
BoundaryHandleError(b, error)
1. If b is not able to handle errors, throw error.
2. Destroy the effects of the content, of the pending snippet and of the failed snippet of b, if they exist; their DOM nodes are removed, without outro transitions, and their teardown functions run.
3. Queue a boundary task (see below) that performs the following steps:
   a. If b has been destroyed, return.
   b. Let result be Completion(Call(b.[[TransformError]], undefined, « error »)).
   c. If result is an abrupt completion, perform InvokeErrorBoundary(result's value, the parent of b's effect) and return.
   d. If result's value is a thenable, wait for it to settle; if it is rejected with reason r, perform InvokeErrorBoundary(r, the parent of b's effect) and return. Otherwise set result to its fulfillment value.
   e. Perform BoundaryFail(b, result).
4. Return unused.
```

### BoundaryFail ( b, value ) {#sec-boundaryfail}

```algorithm
BoundaryFail(b, value)
1. If b has been destroyed, return unused.
2. Let reset be a new reset function for b (see below).
3. Let onerror be the current value of the `onerror` property of b.
4. If onerror is not undefined or null, then
   a. Let result be Completion(Call(onerror, undefined, « value, reset »)).
   b. If result is an abrupt completion, perform InvokeErrorBoundary(result's value, the parent of b's effect).
5. If b has been destroyed, return unused.
6. Let failed be the current value of the `failed` property of b.
7. If failed is not undefined or null, then
   a. Create a branch effect whose boundary is b, that renders the snippet failed before the anchor of b with the arguments value and reset (as `{@render failed(value, reset)}` would, [[ref:sec-render-tag]]).
   b. If an exception e is thrown synchronously while creating that branch, perform InvokeErrorBoundary(e, the parent of b's effect).
8. Return unused.
```

A **boundary task** is run, in the order queued, before the next Flush ([[ref:sec-flush]]) returns, or in a microtask, whichever comes first. Errors thrown inside the failed snippet after it has been created (for example by an effect in it) are handled by b again.

The **reset function** of a boundary, when called, performs:

1. If b has been destroyed, return.
2. If this reset function has been called before, emit the warning `svelte_boundary_reset_noop` and return.
3. Mark this reset function as called.
4. If the call happens while the `onerror` handler that received this function is running, throw a runtime error with code `svelte_boundary_reset_onerror`.
5. If the failed snippet of b is rendered, remove it (running its outro transitions).
6. Perform CreateBoundaryContent(b) again, with b's effect active: the content is created anew.

The reset function takes no arguments and returns undefined.

### Requirements {#sec-svelte-boundary-client-requirements}

- [[req:svelte-boundary.content]] A boundary MUST render its content in place, as a fragment would, when no error occurs.
- [[req:svelte-boundary.catch.render]] An exception thrown while the content of a boundary is created (by a template expression, by a block, by the script of a component instantiated in the content, or by a nested element) MUST be handled by the nearest enclosing boundary that is able to handle errors, instead of propagating out of `mount`.
- [[req:svelte-boundary.catch.update]] An exception thrown by the re-evaluation of a template expression or a block in the content of a boundary, after the content was created, MUST be handled by the boundary.
- [[req:svelte-boundary.catch.effect]] An exception thrown by an effect (`$effect`, `$effect.pre`) created in the content of a boundary MUST be handled by the boundary.
- [[req:svelte-boundary.not-caught]] An exception thrown outside the rendering process, such as by an event handler or by a callback scheduled with `setTimeout`, MUST NOT be handled by a boundary: it propagates as it would without the boundary, and the content of the boundary is left unchanged.
- [[req:svelte-boundary.remove-content]] When a boundary handles an exception, its content MUST be removed from the DOM, and the teardown functions of the effects of the content MUST run, before `onerror` is called.
- [[req:svelte-boundary.onerror]] When a boundary handles an exception, its `onerror` function, if any, MUST be called with two arguments: the exception (after the transformation of [[ref:svelte-boundary.transform-error]]) and the reset function of the boundary.
- [[req:svelte-boundary.failed]] When a boundary handles an exception and has a `failed` snippet, that snippet MUST be rendered in place of the content, with the exception and the reset function as arguments, after `onerror` has been called.
- [[req:svelte-boundary.timing]] On the client, `onerror` and the rendering of the `failed` snippet MUST happen before the next `flushSync()` returns, or in a microtask, whichever comes first, after the exception was thrown; they MUST NOT happen synchronously during the throw.
- [[req:svelte-boundary.onerror-only]] A boundary with an `onerror` function and no `failed` snippet MUST handle the exception: the content is removed and nothing is rendered in its place.
- [[req:svelte-boundary.no-handler]] A boundary that has neither `onerror` nor `failed` MUST NOT handle exceptions: they propagate to the next enclosing boundary or, if there is none, to the caller of `mount` (or of `flushSync()`, [[ref:sec-reactivity-errors]]).
- [[req:svelte-boundary.nested]] An exception MUST be handled by the innermost enclosing boundary that is able to handle errors; outer boundaries are not affected.
- [[req:svelte-boundary.onerror-throws]] If `onerror` throws, the exception it throws MUST be handled by the next enclosing boundary that is able to handle errors (or propagate if there is none), and the `failed` snippet of the boundary whose `onerror` threw MUST NOT be rendered if that next boundary removes it.
- [[req:svelte-boundary.failed-throws]] An exception thrown synchronously while the `failed` snippet is rendered MUST be handled by the next enclosing boundary, not by the boundary itself.
- [[req:svelte-boundary.reset]] Calling the reset function MUST remove the `failed` snippet and create the content of the boundary anew, as when the boundary was first created.
- [[req:svelte-boundary.reset-again]] If the content created by a reset throws again, the boundary MUST handle the new exception as the first one, with a new reset function.
- [[req:svelte-boundary.reset-noop]] Calling the same reset function a second time MUST do nothing except emit the runtime warning `svelte_boundary_reset_noop`. The warning is emitted in development and in production mode.
- [[req:svelte-boundary.reset-onerror]] Calling the reset function synchronously from within the `onerror` call that received it MUST throw a runtime error with code `svelte_boundary_reset_onerror`, in development and in production mode. Like any exception thrown by `onerror`, it is handled by the next enclosing boundary or propagates; the boundary's content is not recreated.
- [[req:svelte-boundary.reset-destroyed]] Calling the reset function after the boundary has been destroyed MUST do nothing.
- [[req:svelte-boundary.transform-error]] When the application was mounted or hydrated with a `transformError` option ([[ref:sec-ssr]]), the value passed to `onerror` and to the `failed` snippet MUST be the result of calling `transformError` with the exception; if that result is a thenable, its fulfillment value is used once it is fulfilled.
- [[req:svelte-boundary.pending-sync]] Outside async mode ([[ref:sec-async-enabling]]), the `pending` snippet of a boundary MUST NOT be rendered on the client when the boundary is created; the content is rendered instead.

The use of the `pending` snippet in async mode is specified by [[ref:sec-async-pending]].

## Runtime semantics: server {#sec-svelte-boundary-server}

A boundary does not catch exceptions during server rendering unless it has a `failed` snippet and the `transformError` option of `render` handles the exception ([[ref:sec-ssr]]).

- [[req:svelte-boundary.server.content]] Server rendering of a boundary without a `pending` property MUST output the HTML of its content.
- [[req:svelte-boundary.server.no-failed]] If an exception is thrown while the content of a boundary that has no `failed` snippet is server-rendered, the exception MUST propagate out of `render` (whatever the boundary's `onerror`).
- [[req:svelte-boundary.server.default-rethrow]] If `render` is called without a `transformError` option, an exception thrown in the content of a boundary with a `failed` snippet MUST propagate out of `render`.
- [[req:svelte-boundary.server.failed]] If `render` is called with a `transformError` function and an exception is thrown in the content of a boundary with a `failed` snippet, the output of the content MUST be discarded and the `failed` snippet MUST be rendered in its place, with the value returned by `transformError` as its first argument and a function that does nothing as its second argument. `onerror` MUST NOT be called on the server.
- [[req:svelte-boundary.server.pending]] Server rendering of a boundary that has a `pending` snippet MUST output the `pending` snippet instead of the content, also outside async mode; the content is not evaluated ([[ref:async.ssr.pending]]).

## Runtime semantics: hydration {#sec-svelte-boundary-hydration}

- [[req:svelte-boundary.hydrate.pending]] When the server rendered the `pending` snippet of a boundary, hydration MUST hydrate the `pending` snippet and then, before the next `flushSync()` returns or in a microtask, create the content and replace the `pending` snippet with it once the content has no pending async work ([[ref:async.hydrate.pending]]).

When the server rendered the `failed` snippet of a boundary (because of `transformError`), the server output contains the value returned by `transformError`, serialized with `JSON.stringify`; hydration hydrates the `failed` snippet with the value obtained by `JSON.parse` of that serialization and a working reset function, and calls `onerror` with the same arguments in a microtask. The serialization format is implementation-defined (Annex E).

> NOTE: The value returned by `transformError` must therefore be serializable with `JSON.stringify` for hydration to reproduce the `failed` snippet faithfully.
