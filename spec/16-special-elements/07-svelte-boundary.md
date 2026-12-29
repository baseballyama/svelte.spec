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

> NOTE: In server rendering, the reference implementation uses the `pending` attribute rather than the `pending` snippet when both are present, while it uses the `failed` snippet over the `failed` attribute and the client uses the snippet in both cases. This is a defect: hydration applies the `pending` snippet to the output of the `pending` attribute, and the same code path calls a `pending` attribute that is nullish although a `pending` snippet is present, so that server rendering `<svelte:boundary pending={null}>` with a `pending` snippet throws a TypeError, which would be a defect whichever of the two wins (test `16-special-elements/boundary-pending-nullish-attribute-snippet-server`). The code path was last changed for the nullish attribute by sveltejs/svelte#16855 (commit 499973454af1081e19d7eaae87658f3b76d3d091), which did not handle the case where both are present; the `failed` property, for which the snippet is used, was added to this code by sveltejs/svelte#17672 (commit 2661513cd3ca959049b1b6a42ce24cca8f85b141). [[ref:svelte-boundary.snippet-wins]] specifies the intended behavior.

## Static semantics: early errors {#sec-svelte-boundary-early-errors}

- [[req:svelte-boundary.invalid-attribute]] It is a compile error with code `svelte_boundary_invalid_attribute` if a boundary has a spread attribute, a directive, an attachment, or an attribute whose name is not exactly `onerror`, `failed` or `pending` (names are case-sensitive: `onError` is invalid).
- [[req:svelte-boundary.invalid-attribute-value]] It is a compile error with code `svelte_boundary_invalid_attribute_value` if an attribute of a boundary has no value, a text value, or a value with more than one chunk. Only a single expression, unquoted or quoted (`onerror={f}`, `onerror="{f}"`, `{onerror}`), is allowed.
- [[req:svelte-boundary.attributes-ok]] A boundary whose attributes are `onerror`, `failed` and `pending`, each with a single expression value, MUST be accepted, as MUST a boundary without attributes.

Two attributes with the same name are rejected with `attribute_duplicate` ([[ref:sec-attributes-early-errors]]); two direct child snippets with the same name are rejected with `declaration_duplicate` ([[ref:sec-snippet-block]]).

## Runtime semantics: client {#sec-svelte-boundary-client}

A boundary is **able to handle errors** if ToBoolean of the current value of its `onerror` property or of its `failed` property is true at the time an error reaches it. The attribute expressions are evaluated in the scope that encloses the boundary; when they depend on state, the current value is read each time the property is used.

- [[req:svelte-boundary.able]] A boundary whose `onerror` and `failed` properties are both falsy (for example `failed={false}` and `onerror={0}`, not only undefined or null) MUST NOT handle exceptions; a boundary with a truthy `onerror` or a truthy `failed` property MUST handle them.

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
2. If async mode is enabled ([[ref:sec-async-enabling]]) and the current batch is a fork ([[ref:sec-fork]]), then
   a. Skip the effects of the content, of the pending snippet and of the failed snippet of b in that fork: they are not run while the fork is computed.
   b. Register a callback that runs when the fork is committed and performs: if b has not been destroyed, perform BoundaryHandleErrorNow(b, error). The callback is not run if the fork is discarded.
   c. Return unused.
3. Perform BoundaryHandleErrorNow(b, error).
4. Return unused.
```

### BoundaryHandleErrorNow ( b, error ) {#sec-boundaryhandleerrornow}

```algorithm
BoundaryHandleErrorNow(b, error)
1. Destroy the effects of the content (of every content, if reset functions have created it more than once, see [[ref:sec-boundaryfail]]), of the pending snippet and of the failed snippet of b, if they exist; their DOM nodes are removed, without outro transitions, and their teardown functions run.
2. Let failed be the current value of the `failed` property of b.
3. Queue a boundary task (see below) that performs the following steps:
   a. If b has been destroyed, return.
   b. Let result be Completion(Call(b.[[TransformError]], undefined, « error »)).
   c. If result is an abrupt completion, perform ? InvokeErrorBoundary(result's value, the parent of b's effect) and return.
   d. If result's value is a thenable, wait for it to settle; if it is rejected with reason r, perform ? InvokeErrorBoundary(r, the parent of b's effect) and return. Otherwise set result to its fulfillment value.
   e. Perform ? BoundaryFail(b, result, failed).
4. Return unused.
```

The `failed` property is read once, in step 2, when the boundary takes the error: before `transformError` and `onerror` run. A change that `onerror` makes to the value of the `failed` attribute expression does not change which snippet (if any) BoundaryFail renders.

> NOTE: In the reference implementation, the read of step 2 happens while the boundary's own effect is the active reaction when the exception was thrown while the content was being created. The boundary's effect then depends on the state read by the `failed` attribute expression, and if `onerror` changes that state, the boundary's content is created again (and, if it throws again, the error is handled again and `onerror` is called again). Whether this happens is implementation-defined (Annex E).

### BoundaryFail ( b, value ) {#sec-boundaryfail}

```algorithm
BoundaryFail(b, value, failed)
1. If b has been destroyed, return unused.
2. Let reset be a new reset function for b (see below).
3. Let onerror be the current value of the `onerror` property of b.
4. If onerror is not undefined or null, then
   a. Let result be Completion(Call(onerror, undefined, « value, reset »)). While this call runs, reset is **in its onerror call**; it no longer is once the call completes, normally or abruptly.
   b. If result is an abrupt completion, perform ? InvokeErrorBoundary(result's value, the parent of b's effect).
5. If b has been destroyed, return unused.
6. If ToBoolean(failed) is true, then
   a. Create a branch effect whose boundary is b, that renders the snippet failed before the anchor of b with the arguments value and reset (as `{@render failed(value, reset)}` would, [[ref:sec-render-tag]]).
   b. If an exception e is thrown synchronously while creating that branch, perform ? InvokeErrorBoundary(e, the parent of b's effect).
7. Return unused.
```

In step 4b, when no enclosing boundary handles the exception thrown by `onerror`, InvokeErrorBoundary throws it: BoundaryFail ends without rendering the failed snippet, and the exception propagates out of the boundary task (out of the Flush that runs it, or as an uncaught exception of the microtask). An `onerror` that is neither nullish nor callable makes step 4a throw a TypeError, which is handled in the same way. This includes falsy values: with `onerror={false}` or `onerror={0}`, a boundary is able to handle errors only if its `failed` property is truthy ([[ref:svelte-boundary.able]]), and when it then handles an exception, the TypeError goes to the next enclosing boundary and the failed snippet is not rendered.

A **boundary task** is run, in the order queued, before the next Flush ([[ref:sec-flush]]) returns, or in a microtask, whichever comes first. When an exception propagates out of a boundary task, the tasks queued after it stay queued: they run before the next Flush returns, or in a microtask.

> NOTE: The reference drops the tasks that were queued after one that throws. Their boundaries have already removed their content, and never call `onerror` or render their `failed` snippet. This is a defect ([[ref:sec-annex-f-boundary-task-lost]]); the test `16-special-elements/boundary-task-after-onerror-throws` is an expected failure.

A call of a reset function of b that b received for an earlier exception does not cancel a boundary task of b that is in progress, for example while the thenable that `transformError` returned is pending. The reset function creates the content of b anew (see below); when the task goes on, BoundaryFail calls `onerror` and renders the failed snippet before the anchor of b, after that new content, which stays in the document. In [[ref:svelte-boundary.remove-content]] and [[ref:svelte-boundary.failed]], the content that a boundary removes and replaces is therefore what it showed when it took the exception. Whether the reset is to cancel the task instead is an open question ([[ref:sec-annex-f-unclear]]).

Because the branch effect of the failed snippet has b as its boundary, exceptions thrown inside the failed snippet after it has been created (for example by an effect in it, or by an update of one of its template expressions) are handled by b again: the failed snippet is destroyed, `onerror` is called again, and the failed snippet is rendered anew.

The **reset function** of a boundary, when called, performs:

1. If b has been destroyed or is being destroyed, return.
2. If this reset function has been called before, emit the warning `svelte_boundary_reset_noop` and return.
3. Mark this reset function as called.
4. If this reset function is in its onerror call (see BoundaryFail step 4a), throw a runtime error with code `svelte_boundary_reset_onerror`.
5. If the failed snippet of b is rendered, remove it (running its outro transitions).
6. Perform CreateBoundaryContent(b) again, with b's effect active: the content is created anew.

The reset function takes no arguments and returns undefined.

Step 6 does not remove content that b already shows. When a boundary has given reset functions for two exceptions, for example because its failed snippet threw in an update, and the program calls both, the second call creates the content again next to the first, which stays in the document. BoundaryHandleErrorNow step 1 destroys both. Whether the second call is to replace the content or to do nothing instead is an open question ([[ref:sec-annex-f-unclear]]).

> NOTE: The reference forgets the older content in this state: an exception that the boundary handles later removes only the content that was created last, and the older one stays in the document next to the failed snippet. This is a defect ([[ref:sec-annex-f-boundary-content-twice]]); the test `16-special-elements/boundary-exception-content-twice` is an expected failure.

> NOTE: The reference implementation sets its "in its onerror call" flag before calling `onerror` and clears it only when `onerror` returns normally. When `onerror` throws and the boundary survives (no enclosing boundary destroys it), a reset function saved from that call throws `svelte_boundary_reset_onerror` whenever it is called later, and the content is not recreated. This is a defect, introduced with the check in sveltejs/svelte#16171 (commit 9e1e7139fb406e6ac94cf5fda99d04e6642aa522): the documentation of the error says that it is thrown when reset is called synchronously by `onerror`, "while an error is still being handled", and that `reset()` is typically called later, once the error has been resolved; [[ref:svelte-boundary.reset-after-onerror-throws]] specifies the intended behavior.

### Requirements {#sec-svelte-boundary-client-requirements}

- [[req:svelte-boundary.content]] A boundary MUST render its content in place, as a fragment would, when no error occurs.
- [[req:svelte-boundary.catch.render]] An exception thrown while the content of a boundary is created (by a template expression, by a block, by the script of a component instantiated in the content, or by a nested element) MUST be handled by the nearest enclosing boundary that is able to handle errors, instead of propagating out of `mount`.
- [[req:svelte-boundary.catch.update]] An exception thrown by the re-evaluation of a template expression or a block in the content of a boundary, after the content was created, MUST be handled by the boundary, except as [[ref:svelte-boundary.catch.update-outside-derived]] specifies for a derived owned outside the content. A `pending` snippet is not content of its own boundary: an exception thrown by an update of it, after it was rendered, MUST be handled by the next enclosing boundary that is able to handle errors, whereas an exception thrown synchronously while it is first rendered, by `mount` or by hydration, is handled by its own boundary ([[ref:sec-createboundary]] step 3).
- [[req:svelte-boundary.catch.update-outside-derived]] An exception thrown by a derived whose owner is not inside the content of the boundary (for example a derived declared in the script of the component that contains the boundary) is handled as [[ref:sec-reactivity-errors]] specifies for that derived: HandleError ([[ref:sec-handleerror]]) passes it to the nearest boundary among the ancestors of the derived's owner. When the derived throws while the runtime checks whether a reaction of the content must re-run ([[ref:reactivity.derived.evaluated-by-dependents]]), the exception MUST therefore NOT be handled by the boundary unless the boundary is also an ancestor of the derived's owner; with no such boundary it propagates out of the flush. When no boundary among the ancestors of the derived's owner handles the exception and the reaction is already known to be dirty (because a dependency it reads before the derived changed), the reaction runs, the derived throws inside its function, and the boundary handles the exception as [[ref:svelte-boundary.catch.update]] requires.

> NOTE: The reference's own tests assert both outcomes (`error-boundary-12` for the first, `error-boundary-19` and `error-boundary-30` for the second). sveltejs/svelte#16091 (commit 2d2772a4a15fbafcb101f55458ac6486f7853fd2), titled "invoke parent boundary of deriveds that throw", changed `error-boundary-12` from "the boundary shows its failed snippet" to "the exception propagates out of `flushSync`", and its description says that a boundary must not handle the exception of a derived declared outside it "based on where a value happens to be read first".

- [[req:svelte-boundary.catch.effect]] An exception thrown by an effect (`$effect`, `$effect.pre`) created in the content of a boundary MUST be handled by the boundary.
- [[req:svelte-boundary.not-caught]] An exception thrown outside the rendering process, such as by an event handler or by a callback scheduled with `setTimeout`, MUST NOT be handled by a boundary: it propagates as it would without the boundary, and the content of the boundary is left unchanged.
- [[req:svelte-boundary.remove-content]] When a boundary handles an exception, its content MUST be removed from the DOM, and the teardown functions of the effects of the content MUST run, before `onerror` is called.
- [[req:svelte-boundary.onerror]] When a boundary handles an exception, its `onerror` function, if any, MUST be called with two arguments: the exception (after the transformation of [[ref:svelte-boundary.transform-error]]) and the reset function of the boundary.
- [[req:svelte-boundary.failed]] When a boundary handles an exception and has a `failed` snippet, that snippet MUST be rendered in place of the content, with the exception and the reset function as arguments, after `onerror` has been called, unless that call throws ([[ref:svelte-boundary.onerror-throws]]) or destroys the boundary ([[ref:svelte-boundary.destroyed-before-handled]]).
- [[req:svelte-boundary.timing]] On the client, `onerror` and the rendering of the `failed` snippet MUST happen before the next `flushSync()` returns, or in a microtask, whichever comes first, after the exception was thrown; they MUST NOT happen synchronously during the throw.
- [[req:svelte-boundary.onerror-only]] A boundary with an `onerror` function and no `failed` snippet MUST handle the exception: the content is removed and nothing is rendered in its place.
- [[req:svelte-boundary.no-handler]] A boundary that has neither `onerror` nor `failed` MUST NOT handle exceptions: they propagate to the next enclosing boundary or, if there is none, to the caller of `mount` (or of `flushSync()`, [[ref:sec-reactivity-errors]]).
- [[req:svelte-boundary.no-handler-update]] When an exception thrown by an update of the content of a boundary that has neither `onerror` nor `failed` propagates (out of `flushSync()`, for example), the content of the boundary MUST NOT be removed: it stays in the DOM as it was before the failing update.
- [[req:svelte-boundary.nested]] An exception MUST be handled by the innermost enclosing boundary that is able to handle errors; outer boundaries are not affected.
- [[req:svelte-boundary.onerror-throws]] If calling `onerror` throws, also because its value is neither undefined, null nor callable, the exception MUST be handled by the next enclosing boundary that is able to handle errors, or propagate if there is none; in both cases the `failed` snippet of the boundary whose `onerror` threw MUST NOT be rendered. If the call has also destroyed the parent of the boundary's effect, for example with `unmount`, the exception is discarded instead (step 1 of [[ref:sec-invokeerrorboundary]]): no boundary handles it and it does not propagate.
- [[req:svelte-boundary.failed-read]] The `failed` property MUST be read when the boundary takes the exception, before `transformError` and `onerror` are called: a change that `onerror` makes to a non-reactive value used by the `failed` attribute expression has no effect on what is rendered.
- [[req:svelte-boundary.failed-falsy]] When a boundary handles an exception and its `failed` property is falsy (for example `failed={false}`), nothing MUST be rendered in place of the content; `onerror` is still called.
- [[req:svelte-boundary.failed-throws]] An exception thrown synchronously while the `failed` snippet is rendered MUST be handled by the next enclosing boundary, not by the boundary itself. This includes an exception thrown by the first run of a `$effect.pre` of a component instantiated in the snippet, which runs while the component is initialized ([[ref:effect.pre.init]]); a later run of it belongs to [[ref:svelte-boundary.failed-effect-error]].
- [[req:svelte-boundary.failed-effect-error]] An exception thrown inside the `failed` snippet after it has been rendered (by an effect or a template update in it) MUST be handled by the same boundary again: `onerror` is called again and the `failed` snippet is rendered anew. This includes a `failed` snippet that was hydrated from the server output ([[ref:svelte-boundary.hydrate.failed]]).
- [[req:svelte-boundary.reset]] Calling the reset function MUST remove the `failed` snippet and create the content of the boundary anew, as when the boundary was first created.
- [[req:svelte-boundary.reset-again]] If the content created by a reset throws again, the boundary MUST handle the new exception as the first one, with a new reset function.
- [[req:svelte-boundary.reset-noop]] Calling the same reset function a second time MUST do nothing except emit the runtime warning `svelte_boundary_reset_noop`. The warning is emitted in development and in production mode.
- [[req:svelte-boundary.reset-onerror]] Calling the reset function synchronously from within the `onerror` call that received it MUST throw a runtime error with code `svelte_boundary_reset_onerror`, in development and in production mode. Like any exception thrown by `onerror`, it is handled by the next enclosing boundary or propagates; the boundary's content is not recreated.
- [[req:svelte-boundary.reset-after-onerror-throws]] A reset function MUST NOT throw `svelte_boundary_reset_onerror` when it is called after the `onerror` call that received it has completed, even if that call threw: if the boundary has not been destroyed, the reset function recreates the content.
- [[req:svelte-boundary.reset-destroyed]] Calling the reset function after the boundary has been destroyed, or while it is being destroyed (for example from a teardown function or an action's `destroy` in the `failed` snippet, which run during the destruction of the boundary), MUST do nothing: the content is not created again and no warning is emitted. A boundary is being destroyed from the moment the destruction reaches its effect. Whether a call that a teardown function makes earlier in the same destruction, before it has reached the boundary, does nothing too is implementation-defined (Annex E).
- [[req:svelte-boundary.destroyed-before-handled]] If a boundary is destroyed after it took an exception but before its boundary task has completed (for example while the thenable returned by `transformError` is pending), `onerror` MUST NOT be called and the `failed` snippet MUST NOT be rendered for that exception (steps 3a of [[ref:sec-boundaryhandleerrornow]] and 1 and 5 of [[ref:sec-boundaryfail]]).
- [[req:svelte-boundary.transform-error]] When the application was mounted or hydrated with a `transformError` option ([[ref:sec-ssr]]), the value passed to `onerror` and to the `failed` snippet MUST be the result of calling `transformError` with the exception; if that result is a thenable, its fulfillment value is used once it is fulfilled.
- [[req:svelte-boundary.transform-error-throws]] If `transformError` throws when a boundary handles an exception (step 3c of [[ref:sec-boundaryhandleerrornow]]), the exception it throws MUST be handled by the next enclosing boundary that is able to handle errors (which applies `transformError` to it in turn), or propagate if there is none; the `onerror` function and the `failed` snippet of the boundary MUST NOT be called or rendered.
- [[req:svelte-boundary.transform-error-rejects]] If `transformError` returns a thenable that is rejected (step 3d of [[ref:sec-boundaryhandleerrornow]]), the rejection reason MUST be handled in the same way as an exception thrown by `transformError` ([[ref:svelte-boundary.transform-error-throws]]).
- [[req:svelte-boundary.fork-deferred]] In async mode, an exception that reaches a boundary while the current batch is a fork that has not been committed MUST NOT be handled while the fork is pending: the content stays as it is and `onerror` is not called. If the fork is committed, the exception MUST then be handled; if the fork is discarded, it MUST NOT be handled.
- [[req:svelte-boundary.pending-sync]] Outside async mode ([[ref:sec-async-enabling]]), the `pending` snippet of a boundary MUST NOT be rendered on the client when the boundary is created; the content is rendered instead.

The use of the `pending` snippet in async mode is specified by [[ref:sec-async-pending]].

## Runtime semantics: server {#sec-svelte-boundary-server}

On the server, a boundary takes part in error handling only if its `failed` property is truthy; `onerror` is never called on the server. A boundary whose `failed` property is falsy behaves, for error handling, as if its content were not inside a boundary: an exception thrown in its content goes to the nearest enclosing boundary with a truthy `failed` property. An exception is caught by such a boundary only when the `transformError` option of `render` ([[ref:sec-ssr]]) is given.

When an exception reaches a boundary with a truthy `failed` property during server rendering, the boundary performs:

1. If `render` was called without a `transformError` option, rethrow the exception: it goes to the next enclosing boundary, which rethrows it in the same way, and so out of `render`.
2. Let result be Completion(Call(transformError, undefined, « exception »)). If result is an abrupt completion, its exception goes to the next enclosing boundary with a truthy `failed` property, which performs these steps for it (so `transformError` is called with it in turn), or out of `render` if there is none.
3. Discard everything that the content of the boundary added to the output: its body HTML, and the head content (including `title` elements) added by components rendered in it.
4. If the exception was thrown by asynchronous content of the boundary (content that is still pending after it was first evaluated, in asynchronous rendering, [[ref:sec-async-enabling]]), wait for result's value as an `await` expression does (any thenable is unwrapped) and set result to its fulfillment value. Otherwise, if result's value is a Promise (an object for which `instanceof Promise` is true; other thenables are used as values), then: in synchronous rendering, throw a runtime error with code `await_invalid`; in asynchronous rendering, wait for it and set result to its fulfillment value. A rejection reason, and the `await_invalid` error, go to the next enclosing boundary or out of `render`, as in step 2.
5. Render the `failed` snippet in place of the content, with the arguments result and a function that does nothing and returns undefined. An exception thrown while the `failed` snippet is rendered goes to the next enclosing boundary.

- [[req:svelte-boundary.server.content]] Server rendering of a boundary without a `pending` property MUST output the HTML of its content.
- [[req:svelte-boundary.server.no-failed]] If an exception is thrown while the content of a boundary whose `failed` property is falsy is server-rendered, the exception MUST propagate to the nearest enclosing boundary with a truthy `failed` property, or out of `render` if there is none (whatever the boundary's `onerror`).
- [[req:svelte-boundary.server.nested]] If `render` is called with a `transformError` function and an exception is thrown in the content of an inner boundary without a `failed` property that is inside an outer boundary with a `failed` snippet, the outer boundary's `failed` snippet MUST be rendered in place of the outer boundary's content.
- [[req:svelte-boundary.server.default-rethrow]] If `render` is called without a `transformError` option, an exception thrown in the content of a boundary with a `failed` snippet MUST propagate out of `render`.
- [[req:svelte-boundary.server.failed]] If `render` is called with a `transformError` function and an exception is thrown in the content of a boundary with a `failed` snippet or a truthy `failed` attribute, the output of the content MUST be discarded and the `failed` snippet MUST be rendered in its place, with the value returned by `transformError` as its first argument and a function that does nothing as its second argument. `onerror` MUST NOT be called on the server.
- [[req:svelte-boundary.server.failed-head]] When the `failed` snippet replaces the content of a boundary on the server, no head content produced by the content (including `title` elements and the `svelte:head` content of components rendered in it) MUST be part of the head of the result.
- [[req:svelte-boundary.server.failed-throws]] An exception thrown while a boundary renders its `failed` snippet on the server MUST be handled by the next enclosing boundary with a truthy `failed` property (or propagate out of `render` if there is none), not by the boundary itself.
- [[req:svelte-boundary.server.transform-throws]] An exception thrown by `transformError` during server rendering, and the rejection reason of a thenable returned by it that asynchronous rendering waits for, MUST be handled by the next enclosing boundary with a truthy `failed` property (which applies `transformError` to it in turn), or propagate out of `render` if there is none, as on the client ([[ref:svelte-boundary.transform-error-throws]]); the `failed` snippet of the boundary MUST NOT be rendered.
- [[req:svelte-boundary.server.transform-promise]] If `transformError` returns a Promise during server rendering, asynchronous rendering MUST wait for it and pass its fulfillment value to the `failed` snippet; synchronous rendering MUST throw a runtime error with code `await_invalid`. That error is handled like an exception thrown by `transformError` ([[ref:svelte-boundary.server.transform-throws]]). A thenable that is not a Promise MUST be passed to the `failed` snippet as is, except for an exception thrown by asynchronous content of the boundary, for which asynchronous rendering MUST wait for any thenable as an `await` expression does (step 4).
- [[req:svelte-boundary.server.pending]] Server rendering of a boundary that has a `pending` snippet MUST output the `pending` snippet instead of the content, also outside async mode; the content is not evaluated ([[ref:async.ssr.pending]]).
- [[req:svelte-boundary.server.pending-nullish]] A `pending` attribute whose value is undefined or null gives the boundary no `pending` property: server rendering MUST output the content.

## Runtime semantics: hydration {#sec-svelte-boundary-hydration}

- [[req:svelte-boundary.hydrate.pending]] When the server rendered the `pending` snippet of a boundary, hydration MUST hydrate the `pending` snippet and then, before the next `flushSync()` returns or in a microtask, create the content and replace the `pending` snippet with it once the content has no pending async work ([[ref:async.hydrate.pending]]).

When the server rendered the `failed` snippet of a boundary (because of `transformError`, [[ref:svelte-boundary.server.failed]]), the server output contains the value returned by `transformError`, serialized with `JSON.stringify`. How it is serialized and found is implementation-defined (Annex E). Let value be the result of `JSON.parse` of that serialization, that is, `JSON.parse(JSON.stringify(v))` where v is the value returned by `transformError` on the server. When `JSON.stringify(v)` does not return a String (v is undefined, a function or a symbol, or it throws), what server rendering does is implementation-defined ([[ref:sec-annex-e-special-elements-list]]).

- [[req:svelte-boundary.server.failed-serialization]] The serialization of the value returned by `transformError` MUST NOT change how the rest of the server output is parsed: a value that contains comment delimiters (such as `-->`, `--!>` or `<!--`) or markup MUST NOT end a comment early or inject elements, and hydration MUST receive value as defined above (which is v itself only when `JSON.stringify` serializes v faithfully).
- [[req:svelte-boundary.hydrate.failed]] When the server rendered the `failed` snippet of a boundary, hydration MUST hydrate the server-rendered `failed` snippet (its DOM nodes are reused, not created anew) with the arguments value and a reset function of the boundary, and MUST NOT evaluate the content of the boundary.
- [[req:svelte-boundary.hydrate.failed-onerror]] In that case, the `onerror` function of the boundary, if any, MUST be called once with value and the same reset function, unless the boundary is destroyed before that call, for example by `unmount` or because an enclosing boundary handles an exception; `onerror` MUST NOT be called then. The call MUST NOT happen before `hydrate` returns; it happens before the next `flushSync()` returns, or in a microtask, whichever comes first.
- [[req:svelte-boundary.hydrate.failed-reset]] Calling that reset function MUST remove the `failed` snippet and create the content of the boundary, as [[ref:svelte-boundary.reset]] specifies.

- [[req:svelte-boundary.hydrate.mismatch]] A hydration failure raised because of a hydration mismatch ([[ref:sec-hydration-mismatch]]) while the content of a boundary is hydrated MUST NOT be handled by the boundary or by any enclosing boundary, even one that is able to handle errors: `onerror` is not called, no `failed` snippet is rendered, and the failure reaches `hydrate`, which recovers by mounting the component or throws ([[ref:api.hydrate.mismatch-recover]], [[ref:api.hydrate.mismatch-no-recover]]). After a recovery, the content of the boundary is shown as created by the client. A user exception thrown while the content is hydrated is handled by the boundary like any exception thrown while the content is created ([[ref:svelte-boundary.catch.render]]).

Which structural differences are detected as a hydration mismatch is implementation-defined ([[ref:sec-hydration-mismatch]]); a difference that the implementation repairs is not a hydration failure, and the boundary does not handle it either.

> NOTE: In the reference implementation (5.59.2), when an if, each or await block or a dynamic component in the content of a boundary does not match the server output during hydration and the content that the client creates instead throws, the boundary leaves the server-rendered nodes of its content that follow that block in the document, next to the `failed` snippet, and the rest of the component is not hydrated (test `16-special-elements/boundary-hydrate-client-error-after-mismatch`). This contradicts [[ref:svelte-boundary.remove-content]]; it was fixed after that release by sveltejs/svelte#19021 (commit f076077c6a07496a431e799a51dc361eda6562ab, issue sveltejs/svelte#19020), first released in svelte 5.60.0 ([[ref:sec-annex-f-boundary-hydrate-mismatch]]).

> NOTE: When the content of a boundary throws during hydration before a `svelte:head` in it has been hydrated completely, the reference implementation leaves the server-rendered nodes of that `svelte:head` in `document.head`, contrary to [[ref:svelte-boundary.remove-content]], and a reset of the boundary adds the head content a second time. This is a defect ([[ref:sec-annex-f-boundary-hydrate-head]]); the tests `16-special-elements/boundary-hydrate-error-before-head`, `boundary-hydrate-error-before-sibling-head`, `boundary-hydrate-error-in-head` and `boundary-hydrate-error-head-reset` are expected failures.

> NOTE: When the content of a boundary throws during hydration after a component or a snippet directly inside an element of the content was hydrated, the reference implementation does not handle the exception in the boundary: hydration fails, and `hydrate` mounts the component anew. This violates [[ref:svelte-boundary.catch.render]] and is a defect ([[ref:sec-annex-f-boundary-hydrate-nested-component]]); the tests `16-special-elements/boundary-hydrate-error-after-nested-component`, `16-special-elements/boundary-hydrate-error-after-nested-component-inner` and `16-special-elements/boundary-hydrate-error-after-nested-snippet` are expected failures.

> NOTE: The reference does not make its boundary the owner of what it hydrates in two cases. An exception thrown by an effect or an update of a hydrated `failed` snippet ([[ref:svelte-boundary.failed-effect-error]]), and an exception thrown while a `pending` snippet is hydrated ([[ref:svelte-boundary.catch.update]]), go to the next enclosing boundary, or propagate if there is none, although the boundary itself handles them after `mount`. These are defects ([[ref:sec-annex-f-boundary-hydrated-failed-owner]], [[ref:sec-annex-f-boundary-hydrated-pending-throws]]); the tests `16-special-elements/boundary-hydrate-failed-effect-error` and `16-special-elements/boundary-hydrate-pending-throws` are expected failures.

> NOTE: The value returned by `transformError` must therefore be serializable with `JSON.stringify` for hydration to reproduce the `failed` snippet faithfully.
