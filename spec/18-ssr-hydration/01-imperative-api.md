---
id: sec-imperative-api
title: The imperative component API
---

## Summary {#sec-imperative-api-summary}

The imperative component API consists of the following functions. A **component** is the default export of a component module ([[ref:sec-component-interface]]). Components compiled with `generate: "client"` are passed to the functions of `svelte`; components compiled with `generate: "server"` are passed to `render`.

| Function | Module | Signature | Returns | Clause |
|---|---|---|---|---|
| `mount` | `svelte` | `mount(component, options)` | the instance exports object of the root instance | [[ref:sec-mount]] |
| `hydrate` | `svelte` | `hydrate(component, options)` | the instance exports object of the root instance | [[ref:sec-api-hydrate]] |
| `unmount` | `svelte` | `unmount(exports, options?)` | a promise for undefined | [[ref:sec-unmount]] |
| `render` | `svelte/server` | `render(component, options?)` | a render result ([[ref:sec-render-result]]) | [[ref:sec-api-render]] |
| `hydratable` | `svelte` | `hydratable(key, fn)` | the value of `fn()`, or the value transferred from the server | [[ref:sec-hydratable]] |

The options of `mount` and `hydrate` are:

| Option | `mount` | `hydrate` | Meaning | Clause |
|---|---|---|---|---|
| `target` | required | required | the element, shadow root or other document fragment to render into; for `hydrate` also a document | [[ref:sec-mount]] |
| `anchor` | optional | not used | a child of `target` before which the content is inserted | [[ref:sec-mount]] |
| `props` | optional | optional | the props object of the root instance; default a new empty object | [[ref:sec-mount]] |
| `context` | optional | optional | a `Map` of context entries visible to the root instance | [[ref:sec-mount]], [[ref:sec-context]] |
| `intro` | default `true` | default `false`, also for the mount performed when hydration fails | whether intro transitions of the initial render play | [[ref:sec-transition-intro-option]], [[ref:api.hydrate.recover-intro]] |
| `events` | optional | optional | legacy component events | Annex B ([[ref:sec-annex-b-legacy]]) |
| `transformError` | optional | optional | transforms errors caught by error boundaries | [[ref:sec-svelte-boundary]] |
| `recover` | not used | default `true` | whether a failed hydration falls back to mounting | [[ref:sec-api-hydrate]] |
| `renderer` | optional | not used | a custom renderer | [[ref:sec-custom-renderers]] |

`unmount` takes an optional object whose only option is `outro` (default `false`) ([[ref:sec-unmount]]).

The options of `render` are `props`, `context`, `idPrefix`, `csp` and `transformError` ([[ref:sec-render-options]]).

## Host document {#sec-imperative-api-host-document}

The client runtime semantics of this specification, including those of `mount` and `hydrate`, are specified for a target whose node document is an [HTML document](https://dom.spec.whatwg.org/#html-document), as is the document produced by parsing a `text/html` resource. Whether the implementation supports a target in an [XML document](https://dom.spec.whatwg.org/#xml-document), such as an XHTML document served as `application/xhtml+xml`, and which DOM it produces and how it updates that DOM in one, are implementation-defined (Annex E).

> NOTE: In an XML document, the `tagName` of an element in the HTML namespace is not converted to upper case, and markup is parsed by the XML parser. The reference decides once, when its client runtime module is evaluated, whether `globalThis.document.contentType` contains `xml`; if it does, the runtime compares element names in lower case. The reference also writes the comments of its templates in a form that is well-formed XML. Its own test suite `runtime-xhtml` exercises this mode.

- [[req:api.mount.other-document]] The target of `mount` MAY be a node of an HTML document other than the global `document`, such as the document of an `iframe` or one created by `document.implementation.createHTMLDocument()`. The nodes of the instance MUST then be in the node document of the target, and the instance MUST behave as in the global document: its event handlers run, and changes of its state update its DOM. The injection of CSS into such a document is specified by [[ref:css.injected.other-document]].

## Additional requirements on mount and unmount {#sec-imperative-api-mount}

The basic behavior of `mount` and `unmount` is specified by [[ref:sec-component-mount]]. In addition:

- [[req:api.mount.throw]] If the instantiation of the root instance throws an exception (and no error boundary handles it), `mount` MUST throw that exception, and the target MUST then contain no element and no non-empty text produced by the component: its elements and the text it contains are those it had before the call. Whether an empty text node used as an anchor remains in the target is implementation-defined (Annex E).
- [[req:api.mount.throw-cleanup]] In the situation of [[ref:api.mount.throw]], the event listeners that the root instance or its descendants added to the window, the document or the `body` element (with `svelte:window`, `svelte:document` and `svelte:body`, [[ref:sec-svelte-window]], [[ref:sec-svelte-document]], [[ref:sec-svelte-body]]) before the exception MUST be removed: later events do not call them.
- [[req:api.mount.context-copy]] The `Map` given as the `context` option MUST NOT be modified by the component: `setContext` called by the root instance adds an entry that is visible to the root instance and its descendants but not to the `Map` given by the caller.
- [[req:api.mount.multiple]] Several root instances MAY be mounted in the same target. Each one MUST be independent: unmounting one of them MUST remove only its own nodes.
- [[req:api.unmount.hydrated]] `unmount` MUST accept the exports object returned by `hydrate`, and destroy the hydrated instance as it destroys a mounted one: its nodes (the adopted server-rendered nodes) are removed from the target.

## Misuse of the imperative API {#sec-imperative-api-misuse}

Components of Svelte 5 are functions, not classes, and their exports objects have no methods other than the exports of the component ([[ref:sec-component-instance-exports]]). In development mode, the implementation detects code written for the class component API of earlier versions of Svelte:

- [[req:api.misuse.new]] In development mode, calling a component compiled without `compatibility.componentApi: 4` ([[ref:sec-compile-options]]) as a constructor (with `new`) MUST throw a runtime error with code `component_api_invalid_new`.
- [[req:api.misuse.legacy-methods]] In development mode, the instance exports object ([[ref:sec-component-instance-exports]]) of every instance of a component compiled without `compatibility.componentApi: 4`, whether it is returned by `mount` or `hydrate` or obtained with `bind:this`, MUST have the properties `$set`, `$on` and `$destroy`, and calling any of them MUST throw a runtime error with code `component_api_changed`. If the component exports a binding under one of these names, the property is that export.

In production mode, calling a component with `new` and the presence of these three properties on instance exports objects are implementation-defined (Annex E). The behavior with `compatibility.componentApi: 4` is specified in Annex B ([[ref:sec-annex-b-legacy]]).

The functions of the client and server builds that cannot work in the other environment throw:

| Call | Error code | Clause |
|---|---|---|
| `mount`, `hydrate`, `unmount` of `svelte` during server rendering (in the server build of the runtime) | `lifecycle_function_unavailable` | [[ref:component.mount.server]] |
| `fork` of `svelte` in the server build | `lifecycle_function_unavailable` | [[ref:sec-async-fork-server]] |
| `hydratable` without `experimental.async` | `experimental_async_required` | [[ref:sec-async-enabling]] |
| `hydratable` in the server build when the call has no current render (outside the asynchronous execution context of any asynchronous render) | `server_context_required` | [[ref:sec-hydratable-server]] |
| `render` with both `csp.hash` and `csp.nonce` | `invalid_csp` | [[ref:sec-render-options]] |
| `render` with an `idPrefix` that contains `--` | `invalid_id_prefix` | [[ref:sec-render-options]] |
| `hydrate` with `recover: false` on a target it cannot hydrate | `hydration_failed` | [[ref:sec-api-hydrate]] |
| `unmount` of a value that is not a mounted root instance, in development mode | warning `lifecycle_double_unmount` (in production mode, nothing is emitted) | [[ref:sec-unmount]] |
