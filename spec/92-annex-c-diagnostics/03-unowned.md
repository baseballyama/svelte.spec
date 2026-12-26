---
id: sec-diagnostics-unowned
title: Diagnostics without an owning construct
---

This clause specifies the diagnostic codes of the reference implementation that are not tied to the semantics of one construct: runtime errors raised by the gating of optional profiles, codes that the reference implementation defines but never emits, and codes that signal a failure of the implementation itself. Every other code is specified by the clause that [[ref:sec-diagnostics-catalogue]] names for it.

## Codes for the experimental-async profile {#sec-diagnostics-async-required}

The runtime is in **async mode** once code compiled with the `experimental.async` compile option has been loaded ([[ref:sec-async-runtime-mode]]); whether a Svelte module compiled with the option has this effect when no component compiled with it is loaded is implementation-defined ([[ref:sec-annex-e-05-derived-effects]]). Async mode is a property of the whole runtime instance, not of a component; the requirements below apply to a runtime instance that has never been put into async mode.

- [[req:diag.experimental_async_required.fork]] If the client runtime is not in async mode, a call of `fork(fn)` ([[ref:sec-async-fork]]) in the client runtime MUST throw a runtime error with code `experimental_async_required` before *fn* is called. (The server runtime's `fork` is specified by [[ref:sec-async-fork]]: it throws whether or not the runtime is in async mode.)
- [[req:diag.experimental_async_required.hydratable]] If the runtime is not in async mode, a call of `hydratable(key, fn)` ([[ref:sec-hydratable]]) MUST throw a runtime error with code `experimental_async_required`, in the client runtime and in the server runtime, before *fn* is called and whether or not a render is in progress.

> NOTE: Because a conformance test shares its runtime instance with the other tests of its worker process, the tests of these requirements run the call in a new process that loads only the runtime (and, for a call during a render, one component compiled without `experimental.async`).

## Reserved codes {#sec-diagnostics-reserved}

The following codes exist in the reference implementation but are never emitted by it. A conforming implementation MUST NOT emit them. The behavior they once reported is specified by the clause named in the table, and in each case it is not an error.

| Code | Kind | Former condition | Current behavior |
|---|---|---|---|
| `bind_invalid_export` | runtime error | `bind:` to a name that the child component exports with `export const` or `export function` | [[ref:sec-bind-runtime]] |
| `bind_not_bindable` | runtime error | `bind:` to a prop that is not declared with `$bindable()` | [[ref:bindable.not-bindable]] |
| `flush_sync_in_effect` | runtime error | `flushSync()` called while an effect runs | [[ref:batch.flushsync.nested]] |
| `a11y_incorrect_aria_attribute_type_id` | compile warning | an empty value of an ARIA attribute of type id | [[ref:a11y.aria-type.id-reserved]] |

These statements have no requirement markers of this clause: the absence of a code is checked by the tests of the clauses named in the last column, and a code that is never emitted cannot be the expected result of a test.

## Implementation failures {#sec-diagnostics-implementation-failures}

The following codes report a defect of the implementation, not of the program. A conforming program cannot cause them, and a conforming implementation never raises them while running a conforming program.

- `invariant_violation` (shared runtime error, development mode only). The reference implementation checks some invariants of its scheduler while it runs in development mode, and throws a runtime error with this code when one of them does not hold. The checks, and whether an implementation makes them, are implementation-defined.
- `custom_renderer_unsupported_operation` (client runtime error). The reference implementation throws a runtime error with this code when an operation that only exists for the DOM (setting text content or inner HTML of a node, cloning or importing a template node, dispatching a DOM event) is reached while a custom renderer is active ([[ref:sec-custom-renderers]]). The constructs that use these operations are rejected in a custom renderer component ([[ref:sec-custom-renderer-early-errors]]) or belong to hydration, which custom renderers do not support, so the code is only reached through a defect of the implementation ([[ref:sec-custom-renderer-snippets]]).

## Codes that depend on the host or on compile options outside the suite {#sec-diagnostics-host}

- `async_local_storage_unavailable` (server runtime error). The reference implementation throws a runtime error with this code when asynchronous server rendering needs the Node.js `AsyncLocalStorage` API and the host does not provide it ([[ref:sec-async-server]]). Whether such a host API is needed is implementation-defined.
- `options_renamed_ssr_dom` (compile warning). The compiler emits a warning with this code when the `generate` compile option is `"dom"` or `"ssr"`, and then compiles as for `"client"` and `"server"` respectively ([[ref:sec-compile-options]]). The conformance harness always chooses `generate` itself, so this statement is not covered by the suite.
