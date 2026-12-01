---
id: sec-annex-e-ssr-hydration
title: Server rendering, hydration and the imperative API
---

## Implementation-defined aspects of server rendering, hydration and the imperative API {#sec-annex-e-ssr-hydration-list}

- The text, number and position of hydration markers in the server output, and whether hydration removes them later ([[ref:sec-hydration-markers]], [[ref:ssr.output.markers]]).
- Whether rendering is performed when `render` is called or when its result is first read or awaited, and whether reading the result synchronously and also awaiting it renders the component once or twice ([[ref:sec-render-result]]).
- How many times the template of a component with component bindings is rendered on the server, and therefore how many times its expressions and the instance scripts of its children run ([[ref:sec-server-bind-rerender]]).
- In production mode, what happens when a component is called with `new`, and whether the exports object returned by `mount` or `hydrate` has the properties `$set`, `$on` and `$destroy` ([[ref:sec-imperative-api-misuse]]).
- The state of the target after `hydrate` throws `hydration_failed` ([[ref:sec-api-hydrate]]).
- Whether and how the implementation reports a user exception that made hydration fail before it mounts the component again (the reference calls `console.warn` with the exception) ([[ref:sec-api-hydrate]]).
- Whether hydration detects differences in the static parts of the template (element names, static attributes, static text) between the claimed DOM and the template, and what it does with them; the reference does not check them and keeps the server-rendered nodes ([[ref:sec-hydration-repairs]]).
- Which structural differences other than trailing nodes are detected as a hydration mismatch, which are repaired locally, and which make hydration fail with another exception ([[ref:sec-hydration-mismatch]]).
- The text of the inline `script` element that transfers `hydratable` values, and the mechanism by which it makes them available to the client ([[ref:sec-hydratable]]).
- Which exception makes a render fail when a `hydratable` value is not serializable (the reference propagates the exception of `devalue`) ([[ref:api.hydratable.server.unserializable]]).
- Whether `hydratable` calls its function again for a key that is already in the table of the render, in production mode ([[ref:sec-hydratable-server]]).
- The wording of the messages of `hydration_failed`, `hydration_mismatch`, `hydration_html_changed`, `invalid_csp`, `invalid_id_prefix`, `html_deprecated`, `server_context_required`, `hydratable_clobbering`, `hydratable_serialization_failed`, `unresolved_hydratable`, `hydratable_missing_but_required`, `hydratable_missing_but_expected`, `component_api_invalid_new` and `component_api_changed`, including the locations and stack traces that they contain.
