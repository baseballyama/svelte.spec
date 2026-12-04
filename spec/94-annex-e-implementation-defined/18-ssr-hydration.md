---
id: sec-annex-e-ssr-hydration
title: Server rendering, hydration and the imperative API
---

## Implementation-defined aspects of server rendering, hydration and the imperative API {#sec-annex-e-ssr-hydration-list}

- Whether hydration claims the Text node of the content of an element whose content is only text and expression tags, or replaces it with a new Text node holding the same text ([[ref:sec-hydration-repairs]]). The reference implementation replaces it when the content has no state, `await` or blocker that makes it update (`use_text_content` in the client transform of `RegularElement`), for example in `<em>{"p"}</em>`.
- The text, number and position of hydration markers in the server output, and whether hydration removes them later ([[ref:sec-hydration-markers]], [[ref:ssr.output.markers]]).
- Whether rendering is performed when `render` is called or when its result is first read or awaited, and whether reading the result synchronously and also awaiting it renders the component once or twice ([[ref:sec-render-result]]).
- How many times the template of a component with component bindings is rendered on the server, and therefore how many times its expressions and the instance scripts of its children run ([[ref:sec-server-bind-rerender]]).
- In production mode, what happens when a component is called with `new`, and whether the exports object returned by `mount` or `hydrate` has the properties `$set`, `$on` and `$destroy` ([[ref:sec-imperative-api-misuse]]).
- Whether an empty text node remains in the target when `mount` throws (the reference leaves the empty text node that it appended as the anchor of the root instance) ([[ref:api.mount.throw]]).
- The state of the target after `hydrate` throws `hydration_failed` ([[ref:sec-api-hydrate]]).
- Whether and how the implementation reports a user exception that made hydration fail before it mounts the component again (the reference calls `console.warn` with the exception) ([[ref:sec-api-hydrate]]).
- Whether hydration detects differences in the static parts of the template (element names, static attributes, static text) between the claimed DOM and the template, and what it does with them; the reference does not check them and keeps the server-rendered nodes ([[ref:sec-hydration-repairs]]).
- What hydration does when the client value of an `{@html}` tag is empty and the server rendered content for it; the reference reports a hydration mismatch ([[ref:sec-hydration-repairs]]).
- Which structural differences other than trailing nodes are detected as a hydration mismatch, which are repaired locally, and which make hydration fail with another exception ([[ref:sec-hydration-mismatch]]).
- The text of the inline `script` element that transfers `hydratable` values, and the mechanism by which it makes them available to the client ([[ref:sec-hydratable]]).
- Which exception `hydratable` throws when a value is not serializable (the reference propagates the exception of `devalue`) ([[ref:api.hydratable.server.unserializable]]).
- What happens when `hydratable` is called, after its render has completed, from asynchronous work that the render started (the reference adds the entry to the table of the completed render, which is never serialized again, and does not throw) ([[ref:sec-hydratable-server]]).
- Whether a call of `hydratable` made by an instance script after an `await`, while the instance is being hydrated, returns the transferred value (the reference calls *fn*) ([[ref:sec-hydratable-client]]).
- The `nonce` attribute produced for a `csp.nonce` value that contains characters that need escaping in an attribute value (the reference inserts the value without escaping it) ([[ref:sec-hydratable-csp]]).
- When a server render fails, whether its abort signal is aborted before or after its `onDestroy` callbacks run (the reference aborts first in an awaited render and last in a synchronous one) ([[ref:sec-rendercomponent]]).
- Whether hydration sets again a dynamic attribute whose client value equals the value that the server rendered (observable only through mutation records; the reference does not) ([[ref:sec-hydration-repairs]]).
- Whether hydration removes an attribute that the server rendered but that the client does not render at all, such as a key that only the server's spread object has (the reference keeps it) ([[ref:sec-hydration-repairs]]).
- Whether `hydratable` calls its function again for a key that is already in the table of the render, in production mode ([[ref:sec-hydratable-server]]).
- Whether `mount` and `hydrate` support a target whose node document is an XML document (such as an XHTML document), and the DOM they produce and update in one (the reference selects lower-case element-name comparisons when `document.contentType` contains `xml` at the time its client runtime is evaluated) ([[ref:sec-imperative-api-host-document]]).
- Whether `hydrate` assigns the `intro` property of the options object given by the caller (the reference sets it to `options.intro ?? false`, so a frozen options object makes the call throw a `TypeError`) ([[ref:sec-api-hydrate]]).
- In development mode, whether and how the `message` and `stack` properties of a user exception that propagates out of component code (to the caller of `mount`, `hydrate` or `render`, or to an error boundary) are changed; the exception remains the same object (the reference client runtime redefines both properties to add the component stack) ([[ref:sec-ssr-hydration-conventions]]).
- Whether hydration merges consecutive claimed Text nodes of a text sequence that contains an expression tag when the first node is shorter than 65536 code units, and what hydration does when the server-rendered text of static text that contains no expression tag appears as several Text nodes ([[ref:hydrate.text.split]]).
- The wording of the messages of `hydration_failed`, `hydration_mismatch`, `hydration_html_changed`, `invalid_csp`, `invalid_id_prefix`, `html_deprecated`, `server_context_required`, `hydratable_clobbering`, `hydratable_serialization_failed`, `unresolved_hydratable`, `hydratable_missing_but_required`, `hydratable_missing_but_expected`, `component_api_invalid_new` and `component_api_changed`, including the locations and stack traces that they contain.
