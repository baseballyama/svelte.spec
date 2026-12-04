---
id: sec-annex-e-04-state
title: State
---

## Implementation-defined aspects of state {#sec-annex-e-04-state-list}

- Which code is reported when a source text violates several of the early errors of [[ref:sec-runes-early-errors]] or [[ref:sec-state-placement]] at once.
- The wording of the messages of `rune_invalid_name`, `rune_renamed`, `rune_removed`, `rune_missing_parentheses`, `rune_invalid_computed_property`, `rune_invalid_spread`, `rune_invalid_arguments`, `rune_invalid_arguments_length`, `state_invalid_placement`, `state_field_duplicate`, `state_field_invalid_assignment`, `duplicate_class_field`, `state_invalid_export`, `state_referenced_locally`, `non_reactive_update`, `rune_outside_svelte`, `state_descriptors_fixed`, `state_prototype_fixed`, `state_unsafe_mutation`, `state_snapshot_uncloneable` (including the list of property paths it may contain), `state_proxy_equality_mismatch`, `console_log_state`, `assignment_value_stale`, `ownership_invalid_mutation` and `ownership_invalid_binding`.
- Whether a state variable that is never reassigned is backed by a source at all (the reference implementation stores the value directly, which is not observable) ([[ref:sec-initializestatevariable]]).
- Whether `$state` creates a proxy on the server, and the identity of the values it returns there ([[ref:sec-state-runtime-server]]). The reference implementation returns the argument itself.
- On the server, whether a `$state` or `$state.raw` field is an own data property of instances or an accessor on the class prototype ([[ref:sec-state-fields-runtime-server]]).
- The result of reading a state field declared in a constructor before its declaration has been executed. The reference implementation throws a `TypeError` on the client and returns `undefined` on the server ([[ref:sec-state-fields-runtime-client]]).
- The relative order, in the result of `[[OwnPropertyKeys]]` of a state proxy, of the keys added through the proxy ([[ref:state.proxy.ownkeys-order]]).
- The behavior of `Object.preventExtensions` and `Object.isExtensible` on a state proxy, which the reference implementation forwards to the target (after which enumerating the keys of the proxy can throw a `TypeError` because of the Proxy invariants).
- The names of the private fields and other members that the implementation generates for state fields; they are not observable by the program.
- Whether development mode additionally logs a snapshot of the arguments of a `console` call that received a state proxy ([[ref:sec-state-dev-console]]).
- Whether the `Array.prototype` methods `indexOf`, `lastIndexOf` and `includes` are replaced globally in development mode to emit `state_proxy_equality_mismatch` ([[ref:state.dev.equality-array-methods]]), and from which point in time.
- In development mode, the labels attached to sources and proxies for debugging tools such as `$inspect.trace`.
- Which of `state_invalid_export` and `constant_assignment` is reported for an exported `const` state variable that is assigned, and which of `state_invalid_export` and `legacy_export_invalid` is reported for a reassigned state variable declared with `export let` in the instance script ([[ref:sec-state-exports]]).
- Whether a reference to a binding that precedes, in source order, an export specifier of the instance script naming that binding sees the binding as reassigned for the purpose of `state_referenced_locally` ([[ref:state.variable.reassigned-export-specifier]]). The reference implementation does not.
- The behavior of a state proxy for a key after an attempt to delete a non-configurable property of its target has thrown a `TypeError` ([[ref:state.proxy.delete-non-configurable]]).
- The result of assigning a state variable declared with `var` before its declarator has been evaluated ([[ref:state.decl.var-hoisting]]). The reference implementation throws a `TypeError` on the client and performs an ordinary assignment, later overwritten by the initializer, on the server.
- Whether `state_unsafe_mutation` is thrown for a write made by a reaction created outside the initialization of every component, in an application in which a legacy-mode component is loaded ([[ref:state.unsafe-mutation.mode]]). The reference implementation does not throw.
- Whether `non_reactive_update` is emitted for a snippet declared at the top level of the template that is reassigned ([[ref:state.warn.non-reactive-update]] places no requirement on snippets). The reference implementation emits it, also when the snippet is not rendered: it counts the snippet block itself as a reference in the template (`2-analyze/index.js`, 5.59.2).
