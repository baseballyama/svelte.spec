---
id: sec-annex-e-scoping
title: Scoping, bindings, expressions, stores and TypeScript
---

## Implementation-defined aspects of scoping, stores and TypeScript {#sec-annex-e-scoping-list}

- The names that the implementation introduces in generated code, and how it avoids collisions with user names ([[ref:scope.hygiene]]).
- The value of `this` at the top level of the instance script and in a template expression that is not inside a non-arrow function ([[ref:sec-template-expressions]]).
- Whether `subscribe` receives arguments after the subscriber function ([[ref:sec-store-contract]]).
- Outside development mode, what happens when a store subscription reads a value that is neither `undefined`, `null` nor a store: the reference throws the `TypeError` that results from calling a missing `subscribe` method ([[ref:store.sub.invalid-shape]]).
- Whether reassigning the binding of a store in the component unsubscribes from the previous store immediately, or at the next evaluation of the store subscription ([[ref:store.sub.store-change]]).
- Whether a logical assignment (`&&=`, `||=`, `??=`) to a store subscription that short-circuits still calls `set` with the current value; the reference calls it ([[ref:store.sub.compound]]).
- What a component does after it has caught the `TypeError` thrown when `subscribe` returns `undefined` or `null`; the reference server renderer fails at the end of rendering ([[ref:store.sub.contract-nullish]]).
- Which store subscription is set after a write to an each item when the collection expression references more than one store subscription ([[ref:store.sub.each-item-mutation]]).
- During server rendering, whether a write to an each item (or to a member rooted at one) whose collection expression references a store subscription calls `set`; the reference does not call it ([[ref:store.sub.each-item-mutation]]).
- The runtime behavior of a component that declares a template binding named `$` or starting with `$$` ([[ref:sec-scopes-runtime]]).
- Whether an assignment to a `const` or import binding whose name occurs only inside a rest element or a destructuring default, or in the head of a `for-in` or `for-of` statement, is rejected with `constant_assignment` or throws a `TypeError` when evaluated ([[ref:sec-assignments-early-errors]]).
- The exact TypeScript syntax accepted when `lang="ts"` is used, beyond the constructs listed in [[ref:sec-typescript]], and the TypeScript version it corresponds to.
- Whether TypeScript syntax that is neither erasable nor listed as an early error, such as `import x = require('...')` and `export = x`, is rejected ([[ref:sec-typescript-erasure]]).
- The wording of the messages of `dollar_binding_invalid`, `dollar_prefix_invalid`, `global_reference_invalid`, `declaration_duplicate`, `declaration_duplicate_module_import`, `invalid_arguments_usage`, `constant_assignment`, `constant_binding`, `each_item_invalid_assignment`, `snippet_parameter_assignment`, `store_invalid_subscription`, `store_invalid_scoped_subscription`, `store_invalid_subscription_module`, `store_rune_conflict`, `typescript_invalid_feature` and `store_invalid_shape`, including the hint that suggests `lang="ts"` in a `js_parse_error` message.
