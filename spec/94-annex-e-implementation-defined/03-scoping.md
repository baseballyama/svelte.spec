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
- When an unsubscriber throws while the component is destroyed, whether the other store subscriptions of the component are still unsubscribed ([[ref:store.sub.unsubscribe-destroy]]); in the reference those that follow are not. When it throws because its store is replaced, whether the exception is thrown by the assignment of the store name or by the next evaluation of the store subscription, and whether the unsubscriber is called again by later evaluations; in the reference it is thrown by an assignment in the component, and a later evaluation calls it again ([[ref:sec-storeget]]).
- Whether a logical assignment (`&&=`, `||=`, `??=`) to a store subscription that short-circuits still calls `set` with the current value; the reference calls it ([[ref:store.sub.compound]]).
- Whether the subscriptions of a component are unsubscribed during server rendering when the rendering of the component throws; the reference does not unsubscribe them ([[ref:store.sub.server]]).
- When an assignment to a member of a store subscription `$s` itself assigns `s` (for example `$s.a = (s = other, 1)`), which store is set and with which value; the reference mutates the value of the previous store and then calls its `set` with the value of the new one ([[ref:store.sub.mutate]]).
- Whether a write to an each item sets the store when the store subscription in the collection expression has not been evaluated by the component instance ([[ref:store.sub.each-item-mutation]]).
- What `$name` evaluates to in the instance script when the module scope declares `name` and a top-level snippet has the same name ([[ref:scope.top-level-snippet]]); the reference subscribes to the function of the snippet, which throws a `TypeError`.
- What a component does after it has caught the `TypeError` thrown when `subscribe` returns `undefined` or `null`; the reference server renderer fails at the end of rendering ([[ref:store.sub.contract-nullish]]).
- What a call of a rune name in the module script of a legacy-mode component means where it is not rejected with `rune_invalid_usage` ([[ref:store.sub.module-script-rune-callee]]). The reference compiles some of these calls as the rune and rejects others with the code of a misplaced rune.
- Which store subscription is set after a write to an each item when the collection expression references more than one store subscription ([[ref:store.sub.each-item-mutation]]).
- During server rendering, whether a write to an each item (or to a member rooted at one) whose collection expression references a store subscription calls `set`; the reference does not call it ([[ref:store.sub.each-item-mutation]]).
- The runtime behavior of a component that declares a template binding named `$` or starting with `$$` ([[ref:sec-scopes-runtime]]).
- Whether an assignment to a `const` or import binding whose name occurs only inside a rest element or a destructuring default, or in the head of a `for-in` or `for-of` statement, is rejected with `constant_assignment` or throws a `TypeError` when evaluated ([[ref:sec-assignments-early-errors]]).
- Whether the key expression of an each block, or a default value or a computed key in its context pattern, sees the declarations at the top level of the body of the block ([[ref:scope.each]]). In the key, the client output of the reference reads the outer binding. The analysis of the reference resolves a name to such a declaration; the generated code then reads an internal object on the client and throws on the server.
- Whether a class expression named `arguments` is rejected with `js_parse_error` or with `invalid_arguments_usage` ([[ref:scope.arguments]]). The reference reports the latter.
- The exact TypeScript syntax accepted when `lang="ts"` is used, beyond the constructs listed in [[ref:sec-typescript]], and the TypeScript version it corresponds to.
- Whether an exported `declare enum` is rejected with `typescript_invalid_feature` or erased ([[ref:ts.invalid.enum]]); the reference erases it, although it rejects a `declare enum` without `export`.
- Whether TypeScript syntax that is neither erasable nor listed as an early error, such as `import x = require('...')` and `export = x`, is rejected ([[ref:sec-typescript-erasure]]).
- The wording of the messages of `dollar_binding_invalid`, `dollar_prefix_invalid`, `global_reference_invalid`, `declaration_duplicate`, `declaration_duplicate_module_import`, `invalid_arguments_usage`, `constant_assignment`, `constant_binding`, `each_item_invalid_assignment`, `snippet_parameter_assignment`, `store_invalid_subscription`, `store_invalid_scoped_subscription`, `store_invalid_subscription_module`, `store_rune_conflict`, `typescript_invalid_feature` and `store_invalid_shape`, including the hint that suggests `lang="ts"` in a `js_parse_error` message.
