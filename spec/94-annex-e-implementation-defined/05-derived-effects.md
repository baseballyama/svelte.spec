---
id: sec-annex-e-05-derived-effects
title: Derived state and effects
---

## Implementation-defined aspects of derived state and effects {#sec-annex-e-05-derived-effects-list}

- The exception thrown when a derived reads itself during its own evaluation outside development mode, and on the server in all modes ([[ref:derived.self-reference]]). The reference implementation overflows the call stack and throws a `RangeError`; its server runtime has no self-reference check, also in development mode.
- Whether, on the server, a later read of a derived whose function threw calls the function again ([[ref:derived.server.error]]). The reference implementation calls it again at every read, because the memoization of server deriveds stores nothing when the function throws.
- The relative order in which, when a derived becomes disconnected, the teardown function of an owned effect and the teardown functions of the child effects of that effect are called ([[ref:effect.owned-derived.disconnect]]). The reference implementation calls the teardown function of the owned effect first, which is the reverse of the order of [[ref:effect.teardown.order]].
- How many times the function of a derived is called on the server outside the rendering of a component, for example for a derived at the top level of a Svelte module ([[ref:sec-derived-runtime-server]]). The reference implementation calls it at every read.
- Whether a value assigned on the server to a derived created outside the rendering of a component is discarded when a state that the derived reads is written ([[ref:sec-derived-runtime-server]]). The reference implementation keeps the assigned value.
- The number of flush iterations after which `effect_update_depth_exceeded` is thrown ([[ref:effect.update-depth]]). The reference implementation throws after more than 1000 iterations of one flush.
- The interleaving of a child component's `$effect.pre` functions with the template updates of its parent components within one flush, beyond what tree order requires ([[ref:sec-effect-ordering]]).
- The messages of the errors `derived_references_self`, `effect_orphan`, `effect_in_teardown`, `effect_in_unowned_derived`, `effect_update_depth_exceeded`, `effect_pending_outside_reaction`, `state_unsafe_mutation` and of the warning `derived_inert`, and of the compile errors and warnings of [[ref:sec-derived-early-errors]] and [[ref:sec-effects-early-errors]].
- Whether `effect_update_depth_exceeded` is accompanied by additional diagnostic output (the reference implementation logs the stack traces of the offending writes with `console.error` in development mode).
- The result of destructuring, with an array pattern of a derived declarator, a value that is not iterable ([[ref:sec-desugarderiveddestructuring]]). The reference implementation accepts array-like objects and reads their elements by index.
- How many times a derived is evaluated to provide a teardown function with the values from before the writes of a flush ([[ref:effect.teardown.values]]), when the same derived was also evaluated with the new values in that flush. The reference implementation sometimes reuses a value computed earlier and sometimes evaluates the derived again (it differs between a mounted and a hydrated component in development mode).
