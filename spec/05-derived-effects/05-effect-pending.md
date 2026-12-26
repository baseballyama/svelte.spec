---
id: sec-effect-pending
title: Pending work
---

The rune `$effect.pending()` returns the number of promises that are pending in the current boundary, not including child boundaries. Its interaction with asynchronous rendering is specified by [[ref:sec-async]]; this clause specifies its general behavior.

## Static semantics {#sec-effect-pending-static}

`$effect.pending()` has no placement restriction. Arguments are not checked by the compiler; they are ignored.

## Runtime semantics: client {#sec-effect-pending-runtime-client}

### EvaluateEffectPending ( ) {#sec-evaluateeffectpending}

```algorithm
EvaluateEffectPending()
1. If the current effect is null, then
   a. If the active reaction is null, throw a runtime error with code effect_pending_outside_reaction.
   b. Return 0. (The active reaction is a derived that was created where there was no current effect. No boundary encloses it.)
2. Let b be the nearest boundary that contains the current effect (a `svelte:boundary`, or the boundary that the implementation places at the root of a mounted component tree), or null. b is null when the current effect belongs to an effect tree that is not inside a mounted component, for example one created by `$effect.root` in a Svelte module outside any component.
3. If b is null, return 0.
4. Let count be the reactive value holding the number of pending promises of b, excluding child boundaries.
5. If the active reaction is not null, perform Get(count) (a tracked read).
6. Return the current value of count.
```

- [[req:effect.pending]] `$effect.pending()` MUST return `0` when no asynchronous work is pending in the current boundary, including when there is no enclosing boundary, for example in a derived that was created where there is no current effect, whatever reads the derived. It may be used in the template, in a derived, in an effect, and in a component's instance script, including as the initializer of a declaration.
- [[req:effect.pending.outside]] Calling `$effect.pending()` when there is no current effect and no active reaction (for example in an event handler) MUST throw a runtime error with code `effect_pending_outside_reaction`.

> NOTE: The reference implementation drops every declaration whose initializer is a `$effect.pending()` call (`const p = $effect.pending();`), in any scope, from both the client and the server output, so later references to the variable throw a `ReferenceError` on the client and render as empty on the server: the client and server code generators omit `$effect.pending` from their list of runes whose calls are kept as initializers. This is a bug of `svelte` 5.59.2, present since `$effect.pending` was added by sveltejs/svelte#15844 (commit 0672e4822): the same omission for `$state.eager` was fixed as a bug by sveltejs/svelte#18809 (commit 34b13ac3e), and sveltejs/svelte#18996 (commit 4994d2464, svelte 5.61.1) made the same fix for `$effect.pending`. The test `05-derived-effects/effect-pending-declaration` is an expected failure of the reference implementation.

> NOTE: In the reference implementation (`svelte` 5.59.2), calling `$effect.pending()` on the client when a current effect exists but no reaction is active (for example at the top level of a component's instance script) throws a `TypeError`, unless the count is already being tracked by a reaction: the reactive pending count of the boundary (`#effect_pending`, declared nullable) is only created when the call is tracked, and is then read anyway through a type cast. This is a bug, present since sveltejs/svelte#15844 (commit 0672e4822): an internal null dereference is neither a count nor the documented `effect_pending_outside_reaction` error. The call passes the guard for that error, which only tests the current effect, and the server returns `0`, so this document requires the call to return the pending count; since the message of that error says that the rune can only be called inside an effect or derived, throwing it would be the alternative. The test `05-derived-effects/effect-pending-untracked` is an expected failure of the reference implementation.

## Runtime semantics: server {#sec-effect-pending-runtime-server}

On the server, `$effect.pending()` evaluates to `0`.
