---
id: sec-effect-root
title: Effect roots
---

The rune `$effect.root(fn)` creates an effect of kind `root`: the root of a new effect tree that is not owned by the current component or effect, and that is destroyed only when the function it returns is called.

## Syntax {#sec-effect-root-syntax}

`$effect.root` is an ECMAScript `CallExpression` ([[ref:sec-runes]]); it may appear anywhere an expression may appear.

## Static semantics: early errors {#sec-effect-root-early-errors}

- [[req:effect.root.arguments]] It is a compile error with code `rune_invalid_arguments_length` if a rune call of `$effect.root` does not have exactly one argument.

## Runtime semantics: client {#sec-effect-root-runtime-client}

### CreateEffectRoot ( fn ) {#sec-createeffectroot}

```algorithm
CreateEffectRoot(fn)
1. Let r be CreateEffect(root, fn). If the current effect is not null, r is recorded as a child of it, but it is never destroyed by it (see UpdateEffect and DestroyEffect).
2. Let previous be the current effect and set the current effect to r. Set the active reaction to null.
3. Let result be ? Call(fn, undefined).
4. Restore the previous active reaction and set the current effect to previous.
5. If IsCallable(result) is true, set the teardown of r to result.
6. Ensure that a flush is scheduled, so that user effects created by fn run.
7. Return a new function destroy that, when called, performs DestroyEffect(r) and returns undefined.
```

Evaluating `$effect.root(fn)` evaluates `fn` and returns `CreateEffectRoot(fn)`.

- [[req:effect.root]] `$effect.root(fn)` MUST call `fn` synchronously and return a function. `$effect` and `$effect.pre` called during `fn` create effects that are descendants of the root; user effects among them run at the next flush. `$effect.root` MAY be called when there is no current effect, for example in an event handler or at the top level of a Svelte module.
- [[req:effect.root.untracked]] Reads performed by `fn` itself MUST NOT be tracked: `fn` is called exactly once and is never re-run.
- [[req:effect.root.destroy]] Calling the returned function MUST destroy the root: its descendant effects are destroyed (their teardown functions called) in order, then the function returned by `fn`, if any, is called. Afterwards, none of these effects run again.
- [[req:effect.root.independent]] An effect root MUST NOT be destroyed when the component or effect that was current when it was created is destroyed or re-runs; only calling the returned function destroys it.
- [[req:effect.root.in-derived]] An effect root created during the evaluation of a derived MUST NOT be owned by the derived: it is not destroyed when the derived is re-evaluated or disconnected ([[ref:sec-effects-in-deriveds]]). `$effect.root` does not perform `ValidateEffectCreation`, so it MUST NOT throw `effect_in_unowned_derived` when the owner of the derived is null.

> NOTE: Effects created inside an effect root are not part of any component; creating an effect root inside a component and never destroying it keeps its effects alive after the component is destroyed.

## Runtime semantics: server {#sec-effect-root-runtime-server}

- [[req:effect.root.server]] On the server, `$effect.root(fn)` MUST NOT call `fn` and MUST evaluate to a function that does nothing and returns `undefined` ([[ref:effect.server]]). The argument expression is not evaluated, whatever the position of the call ([[ref:effect.server.arguments]]).
