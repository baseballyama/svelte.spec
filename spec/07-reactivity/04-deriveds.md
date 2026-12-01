---
id: sec-reactivity-deriveds
title: Evaluation of deriveds
---

Deriveds are **pull-based**: writes only mark them, and a derived is evaluated when its value is needed: when it is read (Get), or when a reaction that depends on it is checked by IsDirty.

- [[req:reactivity.derived.lazy]] A derived MUST NOT be evaluated when it is created. It is first evaluated when it is first read.
- [[req:reactivity.derived.unread-not-evaluated]] Writing a dependency of a derived MUST NOT evaluate the derived. A derived that nothing reads is never re-evaluated.
- [[req:reactivity.derived.memo]] While none of its dependencies has changed, a derived MUST NOT be evaluated again: every read returns the value of the last evaluation. This holds for reads outside any reaction too.
- [[req:reactivity.derived.pull]] A read of a derived MUST return the value computed from the current values of its dependencies, even right after a write and before any flush.
- [[req:reactivity.derived.evaluated-by-dependents]] A connected derived whose dependency changed is re-evaluated during the flush, when a reaction that depends on it is checked ([[ref:sec-isdirty]]), in the order in which reactions are checked ([[ref:sec-reactivity-scheduling]]); not when the dependency is written.

## IsDirty ( reaction ) {#sec-isdirty}

```algorithm
IsDirty(reaction)
1. If reaction.[[Status]] is clean, return false.
2. If reaction is a derived with an assigned value (see [[ref:sec-derived]]), then
   a. If a dependency of the run that produced the derived's previous value was written after the assignment, return true.
3. Else, if reaction.[[Status]] is dirty, return true.
4. Else,
   a. If reaction has never completed a run, return true.
   b. For each (dep, version) of reaction.[[Deps]], in order, do
      i. Perform ? UpdateDerived(dep) (nothing happens if dep is a source).
      ii. If dep.[[Version]] is not version, return true.
5. If reaction is connected, set reaction.[[Status]] to clean.
6. Return false.
```

- [[req:reactivity.derived.maybe-dirty-check]] A reaction whose only changed dependencies are deriveds MUST be re-run only if one of those deriveds, once brought up to date, has a version different from the one the reaction recorded.
- [[req:reactivity.derived.check-order]] The dependencies of a `maybe-dirty` reaction MUST be checked in the order in which the reaction first read them in its last run, and the check MUST stop at the first dependency whose version changed. Deriveds that come after it are not evaluated by the check.

> NOTE: The check order is what lets `visible ? name : ''` be safe when the value read by `name` becomes invalid at the same time as `visible` becomes false: the reaction re-runs without evaluating `name`.

- [[req:reactivity.derived.glitch-free]] Reactions MUST NOT observe inconsistent values: when an effect runs, every derived it reads has been brought up to date with the current values of the sources, and each affected derived is evaluated at most once per change, regardless of the number of paths from the changed source to it (for example in a diamond `a → b, a → c, (b, c) → d`).

## UpdateDerived ( signal ) {#sec-updatederived}

```algorithm
UpdateDerived(signal)
1. If signal is not a derived, return unused.
2. If ? IsDirty(signal) is false, return unused.
3. Perform ? ExecuteDerived(signal).
4. Return unused.
```

## ExecuteDerived ( derived ) {#sec-executederived}

```algorithm
ExecuteDerived(derived)
1. Let owner be derived.[[Owner]].
2. If InTeardown is false, owner is not null, derived.[[HasRun]] is true, and owner has been destroyed or is inert, then
   a. In development mode, emit a runtime warning with code `derived_inert`.
   b. Set derived.[[Status]] to clean if derived is connected or has no dependencies, maybe-dirty otherwise.
   c. Return derived.[[Value]].
3. If development mode is on and derived is already being evaluated (it is on the stack of deriveds being evaluated), throw a runtime error with code `derived_references_self`.
4. Let previousEffect be ActiveEffect. Set ActiveEffect to owner.
5. For each effect e of derived.[[OwnedEffects]], perform DestroyEffect(e). Set derived.[[OwnedEffects]] to a new empty List.
6. Let result be UpdateReaction(derived) ([[ref:sec-updatereaction]]).
7. Set ActiveEffect to previousEffect.
8. Return result.
```

When the run completes, CommitDependencies ([[ref:sec-commitdependencies]]) stores the value with SetDerivedValue:

### SetDerivedValue ( derived, value, isError ) {#sec-setderivedvalue}

```algorithm
SetDerivedValue(derived, value, isError)
1. Clear the assigned-value mark of derived.
2. If isError is true, or derived.[[IsError]] is true, or derived.[[Equals]](value, derived.[[Value]]) is false, then
   a. Set derived.[[Value]] to value.
   b. Set derived.[[Version]] to NewVersion().
   c. Set derived.[[IsError]] to isError.
3. Set derived.[[Status]] to clean if derived is connected or has no dependencies, maybe-dirty otherwise.
4. Set derived.[[HasRun]] to true.
```

- [[req:reactivity.derived.error-value]] If the function of a derived throws, and the exception is not handled by an error boundary ([[ref:reactivity.error.derived-boundary]]), the exception MUST become the value of the derived: Get of the derived throws it. Further reads throw the same exception without evaluating the function again, until a dependency of the derived changes; then the derived is evaluated again.
- [[req:reactivity.derived.self-reference]] In development mode, a derived whose evaluation reads the same derived (directly or through other deriveds) MUST throw a runtime error with code `derived_references_self`.

> NOTE: In production mode the reference implementation does not detect the cycle, which typically ends with a `RangeError` from stack exhaustion (Annex E).

- [[req:reactivity.derived.inert]] When a derived whose owner effect has been destroyed (or is inert, [[ref:sec-pauseeffect]]) needs re-evaluation outside a teardown, it MUST NOT be evaluated: the read returns its last value, and in development mode the runtime emits a warning with code `derived_inert`.
- [[req:reactivity.derived.owned-effects]] Effects created while a derived is evaluated are owned by the derived (as well as being children of ActiveEffect, which is the derived's owner). They MUST be destroyed, running their teardowns, before the derived is evaluated again.

## Evaluation context {#sec-reactivity-derived-context}

While a derived is evaluated, ActiveReaction is the derived, ActiveEffect is its owner, and the component context is the one that was current when it was created. So `$effect` inside `$derived.by` creates a child of the owner, and `getContext` works as at the place of declaration.
