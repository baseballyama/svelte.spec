---
id: sec-reactivity-deriveds
title: Evaluation of deriveds
---

Deriveds are **pull-based**: writes only mark them, and a derived is evaluated when its value is needed: when it is read (Get), or when a reaction that depends on it is checked by IsDirty.

- [[req:reactivity.derived.lazy]] A derived MUST NOT be evaluated when it is created. It is first evaluated when it is first read, or assigned if that happens before ([[ref:sec-assignderived]], step 2).
- [[req:reactivity.derived.unread-not-evaluated]] Writing a dependency of a derived MUST NOT evaluate the derived. A derived that nothing reads is never re-evaluated.
- [[req:reactivity.derived.memo]] While none of its dependencies has changed, a derived MUST NOT be evaluated again: every read returns the value that the last evaluation stored (SetDerivedValue, [[ref:sec-setderivedvalue]]): its result, or the previous value when the result is equal to it by the derived's [[Equals]] ([[ref:reactivity.equality.signed-zero-derived]]). This holds for reads outside any reaction too. It does not cover the evaluations of a teardown that reads the derived through the teardown view (step 3.c of [[ref:sec-teardownvalue]]), which store nothing, nor the evaluation that follows a disconnection that aborted the signal of a run of the derived ([[ref:reactivity.abort.disconnect]], step 2.b of [[ref:sec-removereaction]]).
- [[req:reactivity.derived.pull]] A read of a derived MUST return the value computed from the current values of its dependencies (or the previous value, when the computed one is equal to it by the derived's [[Equals]]), even right after a write and before any flush.
- [[req:reactivity.derived.evaluated-by-dependents]] A connected derived whose dependency changed is re-evaluated during the flush, when a reaction that depends on it is checked ([[ref:sec-isdirty]]), in the order in which reactions are checked ([[ref:sec-reactivity-scheduling]]); not when the dependency is written.

## Checking and updating deriveds {#sec-reactivity-derived-update}

### IsDirty ( reaction ) {#sec-isdirty}

```algorithm
IsDirty(reaction)
1. If reaction.[[Status]] is clean, return false.
2. If reaction is a derived with an assigned value (see [[ref:sec-derived]]), then
   a. If a dependency of the run that produced the derived's previous value was written after the assignment, return true.
3. Else, if reaction.[[Status]] is dirty, return true.
4. Else,
   a. For each (dep, version) of reaction.[[Deps]], in order, do
      i. If dep is not already being checked, perform ? UpdateDerived(dep) (nothing happens if dep is a source).
      ii. If dep is not already being checked and dep.[[Version]] is not version, return true.
5. If reaction is connected and step 4.a found no dependency that was already being checked, in this operation or in one that it performed, set reaction.[[Status]] to clean.
6. Return false.
```

In step 4.a, dep is **already being checked** if an IsDirty(dep) operation is in progress (this one included) and no function of a derived has been called since that operation started. This happens only for deriveds that depend on themselves, directly or through other deriveds, because an evaluation ended with the exception of [[ref:reactivity.derived.self-reference]]. The derived that is being checked tells nothing about a change, so the other dependencies decide, and a later read throws the same exception without evaluating the function again ([[ref:reactivity.derived.error-value]]).

> NOTE: In development mode, the reference implementation checks such a derived again and again when it is read outside a reaction, until the call stack is exhausted ([[ref:sec-annex-f-self-reference-second-read]]).

- [[req:reactivity.derived.maybe-dirty-check]] A reaction whose only changed dependencies are deriveds MUST be re-run only if one of those deriveds, once brought up to date, has a version different from the one the reaction recorded. This includes an effect whose first run threw: it is not run again while the versions that the run recorded hold.
- [[req:reactivity.derived.check-order]] The dependencies of a `maybe-dirty` reaction MUST be checked in the order in which the reaction first read them in its last run, and the check MUST stop at the first dependency whose version changed. Deriveds that come after it are not evaluated by the check.

> NOTE: The check order is what lets `visible ? name : ''` be safe when the value read by `name` becomes invalid at the same time as `visible` becomes false: the reaction re-runs without evaluating `name`.

- [[req:reactivity.derived.glitch-free]] Reactions MUST NOT observe inconsistent values: when an effect runs, every derived it reads has been brought up to date with the current values of the sources, and each affected derived is evaluated at most once per change, regardless of the number of paths from the changed source to it (for example in a diamond `a → b, a → c, (b, c) → d`). As for [[ref:reactivity.derived.memo]], this counts the evaluations that store a value, and a derived that is disconnected and aborted in between ([[ref:reactivity.abort.disconnect]]) is evaluated again when it is next read.

### UpdateDerived ( signal ) {#sec-updatederived}

```algorithm
UpdateDerived(signal)
1. If signal is not a derived, return unused.
2. If ? IsDirty(signal) is false, return unused.
3. Perform ? ExecuteDerived(signal).
4. Return unused.
```

### ExecuteDerived ( derived ) {#sec-executederived}

```algorithm
ExecuteDerived(derived)
1. Let owner be derived.[[Owner]].
2. If InTeardown is false, owner is not null, derived.[[HasRun]] is true, and owner has been destroyed or is inert, then
   a. Emit a runtime warning with code `derived_inert`.
   b. If derived is connected or has no dependencies, set derived.[[Status]] to clean. Otherwise, if derived.[[Status]] is not dirty, set it to maybe-dirty.
   c. Return derived.[[Value]].
3. If development mode is on and derived is already being evaluated (it is on the stack of deriveds being evaluated), throw a runtime error with code `derived_references_self`.
4. Let previousEffect be ActiveEffect. Set ActiveEffect to owner.
5. Repeat, while derived.[[OwnedEffects]] is not empty: let e be its first element, perform DestroyEffect(e), and remove e from derived.[[OwnedEffects]].
6. Let result be UpdateReaction(derived) ([[ref:sec-updatereaction]]).
7. Set ActiveEffect to previousEffect.
8. Return result.
```

In development mode, a derived counts as being evaluated from step 3 until step 8, so also while step 5 calls the teardown functions of its owned effects: a teardown function that reads the derived gets the exception of step 3, if the derived has to be evaluated for that read (step 3.c of [[ref:sec-teardownvalue]]).

Step 2.b keeps the status `dirty` of a disconnected derived. A derived has it when the disconnection aborted the signal of its last run (step 2.b of [[ref:sec-removereaction]]): its value stays outdated, whatever its dependencies are.

Step 5 destroys each owned effect directly with DestroyEffect, not through DestroyEffectChildren, so the abort signals of these effects are not aborted ([[ref:reactivity.abort.derived-owned]]).

When the run completes, CommitDependencies ([[ref:sec-commitdependencies]]) stores the value with SetDerivedValue.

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
- [[req:reactivity.derived.self-reference]] In development mode, a derived whose evaluation reads the same derived (directly or through other deriveds) MUST throw a runtime error with code `derived_references_self`, except when the evaluation has destroyed the owner of a derived that already has a value: step 2 of [[ref:sec-executederived]] then applies, so the read returns the last value and warns ([[ref:derived.self-reference]]).

> NOTE: In production mode the reference implementation does not detect the cycle, which typically ends with a `RangeError` from stack exhaustion (Annex E).

- [[req:reactivity.derived.inert]] When a derived whose owner effect has been destroyed, or is inert ([[ref:sec-pauseeffect]], for example because its branch is playing an outro transition), needs re-evaluation outside a teardown, it MUST NOT be evaluated: the read returns its last value, and the runtime emits a warning with code `derived_inert` (in development and in production mode). A connected derived emits it once per change, not at every read, because step 2.b of [[ref:sec-executederived]] marks it clean ([[ref:derived.inert]]). A derived that is not connected emits it at every read that finds it in need of re-evaluation: when a dependency changed since its last evaluation, and also when a disconnection aborted the signal of its last run ([[ref:reactivity.abort.disconnect]]), even if no dependency changed (a derived without dependencies emits it once in that case).
- [[req:reactivity.derived.owned-effects]] Effects created while a derived is evaluated are owned by the derived (as well as being children of ActiveEffect, which is the derived's owner). They MUST be destroyed, running their teardowns, before the derived is evaluated again.

## Owned effects of disconnected deriveds {#sec-reactivity-derived-owned-effects}

When a derived disconnects ([[ref:sec-removereaction]]), the owned effects that have a teardown or have requested an abort signal are **suspended**; they are resumed when the derived is connected again ([[ref:sec-reconnect]]). The other owned effects are not affected: they keep their dependencies and re-run when those change.

### SuspendOwnedEffects ( derived ) {#sec-suspendownedeffects}

```algorithm
SuspendOwnedEffects(derived)
1. For each effect e of derived.[[OwnedEffects]], in order, do
   a. If e.[[Teardown]] is null and no run of e requested an abort signal, continue.
   b. If e.[[Teardown]] is not null, let teardown be e.[[Teardown]], set e.[[Teardown]] to null, and perform ? Call(teardown, undefined) while ActiveReaction is null and Untracking is false, and then restore both. (InTeardown is not changed.)
   c. If the last completed run of e requested an abort signal, abort it ([[ref:sec-reactivity-abort-signal]]). (If a run of e is in progress and has requested one, that signal is aborted when the run ends.)
   d. If e.[[Fn]] is not null, set e.[[Teardown]] to a function that does nothing, set e.[[Status]] to clean, and mark e as suspended.
   e. For each (s, v) of e.[[Deps]], perform RemoveReaction(s, e) ([[ref:sec-removereaction]]). Then set e.[[Deps]] to a new empty List.
   f. Perform DestroyEffectChildren(e) ([[ref:sec-destroyeffectchildren]]).
2. Return unused.
```

The teardown is called directly, not through RunTeardown: InTeardown is false (unless another teardown function caused the disconnection), so it does not see the teardown view of the flush ([[ref:sec-teardown-view]]) but the current values, and an exception it throws propagates to the code that caused the disconnection. ActiveReaction is null, as for any teardown function: when the disconnection happens during the run of a reaction, that reaction does not depend on what the teardown reads ([[ref:reactivity.get.teardown-untracked]]), and the teardown can write sources. When another teardown function causes the disconnection, for example because it destroys the effect root that contains the last reader of the derived, InTeardown is true and the teardown sees the view of that function.

Step 1.e empties the dependencies of a suspended effect, since it no longer depends on anything. Its run on reconnection then finds no old dependency in CommitDependencies ([[ref:sec-commitdependencies]]) and adds itself to the [[Reactions]] of every signal it reads, also of the signals that its run before the suspension read.

> NOTE: The reference implementation (`freeze_derived_effects` in `deriveds.js`, since sveltejs/svelte#17682) removes the effect from the [[Reactions]] of its dependencies but keeps its list of dependencies, as this step did before. When the run on reconnection reads the same signals in the same order, `update_dependencies` takes its fast path and adds the effect to no [[Reactions]] list, so the effect never runs again when they change ([[ref:sec-annex-f-owned-effect-reconnect]]).

### ResumeOwnedEffects ( derived ) {#sec-resumeownedeffects}

```algorithm
ResumeOwnedEffects(derived)
1. For each effect e of derived.[[OwnedEffects]], in order, do
   a. If e is marked as suspended, unmark it and perform ? RunEffect(e) ([[ref:sec-runeffect]]).
2. Return unused.
```

The resumed effects run synchronously, during the Get that reconnects the derived, whatever their kind.

- [[req:reactivity.derived.disconnect-owned-effects]] When a derived disconnects, each of its owned effects that has a teardown (or has requested an abort signal) MUST be suspended: its teardown runs and sees the current values (not the values from before the flush; but if the derived is disconnected while a teardown function runs, it sees the values that this function sees), then its signal is aborted, and it no longer depends on anything. When the derived is connected again, the suspended effects MUST run again. An owned effect with no teardown and no abort signal MUST NOT be suspended: it still re-runs when its dependencies change.

## Evaluation context {#sec-reactivity-derived-context}

While a derived is evaluated, ActiveReaction is the derived, ActiveEffect is its owner, and the component context is the one that was current when it was created. So `$effect` inside `$derived.by` creates a child of the owner, and `getContext` works as at the place of declaration.
