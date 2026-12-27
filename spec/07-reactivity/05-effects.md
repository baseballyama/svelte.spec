---
id: sec-reactivity-effects
title: Effects
---

## Effect records {#sec-reactivity-effect-records}

An **effect** is a reaction with the following fields.

| Field | Value |
|---|---|
| [[Kind]] | one of the kinds of [[ref:sec-reactivity-effect-kinds]] |
| [[Fn]] | the function to run, or null for an effect that only holds a teardown |
| [[Deps]], [[Status]] | as for any reaction ([[ref:sec-reactivity-reactions]]) |
| [[Parent]] | an effect or null |
| [[Children]] | an ordered List of effects |
| [[Teardown]] | a function or null: the function returned by the last run |
| [[Inert]] | Boolean: set while the effect is in a paused subtree ([[ref:sec-pauseeffect]]) |
| [[Destroyed]] | Boolean |
| [[HasRun]] | Boolean |
| [[Context]] | the component context current when the effect was created |
| [[AbortController]] | an AbortController or null ([[ref:sec-reactivity-abort-signal]]) |

Effects are always connected. The **effect tree** is given by [[Parent]] and [[Children]]; **tree order** is the order of a depth-first, pre-order traversal in which the children of an effect are visited in the order of [[Children]].

The [[Status]] of a branch or root effect has a meaning of its own: it is `clean` when the traversal of a flush does not need to enter the effect's subtree, because no effect in it has been scheduled since the last traversal ([[ref:sec-traverseeffecttree]]). A new branch or root effect is `dirty`.

## Kinds of effects {#sec-reactivity-effect-kinds}

| Kind | Created by | Runs |
|---|---|---|
| `root` | `$effect.root`, `mount`, `hydrate` ([[ref:sec-effect-root]]) | once, synchronously when created; never re-runs. ActiveReaction is null while it runs. A root effect created while another effect runs is a child of it in the tree (and is traversed with it), but it is not destroyed with it: when its parent is destroyed or re-runs, it becomes an independent root ([[ref:sec-destroyeffectchildren]]). A root effect created while a derived is evaluated is not owned by the derived. |
| `branch` | the content of a block branch, of a component, of a snippet | once, synchronously when created. ActiveReaction is null while it runs. |
| `block` | a control-flow block or other template construct that chooses which branches exist (`{#if}`, `{#each}`, `{#key}`, `{#await}`, `{@render}`, `<svelte:element>`, dynamic components, ...) | synchronously when created; re-runs during the traversal of a flush, in tree order, and eagerly while the user effects of a flush run ([[ref:sec-runusereffects]]). |
| `render` | template expressions that update the DOM; also called template effects | synchronously when created; re-runs during the traversal, in tree order. |
| `pre` | `$effect.pre` | synchronously when created; re-runs during the traversal, in tree order. |
| `user` | `$effect` | after the traversal of a flush, in tree order ([[ref:sec-reactivity-scheduling]]). A top-level `$effect` of a component's script is created when the script and template of the component have been run, so it comes after the template effects of the component in tree order. |
| `eager` | `$inspect` ([[ref:sec-inspect-rune]]), `$state.eager` ([[ref:sec-state-eager]]) | synchronously, right after each write that marks it (outside the flush). |

A block effect's re-run keeps its branch children (they are paused, resumed or destroyed by the block, [[ref:sec-control-flow]]); a re-run of any other kind of effect destroys all of its children first ([[ref:sec-runeffect]]).

- [[req:reactivity.effect.root-independent]] A root effect created while an effect runs or while a derived is evaluated MUST NOT be destroyed when its creator re-runs, is re-evaluated or is destroyed: its effects keep running, and their teardowns run only when the root itself is destroyed.

## Creating and running effects {#sec-reactivity-effect-lifecycle}

### CreateEffect ( kind, fn ) {#sec-createeffect}

```algorithm
CreateEffect(kind, fn)
1. Let parent be ActiveEffect.
2. Let effect be a new effect with [[Kind]] kind, [[Fn]] fn, [[Deps]] a new empty List, [[Status]] dirty, [[Parent]] parent,
   [[Children]] a new empty List, [[Teardown]] null, [[Inert]] (true if kind is not root, parent is not null and parent.[[Inert]] is true, false otherwise),
   [[Destroyed]] false, [[HasRun]] false, [[Context]] the current component context, [[AbortController]] null.
3. If ActiveReaction is a derived and kind is not root, append effect to ActiveReaction.[[OwnedEffects]].
4. If kind is user, then
   a. If CollectedEffects is not null, append effect to CollectedEffects.
   b. Else, perform ScheduleEffect(effect, dirty).
5. Else, if fn is not null, then
   a. Let flushes be FlushCount.
   b. Let result be Completion(RunEffect(effect)).
   c. If result is an abrupt completion, perform ? DestroyEffect(effect) and return ? result. (An exception that DestroyEffect throws replaces the one of the run.)
6. If parent is not null, then
   a. Append effect to parent.[[Children]].
   b. If step 5 was performed, FlushCount is not flushes, and effect.[[Destroyed]] is false, then
      i. For effect and each descendant b of effect with no root effect on the path from effect to b, if it is a branch effect, set its [[Status]] to clean.
      ii. For each descendant d of effect, in tree order, that is not a branch or root effect, has not been destroyed and whose [[Status]] is not clean, perform ScheduleEffect(d, d.[[Status]]) ([[ref:sec-scheduleeffect]]).
7. Return effect.
```

An effect is appended to the children of its parent only after its first run (step 6). Effects that are created during that run as children of the same parent (for example by a derived that the run reads for the first time, whose owner is the parent) therefore come before it in tree order.

A flush performed during the first run (a `flushSync()` called by the run, which increments FlushCount, [[ref:sec-flushbatch]]) cannot reach the effects scheduled below effect, because the traversal starts from the tree and effect is not in it yet; ResolveRoots empties the list of scheduled effects anyway. Step 6.b schedules those effects again once effect is in the tree, so that they are not lost ([[ref:reactivity.inv.no-lost-updates]]). ResolveRoots has also marked the branch effects between them and effect; step 6.b.i removes these marks, since ResolveRoots would otherwise take the effects for covered by a traversal that will not come.

A root effect does not depend on the branch in which it is created ([[ref:reactivity.effect.root-independent]]), so step 2 does not make it inert when an effect of a paused branch creates it.

> NOTE: The reference implementation copies the inert flag of the parent to root effects too, so the effects of such a root never run ([[ref:sec-annex-f-root-created-in-outro]]).

The rune-level rules for creating effects (`effect_orphan`, `effect_in_teardown`, `effect_in_unowned_derived`, and the deferral of a component's top-level `$effect` until the component has been initialized) are specified by [[ref:sec-effects]].

- [[req:reactivity.effect.pre-during-init]] A `pre` effect MUST run synchronously when it is created; in particular a top-level `$effect.pre` of a component runs while the component's script runs, before the component's DOM exists.
- [[req:reactivity.effect.user-after-mount]] A `user` effect MUST NOT run when it is created; it runs in the next flush, after the template effects of the flush have run, so the DOM it sees is up to date.
- [[req:reactivity.effect.children]] An effect created while another effect runs is a child of it. A child effect has its own dependencies and re-runs independently of its parent.
- [[req:reactivity.effect.tree-position]] An effect that runs when it is created MUST take its place among the children of its parent when its first run completes, after the children that were added to the parent during that run.
- [[req:reactivity.effect.no-dependencies]] An effect whose run reads no signal never re-runs after that run, also when a signal that only an earlier run read changes during the run, and also when the run throws; its teardown, if any, runs when it is destroyed. There are two exceptions. An effect owned by a derived runs again when it is resumed after a suspension ([[ref:reactivity.derived.disconnect-owned-effects]]). When the run was nested in another run of the same effect (by a `flushSync()` that the outer run called), the dependencies are those of the outer run once it ends.

### RunEffect ( effect ) {#sec-runeffect}

```algorithm
RunEffect(effect)
1. If effect.[[Destroyed]] is true, return unused.
2. Let previousEffect be ActiveEffect. Set ActiveEffect to effect.
3. If effect is a block effect, then for each child c of effect that is not a branch effect: if c is a root effect, set c.[[Parent]] to null and remove c from effect.[[Children]]; otherwise, perform ? DestroyEffect(c). If effect is not a block effect, perform ? DestroyEffectChildren(effect).
4. Perform ? RunTeardown(effect). Then, if effect.[[Destroyed]] is true (an error boundary that handled an exception of step 3 or 4 destroyed it), set ActiveEffect to previousEffect and return unused.
5. Set effect.[[Status]] to clean.
6. Let result be Completion(UpdateReaction(effect)).
7. Set ActiveEffect to previousEffect.
8. If result is a normal completion, then
   a. Let teardown be result's value if IsCallable(result's value) is true, null otherwise.
   b. If effect.[[Destroyed]] is true and teardown is not null, then (the effect was destroyed during the run, for example by a `flushSync()` that the run called and that re-ran its parent)
      i. Set effect.[[Teardown]] to teardown.
      ii. Return ? RunTeardown(effect).
   c. Set effect.[[Teardown]] to teardown.
9. Return ? result.
```

(If step 3 or 4 completes abruptly, ActiveEffect is restored to previousEffect before the completion propagates.)

The status becomes `clean` only after the children and the teardown have run (step 5), so a write made by one of those teardowns to a dependency of effect does not schedule effect again: the run that follows sees the write ([[ref:reactivity.inv.no-spurious-reruns]]). Step 8.b calls the teardown of a run whose effect was destroyed while the run was in progress, since nothing else would ([[ref:reactivity.inv.teardown-once]]).

- [[req:reactivity.effect.children-destroyed-first]] Before an effect re-runs, its children MUST be destroyed (their teardowns run, children before parent, [[ref:sec-destroyeffect]]), then its own teardown MUST run, then its function.
- [[req:reactivity.effect.teardown-before-rerun]] The teardown returned by a run of an effect MUST run before the next run of that effect.
- [[req:reactivity.effect.non-function-return]] A value returned by the function of an effect that is not callable MUST be ignored: the effect has no teardown, and no error is thrown when it re-runs or is destroyed.

### UpdateReaction ( reaction ) {#sec-updatereaction}

UpdateReaction runs the function of a derived or an effect, recording what it reads.

```algorithm
UpdateReaction(reaction)
1. Save ActiveReaction, Untracking, the current component context and the current run record (the run record of the enclosing UpdateReaction in progress, or null).
2. Let run be a new run record with [[Reaction]] reaction, [[Reads]] a new empty List, [[ReadVersions]] a new empty Map, [[Writes]] a new empty List, [[Owned]] a new empty List, [[Start]] WriteVersion, [[Disconnected]] false. Make run the current run record.
3. Set ActiveReaction to null if reaction is a branch or root effect, reaction otherwise.
4. Set Untracking to false. Set the current component context to reaction's [[Context]].
5. If the last run of reaction that has ended requested an abort signal, abort it ([[ref:sec-reactivity-abort-signal]]).
6. Let completion be Completion(Call(reaction.[[Fn]], undefined)).
7. If completion is a normal completion, then
   a. Set reaction.[[HasRun]] to true.
   b. Perform CommitDependencies(reaction, run, completion's value, false). If reaction is an effect, perform WeakenPreviousMarks(reaction, run).
   c. If reaction is an effect, the runes flag is true, run.[[Reads]] is not empty, run.[[Writes]] is not empty, Untracking is false and reaction.[[Status]] is clean, perform ScheduleSelfInvalidation(reaction, run.[[Writes]]).
   d. If reaction is an effect, the runes flag is true, reaction.[[Destroyed]] is false, reaction.[[Status]] is clean, and for some (dep, version) of reaction.[[Deps]], dep.[[Version]] is not version and ChangedByOthers(dep, run) is true, perform ScheduleEffect(reaction, dirty).
   e. If reaction is an effect, the runes flag is true, reaction.[[Destroyed]] is false, reaction.[[Status]] is clean, and for some derived dep of reaction.[[Deps]], dep.[[Status]] is not clean and ChangedByOthers(dep, run) is true, perform ScheduleEffect(reaction, maybe-dirty).
   f. If the saved ActiveReaction is not null and is not reaction, append the elements of run.[[Writes]] to the [[Writes]] of the saved run record ([[ref:reactivity.set.self-invalidation.nested]]).
8. Else,
   a. Let error be completion's value.
   b. Let handled be Completion(HandleError(error)) ([[ref:sec-handleerror]]).
   c. If handled is a normal completion, perform CommitDependencies(reaction, run, handled's value, handled's value is error); let completion be handled.
   d. Else, perform CommitDependencies(reaction, run, error, true); let completion be handled.
   e. If reaction is an effect, perform WeakenPreviousMarks(reaction, run).
9. Restore the values saved in step 1.
10. Return ? completion.
```

### ChangedByOthers ( signal, run ) {#sec-changedbyothers}

A run may write the sources that it creates without running again ([[ref:reactivity.owned.effect-sync]]), but such a write can change a derived that the run has read. ChangedByOthers returns whether signal can have changed since the start of run for another reason.

```algorithm
ChangedByOthers(signal, run)
1. If signal is a source, or a derived with an assigned value, then
   a. If signal.[[Version]] is not greater than run.[[Start]], return false.
   b. If experimental async mode is off and signal is an element of run.[[Owned]], return false.
   c. Return true.
2. For each (dep, version) of signal.[[Deps]] for which no ChangedByOthers operation is in progress, if ChangedByOthers(dep, run) is true, return true.
3. Return false.
```

(An operation for dep is in progress only if a derived depends on itself, [[ref:reactivity.derived.self-reference]].)

### WeakenPreviousMarks ( effect, run ) {#sec-weakenpreviousmarks}

While an effect runs, the edges of its previous run still exist, so a write made by a run nested in it (for example by a child `$effect.pre`) can mark it `dirty` through a signal that only the previous run read. WeakenPreviousMarks leaves the decision to IsDirty in that case.

```algorithm
WeakenPreviousMarks(effect, run)
1. For each s of run.[[Reads]], if s is a source, or a derived with an assigned value, and s.[[Version]] > run.[[Start]], return unused.
2. If effect.[[Status]] is dirty, set effect.[[Status]] to maybe-dirty.
3. If CurrentBatch is not null and CurrentBatch.[[Unprocessed]] has a pair for effect, set the status of the pair to maybe-dirty.
4. Return unused.
```

An effect is marked `dirty`, and not `maybe-dirty`, only by a write to a signal that it depends on directly. If the run read no signal that was written since it started, such a mark comes from an edge of the previous run. IsDirty then compares the versions that the run recorded with the current ones: it finds the effect clean, unless a derived that the run read has changed since.

> NOTE: The reference implementation keeps the mark, so the effect runs again ([[ref:sec-annex-f-self-invalidation-dropped]]).

### CommitDependencies ( reaction, run, value, isError ) {#sec-commitdependencies}

```algorithm
CommitDependencies(reaction, run, value, isError)
1. If reaction is an effect that was destroyed during the run, then
   a. If the run requested an abort signal, abort it ([[ref:reactivity.abort.destroy]]).
   b. Return unused.
2. If run.[[Disconnected]] is true, abort the signal of the run ([[ref:reactivity.abort.disconnect]]). Let old be the signals of reaction.[[Deps]].
3. Set reaction.[[Deps]] to the List of (s, v) for each s of run.[[Reads]], in order, where v is run.[[ReadVersions]][s] if reaction is an effect and run.[[ReadVersions]] has an entry for s, and s.[[Version]] otherwise.
4. If reaction is connected, then
   a. For each s of run.[[Reads]] that is not in old, append reaction to s.[[Reactions]].
   b. For each s of old that is not in run.[[Reads]], perform RemoveReaction(s, reaction).
5. If reaction is a derived, perform SetDerivedValue(reaction, value, isError). Then, if run.[[Disconnected]] is true, set reaction.[[Status]] to dirty.
```

If reaction is a derived that is not connected, step 4 is not performed. It is implementation-defined whether RemoveReaction(s, reaction) is then performed for each signal s of old that is not in run.[[Reads]] (Annex E). This is observable only when s is a derived that no reaction in [[Reactions]] depends on: its owned effects are suspended and the abort signal of its last run is aborted.

run.[[Disconnected]] is true if reaction is a derived that was disconnected during the run, after the run had requested an abort signal (step 2.b of [[ref:sec-removereaction]]). The value of the run is stored, but its signal is aborted, so the next read evaluates the derived again.

> NOTE: The reference implementation marks the derived `dirty` when it is disconnected (`remove_reaction` in `runtime.js`), but replaces the status when it stores the value of the run, so the next read returns the value of the aborted run ([[ref:sec-annex-f-abort-disconnect-own-run]]).

The version that an effect records for a dependency is the version that the first read of it in the run saw (step 4 of Get); a derived records the version that the dependency has when the run ends. A dependency of an effect that changed during the run after it was read therefore has a version different from the recorded one: IsDirty finds the reaction dirty if a write marked it, and step 7.d of UpdateReaction schedules an effect that nothing marked (for example because the edge did not exist yet, or because a `flushSync()` called by the run processed the write), unless only writes to owned sources of the run changed it. The steps 7.c to 7.e apply only in runes mode: a callback of a legacy component does not run again because of its own writes ([[ref:legacy.lifecycle.self-write]]). Step 7.e does the same as step 7.d for a derived that such a write marked and that has not been evaluated since, so that its version is still the recorded one: for example, the first run of an effect reads a derived and then creates an effect root in which a `pre` effect writes a source of the derived. A derived can change a dependency during its run only in `untrack` ([[ref:reactivity.set.unsafe-mutation.untracked]]) or in code that runs with ActiveReaction null, such as a managed listener. Such a change does not make it run again: the recorded versions are those after the change, and it is evaluated again only when a dependency changes later.

In step 3, run.[[ReadVersions]] of an effect has no entry for a signal only if every tracked read of it in the run completed abruptly in step 3 of Get (for example a derived that throws `derived_references_self`, [[ref:reactivity.derived.self-reference]], in a run that catches the exception and goes on, or that ends with it); the version recorded is then the one the signal has when the run ends.

> NOTE: The reference implementation records the version that each dependency has when the run ends (`update_dependencies` in `runtime.js`), so a write made during the run after the read is not seen when the write reaches the effect through a derived (which only marks it `maybe-dirty`: through an edge of its previous run, which also skips the self-invalidation, or through the self-invalidation, when the run read the derived again after the write), or when it is made by the effects of a nested `flushSync()` in the first run of the effect. The effect is not run again although it read an old value ([[ref:sec-annex-f-inv-read-version]]).

### RemoveReaction ( signal, reaction ) {#sec-removereaction}

```algorithm
RemoveReaction(signal, reaction)
1. Remove reaction from signal.[[Reactions]].
2. If signal is a derived, signal.[[Reactions]] is now empty, and signal is not among the [[Reads]] of any run record in progress (the current run record and those of the enclosing UpdateReaction operations), then
   a. Set signal.[[Connected]] to false.
   b. If the last completed run of signal requested an abort signal, abort it and set signal.[[Status]] to dirty. If a run of signal is in progress and has requested an abort signal, set the [[Disconnected]] field of its run record to true: that signal is aborted when the run ends (step 2 of [[ref:sec-commitdependencies]]).
   c. Otherwise, if signal.[[HasRun]] is true, set signal.[[Status]] to maybe-dirty if it has dependencies, clean otherwise.
   d. Perform ? SuspendOwnedEffects(signal) ([[ref:sec-suspendownedeffects]]).
   e. For each (dep, version) of signal.[[Deps]], perform ? RemoveReaction(dep, signal).
```

A run that has read signal adds itself to signal.[[Reactions]] only when it commits its dependencies, so until then the reads of the runs in progress are what keeps signal connected. In `$effect(() => { if (!c) log(d); log(e); })` with `e = $derived(c ? d : 0)`, the effect reads `d` and then `e`, whose re-evaluation stops reading `d`; `d` must stay connected, since the effect depends on it once its run ends.

> NOTE: The reference implementation (`remove_reaction` in `runtime.js`, since sveltejs/svelte#13292, "avoid disconnecting deriveds that are still active") only looks at the reads of the innermost run, as this step did before. It disconnects `d` in the example, and later writes to the dependencies of `d` do not reach the effect ([[ref:sec-annex-f-inv-disconnected]]).

## Teardown functions {#sec-reactivity-teardown}

### RunTeardown ( effect ) {#sec-runteardown}

```algorithm
RunTeardown(effect)
1. Let teardown be effect.[[Teardown]].
2. If teardown is null, return unused.
3. Set effect.[[Teardown]] to null.
4. Save InTeardown, ActiveReaction and TeardownView. Set InTeardown to true and ActiveReaction to null.
5. Let completion be Completion(Call(teardown, null)).
6. Restore InTeardown, ActiveReaction and TeardownView.
7. If completion is an abrupt completion, perform ? InvokeErrorBoundary(completion's value, effect.[[Parent]]) ([[ref:sec-invokeerrorboundary]]).
8. Return unused.
```

Step 3 makes a teardown the counterpart of one run: once called, it is not the teardown of the effect any more. Only a run that completes normally stores a new one (step 8 of [[ref:sec-runeffect]]), so after a run that throws the effect has no teardown, and neither its next run nor its destruction calls one.

- [[req:reactivity.effect.teardown-cleared]] A teardown function MUST NOT be called again after it has been called. When the run that follows the call throws, the effect has no teardown: the teardown is not called again before the next run, nor when the effect is destroyed (for example by the error boundary that handles the exception).

> NOTE: The reference implementation (`execute_effect_teardown` in `reactivity/effects.js`) does not clear the teardown, and `update_effect` in `runtime.js` replaces it only when the run returns. After a run that throws, it calls the teardown of the run before again: before the next run when no boundary handled the exception, or at once when the boundary that handles it destroys the effect ([[ref:sec-annex-f-teardown-repeated]]).

If an error boundary handles the exception (step 7 returns normally), the operation that ran the teardown continues: the remaining teardowns of a destruction run. Otherwise the exception propagates out of RunTeardown and, through the `?` of the callers, out of the operation that destroyed or re-ran the effect ([[ref:reactivity.error.teardown]]).

### Teardown view {#sec-teardown-view}

A teardown is the counterpart of the run that returned it, so it sees the world as that run saw it. While a batch is flushed, the **teardown view** of the flush maps each source written by the batch to the value (and version) it had before the batch's first write to it (RecordPreviousValue, called by InternalSet, records it). The entries of earlier batches of the same flush are dropped when a batch is done, unless they are also entries of the next batch ([[ref:sec-processbatch]]), so the teardowns run by a batch see the writes of the batches before it. A write made while a teardown runs, even of a value equal to the current one, removes the source from the view (TeardownWrite), so the teardown sees its own writes, and so do the teardowns that run after it. A write made by a user effect while the batch commits goes to the next batch, and RecordPreviousValue replaces the entry of the source with the value the source had when the user effects started; the teardowns that run in the rest of the commit see that value, next to the values from before the batch of the sources that no user effect wrote ([[ref:reactivity.inv.teardown-view]]).

### TeardownWrite ( source ) {#sec-teardownwrite}

```algorithm
TeardownWrite(source)
1. For TeardownView and each teardown view saved by an enclosing FlushBatch ([[ref:sec-flushbatch]]), remove the entry for source, if any, and clear the cached deriveds of the view.
2. Return unused.
```

### TeardownValue ( signal ) {#sec-teardownvalue}

```algorithm
TeardownValue(signal)
1. If TeardownView is null, set TeardownView to a new teardown view with no entries (RunTeardown discards it when the teardown returns).
2. If signal is a source and TeardownView has an entry for signal, return that entry.
3. If signal is a derived, then
   a. If TeardownView has a cached value for signal, return it.
   b. If signal.[[HasRun]] is true and, for each (dep, version) of signal.[[Deps]], the version of dep in TeardownView equals version, let held be signal's current value.
   c. Otherwise, if development mode is on and signal is already being evaluated (step 3 of [[ref:sec-executederived]]), throw a runtime error with code `derived_references_self`. If not, evaluate signal's function with Get reading through the teardown view, without storing the result in signal. Let held be the result (a value or an error value), with version M, where M is the greatest version, in TeardownView, of the signals that the evaluation read outside `untrack` (0 if none). However, if the result is not an error value, signal.[[HasRun]] is true, signal.[[IsError]] is false, signal.[[Version]] < M, and signal.[[Equals]](result, signal.[[Value]]) is true, held has signal.[[Version]].
   d. Cache held for signal in TeardownView and return it.
4. Return empty.
```

- [[req:reactivity.effect.teardown-previous-values]] A teardown that runs during a flush (because its effect re-runs or is destroyed by the flush) MUST see, when it reads sources and deriveds, the values they had before the writes of the batch being flushed, except for sources written by teardowns ([[ref:reactivity.effect.teardown-own-writes]]) and by the user effects of the batch, except for the teardowns that an eager re-run of a block effect, or a commit action that it recorded, runs ([[ref:reactivity.effect.eager-block]]), and except when an effect calls `flushSync()` during the flush: the flush that this starts also reverts writes of the enclosing flush, the writes made by the effects that it runs are visible to the teardowns that the enclosing flush calls afterwards, and a source that an effect writes after the call shows the value from before the batch that this write starts ([[ref:reactivity.inv.teardown-view]]).
- [[req:reactivity.effect.teardown-own-writes]] Writes made by a teardown MUST be visible to it and to the teardowns that run after it in the batch, including a write of a value equal to the source's current value (after which the teardown sees the current value instead of the value from before the batch); deriveds that it reads afterwards are computed from these values. If an effect writes the source again afterwards in the same flush, or if the later teardown runs in a flush that an effect started with `flushSync()`, the source shows the value that [[ref:reactivity.inv.teardown-view]] gives instead.
- [[req:reactivity.effect.teardown-view-batches]] A teardown run by a batch that is processed after other batches in the same flush MUST see the writes of those earlier batches: only the writes of its own batch are reverted.
- [[req:reactivity.effect.teardown-current-values-outside-flush]] A teardown that runs outside a flush (for example because an effect root is destroyed by an event handler, or a component is unmounted) MUST see the current values, including writes that have not been flushed yet.

## Destroying effects {#sec-reactivity-destroy}

### DestroyEffect ( effect ) {#sec-destroyeffect}

```algorithm
DestroyEffect(effect)
1. Remove the DOM nodes owned by effect, if any (only for the topmost destroyed effect that owns nodes; descendants' nodes are removed with it).
2. Perform ? DestroyEffectChildren(effect).
3. For each (s, v) of effect.[[Deps]], perform ? RemoveReaction(s, effect).
4. Stop the transitions of effect ([[ref:sec-transitions]]).
5. Perform ? RunTeardown(effect).
6. Set effect.[[Destroyed]] to true. Remove effect from its parent's [[Children]].
7. Return unused.
```

DestroyEffect does not abort the abort signal of effect itself; DestroyEffectChildren aborts the signals of the children it destroys ([[ref:reactivity.abort.destroy]]).

### DestroyEffectChildren ( effect ) {#sec-destroyeffectchildren}

```algorithm
DestroyEffectChildren(effect)
1. Let children be effect.[[Children]]. Set effect.[[Children]] to a new empty List.
2. For each child c of children, in order, do
   a. If the last completed run of c requested an abort signal, abort it. (The signal of a run in progress is aborted when that run ends, step 1 of [[ref:sec-commitdependencies]].)
   b. If c is a root effect, set c.[[Parent]] to null (it becomes independent; if it has been marked for the traversal in progress, step 5.c of [[ref:sec-processbatch]] still visits it).
   c. Else, perform ? DestroyEffect(c).
3. Return unused.
```

- [[req:reactivity.effect.teardown-on-destroy]] Destroying an effect MUST run the teardowns of all its descendants and then its own: the children of an effect are destroyed in the order of [[Children]] (creation order, except that an each block moves the effects of the items that it moves, [[ref:sec-createeachblock]]), each child's descendants before the child.
- [[req:reactivity.effect.destroyed-not-run]] A destroyed effect MUST NOT run again, even if it was scheduled before it was destroyed in the same flush, or if the teardowns that precede its next run destroyed it (step 4 of [[ref:sec-runeffect]]).

## Pausing and resuming {#sec-reactivity-pause}

A subtree is **paused** while it plays outro transitions before being destroyed ([[ref:sec-transitions]]).

### PauseEffect ( effect, callback ) {#sec-pauseeffect}

```algorithm
PauseEffect(effect, callback)
1. Mark effect as the root of a paused subtree.
2. Set [[Inert]] to true on effect and on its descendants (stopping at root effects), collecting the outro transitions of the subtree that apply (local transitions, and global ones of descendants).
3. When all collected transitions have finished (immediately if there are none), perform DestroyEffect(effect) and call callback, if any.
```

### ResumeEffect ( effect ) {#sec-resumeeffect}

```algorithm
ResumeEffect(effect)
1. Unmark effect as the root of a paused subtree.
2. For effect and each descendant d that is inert (skipping subtrees that were paused for their own reasons), do
   a. Set d.[[Inert]] to false.
   b. If d.[[Status]] is not clean, perform ScheduleEffect(d, maybe-dirty).
   c. Play the intro transitions of d that apply.
```

- [[req:reactivity.effect.paused-not-run]] An inert effect MUST NOT run, even if its dependencies change, except for its first run if it runs when it is created (step 5 of [[ref:sec-createeffect]]; for example a `pre` effect that a running effect creates after a `flushSync()` paused its branch), and for a run started by ResumeOwnedEffects ([[ref:sec-resumeownedeffects]]).
- [[req:reactivity.effect.resume]] When an inert effect is resumed, it MUST be scheduled if a dependency changed while it was inert, so that it re-runs with the current values.
