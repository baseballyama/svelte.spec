---
id: sec-reactivity-writes
title: Writing sources
---

## Writing a source {#sec-reactivity-writing}

### Set ( source, value ) {#sec-set}

Set is what an assignment to a `$state` variable or to a state proxy property does on the client (after the value is wrapped in a state proxy, [[ref:sec-state]]). The reactive classes of `svelte/reactivity` write their internal sources with Set too.

```algorithm
Set(source, value)
1. Perform ? CheckMutation(source).
2. Return InternalSet(source, value, user).
```

The runtime also writes some sources of its own with InternalSet(source, value, internal), without CheckMutation: the item and index sources of `{#each}` blocks ([[ref:sec-control-flow]]), the value source of `{#await}` blocks, and the pending count of error boundaries ([[ref:sec-svelte-boundary]]). The second argument of InternalSet, the **origin** of the write, only matters while a batch traverses the effect tree ([[ref:sec-markreactions]]).

### CheckMutation ( source ) {#sec-checkmutation}

```algorithm
CheckMutation(source)
1. If ActiveReaction is null, return unused.
2. If Untracking is true and ActiveReaction is not an eager effect ([[ref:sec-reactivity-effect-kinds]]), return unused.
3. If the runes flag is false, return unused.
4. If ActiveReaction is a derived, a block effect, an async reaction ([[ref:sec-async]]) or an eager effect, and source is not an owned source of ActiveReaction ([[ref:sec-reactivity-owned-sources]]), then
   a. Throw a runtime error with code `state_unsafe_mutation`.
5. Return unused.
```

- [[req:reactivity.set.unsafe-mutation.derived]] Writing a source while a derived is evaluated MUST throw a runtime error with code `state_unsafe_mutation`, unless the source is owned by the derived or the write is made inside `untrack`. The error propagates like any exception thrown by the derived ([[ref:sec-reactivity-errors]]).
- [[req:reactivity.set.unsafe-mutation.block]] Writing a source while a block effect evaluates the expression of a control-flow block or of another construct that a block effect evaluates MUST throw a runtime error with code `state_unsafe_mutation`, unless the source is owned by the block effect or the write is made inside `untrack`. These expressions are the condition of `{#if}` and `{:else if}`, the collection of `{#each}`, the expression of `{#await}` and of `{#key}`, the expression that yields the snippet of `{@render}`, the `this` expression of `<svelte:element>`, and the expression that names a dynamic component.
- [[req:reactivity.set.unsafe-mutation.owned]] Writing a source that the running derived created during the same evaluation MUST NOT throw.
- [[req:reactivity.set.unsafe-mutation.untracked]] A write made inside `untrack` while a derived runs MUST NOT throw `state_unsafe_mutation`.
- [[req:reactivity.set.unsafe-mutation.eager]] A write made while an eager effect runs (for example in the callback of `$inspect(...).with`, which runs untracked) to a source that is not an owned source of the eager effect MUST throw a runtime error with code `state_unsafe_mutation`, even inside `untrack`; a write to a source that the eager effect created during its run MUST NOT throw (step 4 of CheckMutation, [[ref:state.unsafe-mutation.eager]]). The error propagates out of the write that ran the eager effect ([[ref:sec-reactivity-effect-kinds]]).
- [[req:reactivity.set.effects-may-write]] Writes made by code that a `user`, `pre` or `render` effect runs directly are allowed; they schedule the affected effects like any other write. For a render effect this includes code reached from a template expression that the render effect evaluates itself (for example a getter reached by a member access in an expression tag). A template expression that the template memoizes in a derived (an expression that contains a call, [[ref:sec-state-unsafe-mutation]]) is evaluated by that derived, so a write made while it is evaluated throws `state_unsafe_mutation` ([[ref:reactivity.set.unsafe-mutation.derived]]).

> NOTE: The `state_unsafe_mutation` rule keeps deriveds and block expressions free of side effects on state, so that their evaluation, which may happen at any time a value is needed, never invalidates other reactions. A render effect that writes a source it reads invalidates itself forever and ends in `effect_update_depth_exceeded` ([[ref:batch.depth-exceeded]]).

### InternalSet ( source, value, origin ) {#sec-internalset}

```algorithm
InternalSet(source, value, origin)
1. If source.[[IsError]] is false and source.[[Equals]](value, source.[[Value]]) is true, then
   a. If InTeardown is true, perform TeardownWrite(source) ([[ref:sec-teardownwrite]]).
   b. Return value.
2. Let batch be EnsureBatch() ([[ref:sec-ensurebatch]]).
3. If source is a derived whose [[Status]] is dirty and that has no assigned value, perform ExecuteDerived(source) (this is the assignment to a writable derived, [[ref:sec-derived]]).
4. Perform RecordPreviousValue(batch, source) ([[ref:sec-recordpreviousvalue]]).
5. Set source.[[Value]] to value, source.[[IsError]] to false and source.[[Version]] to NewVersion().
6. If source is a derived, mark the value as assigned (it holds until a dependency of the derived changes, [[ref:sec-derived]]).
7. Perform MarkReactions(source, dirty, origin).
8. If the runes flag is true, then
   a. Let run be the run record of the innermost UpdateReaction in progress ([[ref:sec-updatereaction]]), if any.
   b. If run is not null, and either run.[[Reaction]] is a derived, or ActiveEffect is not null, is not a branch or root effect and has the [[Status]] `clean`, append source to run.[[Writes]] ([[ref:sec-scheduleselfinvalidation]]).
9. Return value.
```

Set returns the written value; the assignment expression evaluates to it.

- [[req:reactivity.set.schedules]] A write that changes a source MUST NOT run any effect synchronously (other than eager effects, [[ref:sec-reactivity-effect-kinds]], and the eager re-run of block effects during the user effects of a flush, [[ref:sec-runusereffects]]): the effects that depend on the source are scheduled and run when the batch is flushed. The DOM is not updated before the flush.

### MarkReactions ( signal, status, origin ) {#sec-markreactions}

```algorithm
MarkReactions(signal, status, origin)
1. For each reaction r of signal.[[Reactions]], do
   a. If r is an effect, a run of r is in progress, and either r is ActiveEffect or, outside experimental async mode, the source whose write performs the marking is an owned source of that run ([[ref:reactivity.owned.effect-sync]]), continue (whether the running effect must run again is decided at the end of its run, by ScheduleSelfInvalidation; in legacy mode, [[ref:sec-annex-b-legacy]], it is not).
   b. If r is an eager effect, then
      i. If r.[[Status]] is not dirty, set r.[[Status]] to status.
      ii. Add r to the eager effects to run once the write completes ([[ref:sec-reactivity-effect-kinds]]).
   c. Else, if r is a derived, then
      i. If r.[[Status]] is not dirty, set r.[[Status]] to status.
      ii. Perform MarkReactions(r, maybe-dirty, origin).
   d. Else, if r.[[Status]] is not dirty, then
      i. If r is a block effect and EagerBlocks is not null, set r.[[Status]] to status and append r to EagerBlocks if it is not already in it ([[ref:sec-runusereffects]]).
      ii. If origin is user and TraversalUpdates is not null, then
          1. Set r.[[Status]] to status.
          2. Append r to TraversalUpdates ([[ref:sec-processbatch]]).
      iii. Else, perform ScheduleEffect(r, status) ([[ref:sec-scheduleeffect]]).
```

ActiveEffect is also the owner of a derived that other code evaluates (step 4 of [[ref:sec-executederived]]) while no run of the owner is in progress. A write in `untrack` made by that derived does schedule the owner if it depends on the source, which is why step 1.a asks for a run in progress.

Marking never evaluates a derived. A derived reachable from the source through several paths is marked once per path; the result does not depend on the number of paths.

TraversalUpdates is not null while a batch traverses the effect tree (step 3 of ProcessBatch). A write made by user code at that time (for example by a `pre` effect) marks the effects it affects as dirty without scheduling them: the traversal in progress runs those that it has not visited yet, and the others are scheduled in a new batch after the traversal ([[ref:reactivity.effect.invalidated-during-traversal]]). A write made by the runtime itself at that time (origin internal, for example when an `{#each}` block updates the item sources of its items) schedules the affected effects in the batch being processed, which traverses the tree again.

## Self-invalidation {#sec-reactivity-self-invalidation}

An effect that writes a source and also depends on it must run again, otherwise the effect would not observe its own write the next time it runs. While the effect runs, the edge from the source to the effect may not exist yet (it is created when the run ends), so the writes of the run are recorded (step 8 of InternalSet) and checked afterwards.

The writes recorded for a run include the writes recorded for the runs nested in it: when a run of a reaction ends normally inside the run of another reaction (for example a child effect created and run synchronously, or a derived evaluated, while a parent effect runs), its writes are appended to the writes of the enclosing run ([[ref:sec-updatereaction]]).

### ScheduleSelfInvalidation ( effect, writes ) {#sec-scheduleselfinvalidation}

This operation is performed at the end of a successful run of effect ([[ref:sec-updatereaction]]), if the runes flag is true, the run read at least one signal, Untracking is false, and effect.[[Status]] is still `clean`.

```algorithm
ScheduleSelfInvalidation(effect, writes)
1. For each source s of writes, do
   a. If experimental async mode is off and s is an owned source of the run, continue.
   b. Perform ReachSelfInvalidation(effect, s, true).
2. Return unused.
```

### ReachSelfInvalidation ( effect, signal, direct ) {#sec-reachselfinvalidation}

```algorithm
ReachSelfInvalidation(effect, signal, direct)
1. For each reaction r of signal.[[Reactions]], do
   a. If r is a derived, perform ReachSelfInvalidation(effect, r, false).
   b. Else, if r is effect, perform ScheduleEffect(effect, dirty if direct is true, maybe-dirty otherwise).
2. Return unused.
```

Since the edges were committed at the end of the run, an effect that reads the source through a derived is scheduled `maybe-dirty`, and IsDirty then decides: the effect runs again only if the derived, brought up to date, has a version different from the one the run recorded, which is the version that the first read of the derived in the run saw ([[ref:sec-commitdependencies]]).

ScheduleSelfInvalidation is skipped if the effect is no longer `clean` when its run ends (a run nested in it wrote a source and marked it): it has been scheduled already, and IsDirty compares the versions that the run read with the current ones.

> NOTE: The reference implementation marks the running effect through the edges of its previous run, so an effect that writes a source which only its previous run read runs once more ([[ref:sec-annex-f-self-invalidation-dropped]]). Step 1.a of MarkReactions had the same defect, and so had the end of a run when a run nested in it wrote the source ([[ref:sec-weakenpreviousmarks]]). The corrected steps were checked with the executable model and the invariant oracle of Annex D on generated programs.

- [[req:reactivity.set.self-invalidation]] If, during a run, an effect changes a source and, at the end of that run, the effect depends on that source directly, the effect MUST be scheduled to run again in the same flush, whether the write came before or after the read. If the effect depends on the source only through deriveds, it MUST run again if one of those deriveds, brought up to date, has a version different from the version that the first read of it in the run saw, and the write MUST NOT run it again otherwise: a write made after the run first read the derived re-runs the effect if it changes the derived, also when the run read the derived again after the write and so saw the new value; a write made before the first read of the derived (whose effect the run already saw) does not. A write to a source the effect does not depend on after the run does not schedule it. Outside experimental async mode, neither does a write to an owned source of the run, also when the effect depends on the source through deriveds ([[ref:reactivity.owned.effect-sync]]).
- [[req:reactivity.set.self-invalidation.nested]] Writes made by a run nested in the run of an effect (for example by a child `$effect.pre` that runs synchronously when the parent creates it) MUST count as writes of the enclosing run: if the parent depends on the written source at the end of its run, it runs again.

> EXAMPLE: With `let s = $state(0)`, `const d = $derived(s * 2)` and a plain variable `once`, the effect `$effect(() => { const first = d; if (once) { once = false; s = 1; } const second = d; })` reads `d` as 0, writes `s`, and reads `d` as 2. It runs a second time (reading 2 twice): the version of `d` differs from the one that its first read saw, although the value at the end of the run is the value that the run saw last.

> NOTE: An effect such as `$effect(() => { if (count < 3) count++; })` therefore runs until the condition stops it (here four times). An effect that always changes a source it reads never stops, and the flush ends with `effect_update_depth_exceeded` ([[ref:batch.depth-exceeded]]).
