---
id: sec-reactivity-writes
title: Writing sources
---

## Set ( source, value ) {#sec-set}

Set is what an assignment to a `$state` variable or to a state proxy property does on the client (after the value is wrapped in a state proxy, [[ref:sec-state]]).

```algorithm
Set(source, value)
1. Perform ? CheckMutation(source).
2. Return InternalSet(source, value).
```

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
- [[req:reactivity.set.unsafe-mutation.block]] Writing a source while a block effect evaluates the expression of a control-flow block (for example the condition of `{#if}`) MUST throw a runtime error with code `state_unsafe_mutation`.
- [[req:reactivity.set.unsafe-mutation.owned]] Writing a source that the running derived created during the same evaluation MUST NOT throw.
- [[req:reactivity.set.unsafe-mutation.untracked]] A write made inside `untrack` while a derived runs MUST NOT throw `state_unsafe_mutation`.
- [[req:reactivity.set.effects-may-write]] Writes made while a `user`, `pre` or `render` effect runs (including the functions of template expressions) are allowed. They schedule the affected effects like any other write.

> NOTE: The `state_unsafe_mutation` rule keeps deriveds and block expressions free of side effects on state, so that their evaluation, which may happen at any time a value is needed, never invalidates other reactions. A render effect that writes a source it reads invalidates itself forever and ends in `effect_update_depth_exceeded` ([[ref:batch.depth-exceeded]]).

### InternalSet ( source, value ) {#sec-internalset}

```algorithm
InternalSet(source, value)
1. If source.[[IsError]] is false and source.[[Equals]](value, source.[[Value]]) is true, return value.
2. Let batch be EnsureBatch() ([[ref:sec-ensurebatch]]).
3. If source is a derived whose [[Status]] is dirty and that has no assigned value, perform ExecuteDerived(source) (this is the assignment to a writable derived, [[ref:sec-derived]]).
4. Perform RecordPreviousValue(batch, source) ([[ref:sec-teardown-view]]).
5. Set source.[[Value]] to value, source.[[IsError]] to false and source.[[Version]] to NewVersion().
6. If source is a derived, mark the value as assigned (it holds until a dependency of the derived changes, [[ref:sec-derived]]).
7. Perform MarkReactions(source, dirty).
8. If the runes flag is true, ActiveEffect is not null, ActiveEffect is not a branch or root effect, and ActiveEffect is running and its status is `clean`, then
   a. Append source to the writes of the run of ActiveEffect ([[ref:sec-scheduleselfinvalidation]]).
9. Return value.
```

Set returns the written value; the assignment expression evaluates to it.

- [[req:reactivity.set.schedules]] A write that changes a source MUST NOT run any effect synchronously (other than eager effects, [[ref:sec-reactivity-effect-kinds]]): the effects that depend on the source are scheduled in the current batch and run when the batch is flushed. The DOM is not updated before the flush.

### MarkReactions ( signal, status ) {#sec-markreactions}

```algorithm
MarkReactions(signal, status)
1. For each reaction r of signal.[[Reactions]], do
   a. If the runes flag is false and r is ActiveEffect, continue (legacy mode, [[ref:sec-annex-b-legacy]]).
   b. If r is an eager effect, then
      i. If r.[[Status]] is not dirty, set r.[[Status]] to status.
      ii. Add r to the eager effects to run once the write completes ([[ref:sec-reactivity-effect-kinds]]).
   c. Else, if r is a derived, then
      i. If r.[[Status]] is not dirty, set r.[[Status]] to status.
      ii. Perform MarkReactions(r, maybe-dirty).
   d. Else, if r.[[Status]] is not dirty, perform ScheduleEffect(r, status) ([[ref:sec-scheduleeffect]]).
```

Marking never evaluates a derived. A derived reachable from the source through several paths is marked once per path; the result does not depend on the number of paths.

## Self-invalidation {#sec-reactivity-self-invalidation}

An effect that writes a source and also depends on it must run again, otherwise the effect would not observe its own write the next time it runs. While the effect runs, the edge from the source to the effect may not exist yet (it is created when the run ends), so the writes of the run are recorded (step 8 of InternalSet) and checked afterwards.

### ScheduleSelfInvalidation ( effect, writes ) {#sec-scheduleselfinvalidation}

This operation is performed at the end of a successful run of effect ([[ref:sec-updatereaction]]), if the runes flag is true, the run read at least one signal, Untracking is false, and effect.[[Status]] is still `clean`.

```algorithm
ScheduleSelfInvalidation(effect, writes)
1. For each source s of writes, do
   a. If experimental async mode is off and s is an owned source of the run, continue.
   b. Perform Reach(s, true).
2. Return unused.

where Reach(signal, direct) is:
1. For each reaction r of signal.[[Reactions]], do
   a. If r is a derived, perform Reach(r, false).
   b. Else, if r is effect, perform ScheduleEffect(effect, dirty if direct is true, maybe-dirty otherwise).
```

- [[req:reactivity.set.self-invalidation]] If, during a run, an effect changes a source and, at the end of that run, the effect depends on that source (directly, or through deriveds whose value then changes), the effect MUST be scheduled to run again in the same flush. This holds whether the write came before or after the read. A write to a source the effect does not depend on after the run does not schedule it.

> NOTE: An effect such as `$effect(() => { if (count < 3) count++; })` therefore runs until the condition stops it (here four times). An effect that always changes a source it reads never stops, and the flush ends with `effect_update_depth_exceeded` ([[ref:batch.depth-exceeded]]).
