---
id: sec-reactivity-scheduling
title: Batches and scheduling
---

## Batches {#sec-reactivity-batches}

A **batch** is a record that collects the writes made between two flushes and the effects they scheduled.

| Field | Value |
|---|---|
| [[Scheduled]] | a List of effects scheduled in the batch, not yet processed |
| [[Unprocessed]] | a List of (effect, status) pairs: effects that writes made while another batch committed scheduled in this batch, whose status applies only when this batch is processed |
| [[Previous]] | a Map from each source written by the batch to its value and version before the batch's first write to it |
| [[Skipped]] | a List of branch effects that the batch skips: branches that block effects re-run eagerly for this batch deselected ([[ref:sec-runusereffects]]) |
| [[CommitActions]] | a List of steps to perform when the batch commits: the DOM changes and branch destructions that eager re-runs of block effects recorded for this batch |
| [[Started]] | Boolean |
| [[Settled]] | a promise capability or null ([[ref:sec-settled]]) |

Outside experimental async mode, at most one batch receives writes at any time (CurrentBatch), and a batch is discarded once it has been flushed. With async work in flight, several batches can coexist; their interaction is specified by [[ref:sec-async]].

An effect is **skipped by** a batch if it is a branch effect in the batch's [[Skipped]], or a descendant of one with no root effect on the path between them. (A root effect does not depend on the branch in which it was created, [[ref:reactivity.effect.root-independent]].)

> NOTE: The reference implementation also takes the effects of such a root effect for skipped, so they miss a change ([[ref:sec-annex-f-root-in-skipped-branch]]).

### CurrentBatch ( ) {#sec-currentbatch}

CurrentBatch() returns the field CurrentBatch of the agent state: the batch that receives writes, or null if there have been no writes since the last flush.

### EnsureBatch ( ) {#sec-ensurebatch}

```algorithm
EnsureBatch()
1. If CurrentBatch is null, then
   a. Let batch be a new batch with empty [[Scheduled]], [[Unprocessed]], [[Previous]], [[Skipped]] and [[CommitActions]], [[Started]] false and [[Settled]] null.
   b. Set CurrentBatch to batch.
   c. If ProcessingBatch is null and IsFlushingSync is false, then
      i. Queue a microtask ([[ref:sec-microtask-flush]]) that performs: if batch.[[Started]] is false, FlushBatch(batch).
2. Return CurrentBatch.
```

### RecordPreviousValue ( batch, source ) {#sec-recordpreviousvalue}

```algorithm
RecordPreviousValue(batch, source)
1. If batch.[[Previous]] has no entry for source and source has a value (it is not uninitialized), set batch.[[Previous]][source] to source's value, version and error flag.
2. If InTeardown is true, perform TeardownWrite(source) ([[ref:sec-teardownwrite]]) and return.
3. If TeardownView is not null and batch.[[Previous]] has an entry for source, set TeardownView's entry for source to it and clear the cached deriveds of TeardownView.
```

## Scheduling {#sec-reactivity-schedule}

### ScheduleEffect ( effect [ , status ] ) {#sec-scheduleeffect}

```algorithm
ScheduleEffect(effect, status)
1. If status is not present, set status to dirty.
2. Let batch be EnsureBatch().
3. If ViewBatch is not null, ViewBatch is not batch, and effect is not ActiveReaction, then
   a. If effect is running (an UpdateReaction of it is in progress), let pending be status; otherwise let pending be maybe-dirty.
   b. If batch.[[Unprocessed]] has a pair for effect, set its status to pending unless it is dirty; otherwise append (effect, pending) to batch.[[Unprocessed]].
   c. Return unused. (effect.[[Status]] is not changed.)
4. If ProcessingBatch is not batch and ActiveReaction is null, set status to maybe-dirty.
5. If effect.[[Status]] is not dirty, set effect.[[Status]] to status.
6. Append effect to batch.[[Scheduled]].
```

Step 3 applies to writes made while a batch commits (steps 7 to 9 of ProcessBatch), which go to another batch: the effects they affect keep their status until that batch is processed, and are then checked by IsDirty. So an effect that the committing batch collected but has not run yet, and that such a write invalidates, does not run as part of the commit: it runs when the next batch is processed ([[ref:reactivity.effect.invalidated-during-user-effects]]).

> NOTE: Step 4 makes no difference to which effects run: an effect scheduled from outside any reaction is checked by IsDirty when the batch is processed, and a dependency that was written has a new version, so the effect is found dirty.

- [[req:batch.coalesce]] All writes made between two flushes MUST belong to the same batch: an effect affected by several of them runs once, when the batch is flushed, and sees the final values.

## Microtask flush {#sec-microtask-flush}

- [[req:batch.microtask]] When a write is made while no batch exists and no flush is in progress, the implementation MUST queue a microtask (with the semantics of the ECMAScript `queueMicrotask`) that flushes the batch, unless the batch has been flushed by then (for example by `flushSync()`). Until the flush, the write does not update the DOM and runs no effect, except eager effects ([[ref:reactivity.set.schedules]]). An effect that is created before the flush and that runs when it is created, such as a `pre` effect ([[ref:effect.pre.immediate]]), has its first run at that time.
- [[req:batch.microtask-order]] The microtask is queued by the first write of the batch. Consequently, it runs before any microtask that user code queued after that write, and an `await` of an already resolved promise placed after the write resumes after the flush.

## Flushing a batch {#sec-reactivity-flush-batch}

### FlushBatch ( batch ) {#sec-flushbatch}

```algorithm
FlushBatch(batch)
1. Let previousView be TeardownView. Set TeardownView to a new teardown view initialized from batch.[[Previous]] (and inheriting the entries of previousView).
2. Set FlushCount to FlushCount + 1. Let next be batch.
3. Repeat, while next is not null,
   a. Let result be Completion(ProcessBatch(next)).
   b. If result is an abrupt completion, then
      i. Set the [[Status]] of every branch or root effect that a ResolveRoots operation of a batch processed by this FlushBatch marked, and that has not been destroyed, to clean.
      ii. Set the [[Status]] of every other effect that is dirty, has not been destroyed and whose function has run (normally or not) to maybe-dirty.
      iii. Perform step 4 and return ? result.
   c. Set next to result's value.
4. If no other FlushBatch is in progress, set the flush round counter to 0. Set TeardownView to previousView. Set CurrentBatch, ProcessingBatch, ViewBatch, CollectedEffects, TraversalUpdates and EagerBlocks to null.
5. Return unused.
```

When an exception propagates out of ProcessBatch (an exception of an effect, a teardown or a derived that no error boundary handled, or `effect_update_depth_exceeded`), the flush ends: the batch being processed and any batch created during the flush are dropped, without running their remaining effects. An effect that did not run stays invalid, and runs when it is next scheduled ([[ref:reactivity.error.effect-no-boundary-ends-flush]]). Step 3.b.ii makes this possible: a write in the traversal can have made the effect `dirty`, and MarkReactions passes over a `dirty` effect, so an effect that kept this status would not be scheduled again. As `maybe-dirty`, it is scheduled by the next change of a dependency and then checked by the versions of its dependencies. An effect that has never run stays `dirty`: it has no dependencies, so IsDirty would find it clean. Step 3.b.i removes the marks of the branch and root effects that the traversal did not reach: with them, ResolveRoots would take every effect that is scheduled below them later for covered, and it would never run again.

> NOTE: The reference implementation (5.59.2) resets only the root effect that was being traversed and the effects below it, so it does neither step for the effects of other root effects ([[ref:sec-annex-f-root-error-siblings]]). When the round limit ends the flush, it resets nothing ([[ref:sec-annex-f-update-depth-waiting]]).

A FlushBatch performed by a `flushSync()` inside an effect (a nested flush) does not reset the round counter of the flush that runs the effect: its rounds count towards the same limit. Otherwise an effect that invalidates itself in every run and calls `flushSync()` in every run would never reach the limit, and the flush would not end ([[ref:reactivity.inv.termination]]).

> NOTE: The reference implementation sets the counter to 0 at the end of every flush, nested or not (`flush` in `batch.js`), so such an effect runs forever ([[ref:sec-annex-f-inv-nested-rounds]]).

### ProcessBatch ( batch ) {#sec-processbatch}

```algorithm
ProcessBatch(batch)
1. Set CurrentBatch, ProcessingBatch and ViewBatch to batch. Set batch.[[Started]] to true. If TeardownView is not null, clear its cached deriveds.
2. For each (e, s) of batch.[[Unprocessed]], in order, do
   a. If e.[[Status]] is not dirty, set e.[[Status]] to s.
   b. Append e to batch.[[Scheduled]].
3. Set batch.[[Unprocessed]] to a new empty List.
4. Let effects be a new empty List. Set CollectedEffects to effects. Let updates be a new empty List. Set TraversalUpdates to updates.
5. Repeat, while batch.[[Scheduled]] is not empty,
   a. Set the flush round counter to the counter + 1. If the counter before the increment was greater than the implementation's round limit ([[ref:batch.depth-limit]]), then
      i. Let error be a new runtime error with code `effect_update_depth_exceeded`.
      ii. If the counter before the increment was greater than the implementation's hard limit, which is greater than its round limit, throw error.
      iii. Perform ? InvokeErrorBoundary(error, the effect of the last ScheduleEffect that appended an effect). (This is not always the last element of batch.[[Scheduled]], since step 5.d appends the collected user effects.)
   b. Let roots and nested be the two Lists that ResolveRoots(batch) returns ([[ref:sec-resolveroots]]).
   c. For each root of roots, perform ? TraverseEffectTree(root, effects, batch). Then, for each root effect r of nested, in order, if r has not been destroyed and r.[[Status]] is not clean, perform ? TraverseEffectTree(r, effects, batch).
   d. If batch.[[Scheduled]] is not empty, then (effects scheduled during the traversal are processed in another round; the user effects collected so far are re-collected so that they stay in tree order) set batch.[[Scheduled]] to the concatenation of batch.[[Scheduled]] and effects, and empty effects.
6. If CurrentBatch is batch, set CurrentBatch to null. Set CollectedEffects to null. Set TraversalUpdates to null.
7. If updates is not empty, then
   a. Perform EnsureBatch().
   b. For each effect e of updates whose [[Status]] is not clean, perform ScheduleEffect(e, maybe-dirty).
8. Perform each step of batch.[[CommitActions]], in order, and empty the list; then apply the DOM changes that blocks deferred to the end of the traversal ([[ref:sec-control-flow]]); then, for each action update effect u ([[ref:sec-applyaction]], [[ref:sec-fromaction]]) that the traversal visited, in tree order, if u is not destroyed and ? IsDirty(u) is true, perform ? RunEffect(u).
9. Perform ? RunUserEffects(effects) ([[ref:sec-runusereffects]]).
10. If batch.[[Settled]] is not null, resolve its promise with undefined.
11. Let next be CurrentBatch (the batch created by writes made in steps 7 to 9, or null).
12. If next is not null and TeardownView is not null, then for each source s that has an entry in TeardownView, if next.[[Previous]] has no entry for s or that entry's version differs from the version of TeardownView's entry, remove the entry for s from TeardownView.
13. Return next.
```

In step 6, CurrentBatch is another batch than batch only if an effect of the traversal called `flushSync()` (which processed batch's pending writes and ended with CurrentBatch null) and then wrote a source: that write created a new batch, which stays current and is processed next by the same FlushBatch (step 11), so the effects it invalidated are not lost ([[ref:reactivity.inv.no-lost-updates]]).

> NOTE: The reference implementation sets the current batch to null in step 6 whatever it is (`#process_step` in `batch.js`), as this step did before. The batch of such a write is dropped and its effects stay pending; sveltejs/svelte#18546 (closed) reported this mechanism ([[ref:sec-annex-f-inv-dropped-batch]]).

> NOTE: The reference implementation keeps a list of the batches that exist, and a batch leaves it only when it is processed to the end. Two cases leave a batch in the list for good. (1) When an exception ends a flush, the batch being processed stays in the list; a later batch that writes one of its sources merges into it and processes it. (2) When the batch of a nested flush (a `flushSync()` called by a user effect) merges into the batch of the enclosing flush that is still in progress (it wrote the same source, `#find_earlier_batch` in `batch.js`, 5.59.2), the batch that step 7 created for TraversalUpdates, which is CurrentBatch at that point, is neither processed nor removed: processing continues with the earlier batch. Such a batch has no writes, so no later batch merges into it. While a batch is left in the list, later flushes take the paths that the reference uses when several batches coexist, and these differ observably from this specification: a write to a source that a derived no longer reads re-evaluates the derived (`07-reactivity/nested-flush-later-derived-memo`), and the update of a derived that creates a `fromStore` object and reads its `current` property never terminates. The reference's own test suite removes all batches after each test (`clear()` in `batch.js`, called by `tests/runtime-legacy/shared.ts`), so it does not observe this. Case (2) happens in the same way on main at b3d8f3e68 ([[ref:sec-annex-f-nested-flush-leak]]).

The writes made while the batch commits (steps 7 to 9), in particular by user effects, which run after CurrentBatch was set to null, go to a new batch, which is processed next by the same FlushBatch: the flush continues until no batch is left. Step 12 makes the teardowns run by that batch see the writes of this one ([[ref:reactivity.effect.teardown-view-batches]]).

TraversalUpdates collects the effects that writes of user code (origin `user`, [[ref:sec-markreactions]]) mark while the batch traverses the tree. Those that come later in tree order than the effect that wrote, in a part of the tree that the traversal visits, run in the same traversal, because IsDirty finds them dirty. The others (earlier in tree order, or inside a branch that the traversal does not enter) are scheduled by step 7 in the next batch, so they run after the user effects of this batch, unless the batch traverses the tree again (step 5.d) and that traversal has run them.

- [[req:reactivity.effect.invalidated-during-traversal]] When user code that runs during the traversal of a flush (for example a `pre` effect) writes a source, the block, render and pre effects that the write invalidates and that the traversal has not visited yet MUST run in the same traversal; those that it has already visited MUST run later in the same flush: in a later traversal of the batch being processed, before its user effects, if the batch traverses the tree again (step 5 of [[ref:sec-processbatch]]) and that traversal reaches them, and otherwise in the next batch, after the user effects of the current batch. The effect whose run makes the write is not among them: it runs again as [[ref:reactivity.set.self-invalidation]] says, in the batch being processed, before its user effects.

### ResolveRoots ( batch ) {#sec-resolveroots}

```algorithm
ResolveRoots(batch)
1. Let roots and nested be new empty Lists.
2. For each effect e of batch.[[Scheduled]], in order, do
   a. If e is destroyed or e.[[Status]] is clean, continue.
   b. Let a be e. Let covered be false.
   c. Repeat, while a.[[Parent]] is not null,
      i. Set a to a.[[Parent]].
      ii. If a is a branch or root effect, then
          1. If a.[[Status]] is not clean, set covered to true and exit this loop.
          2. Set a.[[Status]] to dirty.
          3. If a is a root effect and a.[[Parent]] is not null, append a to nested.
   d. If covered is false, append a to roots.
3. Set batch.[[Scheduled]] to a new empty List.
4. Return roots and nested.
```

ResolveRoots marks the branch and root effects on the path from each scheduled effect to the root of its tree, so that the traversal enters them.

A root effect that was created while another effect ran is traversed with the tree of its creator, but the traversal may not reach it: the creator can run again or be destroyed before its turn, which makes the root effect independent ([[ref:sec-destroyeffectchildren]]), or the root effect is below a branch that is inert or skipped by the batch. The second part of step 5.c of ProcessBatch visits these root effects. Otherwise they would stay marked, step 2.c.ii.1 would take every effect that is scheduled below them later for covered, and their effects would never run again ([[ref:reactivity.effect.root-independent]], [[ref:reactivity.inv.no-lost-updates]]).

> NOTE: The reference implementation loses these updates ([[ref:sec-annex-f-nested-root-same-flush]], [[ref:sec-annex-f-root-in-outro]]).

When effects of several independent effect trees are scheduled in the same batch, the relative order of those trees in roots is implementation-defined ([[ref:sec-annex-e-07-reactivity]]).

### TraverseEffectTree ( root, effects, batch ) {#sec-traverseeffecttree}

```algorithm
TraverseEffectTree(root, effects, batch)
1. Set root.[[Status]] to clean.
2. For each effect e that is a descendant of root, in tree order, do
   a. If e is a branch or root effect and e.[[Status]] is clean, skip e and its descendants.
   b. If e is inert, is an eager effect, or is a branch effect in batch.[[Skipped]], skip e and its descendants.
   c. If e is a branch or root effect, set e.[[Status]] to clean and continue (its children are visited).
   d. If e is a user effect that is not in effects, append e to effects.
   e. Else (a block, render or pre effect) that is not an action update effect that has already run (step 8 of ProcessBatch runs those), if ? IsDirty(e) is true, perform ? RunEffect(e). If this makes a block effect select a branch b that is in batch.[[Skipped]], perform UnskipBranch(batch, b) ([[ref:sec-unskipbranch]]).
   f. The children visited after e are its children as they are after step e.
```

- [[req:reactivity.effect.traversal-skips-clean-branches]] The traversal of a flush MUST NOT enter a branch whose subtree contains no effect scheduled in the batch: a block, render or pre effect inside such a branch that a write of the traversal invalidates runs in the next batch, after the user effects, even if it comes later in tree order, unless a later traversal of the batch enters the branch ([[ref:reactivity.effect.invalidated-during-traversal]]). An effect that waits since an exception ended an earlier flush counts as scheduled in the batch if the implementation runs it in this flush, which is implementation-defined ([[ref:reactivity.error.effect-no-boundary-ends-flush]]).

### RunUserEffects ( effects ) {#sec-runusereffects}

```algorithm
RunUserEffects(effects)
1. For each effect e of effects, in order, do
   a. If e is destroyed or inert, continue.
   b. If CurrentBatch is not null and e is skipped by CurrentBatch, continue.
   c. If e is inside an error boundary that is pending ([[ref:sec-svelte-boundary]]), defer e until the boundary is revealed and continue.
   d. If ? IsDirty(e) is true, then
      i. Set EagerBlocks to a new empty List.
      ii. Perform ? RunEffect(e).
      iii. If EagerBlocks is not null, perform ? RunEagerBlocks(). (A `flushSync()` called by e sets EagerBlocks to null, step 4 of [[ref:sec-flushbatch]]; it has run the block effects that e had invalidated before the call.)
      iv. Set EagerBlocks to null.
2. Return unused.
```

While a user effect runs, the block effects that its writes invalidate are collected in EagerBlocks (step d.i of [[ref:sec-markreactions]]); they are also scheduled in the batch that receives the writes. RunEagerBlocks re-runs them right after the user effect, so that the rest of RunUserEffects knows which branches are going away:

### RunEagerBlocks ( ) {#sec-runeagerblocks}

```algorithm
RunEagerBlocks()
1. For each block effect b of EagerBlocks, in order (including blocks appended while this loop runs), do
   a. If b is destroyed or inert, or CurrentBatch is not null and b is skipped by CurrentBatch, continue.
   b. Let chain be the List of b and of those ancestors of b that are in EagerBlocks, ordered from the outermost ancestor to b. Remove the ancestors from EagerBlocks.
   c. For each block effect c of chain, in order, do
      i. If c is destroyed or inert, or c is skipped by CurrentBatch, continue.
      ii. Perform ? RunEffect(c) as an **eager re-run**.
2. Set EagerBlocks to a new empty List.
```

An eager re-run of a block effect selects its branches for CurrentBatch (the batch that holds the writes) without changing the DOM ([[ref:sec-control-flow]]): a branch that it deselects is appended to CurrentBatch.[[Skipped]], a branch that it newly selects is created offscreen, and the insertion of new branches and the destruction of deselected ones are appended to CurrentBatch.[[CommitActions]], performed when that batch commits (step 8 of ProcessBatch). A branch that a later run of its block effect for the same batch selects again, in an eager re-run or in the traversal of the batch, is removed from [[Skipped]] by UnskipBranch, also if its block effect was itself inside a skipped branch in between. User effects inside a deselected branch are not run by the rest of RunUserEffects (step 1.b), and the traversal of CurrentBatch does not enter the branch. The teardowns run by an eager re-run, and by the commit actions it records, see the teardown view of the flush, except that the sources written by the user effects that ran before the effect whose writes caused the eager re-run, in the same RunUserEffects, show the values those effects wrote.

### UnskipBranch ( batch, branch ) {#sec-unskipbranch}

```algorithm
UnskipBranch(batch, branch)
1. If branch is not in batch.[[Skipped]], return unused.
2. Remove branch from batch.[[Skipped]].
3. For each effect e that is a descendant of branch, in tree order, do
   a. If e is destroyed or inert, or is a branch effect in batch.[[Skipped]], skip e and its descendants.
   b. If e is not a branch, root or eager effect, perform ScheduleEffect(e, maybe-dirty).
```

While a branch was skipped, RunUserEffects passed over its user effects and no traversal of the batch entered it. Step 3 makes the batch check these effects again, so that the updates that they missed are not lost ([[ref:reactivity.inv.no-lost-updates]]); IsDirty finds which of them have to run.

> NOTE: The reference implementation (5.59.2) performs UnskipBranch in an eager re-run, but not when the block effect selects the branch again in the traversal (`BranchManager.ensure` in `branches.js` calls `unskip_effect` only when the insertion is deferred). The branch then stays skipped and its effects miss the update. This is a defect, corrected by sveltejs/svelte#19656 in svelte 5.61.0 ([[ref:sec-annex-f-skipped-branch]]); the test `07-reactivity/eager-deselected-branch-selected-in-traversal` is an expected failure.

- [[req:reactivity.effect.eager-block]] When a user effect writes a source that a block effect depends on (for example the condition of an `{#if}`), the block effect MUST re-run right after that user effect, before the next user effect of the flush, unless the block effect was already dirty before the write (for example because a `pre` effect had invalidated it after the traversal visited it): it then re-runs only in the next batch, and the user effects in its branch run as usual until then. User effects inside a branch that the re-run deselects MUST NOT run again in that flush, unless the block effect selects the branch again before the batch holding the write commits: the branch is then kept, and those of its user effects that have an update to observe run after that. A branch that is not selected again keeps its DOM until the batch holding the write commits, and is then destroyed, its teardowns seeing the values from before that batch's writes except those written by user effects that ran before the writing effect.
- [[req:reactivity.effect.invalidated-during-user-effects]] When a user effect writes a source that a later user effect of the same batch depends on, and that later effect was not invalidated by the writes of the batch itself, the later effect MUST NOT run in that batch: it runs in the next batch of the same flush, after the remaining user effects of the current batch.
- [[req:reactivity.effect.nested-user-order]] A user effect created while a user effect runs (for example a nested `$effect`) MUST run in the next batch of the same flush, after the remaining user effects of the current batch, not right after the effect that created it.
- [[req:reactivity.effect.order-mount]] When a component is mounted, its user effects and those of its descendants MUST run in tree order. Since a child component's template is created before the parent's top-level `$effect`s, the effects of a child component run before the top-level effects of its parent.
- [[req:reactivity.effect.order-update]] In a flush, the dirty block, render and pre effects MUST run in tree order before any user effect of the same batch runs; then the dirty user effects MUST run in the order in which the traversal collects them ([[ref:sec-traverseeffecttree]]): tree order, except that a user effect that is created during the traversal is collected when it is created. So the user effects that an effect creates when it runs come before the user effects below that effect that existed before, and before those that a later visit of the traversal below that effect creates. If the batch traverses the tree again (step 5.d of [[ref:sec-processbatch]]), the user effects collected so far are collected again, so this exception holds only for the user effects that the last traversal creates; those that an earlier traversal created run in tree order.
- [[req:reactivity.effect.pre-sees-old-dom]] Consequently, a `pre` effect of a component runs before the template effects of that component and sees the DOM as it was before the flush updates it.
- [[req:batch.cascade]] Writes made by effects during a flush MUST be processed by the same flush: the flush ends only when no batch with scheduled effects remains.

### Update depth {#sec-reactivity-update-depth}

- [[req:batch.depth-exceeded]] If effects keep invalidating each other or themselves, the implementation MUST end the flush by throwing a runtime error with code `effect_update_depth_exceeded` (passed to an error boundary as specified below, otherwise thrown by the operation that performed the flush: `flushSync`, `tick`, or the microtask flush). If the flush goes on after error boundaries handled the error and reaches the hard limit, the error MUST be thrown by that operation, and no error boundary handles it.
- [[req:batch.depth-exceeded-boundary]] Below the hard limit, the `effect_update_depth_exceeded` error MUST be passed to InvokeErrorBoundary with the most recently scheduled effect, so that the nearest error boundary of that effect handles it.
- [[req:batch.depth-limit]] The round limit MUST be at least 1000 rounds per flush, and the same for every flush: a flush in which effects re-run fewer than 1000 times in a row completes normally.

The values of the round limit and of the hard limit are otherwise implementation-defined (Annex E).

> NOTE: The reference implementation has no hard limit. When every round creates the error boundary again, or another one, its flush never ends ([[ref:sec-annex-f-update-depth-boundary]]).

> NOTE: The reference implementation counts the rounds of step 5 of ProcessBatch across all batches processed by one FlushBatch, and throws on round 1002 (but restarts the count after a nested flush, [[ref:sec-flushbatch]]). In development mode it also logs, with `console.error`, the stack traces of the writes that were repeated.

## Scheduling functions {#sec-reactivity-scheduling-functions}

`flushSync`, `tick` and `settled` are exported by `svelte`.

### Flush ( [ fn ] ) {#sec-flush}

`flushSync(fn)` performs Flush(fn).

```algorithm
Flush(fn)
1. Let previous be IsFlushingSync. If ViewBatch is CurrentBatch, let previousView be null; otherwise let previousView be ViewBatch. Set IsFlushingSync to true.
2. Let result be undefined.
3. If fn is present and ToBoolean(fn) is true, then
   a. Let nested be Completion(Flush()). If nested is an abrupt completion, set IsFlushingSync to previous, set ViewBatch to previousView and return ? nested.
   b. Let completion be Completion(Call(fn, undefined)).
   c. If completion is an abrupt completion, then
      i. Set IsFlushingSync to previous and ViewBatch to previousView.
      ii. If CurrentBatch is not null, ProcessingBatch is null and IsFlushingSync is false, queue a microtask that performs, for batch the value of CurrentBatch at this point: if batch.[[Started]] is false, FlushBatch(batch).
      iii. Return ? completion.
   d. Set result to completion's value.
4. Repeat,
   a. Run the internal tasks that the runtime queued for the microtask flush (without waiting for the microtask). Whether the tasks that were queued after CurrentBatch was created outside a flush run before or after step 4.c is implementation-defined (Annex E).
   b. If CurrentBatch is null, go to step 5.
   c. Let flushed be Completion(FlushBatch(CurrentBatch)). If flushed is an abrupt completion, set IsFlushingSync to previous, set ViewBatch to previousView and return ? flushed.
5. Set IsFlushingSync to previous and ViewBatch to previousView.
6. Return result.
```

ViewBatch is restored so that a `flushSync()` called by a user effect does not end the commit that runs the effect: the writes that follow the call in that commit still defer the effects they invalidate to the next batch ([[ref:reactivity.effect.invalidated-during-user-effects]]). A `flushSync()` called during the traversal of a batch, when ViewBatch is CurrentBatch, leaves ViewBatch null.

- [[req:batch.flushsync.applies]] `flushSync()` MUST synchronously flush every pending batch: when it returns, the DOM is updated and every effect affected by the pending writes has run. The exception is a call by a `user` effect while its batch commits ([[ref:batch.inv.flush-completeness]]): an effect that the commit has made dirty and not run yet runs inside the call only if the traversal of the nested ProcessBatch ([[ref:sec-traverseeffecttree]]) visits it, which depends on the branch and root effects that ResolveRoots marks for the effects the nested batch schedules ([[ref:sec-resolveroots]]); otherwise it runs later in the commit, after the call returns. For example, a dirty effect in another effect root than every effect that the nested batch schedules has not run when the call returns.
- [[req:batch.flushsync.idle]] `flushSync()` with nothing pending MUST do nothing and return undefined.
- [[req:batch.flushsync.callback]] `flushSync(fn)` MUST first flush pending changes, then call fn, then flush the changes made by fn, and return the result of fn.
- [[req:batch.flushsync.falsy-callback]] `flushSync(v)` where v is falsy (for example `null`, `0`, `''` or `false`) MUST behave as `flushSync()`: v is not called, and the result is undefined.
- [[req:batch.flushsync.callback-throws]] If fn throws, `flushSync(fn)` MUST propagate the exception without flushing the changes that fn made. Those changes remain pending and MUST be flushed by a microtask flush, as if they had been made outside `flushSync`.
- [[req:batch.flushsync.nested]] `flushSync()` MAY be called while an effect runs (during a flush). It flushes the changes made so far, including those made by the running effect, and returns, with the exception that [[ref:batch.flushsync.applies]] states for a call by a `user` effect while its batch commits.

> NOTE: The reference implementation (5.59.2, unchanged on main at b3d8f3e68) omits step 3.c.ii. A batch created by fn gets no microtask because IsFlushingSync is true (`Batch.ensure`), and when fn throws `flushSync` exits without flushing the batch, which stays current. Later writes join it and queue no microtask either, so nothing is flushed until the next `flushSync()` or `tick()`; the next such call recovers. The same writes followed by a throw outside `flushSync` are flushed. svelte 5.36.0 to 5.36.3 flush the changes in a microtask, as required here; 5.36.4 does not, and contains sveltejs/svelte#16394 (commit 4947283fa), which stopped queuing the microtask in `flushSync` purely as an optimization. The condition took its current form (`is_flushing_sync`) in sveltejs/svelte#16482 (commit 8e2f4b51c). Versions 5.21.0 to 5.28.0 that were tested also flush; 5.29.0 to 5.35.7 do not. A similar stranded batch, created while another batch is processed, was reported as sveltejs/svelte#18761 and closed as completed by sveltejs/svelte#19030. In `fork`, whose callback runs inside `flushSync`, a throw is caught and the batch is discarded (sveltejs/svelte#19120); for ordinary writes the remedy (a microtask, or a flush before the exception propagates) is inferred. No issue reporting the case of a throwing callback was found. The test `07-reactivity/flushsync-callback-throws-pending-flushed` is an expected failure of the reference implementation for [[ref:batch.flushsync.callback-throws]]. The reference also defines the error code `flush_sync_in_effect` but never throws it.

### Tick ( ) {#sec-tick}

`tick()` performs Tick() and returns its result:

```algorithm
Tick()
1. If experimental async mode is on, return a promise that resolves (with undefined) when the first of these happens: an animation frame callback runs, or a zero-delay timeout fires; see [[ref:sec-async]].
2. Return a promise that is resolved, with undefined, by these steps run after one microtask turn: perform ? Flush(); resolve.
```

- [[req:tick.applies-pending]] The promise returned by `tick()` MUST resolve to undefined after all changes pending at the time of the call have been flushed. If the flush that `tick()` performs (step 2 of Tick) throws, the promise MUST be rejected with the exception instead.
- [[req:tick.idle]] `tick()` MUST return a promise even when nothing is pending; the promise resolves.

### Settled ( ) {#sec-settled}

`settled()` performs Settled() and returns its result:

```algorithm
Settled()
1. Let batch be EnsureBatch().
2. If batch.[[Settled]] is null, set batch.[[Settled]] to a new promise capability.
3. Return batch.[[Settled]]'s promise.
```

- [[req:batch.settled]] The promise returned by `settled()` MUST resolve (to undefined) once the current batch has been flushed and its effects have run (and, in experimental async mode, once its async work has resolved, [[ref:sec-async]]). If an exception ends the processing of the batch, so that step 10 of ProcessBatch ([[ref:sec-processbatch]]) is not reached, that flush MUST NOT settle the promise. Whether a later flush resolves it is implementation-defined (Annex E).
- [[req:batch.settled-idle]] If no batch exists, `settled()` creates one (which is flushed by a microtask flush with nothing to do), so the promise resolves.
