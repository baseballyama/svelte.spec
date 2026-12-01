---
id: sec-reactivity-scheduling
title: Batches and scheduling
---

## Batches {#sec-reactivity-batches}

A **batch** is a record that collects the writes made between two flushes and the effects they scheduled.

| Field | Value |
|---|---|
| [[Scheduled]] | a List of effects scheduled in the batch, not yet processed |
| [[Previous]] | a Map from each source written by the batch to its value and version before the batch's first write to it |
| [[Started]] | Boolean |
| [[Settled]] | a promise capability or null ([[ref:sec-settled]]) |

Outside experimental async mode, at most one batch receives writes at any time (CurrentBatch), and a batch is discarded once it has been flushed. With async work in flight, several batches can coexist; their interaction is specified by [[ref:sec-async]].

### CurrentBatch ( ) {#sec-currentbatch}

CurrentBatch() returns the field CurrentBatch of the agent state: the batch that receives writes, or null if there have been no writes since the last flush.

### EnsureBatch ( ) {#sec-ensurebatch}

```algorithm
EnsureBatch()
1. If CurrentBatch is null, then
   a. Let batch be a new batch with empty [[Scheduled]] and [[Previous]], [[Started]] false and [[Settled]] null.
   b. Set CurrentBatch to batch.
   c. If ProcessingBatch is null and IsFlushingSync is false, then
      i. Queue a microtask ([[ref:sec-microtask-flush]]) that performs: if batch.[[Started]] is false, FlushBatch(batch).
2. Return CurrentBatch.
```

### RecordPreviousValue ( batch, source ) {#sec-recordpreviousvalue}

```algorithm
RecordPreviousValue(batch, source)
1. If InTeardown is true, remove source from TeardownView (if present) and clear the cached deriveds of TeardownView, and return.
2. If batch.[[Previous]] has no entry for source and source has a value (it is not uninitialized), set batch.[[Previous]][source] to source's value, version and error flag.
3. If TeardownView is not null and batch.[[Previous]] has an entry for source, set TeardownView's entry for source to it and clear the cached deriveds of TeardownView.
```

## Scheduling {#sec-reactivity-schedule}

### ScheduleEffect ( effect [ , status ] ) {#sec-scheduleeffect}

```algorithm
ScheduleEffect(effect, status)
1. If status is not present, set status to dirty.
2. Let batch be EnsureBatch().
3. If ProcessingBatch is not batch and ActiveReaction is null, set status to maybe-dirty.
4. If effect.[[Status]] is not dirty, set effect.[[Status]] to status.
5. Append effect to batch.[[Scheduled]].
```

> NOTE: Step 3 is not observable: an effect scheduled from outside any reaction is checked by IsDirty when the batch is processed, and a dependency that was written has a new version, so the effect is found dirty.

- [[req:batch.coalesce]] All writes made between two flushes MUST belong to the same batch: an effect affected by several of them runs once, when the batch is flushed, and sees the final values.

## Microtask flush {#sec-microtask-flush}

- [[req:batch.microtask]] When a write is made while no batch exists and no flush is in progress, the implementation MUST queue a microtask (with the semantics of the ECMAScript `queueMicrotask`) that flushes the batch, unless the batch has been flushed by then (for example by `flushSync()`). Until the flush, the DOM is not updated and no effect runs.
- [[req:batch.microtask-order]] The microtask is queued by the first write of the batch. Consequently, it runs before any microtask that user code queued after that write, and an `await` of an already resolved promise placed after the write resumes after the flush.

## Flushing a batch {#sec-reactivity-flush-batch}

### FlushBatch ( batch ) {#sec-flushbatch}

```algorithm
FlushBatch(batch)
1. Let previousView be TeardownView. Set TeardownView to a new teardown view initialized from batch.[[Previous]] (and inheriting the entries of previousView).
2. Let next be batch.
3. Repeat, while next is not null,
   a. Set next to Completion(ProcessBatch(next)); if it is an abrupt completion, go to step 4 and then return it.
4. Set the flush round counter to 0. Set TeardownView to previousView. Set CurrentBatch and ProcessingBatch to null.
5. Return unused.
```

### ProcessBatch ( batch ) {#sec-processbatch}

```algorithm
ProcessBatch(batch)
1. Set CurrentBatch and ProcessingBatch to batch. Set batch.[[Started]] to true.
2. Let effects be a new empty List. Set CollectedEffects to effects.
3. Repeat, while batch.[[Scheduled]] is not empty,
   a. Set the flush round counter to the counter + 1. If the counter before the increment was greater than the implementation's round limit ([[ref:batch.depth-limit]]), then
      i. Let error be a new runtime error with code `effect_update_depth_exceeded`.
      ii. Perform ? InvokeErrorBoundary(error, the effect most recently scheduled).
   b. Let roots be the root effects that contain an effect of batch.[[Scheduled]] that is neither destroyed nor clean. Set batch.[[Scheduled]] to a new empty List.
   c. For each root of roots, perform ? TraverseEffectTree(root, effects).
   d. If batch.[[Scheduled]] is not empty, then (effects scheduled during the traversal are processed in another round; the user effects collected so far are re-collected so that they stay in tree order) set batch.[[Scheduled]] to the concatenation of batch.[[Scheduled]] and effects, and empty effects.
4. Set CurrentBatch to null. Set CollectedEffects to null.
5. Apply the DOM changes that blocks deferred to the end of the traversal (insertion of new branches, removal of destroyed ones; [[ref:sec-control-flow]]).
6. Perform ? RunUserEffects(effects).
7. If batch.[[Settled]] is not null, resolve its promise with undefined.
8. Return CurrentBatch (the batch created by writes made in step 5 or 6, or null).
```

The writes made by user effects, which run after CurrentBatch was set to null, go to a new batch, which is processed next by the same FlushBatch: the flush continues until no batch is left.

### TraverseEffectTree ( root, effects ) {#sec-traverseeffecttree}

```algorithm
TraverseEffectTree(root, effects)
1. For each effect e that is a descendant of root, in tree order, do
   a. If e is inert or is an eager effect, skip e and its descendants.
   b. If e is a branch or root effect, continue (its children are visited).
   c. If e is a user effect, append e to effects.
   d. Else (a block, render or pre effect), if ? IsDirty(e) is true, perform ? RunEffect(e).
   e. The children visited after e are its children as they are after step d.
```

An implementation MAY skip any subtree that contains no scheduled effect; this is not observable.

### RunUserEffects ( effects ) {#sec-runusereffects}

```algorithm
RunUserEffects(effects)
1. For each effect e of effects, in order, do
   a. If e is destroyed or inert, continue.
   b. If e is inside an error boundary that is pending ([[ref:sec-svelte-boundary]]), defer e until the boundary is revealed and continue.
   c. If ? IsDirty(e) is true, perform ? RunEffect(e).
```

User effects created while user effects run (for example a nested `$effect`) are scheduled in the next batch, so they run after the effect that created them, in the same flush.

- [[req:reactivity.effect.order-mount]] When a component is mounted, its user effects and those of its descendants MUST run in tree order. Since a child component's template is created before the parent's top-level `$effect`s, the effects of a child component run before the top-level effects of its parent.
- [[req:reactivity.effect.order-update]] In a flush, the dirty block, render and pre effects MUST run in tree order before any user effect of the same batch runs; then the dirty user effects MUST run in tree order.
- [[req:reactivity.effect.pre-sees-old-dom]] Consequently, a `pre` effect of a component runs before the template effects of that component and sees the DOM as it was before the flush updates it.
- [[req:batch.cascade]] Writes made by effects during a flush MUST be processed by the same flush: the flush ends only when no batch with scheduled effects remains.

### Update depth {#sec-reactivity-update-depth}

- [[req:batch.depth-exceeded]] If effects keep invalidating each other or themselves, the implementation MUST end the flush by throwing a runtime error with code `effect_update_depth_exceeded` (passed to an error boundary as specified below, otherwise thrown by the operation that performed the flush: `flushSync`, `tick`, or the microtask flush).
- [[req:batch.depth-exceeded-boundary]] The `effect_update_depth_exceeded` error MUST be passed to InvokeErrorBoundary with the most recently scheduled effect, so that the nearest error boundary of that effect handles it.
- [[req:batch.depth-limit]] The round limit is implementation-defined but MUST be at least 1000 rounds per flush: a flush in which effects re-run fewer than 1000 times in a row completes normally.

> NOTE: The reference implementation counts the rounds of step 3 of ProcessBatch across all batches processed by one FlushBatch, and throws on round 1002. In development mode it also logs, with `console.error`, the stack traces of the writes that were repeated.

## flushSync ( [ fn ] ) {#sec-flush}

`flushSync(fn)`, exported by `svelte`, performs Flush(fn).

```algorithm
Flush(fn)
1. Let previous be IsFlushingSync. Set IsFlushingSync to true.
2. Let result be undefined.
3. If fn is present and not undefined, then
   a. Perform ? Flush().
   b. Set result to ? Call(fn, undefined). (On an abrupt completion, go to step 5 first.)
4. Repeat,
   a. Run the internal tasks that the runtime queued for the microtask flush (without waiting for the microtask).
   b. If CurrentBatch is null, go to step 5.
   c. Perform ? FlushBatch(CurrentBatch).
5. Set IsFlushingSync to previous.
6. Return result.
```

- [[req:batch.flushsync.applies]] `flushSync()` MUST synchronously flush every pending batch: when it returns, the DOM is updated and every effect affected by the pending writes has run.
- [[req:batch.flushsync.idle]] `flushSync()` with nothing pending MUST do nothing and return undefined.
- [[req:batch.flushsync.callback]] `flushSync(fn)` MUST first flush pending changes, then call fn, then flush the changes made by fn, and return the result of fn.
- [[req:batch.flushsync.callback-throws]] If fn throws, `flushSync(fn)` MUST propagate the exception without flushing the changes that fn made. Those changes remain pending and MUST be flushed by a microtask flush, as if they had been made outside `flushSync`.
- [[req:batch.flushsync.nested]] `flushSync()` MAY be called while an effect runs (during a flush). It flushes the changes made so far, including those made by the running effect, and returns.

> NOTE: The reference implementation does not queue a microtask for the changes left pending by a callback that threw (they are only flushed by a later `flushSync()` or `tick()`); see the expected failure listed for [[ref:batch.flushsync.callback-throws]]. The reference also defines the error code `flush_sync_in_effect` but never throws it.

## tick ( ) {#sec-tick}

`tick()`, exported by `svelte`, returns a promise:

```algorithm
Tick()
1. If experimental async mode is on, return a promise that resolves (with undefined) when the first of these happens: an animation frame callback runs, or a zero-delay timeout fires; see [[ref:sec-async]].
2. Return a promise that is resolved, with undefined, by these steps run after one microtask turn: perform ? Flush(); resolve.
```

- [[req:tick.applies-pending]] The promise returned by `tick()` MUST resolve to undefined after all changes pending at the time of the call have been flushed.
- [[req:tick.idle]] `tick()` MUST return a promise even when nothing is pending; the promise resolves.

## settled ( ) {#sec-settled}

`settled()`, exported by `svelte`, returns a promise:

```algorithm
Settled()
1. Let batch be EnsureBatch().
2. If batch.[[Settled]] is null, set batch.[[Settled]] to a new promise capability.
3. Return batch.[[Settled]]'s promise.
```

- [[req:batch.settled]] The promise returned by `settled()` MUST resolve (to undefined) once the current batch has been flushed and its effects have run (and, in experimental async mode, once its async work has resolved, [[ref:sec-async]]).
- [[req:batch.settled-idle]] If no batch exists, `settled()` creates one (which is flushed by a microtask flush with nothing to do), so the promise resolves.
