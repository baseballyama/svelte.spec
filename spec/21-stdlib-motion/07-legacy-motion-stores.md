---
id: sec-motion-legacy-stores
title: The spring and tweened stores
---

The functions `spring` and `tweened` are deprecated predecessors of the `Spring` and `Tween` classes. Each returns a store ([[ref:sec-svelte-store]]) whose value moves towards the last value passed to `set`. The store has a `subscribe` method with the behavior of the `subscribe` method of a store created by `writable` of `svelte/store` with the same initial value; the store's value is changed only by the steps below, each of which performs that store's `set` (so subscribers are called only when the value is not `safe_not_equal` to the previous one).

Each store has a **value** (initially the first argument) and a **target value** (initially the same).

## spring ( [ value [ , opts ] ] ) {#sec-legacy-spring}

`spring` returns a new ordinary object *store* with the data properties `set`, `update`, `subscribe`, `stiffness`, `damping` and `precision`. The last three are initialized from opts (default an empty object): `stiffness` (default `0.15`), `damping` (default `0.8`), `precision` (default `0.01`), used as given (not clamped). They are ordinary writable properties, read in every frame.

The store also has the private state: last value (initially the value), last time, a frame task (initially empty), a cancel flag (initially false), a current token, an inverse mass (initially 1) and an inverse mass recovery rate (initially 0).

```algorithm
store.set(newValue, setOpts)
1. If setOpts is undefined, set it to a new empty object.
2. Set the target value to newValue. Let token be a new unique value and set the current token to token.
3. If the value is undefined or null, or ToBoolean(setOpts.hard) is true, or (store.stiffness >= 1 and store.damping >= 1), then
   a. Set the cancel flag to true.
   b. Set the last time to the current time and the last value to newValue.
   c. Set the value to newValue and perform the store's set with it.
   d. Return a promise resolved with undefined.
4. Else, if ToBoolean(setOpts.soft) is true, then
   a. Let rate be 0.5 if setOpts.soft is true, and ToNumber(setOpts.soft) otherwise.
   b. Set the inverse mass recovery rate to 1 / (rate * 60) and the inverse mass to 0.
5. If the frame task is empty, then
   a. Set the last time to the current time and the cancel flag to false.
   b. Set the frame task to CreateFrameTask(a function of now that performs):
      i. If the cancel flag is true, set it to false, set the frame task to empty, and return false.
      ii. Set the inverse mass to Math.min(inverse mass + recovery rate, 1).
      iii. Let elapsed be Math.min(now - last time, 1000 / 30).
      iv. Let ctx be a Record as in SpringFrame ([[ref:sec-springframe]]) with [[InverseMass]] the inverse mass, [[Stiffness]], [[Damping]] and [[Precision]] the current values of store.stiffness, store.damping and store.precision, [[Settled]] true and [[Dt]] elapsed * 60 / 1000.
      v. Let next be ? SpringStep(ctx, last value, value, target value) ([[ref:sec-springstep]]).
      vi. Set the last time to now and the last value to the value. Set the value to next and perform the store's set with it.
      vii. If ctx.[[Settled]] is true, set the frame task to empty.
      viii. Return not ctx.[[Settled]].
6. Return a new promise that is resolved when the frame task's promise is fulfilled, if the current token is then still token; otherwise it is never settled.
```

`store.update(fn, setOpts)` returns `store.set(? Call(fn, undefined, « target value, value »), setOpts)`.

Only the options `hard` and `soft` are read: the options `instant` and `preserveMomentum` of `Spring.prototype.set` ([[ref:sec-spring-set]]) are ignored.

When `set` is called while the frame task is not empty and the cancel flag is true (an immediate `set`, step 3, was called while the store was moving, and no frame has run since), the steps above do not determine the outcome: whether that call continues the movement towards the new target, and when its promise is settled, are implementation-defined (Annex E).

> NOTE: In the reference implementation, step 5 leaves the cancel flag set in that case, so the next frame stops the movement: the value stays at the value of the immediate `set`, the target value is the value of the later `set`, and the promise returned by the later `set` is resolved.

- [[req:lib.motion.legacy.spring.set-options]] `set` MUST ignore the options `instant` and `preserveMomentum`: with a value that is not `undefined` or `null`, and `stiffness` or `damping` below 1, a `set` with only those options MUST NOT change the value synchronously.
- [[req:lib.motion.legacy.spring.store]] `spring(value)` MUST return an object with the methods `subscribe`, `set` and `update` whose `subscribe` calls the subscriber synchronously with the current value and again whenever the value changes.
- [[req:lib.motion.legacy.spring.params]] The returned object MUST have the properties `stiffness`, `damping` and `precision` (by default `0.15`, `0.8`, `0.01`), not clamped, and changes to them MUST apply from the next frame.
- [[req:lib.motion.legacy.spring.step]] In each frame while the store is moving, its value MUST become the result of SpringStep, as for a `Spring` ([[ref:lib.motion.spring.step]]).
- [[req:lib.motion.legacy.spring.immediate]] `set` MUST set the value synchronously and return a resolved promise when the value is `undefined` or `null`, when the option `hard` is truthy, or when both `stiffness` and `damping` are at least 1.
- [[req:lib.motion.legacy.spring.soft]] When `set` is called with a truthy `soft` option and does not set the value synchronously ([[ref:lib.motion.legacy.spring.immediate]]), the inverse mass MUST become 0 and recover by `1 / (rate * 60)` per frame, where rate is `0.5` for `soft: true` and the numeric value of `soft` otherwise.
- [[req:lib.motion.legacy.spring.update]] `update(fn)` MUST call `fn` with the target value and the current value and set the result as by `set`.
- [[req:lib.motion.legacy.spring.promise]] The promise returned by `set` MUST be resolved after the frame in which the store settles if no other `set` was called in the meantime; otherwise it MUST never be settled.

## tweened ( [ value [ , defaults ] ] ) {#sec-legacy-tweened}

`tweened` returns a new ordinary object with the methods `set`, `update` and `subscribe`. defaults (default an empty object) gives the tween options of [[ref:sec-tween-options]]. The store also has a List of frame tasks (the movements that have not ended or been stopped, in creation order, initially empty).

```algorithm
store.set(newValue, opts)
1. Set the target value to newValue.
2. If the value is undefined or null, then set the value to newValue, perform the store's set with it, and return a promise resolved with undefined.
3. Let started be false.
4. Let o be ? MergeTweenOptions(defaults, opts) ([[ref:sec-mergetweenoptions]]), and let duration be o.[[Duration]].
5. If duration is 0, then
   a. For each element e of the frame tasks, perform AbortFrameTask(e), and set the frame tasks to a new empty List.
   b. Set the value to the target value, perform the store's set with it, and return a promise resolved with undefined.
6. Let start be the current time + o.[[Delay]].
7. Let task be CreateFrameTask(a function of now that performs):
   a. If now < start, return true.
   b. If started is false, then let interpolator be ? Call(o.[[Interpolate]], undefined, « value, newValue »); if duration is a function, set duration to ? Call(duration, undefined, « value, newValue »); set started to true.
   c. For each element e of the frame tasks that precedes task, perform AbortFrameTask(e) and remove e from the frame tasks.
   d. Let elapsed be now - start.
   e. If elapsed > duration, set the value to newValue, perform the store's set with it, remove task from the frame tasks, and return false.
   f. Set the value to ? Call(interpolator, undefined, « ? Call(o.[[Easing]], undefined, « elapsed / duration ») »), perform the store's set with it, and return true.
8. Append task to the frame tasks.
9. Return task.[[Promise]].
```

As for `Tween` ([[ref:sec-tween-set]]), a movement stops every movement started by an earlier `set` of the same store, and a `set` with duration 0 stops every movement, unless the value is `undefined` or `null` (step 2 returns before the options are read; this can happen during a movement whose interpolate function returns such a value).

> NOTE: As for `Tween`, the reference implementation remembers only the frame task of the last `set` and stops only that task, so a movement that is still running because the `set` after it is in its delay keeps changing the value after a later movement, or a `set` with duration 0, has ended. This is a defect of the reference: it contradicts sveltejs/svelte#1937 (commit b87f93000: "Any previous tweens won't be cancelled until the new one starts") and sveltejs/svelte#4847 (commit ef2a886c8, fixing sveltejs/svelte#4846: a `set` with duration 0 "will cancel any tweens that are in-progress so the value doesn't keep changing after snapping to the specified value"). See the note of [[ref:sec-tween-set]]. The tests `21-stdlib-motion/legacy-tweened-supersede-all` and `21-stdlib-motion/legacy-tweened-duration-zero-all` are expected failures of the reference.

`store.update(fn, opts)` returns `store.set(? Call(fn, undefined, « target value, value »), opts)`.

- [[req:lib.motion.legacy.tweened.store]] `tweened(value)` MUST return an object with the methods `subscribe`, `set` and `update` whose `subscribe` calls the subscriber synchronously with the current value and again whenever the value changes.
- [[req:lib.motion.legacy.tweened.frames]] In each frame of a movement, the value MUST be computed as for a `Tween` ([[ref:lib.motion.tween.frames]], [[ref:lib.motion.tween.end]]), with the options passed to `set` taking precedence over the defaults passed to `tweened`.
- [[req:lib.motion.legacy.tweened.immediate]] `set` MUST set the value synchronously and return a resolved promise when the value is `undefined` or `null`, or when the duration is 0; with a duration of 0 and a value that is neither `undefined` nor `null`, it MUST also stop every movement started by an earlier `set` (running, or waiting for its delay), whose promises MUST then never be settled.
- [[req:lib.motion.legacy.tweened.update]] `update(fn)` MUST call `fn` with the target value and the current value and set the result as by `set`.
- [[req:lib.motion.legacy.tweened.promise]] The promise returned by `set` MUST be resolved after the last frame of the movement; the promise of a movement that is stopped by a later movement MUST never be settled. When a movement starts, every movement started by an earlier `set` MUST stop.
