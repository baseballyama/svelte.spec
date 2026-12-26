---
id: sec-spring
title: The Spring class
---

A `Spring` object holds a **target** value and a **current** value. When the target changes, the current value moves towards it in frame tasks ([[ref:sec-frame-tasks]]), following a damped spring.

A `Spring` object has the internal slots:

| Slot | Initial value | Meaning |
|---|---|---|
| `[[Current]]` | a source | The current value. |
| `[[Target]]` | a source | The target value. |
| `[[Stiffness]]`, `[[Damping]]`, `[[Precision]]` | sources with values `0.15`, `0.8`, `0.01` | The spring parameters. |
| `[[LastValue]]` | `undefined` | The current value before the last frame. |
| `[[LastTime]]` | `0` | The time of the last frame. |
| `[[InverseMass]]` | `1` | The inverse of the mass of the spring: from 0 to 1, unless a `preserveMomentum` option was not a positive Number. |
| `[[Momentum]]` | `0` | The last `preserveMomentum` option, in milliseconds. |
| `[[Task]]` | empty | The running frame task. |
| `[[Deferred]]` | empty | The promise capability of the last `set` that started or continued an animation. |

## Clamp ( n, min, max ) {#sec-spring-clamp}

Clamp returns `Math.max(min, Math.min(max, n))`.

## new Spring ( value [ , options ] ) {#sec-spring-constructor}

```algorithm
Spring(value, options)
1. If NewTarget is undefined, throw a TypeError exception.
2. If options is undefined, set options to a new empty object.
3. Let S be a new Spring object.
4. Set S.[[Current]] to CreateSource(value) and S.[[Target]] to CreateSource(value).
5. Set S.[[Stiffness]] to CreateSource(0.15), S.[[Damping]] to CreateSource(0.8) and S.[[Precision]] to CreateSource(0.01).
6. Let stiffness be ? Get(options, "stiffness"). If stiffness is a Number, set S.[[Stiffness]].[[Value]] to Clamp(stiffness, 0, 1).
7. Let damping be ? Get(options, "damping"). If damping is a Number, set S.[[Damping]].[[Value]] to Clamp(damping, 0, 1).
8. Let precision be ? Get(options, "precision"). If precision is a Number, set S.[[Precision]].[[Value]] to precision.
9. Return S.
```

Steps 6 to 8, and steps 3 and 4 of [[ref:sec-spring-set]], read each option once; how many times an implementation reads an option is implementation-defined (Annex E).

- [[req:lib.motion.spring.defaults]] A new `Spring` MUST have `current` and `target` equal to the constructor's first argument, `stiffness` `0.15`, `damping` `0.8` and `precision` `0.01`.
- [[req:lib.motion.spring.options]] The options `stiffness`, `damping` and `precision` MUST be used when they are Numbers and ignored otherwise; `stiffness` and `damping` MUST be clamped to the interval from 0 to 1, and `precision` MUST NOT be clamped.

## Accessors {#sec-spring-accessors}

| Property | Get | Set (with value v) |
|---|---|---|
| `current` | Get(S.[[Current]]) | none (an accessor without setter) |
| `target` | Get(S.[[Target]]) | perform S.set(v) and discard its result |
| `stiffness` | Get(S.[[Stiffness]]) | Set(S.[[Stiffness]], Clamp(v, 0, 1)) |
| `damping` | Get(S.[[Damping]]) | Set(S.[[Damping]], Clamp(v, 0, 1)) |
| `precision` | Get(S.[[Precision]]) | Set(S.[[Precision]], v) |

The accessors are defined on `Spring.prototype`.

- [[req:lib.motion.spring.accessors]] Assigning `stiffness` or `damping` MUST store the value clamped to the interval from 0 to 1; assigning `precision` MUST store the value as given.
- [[req:lib.motion.spring.current-readonly]] `current` MUST be an accessor property without a setter: assigning it in strict mode code throws a `TypeError` and does not change the value.
- [[req:lib.motion.spring.target-setter]] Assigning `target` MUST behave as calling `set` with the assigned value and no options.
- [[req:lib.motion.spring.reactive]] Reading `current`, `target`, `stiffness`, `damping` or `precision` in a reaction MUST make the reaction depend on the corresponding source: in runes mode and in an unmarked legacy component ([[ref:sec-legacy-template-expressions]]), a template expression that reads `spring.current` is updated after each frame in which the current value changes.

## Spring.prototype.set ( value [ , options ] ) {#sec-spring-set}

```algorithm
Spring.prototype.set(value, options)
1. Let S be the this value.
2. If S.[[Deferred]] is not empty, reject S.[[Deferred]].[[Promise]] with a new Error object.
3. If options is neither undefined nor null and ToBoolean(? Get(options, "instant")) is true, or S.[[Current]].[[Value]] is undefined, then
   a. If S.[[Task]] is not empty, perform AbortFrameTask(S.[[Task]]) and set S.[[Task]] to empty.
   b. Perform ? Set(S.[[Target]], value).
   c. Perform ? Set(S.[[Current]], value).
   d. Set S.[[LastValue]] to value.
   e. Return a promise resolved with undefined.
4. If options is neither undefined nor null, let momentum be ? Get(options, "preserveMomentum"); if ToBoolean(momentum) is true, then
   a. Set S.[[InverseMass]] to 0.
   b. Set S.[[Momentum]] to momentum.
5. Let d be NewPromiseCapability(%Promise%). Mark d.[[Promise]] as handled.
6. Set S.[[Deferred]] to d.
7. Let p be ? SpringUpdate(S, value).
8. When p is fulfilled: if S.[[Deferred]] is d, resolve d.[[Promise]] with undefined.
9. Return d.[[Promise]].
```

Only the options `instant` and `preserveMomentum` are read: the options `hard` and `soft` of the `spring` store ([[ref:sec-legacy-spring]]) are ignored, and unlike the store, a `Spring` whose `stiffness` and `damping` are both 1 is not set immediately.

- [[req:lib.motion.spring.set-options]] `set` MUST read only the options `instant` and `preserveMomentum`, and MUST treat `null` options as no options: a `set` with the option `hard` or `soft`, a `set` with `null` options, and a `set` on a `Spring` whose `stiffness` and `damping` are both 1 MUST NOT change `current` synchronously (when `current` is not `undefined`).

"Mark as handled" means that rejecting the promise does not report an unhandled rejection ([ECMA-262 HostPromiseRejectionTracker](https://tc39.es/ecma262/#sec-host-promise-rejection-tracker)).

### SpringUpdate ( S, value ) {#sec-springupdate}

```algorithm
SpringUpdate(S, value)
1. Perform ? Set(S.[[Target]], value).
2. If S.[[LastValue]] is undefined or null, set S.[[LastValue]] to S.[[Current]].[[Value]].
3. If S.[[Task]] is empty, then
   a. Set S.[[LastTime]] to the current time.
   b. Set S.[[Task]] to CreateFrameTask(a new function of now that performs SpringFrame(S, now)).
4. Return S.[[Task]].[[Promise]].
```

### SpringFrame ( S, now ) {#sec-springframe}

```algorithm
SpringFrame(S, now)
1. Let rate be 1000 / (S.[[Momentum]] * 60). Set S.[[InverseMass]] to Math.min(S.[[InverseMass]] + rate, 1).
2. Let elapsed be Math.min(now - S.[[LastTime]], 1000 / 30).
3. Let ctx be a Record { [[InverseMass]]: S.[[InverseMass]], [[Stiffness]]: S.[[Stiffness]].[[Value]], [[Damping]]: S.[[Damping]].[[Value]], [[Precision]]: S.[[Precision]].[[Value]], [[Settled]]: true, [[Dt]]: elapsed * 60 / 1000 }.
4. Let next be ? SpringStep(ctx, S.[[LastValue]], S.[[Current]].[[Value]], S.[[Target]].[[Value]]).
5. Set S.[[LastValue]] to S.[[Current]].[[Value]].
6. Set S.[[LastTime]] to now.
7. Perform ? Set(S.[[Current]], next).
8. If ctx.[[Settled]] is true, set S.[[Task]] to empty and return false.
9. Return true.
```

The time step ctx.[[Dt]] is measured in frames of 1/60 second: a frame 16 ms after the previous one has a time step of 0.96. The rate of step 1 is computed in every frame; with the default momentum of 0 it is +∞, so the inverse mass is 1 in every frame.

### SpringStep ( ctx, last, current, target ) {#sec-springstep}

```algorithm
SpringStep(ctx, last, current, target)
1. If current is a Number or a Date object, then
   a. Let delta be target - current (with the ECMAScript - operator, so a Date contributes its time value).
   b. Let dt be ctx.[[Dt]]; if ToBoolean(dt) is false, set dt to 1 / 60.
   c. Let velocity be (current - last) / dt.
   d. Let spring be ctx.[[Stiffness]] * delta.
   e. Let damper be ctx.[[Damping]] * velocity.
   f. Let acceleration be (spring - damper) * ctx.[[InverseMass]].
   g. Let d be (velocity + acceleration) * ctx.[[Dt]].
   h. If Math.abs(d) < ctx.[[Precision]] and Math.abs(delta) < ctx.[[Precision]], return target.
   i. Set ctx.[[Settled]] to false.
   j. If current is a Date object, return a new Date object whose time value is current.getTime() + d.
   k. Return current + d.
2. If IsArray(current) is true, return a new Array with, for each index i of target (as by Array.prototype.map), target[i] if current has no property i, and otherwise ? SpringStep(ctx, last[i], current[i], target[i]), where last[i] is current[i] if last has no property i.
3. If typeof current is "object" (current is null, or an Object that has no [[Call]] internal method), then
   a. Let next be a new ordinary object.
   b. For each enumerable property key k of target, in for-in order, set next[k] to target[k] if current has no property k, and otherwise to ? SpringStep(ctx, last[k], current[k], target[k]), where last[k] is current[k] if last has no property k.
   c. Return next.
4. Throw a new Error object.
```

### Requirements {#sec-spring-requirements}

- [[req:lib.motion.spring.set-target]] `set` MUST set `target` synchronously; unless the set is instant, `current` MUST NOT change before the next animation frame.
- [[req:lib.motion.spring.instant]] When `set` is called with an options object whose `instant` property is truthy, `target` and `current` MUST both be set to the value synchronously, any running animation MUST stop, and the returned promise MUST be already resolved.
- [[req:lib.motion.spring.undefined-current]] When `current` is `undefined`, `set` MUST behave as an instant set.
- [[req:lib.motion.spring.step]] In each animation frame while the spring is moving, `current` MUST become the result of SpringStep with the time step computed from the current time and the time of the previous frame (or of the `set` that started the animation, for the first frame).
- [[req:lib.motion.spring.dt-clamp]] The elapsed time used for a frame MUST be at most 1000/30 milliseconds, however long the time since the previous frame.
- [[req:lib.motion.spring.dt-zero]] When a frame runs at the same time as the previous frame (a time step of 0), the velocity MUST be computed with a time step of 1/60 and, if the sum of the velocity and the acceleration is finite, the step *d* MUST be 0: the value does not move, unless the spring settles in that frame because the distance to the target is below `precision`, in which case `current` becomes the target. If the sum is not finite (by overflow, or because `stiffness` or `damping` is NaN), *d* is NaN, and so is the new value.
- [[req:lib.motion.spring.settle]] When both the movement of a frame and the distance to the target are smaller than `precision`, the animation MUST stop and `current` MUST become the target: for a Number or a Date object, the target value itself (the same value, not a copy); for an Array or an object, a new Array or object whose components are the settled target components ([[ref:lib.motion.spring.compound]]), so that `current` is not the same value as `target`.
- [[req:lib.motion.spring.continue]] Calling `set` while the spring is moving MUST NOT restart the animation: the next frame continues from the current value with the current velocity (computed from the value before the last frame) towards the new target.
- [[req:lib.motion.spring.live-params]] Changes to `stiffness`, `damping` and `precision` while the spring is moving MUST apply from the next frame.
- [[req:lib.motion.spring.compound]] Arrays MUST be animated element by element and objects property by property (recursively), with the same time step for all components; the spring settles when every component has settled, and a settled component takes the target component's value.
- [[req:lib.motion.spring.shape]] The shape of the target decides the shape of `current`: in the first frame, an array element or object property that the current value does not have MUST get the value of the target, and one that the target does not have MUST be dropped, while the others are animated.
- [[req:lib.motion.spring.date]] A Date value MUST be animated by its time value, and every frame that does not settle MUST produce a new Date object.
- [[req:lib.motion.spring.invalid-type]] When the current value (or a component of it that the target has too, [[ref:lib.motion.spring.shape]]) is not a Number, a Date object, an Array or an object (in particular when it is a String, a Boolean or a function), the frame MUST throw an `Error`.
- [[req:lib.motion.spring.promise]] The promise returned by a `set` that starts or continues an animation MUST be resolved after the frame in which the spring settles, provided no other `set` has been called in the meantime.
- [[req:lib.motion.spring.promise-reject]] When `set` is called again, the promise returned by the previous `set` (if it is not settled yet) MUST be rejected with an `Error`.
- [[req:lib.motion.spring.momentum]] When `set` is called with a truthy `preserveMomentum` option *m*, whether or not an animation is running, the inverse mass MUST be 0 and MUST then increase by `1000 / (m * 60)` before each frame (up to 1), so that during the first frames the spring keeps its velocity and is not accelerated towards the target.
- [[req:lib.motion.spring.momentum-persist]] The momentum given by the last `set` with a truthy `preserveMomentum` option, and the inverse mass reached so far, MUST be kept by the `Spring` for later calls: an instant `set` resets neither, and a later `set` without `preserveMomentum` that starts an animation MUST recover the inverse mass by `1000 / (m * 60)` per frame from its current value, where *m* is that momentum.

> NOTE: The reference implementation computes the rate only when a frame task is created, so `preserveMomentum` has no effect when `set` is called while the spring moves: the inverse mass is set to 0 but recovers at the rate of the running task, by default in the next frame. This document had transcribed that behavior ([[ref:sec-annex-f-spring-momentum]]).

> NOTE: The time value of a Date object is an integer: `new Date(t)` truncates *t* towards zero ([ECMA-262 TimeClip](https://tc39.es/ecma262/#sec-timeclip)). For a positive time value this rounds down, so a step *d* with 0 < *d* < 1 leaves the value unchanged, while a step with -1 < *d* < 0 still decreases it by 1. A Date spring can therefore stop at a time value that differs from the target (before it, or past it: from 1003 to 1000 it stops at 998), and it settles only if both *d* and the remaining distance are then below `precision`. With the default `precision` of `0.01`, a Date spring generally never settles: its frame task keeps running and the promise of `set` is not resolved. This follows from SpringStep and is the behavior of the reference implementation.

> NOTE: A spring whose current value is `null` is not instant (step 3 of `set` tests only for `undefined`); its behavior is implementation-defined (Annex E). The reference assigns the target to the current value without notifying reactions.

## Spring.of ( fn [ , options ] ) {#sec-spring-of}

```algorithm
Spring.of(fn, options)
1. Let initial be ? Call(fn, undefined).
2. Let S be ? Construct(Spring, « initial, options »).
3. Perform CreateEffect(render, a function that performs S.set(? Call(fn, undefined))).
4. Return S.
```

`Spring.of` MUST be called while an effect is active (for example while a component is initialized); otherwise its behavior is implementation-defined (Annex E). The effect of step 3 belongs to the active effect and is destroyed with it.

- [[req:lib.motion.spring.of]] `Spring.of(fn)` MUST return a `Spring` whose initial value is the value of `fn()`, and whose `target` MUST be set (with `set`) to the new value of `fn()` whenever a signal read by `fn` changes, until the effect that was active when `Spring.of` was called is destroyed.
- [[req:lib.motion.spring.of-options]] The options passed to `Spring.of` MUST be used as the constructor options.

How many times `fn` is called while `Spring.of` runs is implementation-defined (the reference calls it twice: once for the initial value and once in the first run of the effect).
