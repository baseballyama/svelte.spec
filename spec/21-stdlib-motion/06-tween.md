---
id: sec-tween
title: The Tween class
---

A `Tween` object holds a **target** value and a **current** value. When the target changes, the current value moves to it over a fixed duration, in frame tasks ([[ref:sec-frame-tasks]]), along an interpolation shaped by an easing function.

A `Tween` object has the internal slots `[[Current]]` and `[[Target]]` (sources), `[[Defaults]]` (an object) and `[[Tasks]]` (a List of the frame tasks of the movements that have not ended or been stopped, in creation order, initially empty).

## Tween options {#sec-tween-options}

The options of a tween are read from an object with the properties below; a property whose value is `undefined` takes its default.

| Option | Default | Meaning |
|---|---|---|
| `delay` | `0` | Milliseconds between `set` and the start of the movement. |
| `duration` | `400` | Milliseconds of the movement, or a function `(from, to) => number` called when the movement starts. |
| `easing` | `linear` ([[ref:sec-svelte-easing]]) | The easing function applied to the time fraction. |
| `interpolate` | GetInterpolator ([[ref:sec-getinterpolator]]) | A function `(from, to) => (t) => value` that returns an interpolator. |

### MergeTweenOptions ( defaults, options ) {#sec-mergetweenoptions}

```algorithm
MergeTweenOptions(defaults, options)
1. Let merged be a new ordinary object.
2. Copy the own enumerable properties of defaults, then of options, into merged (as by the object spread `{ ...defaults, ...options }`; undefined and null contribute nothing).
3. Let delay be merged.delay, or 0 if it is undefined.
4. Let duration be merged.duration, or 400 if it is undefined.
5. Let easing be merged.easing, or linear if it is undefined.
6. Let interpolate be merged.interpolate, or GetInterpolator if it is undefined.
7. Return the Record { [[Delay]]: delay, [[Duration]]: duration, [[Easing]]: easing, [[Interpolate]]: interpolate }.
```

> NOTE: Because the options are merged by copying properties, a property of the options of `set` whose value is `undefined` replaces the constructor's option and then takes the default: `tween.set(v, { duration: undefined })` uses a duration of 400 even if the constructor's options give another duration.

## new Tween ( value [ , options ] ) {#sec-tween-constructor}

```algorithm
Tween(value, options)
1. If NewTarget is undefined, throw a TypeError exception.
2. If options is undefined, set options to a new empty object.
3. Let T be a new Tween object.
4. Set T.[[Current]] to CreateSource(value) and T.[[Target]] to CreateSource(value).
5. Set T.[[Defaults]] to options.
6. Return T.
```

The options object is kept, not copied: its properties are read by each call of `set`.

## Accessors {#sec-tween-accessors}

| Property | Get | Set (with value v) |
|---|---|---|
| `current` | Get(T.[[Current]]) | none (an accessor without setter) |
| `target` | Get(T.[[Target]]) | perform T.set(v) and discard its result |

## Tween.prototype.set ( value [ , options ] ) {#sec-tween-set}

```algorithm
Tween.prototype.set(value, options)
1. Let T be the this value.
2. Perform ? Set(T.[[Target]], value).
3. Let opts be ? MergeTweenOptions(T.[[Defaults]], options).
4. Let duration be opts.[[Duration]].
5. If duration is 0 (the Number 0, by IsStrictlyEqual), or T.[[Current]].[[Value]] is undefined or null and opts.[[Interpolate]] is GetInterpolator, then
   a. For each element e of T.[[Tasks]], perform AbortFrameTask(e).
   b. Set T.[[Tasks]] to a new empty List.
   c. Perform ? Set(T.[[Current]], value).
   d. Return a promise resolved with undefined.
6. Let start be the current time + opts.[[Delay]].
7. Let started be false, and let interpolator be undefined.
8. Let task be CreateFrameTask(a new function of now that performs the following steps):
   a. If now < start, return true.
   b. If started is false, then
      i. Set started to true.
      ii. Let from be T.[[Current]].[[Value]].
      iii. Set interpolator to ? Call(opts.[[Interpolate]], undefined, « from, value »).
      iv. If duration is a function, set duration to ? Call(duration, undefined, « from, value »).
      v. For each element e of T.[[Tasks]] that precedes task, perform AbortFrameTask(e) and remove e from T.[[Tasks]].
   c. Let elapsed be now - start.
   d. If elapsed > duration, then
      i. Perform ? Set(T.[[Current]], value).
      ii. Remove task from T.[[Tasks]].
      iii. Return false.
   e. Perform ? Set(T.[[Current]], ? Call(interpolator, undefined, « ? Call(opts.[[Easing]], undefined, « elapsed / duration ») »)).
   f. Return true.
9. Append task to T.[[Tasks]].
10. Return task.[[Promise]].
```

A movement stops every movement of the same `Tween` that was started by an earlier `set`, when it starts (step 8.b.v), and a `set` with duration 0 stops every movement (step 5). Movements of earlier `set` calls whose delay has not yet elapsed are stopped too, so after the last movement ends no other movement changes `current`.

> NOTE: The reference implementation remembers only the frame task of the last `set`, and stops only that task: in step 5 it aborts the task of the last `set`, and in step 8.b.v it aborts the task of the `set` immediately before. A movement that is still running because the `set` after it is in its delay is then not stopped. For example, with `tween.set(100)` running (A), `tween.set(-100, { delay: 5000 })` (B) and then `tween.set(0, { duration: 50 })` (C), C stops B but not A, and A keeps writing `current` after C has ended, so that `current` ends at 100 while `target` is 0; the same happens after a `set` with duration 0. This is a defect of the reference (5.59.2 and main at b3d8f3e68), because it contradicts its stated design. The pull request that introduced the mechanism (sveltejs/svelte#1937, commit b87f93000) defines `delay` as "how long in milliseconds before the value should start changing. Any previous tweens won't be cancelled until the new one starts". The pull request that added the abort for a duration of 0 (sveltejs/svelte#4847, commit ef2a886c8, fixing sveltejs/svelte#4846) states that it "will cancel any tweens that are in-progress so the value doesn't keep changing after snapping to the specified value"; `Tween` took over both (sveltejs/svelte#11519, sveltejs/svelte#14937). The defect also leaves `current` different from `target` after every movement has ended, although the class documentation says that changes to `tween.target` cause `tween.current` to move towards it. The tests `21-stdlib-motion/tween-supersede-all` and `21-stdlib-motion/tween-duration-zero-all` are expected failures of the reference.

> NOTE: The reference implementation has no special case for a current value that is `undefined` or `null`, unlike its `tweened` store (step 2 of [[ref:sec-legacy-tweened]]): the first frame of the movement throws. Its default interpolator also throws when the target has an array element or an object property that the current value does not have. This document had transcribed both; they were corrected after the pinned version by sveltejs/svelte#19801 (commit 6d0a7281a) and sveltejs/svelte#19782 (commit 9fb5f5cdd) ([[ref:sec-annex-f-tween-nullish]], [[ref:sec-annex-f-tween-new-entries]]).

- [[req:lib.motion.tween.defaults]] A new `Tween` MUST have `current` and `target` equal to the constructor's first argument, and its movements MUST use `delay` 0, `duration` 400, the identity easing and GetInterpolator unless options say otherwise.
- [[req:lib.motion.tween.options-merge]] The options passed to `set` MUST take precedence over the options passed to the constructor, option by option; the constructor's options object MUST be read at each `set`, so later changes to it apply to later calls.
- [[req:lib.motion.tween.set-target]] `set` MUST set `target` synchronously; unless the duration is 0 or [[ref:lib.motion.tween.nullish-current]] applies, `current` MUST NOT change before the next animation frame.
- [[req:lib.motion.tween.nullish-current]] When `current` is `null` or `undefined` and no `interpolate` option is in effect, `set` MUST behave as for a duration of 0. With an `interpolate` option the movement runs as usual, and the interpolator is called with the nullish value.
- [[req:lib.motion.tween.frames]] In each animation frame at time *now* from the start time (the time of `set` plus `delay`) up to the start time plus the duration, as long as the movement has not been stopped ([[ref:lib.motion.tween.supersede]], [[ref:lib.motion.tween.duration-zero]]), `current` MUST be `interpolator(easing((now - start) / duration))`, where the interpolator is obtained from the value of `current` at the first such frame and the target.
- [[req:lib.motion.tween.end]] In the first animation frame at a time more than the duration after the start time, if the movement has not been stopped, `current` MUST be set to the target value itself and the promise returned by `set` MUST then be resolved.
- [[req:lib.motion.tween.duration-zero]] When the duration (after merging options) is 0, `set` MUST set `current` synchronously, stop every movement started by an earlier `set` (running, or waiting for its delay), and return an already resolved promise; the promise returned by a `set` whose movement is stopped this way MUST never be settled.
- [[req:lib.motion.tween.duration-fn]] When `duration` is a function, it MUST be called when the movement starts (at the first frame at or after the start time), with the value of `current` at that time and the target, and its result used as the duration.
- [[req:lib.motion.tween.delay]] During the delay, `current` MUST NOT be changed by the new movement, and a movement started by a previous `set` MUST continue until the new movement starts.
- [[req:lib.motion.tween.supersede]] When a movement starts, every movement started by an earlier `set` (running, or waiting for its delay) MUST stop; the promises of those earlier `set` calls MUST never be settled.
- [[req:lib.motion.tween.interpolate-option]] The `interpolate` option MUST be called with the value of `current` and the target when the movement starts, and the function it returns MUST be called with the eased time fraction in each frame.
- [[req:lib.motion.tween.current-readonly]] `current` MUST be an accessor property without a setter.
- [[req:lib.motion.tween.target-setter]] Assigning `target` MUST behave as calling `set` with the assigned value and no options.
- [[req:lib.motion.tween.reactive]] Reading `current` or `target` in a reaction MUST make the reaction depend on it: in runes mode and in an unmarked legacy component ([[ref:sec-legacy-template-expressions]]), a template expression that reads `tween.current` is updated after each frame in which the current value changes.

## Tween.of ( fn [ , options ] ) {#sec-tween-of}

```algorithm
Tween.of(fn, options)
1. Let initial be ? Call(fn, undefined).
2. Let T be ? Construct(Tween, « initial, options »).
3. Perform CreateEffect(render, a function that performs T.set(? Call(fn, undefined))).
4. Return T.
```

As for `Spring.of` ([[ref:sec-spring-of]]), `Tween.of` MUST be called while an effect is active.

- [[req:lib.motion.tween.of]] `Tween.of(fn, options)` MUST return a `Tween` with the given options whose initial value is the value of `fn()`, and whose `target` MUST be set (with `set`) to the new value of `fn()` whenever a signal read by `fn` changes, until the effect that was active when `Tween.of` was called is destroyed.

## GetInterpolator ( a, b ) {#sec-getinterpolator}

GetInterpolator is the default `interpolate` option of `Tween` and `tweened`.

```algorithm
GetInterpolator(a, b)
1. If IsStrictlyEqual(a, b) is true, or a is NaN, return a function that returns a. If a is undefined or null, return a function that returns b.
2. If typeof a is not typeof b, or IsArray(a) is not IsArray(b), throw a new Error object.
3. If IsArray(a) is true, then
   a. Let fns be a new List with, for each index i of b (as by Array.prototype.map), GetInterpolator(a[i], b[i]).
   b. Return a function of t that returns a new Array whose element i is fns[i](t).
4. If typeof a is "object", then
   a. If b is null, throw a new Error object.
   b. If a and b are both Date objects, then
      i. Let an be a.getTime() and delta be b.getTime() - an.
      ii. Return a function of t that returns a new Date object whose time value is an + t * delta.
   c. Let keys be ! EnumerableOwnProperties(b, key) (as Object.keys).
   d. For each key k of keys, let fns[k] be ? GetInterpolator(a[k], b[k]).
   e. Return a function of t that returns a new ordinary object with, for each key k of keys in order, the property k set to fns[k](t).
5. If typeof a is "number", return a function of t that returns a + t * (b - a).
6. Return a function that returns b.
```

- [[req:lib.motion.interpolate.number]] Two Numbers to which [[ref:lib.motion.interpolate.same]] does not apply MUST be interpolated linearly: `a + t * (b - a)`.
- [[req:lib.motion.interpolate.same]] When the two values are the same value (IsStrictlyEqual), or the first is NaN, the interpolator MUST return the first value for every *t*. This rule takes precedence over the others of this list: NaN and a String do not throw, two equal infinities give that infinity, and null and null do not throw.
- [[req:lib.motion.interpolate.date]] Two Date objects MUST be interpolated by time value, producing a new Date object for each *t*.
- [[req:lib.motion.interpolate.array]] Arrays MUST be interpolated element by element over the indices of the second array, producing a new Array for each *t*.
- [[req:lib.motion.interpolate.object]] Objects MUST be interpolated property by property over the own enumerable string keys of the second object, producing a new object for each *t*.
- [[req:lib.motion.interpolate.snap]] Values of other types (strings, booleans, ...) that are not the same MUST NOT be interpolated: the interpolator returns the second value for every *t*, so the current value jumps to the target at the first frame of the movement.
- [[req:lib.motion.interpolate.type-mismatch]] When the first value is neither `undefined`, `null` nor NaN and the types of the two values differ (by `typeof`, or one is an Array and the other is not), GetInterpolator MUST throw an `Error`; for a tween, it is thrown from the first frame of the movement.
- [[req:lib.motion.interpolate.null]] When the first value is an object and the second is `null`, GetInterpolator MUST throw an `Error`.
- [[req:lib.motion.interpolate.new-entries]] An element of the second array, or a property of the second object, that the first value does not have, or whose value there is `undefined` or `null`, MUST have its target value for every *t*, while the other entries are interpolated.
