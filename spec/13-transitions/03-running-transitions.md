---
id: sec-transition-run
title: Running a transition
---

This clause specifies how one intro, outro or animation is played once it has a configuration. Which transitions are requested, and when, is specified in [[ref:sec-intros-outros]] and [[ref:sec-animate-directive]].

## Transition runs {#sec-transition-run-record}

A **transition run** is a Record with the fields:

| Field | Value |
|---|---|
| `[[Element]]` | The element that the run animates. |
| `[[Counterpart]]` | The run in the opposite direction that this run replaces, or empty. |
| `[[Target]]` | The progress at which the run ends: 1 for an intro or animation, 0 for an outro. |
| `[[Delay]]`, `[[Duration]]`, `[[Easing]]`, `[[Css]]`, `[[Tick]]` | The `delay`, `duration`, `easing`, `css` and `tick` properties of the run's configuration, with their defaults ([[ref:sec-transition-configuration]]); `[[Css]]` and `[[Tick]]` are empty when the property is absent or falsy. For a deferred run they are not used. |
| `[[OnBegin]]` | An abstract closure called when the run starts. |
| `[[OnFinish]]` | An abstract closure called when the run finishes, or a closure that does nothing once the run has been deactivated. |
| `[[Aborted]]` | A Boolean, initially false. |
| `[[Animation]]` | The Web Animations `Animation` object that times the run, or empty. |
| `[[Progress]]` | An abstract closure that returns the current progress of the run. |
| `[[Deferred]]` | true if the run was started with a deferred configuration ([[ref:sec-transition-deferred]]), false otherwise. |
| `[[Inner]]` | For a deferred run, the transition run started with the configuration that the deferred configuration returned, or empty. |

### RunTransition ( element, config, counterpart, target, onBegin, onFinish ) {#sec-runtransition}

*counterpart* is the run in the opposite direction that this run replaces, or empty.

```algorithm
RunTransition(element, config, counterpart, target, onBegin, onFinish)
1. Let r be a new transition run with [[Element]] element, [[Counterpart]] counterpart, [[Target]] target, [[OnBegin]] onBegin, [[OnFinish]] onFinish, [[Aborted]] false, [[Animation]] empty, [[Inner]] empty, [[Deferred]] false, and [[Progress]] a closure that returns 1 - target.
2. If IsCallable(config) is true, then
   a. Set r.[[Deferred]] to true.
   b. Enqueue a task on the implementation's microtask queue (which Flush drains, [[ref:sec-flush]]) that performs:
      i. If r.[[Aborted]] is true, return.
      ii. Let options be a new object whose "direction" property is "in" if target is 1 and "out" otherwise.
      iii. Let c be ? Call(config, undefined, « options »).
      iv. Set r.[[Inner]] to RunTransition(element, c, counterpart, target, onBegin, r.[[OnFinish]]).
   c. Return r.
3. If counterpart is not empty, perform DeactivateRun(counterpart) ([[ref:sec-deactivaterun]]).
4. Set r.[[Delay]], r.[[Duration]], r.[[Easing]], r.[[Css]] and r.[[Tick]] from the properties of config ([[ref:sec-transition-configuration]]).
5. If ToBoolean(r.[[Duration]]) is false and ToBoolean(r.[[Delay]]) is false, then
   a. Perform StartRun(r) ([[ref:sec-startrun]]).
6. Else,
   a. Enqueue a task on the implementation's microtask queue that performs:
      i. If r.[[Aborted]] is true, return.
      ii. If target is 1 and counterpart is empty, then
         1. If r.[[Tick]] is not empty, call r.[[Tick]](0, 1).
         2. If r.[[Css]] is not empty, apply the styles of ParseTransitionCss(r.[[Css]](0, 1)) to element until the run starts.
      iii. When r.[[Delay]] milliseconds have elapsed on the animation clock since the task ran, perform StartRun(r), at the time given below.
7. Return r.
```

The end of a delay (step 6.a.iii) and the end of the animation of a run (step 10 of StartRun) are observed as Web Animations observes the end of an animation: at the first animation frame whose time is at or after the time at which they are due, when the frame updates the animations and dispatches their finish events ([Web Animations, update animations and send events](https://drafts.csswg.org/web-animations-1/#update-animations-and-send-events)). StartRun and FinishRun are performed then, and the clock reads the time of that frame, not the due time: a run whose delay ends between two frames starts at the later frame, its counterpart's progress (step 3 of StartRun) is read at the time of that frame, and its animation (step 7) and the progress of step 8 are measured from that time. When the delays or animations of several runs end in the same frame, their StartRun and FinishRun are performed in the order of the times at which they were due, as Web Animations orders finish events by their scheduled event time. When the animations of several runs are due to end at the same time, FinishRun is performed in the order in which step 7 of StartRun created these animations, which is their composite order in Web Animations; a run with a delay creates its animation when the delay ends, so it finishes after a run without a delay that ends at the same time, also when it was requested first. The order between the end of a delay and another end that is due at the same time is implementation-defined (Annex E).

A run whose delay is 0 starts at the clock time of the flush that requested it. The point within the animation frame or task at which the implementation performs StartRun for it is implementation-defined (Annex E), but the clock does not advance before that point, and the elapsed time of the run's animation (step 8 of StartRun) is measured from that clock time.

### StartRun ( r ) {#sec-startrun}

```algorithm
StartRun(r)
1. Call r.[[OnBegin]]().
2. Let counterpart be r.[[Counterpart]].
3. If counterpart is not empty, let t1 be RunProgress(counterpart) ([[ref:sec-runprogress]]) and perform AbortRun(counterpart) ([[ref:sec-abortrun]]); otherwise let t1 be 1 - r.[[Target]].
4. Let delta be r.[[Target]] - t1, and let d be r.[[Duration]] × abs(delta).
5. If d is 0, then
   a. If r.[[Css]] is not empty and r.[[Target]] is 0, apply the styles of ParseTransitionCss(r.[[Css]](0, 1)) to r.[[Element]]; they remain until the element is removed.
   b. Perform FinishRun(r) ([[ref:sec-finishrun]]) and return.
6. If r.[[Css]] is not empty, let keyframes be TransitionKeyframes(r.[[Css]], r.[[Easing]], t1, delta, d); otherwise let keyframes be an empty List.
7. Let animation be the result of r.[[Element]].animate(keyframes, { duration: d, fill: "forwards" }), and set r.[[Animation]] to animation.
8. Set r.[[Progress]] to a closure that returns t1 + delta × r.[[Easing]](e / d), where e is the current time of animation.
9. If r.[[Tick]] is not empty, then on each animation frame while animation is running, let t be r.[[Progress]]() and call r.[[Tick]](t, 1 - t).
10. When animation finishes, perform FinishRun(r).
```

> NOTE: An implementation may also set inline styles on the target to work around host bugs while a run plays, and restore them afterwards. Which styles, and when they are restored, is implementation-defined (Annex E, [[ref:sec-annex-e-transitions-list]]). The reference sets the inline `overflow` to `hidden` between steps 6 and 7 when a keyframe of step 6 contains `overflow: hidden`.

> NOTE: Steps 3 and 8 make the run continuous with the run it replaces: a reversed transition starts at the progress the other one had reached and takes a proportional part of the duration ([[ref:sec-transition-reversal]]).

### FinishRun ( r ) {#sec-finishrun}

```algorithm
FinishRun(r)
1. Set r.[[Progress]] to a closure that returns r.[[Target]].
2. If r.[[Tick]] is not empty, call r.[[Tick]](r.[[Target]], 1 - r.[[Target]]).
3. Call r.[[OnFinish]]().
```

### AbortRun ( r ) {#sec-abortrun}

```algorithm
AbortRun(r)
1. Set r.[[Aborted]] to true.
2. If r.[[Inner]] is not empty, perform AbortRun(r.[[Inner]]).
3. If r.[[Animation]] is not empty, cancel it ([Web Animations, cancel()](https://drafts.csswg.org/web-animations-1/#dom-animation-cancel)), which removes the styles it applied, and ensure that its finish handler is never called.
```

No callback of *r* is called after it has been aborted.

### DeactivateRun ( r ) {#sec-deactivaterun}

```algorithm
DeactivateRun(r)
1. If r.[[Deferred]] is true, then
   a. If r.[[Inner]] is not empty, perform DeactivateRun(r.[[Inner]]).
   b. Return.
2. Set r.[[OnFinish]] to a closure that does nothing.
```

The run continues to play, but finishing it has no further effect.

### ResetRun ( r ) {#sec-resetrun}

```algorithm
ResetRun(r)
1. If r.[[Deferred]] is true, then
   a. If r.[[Inner]] is not empty, perform ResetRun(r.[[Inner]]).
   b. Return.
2. If r.[[Target]] is 0 and r.[[Tick]] is not empty, call r.[[Tick]](1, 0).
```

### RunProgress ( r ) {#sec-runprogress}

```algorithm
RunProgress(r)
1. If r.[[Deferred]] is true, then
   a. If r.[[Inner]] is empty, return 1 - r.[[Target]].
   b. Return RunProgress(r.[[Inner]]).
2. Return r.[[Progress]]().
```

### Requirements {#sec-transition-run-requirements}

- [[req:transition.run.delay]] A transition run MUST NOT start (call `onBegin`, which dispatches the start event, [[ref:sec-transition-events]]) before `delay` milliseconds have elapsed since it was requested.
- [[req:transition.run.intro-initial-state]] During the delay of an intro whose run has no counterpart (it replaces no outro), the target MUST have the styles of `css(0, 1)` applied, and `tick` MUST have been called with arguments 0 and 1, from the end of the flush that requested the intro. An intro that replaces an outro, running or finished (the outro of an each item that waits for its outro group is finished, [[ref:transition.outro.each-group]]), MUST NOT apply styles or call `tick` during its delay; the effect of the outro remains until the intro starts ([[ref:transition.reverse.delay]]). During the delay of an outro, no styles are applied by the outro.
- [[req:transition.run.css]] While a run with a `css` function plays, the inline style of the target MUST be that of the keyframe effect obtained from TransitionKeyframes ([[ref:sec-transitionkeyframes]]) at the elapsed time. With the identity easing, the styles at elapsed time *e* are those of `css(t, 1 - t)` for *t* = *t1* + Δ × *e* / *d*, interpolated by Web Animations between the sampled keyframes.
- [[req:transition.run.css-upfront]] The `css` function MUST be called only when a run starts (and, for an intro, at the beginning of its delay): it is not called on later animation frames.
- [[req:transition.run.easing]] While a run plays, and for its keyframes, the progress *t* passed to `css` and `tick` MUST be *t1* + Δ × `easing`(*p*), where *p* is the linear fraction of the run's duration that has elapsed; `easing` defaults to the identity. The other calls have fixed arguments that do not depend on `easing`: 0 and 1 at the beginning of the delay of an intro and for an outro of duration 0, the final progress when a run finishes ([[ref:sec-finishrun]]), and 1 and 0 when an outro is reset ([[ref:sec-resetrun]]).
- [[req:transition.run.u]] The second argument passed to `css` and `tick` MUST be 1 − *t*.
- [[req:transition.run.tick]] While a run with a `tick` function plays, `tick` MUST be called on each animation frame with the current progress. When the run finishes, `tick` MUST be called once more with the final progress (1 for an intro or animation, 0 for an outro) before the finish event is dispatched.
- [[req:transition.run.fill]] When a run with a `css` function finishes, the styles of its last keyframe MUST stay applied until the transition's owner removes them: an intro removes them when it finishes ([[ref:sec-transitionin]]), and an outro keeps them until its target is removed. The exception is an intro that finishes during the delay of the outro that replaces it: it has been deactivated ([[ref:sec-deactivaterun]]), so the styles of its last keyframe stay until that outro starts.
- [[req:transition.run.zero]] When neither `delay` nor `duration` is non-zero, the run MUST start and finish synchronously when it is requested, within the flush that requested it (for a deferred configuration: when the microtask of that flush calls it, step 2.b of [[ref:sec-runtransition]]). In that case `css` is not called for an intro, and is called once with arguments 0 and 1 for an outro.

### TransitionKeyframes ( css, easing, t1, delta, d ) {#sec-transitionkeyframes}

```algorithm
TransitionKeyframes(css, easing, t1, delta, d)
1. Let n be an implementation-defined integer ≥ 1.
2. Let keyframes be a new empty List.
3. For each integer k from 0 to n, do
   a. Let t be t1 + delta × easing(k / n).
   b. Append ParseTransitionCss(css(t, 1 - t)) to keyframes.
4. Return keyframes.
```

The keyframes are equally spaced over the duration ([Web Animations, computed keyframe offsets](https://drafts.csswg.org/web-animations-1/#compute-missing-keyframe-offsets)), so keyframe *k* applies at elapsed time *d* × *k* / *n*.

> NOTE: The reference uses *n* = ⌈*d* / (1000 / 60)⌉, one keyframe per frame at 60 frames per second. Because the first and last keyframes are always sampled, `css` is called at least with *t1* and with the run's target.

### ParseTransitionCss ( text ) {#sec-parsetransitioncss}

The string returned by a `css` function is a list of CSS declarations of the form `property: value`, separated by `;`, such as `"opacity: 0.5; transform: scale(0.5)"`.

```algorithm
ParseTransitionCss(text)
1. Let keyframe be a new empty mapping from CSS property names to strings.
2. For each part of text split at ";", in order, do
   a. If part contains no ":", or the text of part before the first ":" is empty, stop.
   b. Let name be the text before the first ":" with leading and trailing white space removed.
   c. Let value be the text after the first ":" with leading and trailing white space removed.
   d. Set keyframe[name] to value.
3. Return keyframe.
```

- [[req:transition.run.css-parse]] Each declaration `property: value` returned by `css` MUST set the CSS property `property` (a property name in CSS syntax, such as `background-color`, or a custom property) of the target to `value`. Declarations after an empty one (such as the empty text after a trailing `;`) are ignored.

The result for a value that contains `:`, for the name of a property that is not a custom property and contains an upper-case letter (such as `WIDTH`), and for text that is not a list of declarations, is implementation-defined (Annex E).

## Transition events {#sec-transition-events}

The transition manager dispatches **transition events** at the target:

| Event | Dispatched |
|---|---|
| `introstart` | when an intro run starts (after its delay) |
| `introend` | when an intro run finishes |
| `outrostart` | when an outro run starts (after its delay) |
| `outroend` | when an outro run finishes |

- [[req:transition.events]] A transition event MUST be dispatched as a `CustomEvent` ([DOM, CustomEvent](https://dom.spec.whatwg.org/#interface-customevent)) with the event type of the table above, created without options (it does not bubble and is not cancelable), with no active reaction and no active effect.
- [[req:transition.events.order]] For one run, the start event MUST be dispatched before any `tick` call with a progress other than the initial one, and the end event after the final `tick` call ([[ref:transition.run.tick]]).
- [[req:transition.events.deactivated]] A run that is aborted or deactivated MUST NOT dispatch its end event: when an intro is reversed into an outro, no `introend` is dispatched for it, and when an outro is reversed into an intro, no `outroend` is dispatched for it. A run that has finished before the reversing run deactivates it (step 3 of [[ref:sec-runtransition]], which for a deferred configuration is performed in a microtask) has dispatched its end event: when an intro with a deferred configuration without delay and duration and the outro that reverses it are requested in one flush, `introend` is dispatched before `outrostart`.
- [[req:transition.events.handlers]] Transition events MUST be observable with event attributes (`onintrostart`, `onintroend`, `onoutrostart`, `onoutroend`, [[ref:sec-events]]) and with `addEventListener`.

Animations ([[ref:sec-animate-directive]]) dispatch no events.

## Reversal {#sec-transition-reversal}

A bidirectional transition directive has one manager for both directions, and a new run in one direction is started with the latest run in the other direction as its counterpart ([[ref:sec-transitionin]], [[ref:sec-transitionout]]). Consequently:

- [[req:transition.reverse.intro-to-outro]] When the content of a bidirectional transition is removed while its intro is running, the outro MUST start at the progress that the intro has reached and last `duration` × |*p*| milliseconds (plus its delay), where *p* is that progress, which can be negative or greater than 1 when the easing function returns values outside the range 0 to 1; the intro is stopped when the outro starts, and does not dispatch `introend`.
- [[req:transition.reverse.outro-to-intro]] When the content of a bidirectional transition is selected again while its outro is running, the content MUST be kept (not recreated), and the intro MUST start at the progress that the outro has reached and last `duration` × |1 − *p*| milliseconds (plus its delay), where *p* is that progress, which can be negative or greater than 1 in the same way; the outro does not dispatch `outroend` and does not remove the content.
- [[req:transition.reverse.delay]] When the configuration has a delay, the run being reversed MUST continue to play during the delay of the reversing run; the reversing run starts from the progress reached at the end of the delay.

`in:` and `out:` directives have separate managers, so their runs are not reversed:

- [[req:transition.inout.continue]] When the content of an element with an `in:` directive is removed while its intro is running, the intro MUST continue to play, alongside the outro of an `out:` directive if there is one, and MUST dispatch `introend` when it finishes.
- [[req:transition.inout.restart]] When the content of an element with an `out:` directive is selected again while its outro is running, the outro MUST be aborted (its styles are removed, and its `tick` function, if any, is called with 1 and 0), and the intro of the element's `in:` directive, if any, MUST start again from progress 0.
