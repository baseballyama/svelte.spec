---
id: sec-transition-run
title: Running a transition
---

This clause specifies how one intro, outro or animation is played once it has a configuration. Which transitions are requested, and when, is specified in [[ref:sec-intros-outros]] and [[ref:sec-animate-directive]].

## Transition runs {#sec-transition-run-record}

A **transition run** is a Record with the fields:

| Field | Value |
|---|---|
| `[[Target]]` | The progress at which the run ends: 1 for an intro or animation, 0 for an outro. |
| `[[Aborted]]` | A Boolean, initially false. |
| `[[OnFinish]]` | An abstract closure called when the run finishes, or a closure that does nothing once the run has been deactivated. |
| `[[Animation]]` | The Web Animations `Animation` object that times the run, or empty. |
| `[[Progress]]` | An abstract closure that returns the current progress of the run. |
| `[[Inner]]` | For a deferred configuration, the transition run started with the configuration it returned, or empty. |

The operations on a transition run *r* are:

- **AbortRun**(*r*): set *r*.[[Aborted]] to true; if *r*.[[Inner]] is not empty, perform AbortRun(*r*.[[Inner]]); if *r*.[[Animation]] is not empty, cancel it ([Web Animations, cancel()](https://drafts.csswg.org/web-animations-1/#dom-animation-cancel)), which removes the styles it applied, and ensure that its finish handler is never called. No callback of *r* is called after it has been aborted.
- **DeactivateRun**(*r*): set *r*.[[OnFinish]] (and that of *r*.[[Inner]]) to a closure that does nothing. The run continues to play, but finishing it has no further effect.
- **ResetRun**(*r*): if *r*.[[Target]] is 0 and the configuration of the run has a `tick` function, call it with arguments 1 and 0.
- **RunProgress**(*r*): return *r*.[[Progress]](), or, for a deferred run whose [[Inner]] is empty, 1 − *r*.[[Target]].

### RunTransition ( element, config, counterpart, target, onBegin, onFinish ) {#sec-runtransition}

*counterpart* is the run in the opposite direction that this run replaces, or empty.

```algorithm
RunTransition(element, config, counterpart, target, onBegin, onFinish)
1. Let r be a new transition run with [[Target]] target, [[Aborted]] false, [[OnFinish]] onFinish, [[Animation]] empty, [[Inner]] empty, and [[Progress]] a closure that returns 1 - target.
2. If IsCallable(config) is true, then
   a. Enqueue a task on the implementation's microtask queue (which Flush drains, [[ref:sec-flush]]) that performs:
      i. If r.[[Aborted]] is true, return.
      ii. Let options be a new object whose "direction" property is "in" if target is 1 and "out" otherwise.
      iii. Let c be ? Call(config, undefined, « options »).
      iv. Set r.[[Inner]] to RunTransition(element, c, counterpart, target, onBegin, r.[[OnFinish]]).
   b. Return r.
3. If counterpart is not empty, perform DeactivateRun(counterpart).
4. Let delay, duration, easing, css and tick be the properties of config ([[ref:sec-transition-configuration]]), with their defaults.
5. If ToBoolean(duration) is false and ToBoolean(delay) is false, then
   a. Perform StartRun(r).
6. Else,
   a. Enqueue a task on the implementation's microtask queue that performs:
      i. If r.[[Aborted]] is true, return.
      ii. If target is 1 and counterpart is empty, then
         1. If tick is present, call tick(0, 1).
         2. If css is present, apply the styles of ParseTransitionCss(css(0, 1)) to element until the run starts.
      iii. After delay milliseconds have elapsed on the animation clock, perform StartRun(r).
7. Return r.
```

StartRun(*r*) performs the following steps:

```algorithm
StartRun(r)
1. Call onBegin.
2. If counterpart is not empty, let t1 be RunProgress(counterpart) and perform AbortRun(counterpart); otherwise let t1 be 1 - target.
3. Let delta be target - t1, and let d be duration × abs(delta).
4. If d is 0, then
   a. If css is present and target is 0, apply the styles of ParseTransitionCss(css(0, 1)) to element; they remain until element is removed.
   b. Perform FinishRun(r) and return.
5. If css is present, let keyframes be TransitionKeyframes(css, easing, t1, delta, d); otherwise let keyframes be an empty List.
6. Let animation be the result of element.animate(keyframes, { duration: d, fill: "forwards" }), and set r.[[Animation]] to animation.
7. Set r.[[Progress]] to a closure that returns t1 + delta × easing(e / d), where e is the current time of animation.
8. If tick is present, then on each animation frame while animation is running, let t be r.[[Progress]]() and call tick(t, 1 - t).
9. When animation finishes, perform FinishRun(r).
```

FinishRun(*r*) sets *r*.[[Progress]] to a closure that returns *r*.[[Target]], calls `tick(target, 1 - target)` if `tick` is present, and then calls *r*.[[OnFinish]].

> NOTE: Steps 2 and 7 make the run continuous with the run it replaces: a reversed transition starts at the progress the other one had reached and takes a proportional part of the duration ([[ref:sec-transition-reversal]]).

### Requirements {#sec-transition-run-requirements}

- [[req:transition.run.delay]] A transition run MUST NOT start (call `onBegin`, which dispatches the start event, [[ref:sec-transition-events]]) before `delay` milliseconds have elapsed since it was requested.
- [[req:transition.run.intro-initial-state]] During the delay of an intro that does not replace a running outro, the target MUST have the styles of `css(0, 1)` applied, and `tick` MUST have been called with arguments 0 and 1, from the end of the flush that requested the intro. During the delay of an outro, no styles are applied by the outro.
- [[req:transition.run.css]] While a run with a `css` function plays, the inline style of the target MUST be that of the keyframe effect obtained from TransitionKeyframes ([[ref:sec-transitionkeyframes]]) at the elapsed time. With the identity easing, the styles at elapsed time *e* are those of `css(t, 1 - t)` for *t* = *t1* + Δ × *e* / *d*, interpolated by Web Animations between the sampled keyframes.
- [[req:transition.run.css-upfront]] The `css` function MUST be called only when a run starts (and, for an intro, at the beginning of its delay): it is not called on later animation frames.
- [[req:transition.run.easing]] The progress *t* passed to `css` and `tick` MUST be *t1* + Δ × `easing`(*p*), where *p* is the linear fraction of the run's duration that has elapsed; `easing` defaults to the identity.
- [[req:transition.run.u]] The second argument passed to `css` and `tick` MUST be 1 − *t*.
- [[req:transition.run.tick]] While a run with a `tick` function plays, `tick` MUST be called on each animation frame with the current progress. When the run finishes, `tick` MUST be called once more with the final progress (1 for an intro or animation, 0 for an outro) before the finish event is dispatched.
- [[req:transition.run.fill]] When a run with a `css` function finishes, the styles of its last keyframe MUST stay applied until the transition's owner removes them: an intro removes them when it finishes ([[ref:sec-transitionin]]), and an outro keeps them until its target is removed.
- [[req:transition.run.zero]] When neither `delay` nor `duration` is non-zero, the run MUST start and finish synchronously when it is requested, within the flush that requested it. In that case `css` is not called for an intro, and is called once with arguments 0 and 1 for an outro.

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

The result for a value that contains `:`, and for text that is not a list of declarations, is implementation-defined (Annex E).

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
- [[req:transition.events.deactivated]] A run that is aborted or deactivated MUST NOT dispatch its end event: when an intro is reversed into an outro, no `introend` is dispatched for it, and when an outro is reversed into an intro, no `outroend` is dispatched for it.
- [[req:transition.events.handlers]] Transition events MUST be observable with event attributes (`onintrostart`, `onintroend`, `onoutrostart`, `onoutroend`, [[ref:sec-events]]) and with `addEventListener`.

Animations ([[ref:sec-animate-directive]]) dispatch no events.

## Reversal {#sec-transition-reversal}

A bidirectional transition directive has one manager for both directions, and a new run in one direction is started with the latest run in the other direction as its counterpart ([[ref:sec-transitionin]], [[ref:sec-transitionout]]). Consequently:

- [[req:transition.reverse.intro-to-outro]] When the content of a bidirectional transition is removed while its intro is running, the outro MUST start at the progress that the intro has reached and last `duration` × that progress milliseconds (plus its delay); the intro is stopped when the outro starts, and does not dispatch `introend`.
- [[req:transition.reverse.outro-to-intro]] When the content of a bidirectional transition is selected again while its outro is running, the content MUST be kept (not recreated), and the intro MUST start at the progress that the outro has reached and last `duration` × (1 − that progress) milliseconds (plus its delay); the outro does not dispatch `outroend` and does not remove the content.
- [[req:transition.reverse.delay]] When the configuration has a delay, the run being reversed MUST continue to play during the delay of the reversing run; the reversing run starts from the progress reached at the end of the delay.

`in:` and `out:` directives have separate managers, so their runs are not reversed:

- [[req:transition.inout.continue]] When the content of an element with an `in:` directive is removed while its intro is running, the intro MUST continue to play, alongside the outro of an `out:` directive if there is one, and MUST dispatch `introend` when it finishes.
- [[req:transition.inout.restart]] When the content of an element with an `out:` directive is selected again while its outro is running, the outro MUST be aborted (its styles are removed, and its `tick` function, if any, is called with 1 and 0), and the intro of the element's `in:` directive, if any, MUST start again from progress 0.
