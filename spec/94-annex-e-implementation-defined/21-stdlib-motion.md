---
id: sec-annex-e-stdlib-motion
title: 'Standard library: motion, transition, animate, easing, events, attachments'
---

## Implementation-defined aspects of the motion, transition, animate, easing, events and attachments modules {#sec-annex-e-stdlib-motion-list}

- Rounding differences, within the tolerance of [[ref:sec-stdlib-motion-conventions]], in the results of easing functions, of the `css` functions of `svelte/transition` and `svelte/animate`, and of the values computed by `Spring`, `Tween`, `spring` and `tweened`.
- White space in the CSS text returned by the `css` functions of `svelte/transition` and `svelte/animate` (around declarations, around `;` and `:`, after `,`, and before a value whose base transform or base filter is empty), and whether the text ends with `;` ([[ref:sec-stdlib-motion-conventions]]).
- Whether the default easing functions of the transition functions, of `flip` and of `Tween` are the same function objects as the corresponding exports of `svelte/easing` (the reference uses the export only for `flip` and `Tween`).
- The result of SplitCssUnit for a String that is not a number optionally followed by a unit ([[ref:sec-splitcssunit]]); the reference uses the String itself as the number, which yields `NaN` in the CSS text.
- The behavior of the transition functions when called with a `null` parameters object, or with parameters of other types than those documented (for example a non-numeric `opacity` or `start`).
- The `this` value with which the `fallback` function of `crossfade` is called, and the behavior of `crossfade` when it is called without an argument (the reference throws a `TypeError`).
- The order in which the callbacks of several frame tasks run within one animation frame, and the behavior after a frame task callback throws ([[ref:sec-frame-tasks]]); the reference runs the tasks in creation order, and after a throw it runs no frame task in later frames until the throwing task is aborted and a new task is created.
- Whether a frame task created by a frame task callback runs in the same animation frame, and whether RunFrameTasks may run more than once in one animation frame; the reference runs it twice in the next frame, each run reading the current time again, when a frame task is aborted and another one is created before that frame ([[ref:sec-frame-tasks]]).
- Whether `state_unsafe_mutation` is thrown by `set` of a `Spring` or `Tween` called in a derived that is evaluated outside any component context ([[ref:lib.motion.unsafe-mutation]]); the reference throws it there only when no legacy-mode component has been created in the application.
- Whether frame tasks run outside a browser, in particular during server rendering; the reference never runs them there ([[ref:sec-frame-tasks]]).
- The current time used by frame tasks in hosts without `performance.now()` (the reference uses `Date.now()` outside a browser).
- The behavior of `Spring.of` and `Tween.of` when no effect is active (the reference creates an effect without a parent, which does not re-run), and how many times their function argument is called during the call ([[ref:sec-spring-of]], [[ref:sec-tween-of]]).
- The behavior of a `Spring` whose current value is `null` when `set` is called (the reference assigns the target to the current value without notifying reactions), and of a `Spring` or `spring` store whose value has a shape different from its target (different Array lengths or object keys).
- The behavior of a `Tween` or `tweened` store whose duration is not a non-negative finite Number, or whose duration function returns 0 when the first frame of the movement runs at its start time.
- The message of the `Error` objects thrown by SpringStep and GetInterpolator, and of the `Error` with which the promise of a superseded `Spring.prototype.set` is rejected (the reference uses `Cannot spring <type> values`, `Cannot interpolate values of different type`, `Object cannot be null` and `Aborted`).
- The outcome of a `set` of a `spring` store that is called while the store is moving, after an immediate `set` (for example one with `hard`) and before the next frame ([[ref:sec-legacy-spring]]): whether the movement continues towards the new target, and when the promise of that `set` is settled (the reference stops the movement at the next frame, leaving the value at the value of the immediate `set`, and resolves the promise).
- Whether `prefersReducedMotion` is created when `svelte/motion` is evaluated or when it is first used, and the behavior of evaluating `svelte/motion` on the client in a host without `window.matchMedia` (the reference throws).
- The description of the Symbols returned by `createAttachmentKey` (the reference uses `@attach`).
- For `fromAction`: whether `update` is called when `fn` is re-evaluated to the same value (the reference calls it), how many times `fn` is called when the attachment is applied (the reference calls it twice when the action returns an `update` function), whether signals read by `update` itself become dependencies of the effect that calls it (in the reference they do), and the `this` value of `update` and `destroy` (the reference uses `undefined` and `null`).
- The wording of the message of the runtime warning `transition_slide_display`.
