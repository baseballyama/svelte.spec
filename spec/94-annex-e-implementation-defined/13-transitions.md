---
id: sec-annex-e-transitions
title: Transitions and animations
---

## Implementation-defined aspects of transitions and animations {#sec-annex-e-transitions-list}

- The number of keyframes that TransitionKeyframes samples from a `css` function, and therefore how many times `css` is called and with which intermediate progress values, beyond the first and the last keyframe ([[ref:sec-transitionkeyframes]]). The reference samples ⌈*d* / (1000 / 60)⌉ + 1 keyframes.
- How the styles of a run are applied (the reference uses `Element.prototype.animate` with `fill: "forwards"`, plus a keyframe-less animation as a timer for the delay and for `tick`-only runs), and therefore the `Animation` objects returned by `getAnimations()` during a transition or animation.
- When, within an animation frame or task, a run whose delay is 0 starts (dispatches its start event and calls `onBegin`) after the flush that requested it; the reference starts it when a zero-length Web Animation finishes ([[ref:transition.run.delay]]).
- The order in which the intros, outros and animations requested in the same flush are started and their functions called, and their order relative to other effects of that flush ([[ref:sec-maybescheduleintro]], [[ref:sec-pausetransitions]]).
- The result of ParseTransitionCss for a declaration whose value contains `:` (the reference keeps only the text between the first and the second `:`), and for text that is not a list of `property: value` declarations ([[ref:sec-parsetransitioncss]]); whether custom properties returned by `css` take effect depends on the host's Web Animations implementation.
- The behavior when the `css`, `tick` or `easing` property of a transition configuration is truthy but not callable, or when `delay` or `duration` is not a non-negative finite number ([[ref:sec-transition-configuration]]).
- Inline styles that the implementation sets on the target to work around host bugs while a run plays, and restores afterwards; the reference sets `overflow: hidden` inline while a run whose keyframes contain `overflow: hidden` plays, and restores the previous value when an intro finishes.
- Whether an outro of an `out:` directive that follows an aborted outro of the same element calls the transition function again; the reference reuses the configuration of the aborted outro ([[ref:sec-transition-config-reuse]]).
- Whether the local intros of the pending content of an await block play when the await block is created together with an enclosing block; the reference creates that content after the block's first run, so they play ([[ref:transition.intro.local]]).
- The value of the `inert` property of the target of an `in:` or `out:` directive in hosts that do not implement `inert` (the reference assigns the value read when the manager was created, which may be `undefined`).
- In an animated each block, the exact inline `width`, `height` and `transform` values written when a removed item is fixed (they are derived from `getComputedStyle` and `getBoundingClientRect`, [[ref:animate.fix]]), and whether an item that has running Web Animations is fixed (the reference does not fix it).
- The wording of the messages of `transition_duplicate`, `transition_conflict`, `animation_invalid_placement`, `animation_missing_key`, `animation_duplicate`, and of `directive_missing_name`, `directive_invalid_value`, `component_invalid_directive` and `illegal_await_expression` when reported for transition and animate directives.
