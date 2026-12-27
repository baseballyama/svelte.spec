---
id: sec-svelte-motion
title: The svelte/motion module
---

The module `svelte/motion` provides values that move towards a target over time: the classes `Spring` ([[ref:sec-spring]]) and `Tween` ([[ref:sec-tween]]), the deprecated store factories `spring` and `tweened` ([[ref:sec-motion-legacy-stores]]), and the media query `prefersReducedMotion` ([[ref:sec-prefers-reduced-motion]]).

- [[req:lib.motion.exports]] The module `svelte/motion` MUST export `Spring`, `Tween`, `spring`, `tweened` and `prefersReducedMotion`.

The values of `Spring` and `Tween` objects advance in frame tasks ([[ref:sec-frame-tasks]]). Their `current` and `target` values are stored in sources, so reading them in a reaction makes the reaction depend on them, and their methods write those sources with Set ([[ref:sec-set]]); in particular, calling `set`, or assigning one of the accessor properties `target`, `stiffness`, `damping` or `precision`, on an object created outside a derived, while that derived is evaluated by the client runtime and outside `untrack`, throws `state_unsafe_mutation` ([[ref:sec-state-unsafe-mutation]]). During server rendering there are no reactions ([[ref:sec-state-runtime-server]]): a derived is evaluated on its first read ([[ref:derived.server]]), and writes made during that evaluation are not checked.

- [[req:lib.motion.unsafe-mutation]] In runes mode, on the client, calling `set` on a `Spring` or `Tween` that was not created during the current evaluation of a derived, from inside that evaluation and outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`; calling it on an object created during that evaluation, or inside `untrack`, MUST NOT throw.
- [[req:lib.motion.unsafe-mutation.accessors]] In runes mode, on the client, assigning `target`, `stiffness`, `damping` or `precision` of a `Spring`, or `target` of a `Tween`, that was not created during the current evaluation of a derived, from inside that evaluation and outside `untrack`, MUST throw a runtime error with code `state_unsafe_mutation`; an assignment inside `untrack` MUST NOT throw.
- [[req:lib.motion.unsafe-mutation.server]] On the server, calling `set` on a `Spring` or `Tween`, or assigning one of the accessor properties above, while a derived is evaluated MUST NOT throw, whichever object it is called on; the write takes effect as it would outside the derived (for example, `set(v, { instant: true })` on a `Spring` sets its `current` to `v` before the derived reads it).

## Value types {#sec-motion-value-types}

A `Spring` can animate a **springable value**: a Number, a Date object (a value for which `Object.prototype.toString` returns `"[object Date]"`), an Array of springable values, or an object that is not a function and whose enumerable properties are springable values. A function is not springable, even if its properties are. A `Tween` can animate any value for which its interpolation function ([[ref:sec-getinterpolator]]) returns an interpolator.

## prefersReducedMotion {#sec-prefers-reduced-motion}

`prefersReducedMotion` is an instance of `MediaQuery` of `svelte/reactivity` ([[ref:sec-mediaquery]]) created, when the module is evaluated, for the media query `(prefers-reduced-motion: reduce)` ([Media Queries 5](https://drafts.csswg.org/mediaqueries-5/#prefers-reduced-motion)).

- [[req:lib.motion.reduced.instance]] `prefersReducedMotion` MUST be an instance of the `MediaQuery` class exported by `svelte/reactivity`.
- [[req:lib.motion.reduced.current]] On the client, `prefersReducedMotion.current` MUST be the `matches` value of the `MediaQueryList` returned by `window.matchMedia("(prefers-reduced-motion: reduce)")`.
- [[req:lib.motion.reduced.reactive]] On the client, reading `prefersReducedMotion.current` in a reaction MUST make the reaction re-run when that `MediaQueryList` dispatches a `change` event, with the exception of [[ref:lib.reactivity.mediaquery.reactive]] for a derived that is being evaluated.
- [[req:lib.motion.reduced.server]] During server rendering, `prefersReducedMotion.current` MUST be `false`.

> NOTE: Because `prefersReducedMotion` is created when the module is evaluated, evaluating `svelte/motion` on the client requires `window.matchMedia` (the reference throws a `TypeError` while evaluating the module in a host without it). The conformance harness's DOM does not implement `matchMedia`; the tests of this chapter install a minimal implementation before they import `svelte/motion`.
