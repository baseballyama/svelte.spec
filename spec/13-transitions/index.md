---
id: sec-transitions
title: Transitions and animations
---

A **transition** animates an element when it enters or leaves the document because of a change of state. An **animation** animates an element of a keyed each block when the items of the block are reordered. Both are driven by the [Web Animations API](https://drafts.csswg.org/web-animations-1/) and by animation frame callbacks, and both are configured by user-supplied functions that return a description of the animation.

This chapter specifies:

- the `transition:`, `in:` and `out:` directives, their syntax and early errors ([[ref:sec-transition-directive]]);
- the contract of a transition function and of the configuration object that it returns ([[ref:sec-transition-functions]]);
- how a single transition is run: its delay, duration, easing, CSS keyframes, `tick` callbacks, events and reversal ([[ref:sec-transition-run]]);
- when intro and outro transitions are started, how outros delay the removal of content, and the difference between local and global transitions ([[ref:sec-intros-outros]]);
- the `animate:` directive and the FLIP contract of animation functions ([[ref:sec-animate-directive]]).

The built-in transition and animation functions of `svelte/transition` and `svelte/animate` are specified in [[ref:sec-stdlib-motion]]. The examples and tests of this chapter use custom functions.

Transitions and animations exist only on the client. Server rendering ignores the directives of this chapter ([[ref:transition.server]]).

## Terms {#sec-transitions-terms}

- The **target** of a transition or animation directive is the element whose start tag contains it.
- An **intro** is a transition that plays when its target is inserted into the document; an **outro** is a transition that plays when its target is about to be removed.
- A **transition function** is the function named by a `transition:`, `in:` or `out:` directive; an **animation function** is the function named by an `animate:` directive.
- A **transition configuration** is the object returned by a transition function or an animation function ([[ref:sec-transition-configuration]]).
- The **progress** *t* of a running transition is a number, from 0 to 1 unless the easing function returns a value outside that range (as `backIn` and `elasticOut` of `svelte/easing` do), where 1 is the natural state of the target (as if no transition were applied) and 0 is the state at which an intro begins and an outro ends. The **complement** *u* is 1 − *t*.
- The **fake clock** of the conformance harness ([[ref:sec-conformance]]) controls `performance.now()`, `requestAnimationFrame` and Web Animations; durations and delays in this chapter are in milliseconds of that clock.
