---
id: sec-stdlib-motion
title: 'Standard library: motion, transition, animate, easing, events, attachments'
---

This chapter specifies six public modules of the `svelte` package:

- `svelte/easing` ([[ref:sec-svelte-easing]]): easing functions that map a linear time fraction to a progress fraction;
- `svelte/transition` ([[ref:sec-svelte-transition]]): the built-in transition functions `fade`, `blur`, `fly`, `slide`, `scale`, `draw` and `crossfade`, for use with the `transition:`, `in:` and `out:` directives ([[ref:sec-transition-directive]]);
- `svelte/animate` ([[ref:sec-svelte-animate]]): the built-in animation function `flip`, for use with the `animate:` directive ([[ref:sec-animate-directive]]);
- `svelte/motion` ([[ref:sec-svelte-motion]]): the classes `Spring` and `Tween`, whose `current` value follows a `target` value over time, the media query `prefersReducedMotion`, and the deprecated stores `spring` and `tweened` ([[ref:sec-motion-legacy-stores]]);
- `svelte/events` ([[ref:sec-svelte-events]]): the function `on`, which adds an event listener that is ordered consistently with event attributes;
- `svelte/attachments` ([[ref:sec-svelte-attachments]]): the functions `createAttachmentKey` and `fromAction`.

The functions and classes are specified in the style of the built-in objects of ECMA-262: each has a signature followed by the steps it performs or the value it returns. The reactivity model is that of [[ref:sec-reactivity]]: this chapter uses its sources (`CreateSource`), `Get`, `Set`, `Untrack`, `CreateEffect`, the **active reaction** and the **active effect** ([[ref:sec-reactivity-agent-state]]). Reading the value of a source without tracking it (as the `[[Value]]` field) is written source.[[Value]].

These modules have no syntax of their own: this chapter defines no grammar nonterminals and no compile errors or compile warnings. The only diagnostic code defined here is the runtime warning `transition_slide_display` ([[ref:lib.transition.slide.warning]]).

## Conventions {#sec-stdlib-motion-conventions}

**Numbers.** Formulas in this chapter are written as ECMAScript expressions over Number values (`*`, `/`, `**`, `Math.sqrt`, `Math.sin`, ...). A conforming implementation MUST return the value that the expression yields when evaluated with IEEE 754 double precision arithmetic, except that it MAY differ in rounding: a result that differs from the value of the expression by at most 1e-9 times the larger of 1 and the magnitude of the value is conforming. If the value is NaN, positive infinity or negative infinity, the result MUST be that value. Values for which this chapter states an exact result (for example `expoIn(0)` is `0`) MUST be exact. Which rounding differences occur is implementation-defined (Annex E).

**Number formatting.** When a number is written into a string (in the CSS text returned by a transition or animation function), it is formatted with Number::toString ([ECMA-262](https://tc39.es/ecma262/#sec-numeric-types-number-tostring)), as by a template literal.

**CSS text.** The `css` functions of [[ref:sec-svelte-transition]] and [[ref:sec-svelte-animate]] return a CSS declaration list ([[ref:sec-transition-configuration]]). This chapter specifies the declarations of that list, in order, as `property: value`. The declarations are separated by `;`; white space around the declarations, around `;` and `:`, after `,`, and the presence of a final `;` are implementation-defined (Annex E). Where a value is written as `base fn(...)` and base is the empty string, the value is `fn(...)` with optional leading white space.

**Computed styles.** "The computed value of property p of node" is the value returned by `getComputedStyle(node)[p]` ([CSSOM](https://drafts.csswg.org/cssom/#dom-window-getcomputedstyle)), read when the transition or animation function is called. "ToNumber of a computed value" applies the unary `+` operator to that string; "ParseFloat of a computed value" applies `parseFloat`.

## Frame tasks {#sec-frame-tasks}

`Spring`, `Tween`, `spring` and `tweened` advance their values once per animation frame of the host ([HTML](https://html.spec.whatwg.org/multipage/imagebitmap-and-animations.html#animation-frames)). They do this with **frame tasks**. A frame task is a Record with the fields `[[Callback]]` (a function that takes the current time and returns a Boolean), `[[Promise]]` (a promise) and `[[Active]]` (a Boolean).

The **current time** of the client is the value of `performance.now()`, in milliseconds. A frame task reads the current time when its frame runs; it does not use the timestamp passed to `requestAnimationFrame` callbacks.

### CreateFrameTask ( callback ) {#sec-createframetask}

```algorithm
CreateFrameTask(callback)
1. Let task be a new frame task with [[Callback]] callback, [[Promise]] a new pending promise, and [[Active]] true.
2. Ensure that RunFrameTasks will run in the next animation frame of the host.
3. Return task.
```

### RunFrameTasks ( ) {#sec-runframetasks}

In each animation frame in which RunFrameTasks runs, the implementation reads the current time once, as now, and then performs RunFrameTask(task, now) for each frame task task whose [[Active]] is true and that was created before the frame started (whether a task created by a callback during the frame also runs in that frame is implementation-defined). All the frame tasks of one run of RunFrameTasks are therefore called with the same time.

```algorithm
RunFrameTask(task, now)
1. Let continue be ? Call(task.[[Callback]], undefined, « now »).
2. If ToBoolean(continue) is false, then
   a. Set task.[[Active]] to false.
   b. Resolve task.[[Promise]] with undefined.
```

RunFrameTasks runs again in the next animation frame as long as some frame task is active.

### AbortFrameTask ( task ) {#sec-abortframetask}

```algorithm
AbortFrameTask(task)
1. Set task.[[Active]] to false.
```

An aborted task's [[Promise]] is never settled.

- [[req:lib.motion.frame.next-frame]] The callback of a frame task MUST NOT be called synchronously by the operation that creates the task: unless it is aborted before ([[ref:lib.motion.frame.abort]]), it is first called in the next animation frame, with the current time of that frame. (A frame task that a callback creates during a frame may be called in that frame already, [[ref:sec-runframetasks]].)
- [[req:lib.motion.frame.abort]] The callback of an aborted frame task MUST NOT be called again, and its promise MUST NOT be settled.

The order in which the callbacks of several frame tasks run within one animation frame, whether RunFrameTasks may run more than once in one animation frame (the reference runs it twice in the next frame when a frame task is aborted and another is created before that frame, each run reading the current time again, so the callback of the new task is called twice), and the behavior when a callback throws (the reference stops running the frame tasks of that frame and does not schedule further frames until a new frame task is created after the throwing task has been aborted), are implementation-defined (Annex E).

> NOTE: Server rendering has no animation frames. In the reference implementation, frame tasks created on the server never run, so the values of `Spring` and `Tween` objects used during server rendering change only through the operations that complete synchronously (an instant `set`, a `set` with `duration` 0, or the `target` value itself). Whether frame tasks run outside a browser is implementation-defined (Annex E).
