---
id: sec-svelte-transition
title: The svelte/transition module
---

The module `svelte/transition` exports transition functions for use with the `transition:`, `in:` and `out:` directives ([[ref:sec-transition-directive]]). Each is an ordinary function that follows the contract of [[ref:sec-transition-functions]]: it is called with the target element and a parameters object and returns a transition configuration ([[ref:sec-transition-configuration]]), or, for the functions created by `crossfade`, a deferred configuration ([[ref:sec-transition-deferred]]). They may also be called directly by user code.

- [[req:lib.transition.exports]] The module `svelte/transition` MUST export the functions `fade`, `blur`, `fly`, `slide`, `scale`, `draw` and `crossfade`.

## Common rules {#sec-transition-common}

**Parameters.** The functions `fade`, `blur`, `fly`, `slide`, `scale` and `draw` take a second argument *params*. When *params* is `undefined` (including when it is omitted), it is treated as an empty object. Each parameter named below is read with Get from *params*; when its value is `undefined` its default is used (the defaults apply to `undefined` only: `null` is used as given). The third argument passed by the directive ([[ref:transition.fn.arguments]]) is ignored.

**Configuration.** Each of these functions returns a new ordinary object with exactly the data properties `delay`, `duration`, `easing` and `css`, in that order. None of them has a `tick` property. The values of `delay` and `easing` are the parameters of the same name. The value of `duration` is the `duration` parameter unless stated otherwise. `css` is a function *(t, u)* that returns the CSS declaration list described for each function ([[ref:sec-stdlib-motion-conventions]]), computed from its arguments and from values captured when the transition function was called.

**Computed styles.** Computed values of the target ([[ref:sec-stdlib-motion-conventions]]) are read once, when the transition function is called, not when `css` is called. The **base transform** of an element is its computed `transform`, or the empty string if that is `none`.

- [[req:lib.transition.params-default]] When the parameters argument is `undefined` or omitted, or a parameter's value is `undefined`, the transition functions of this module MUST use the default value of that parameter.
- [[req:lib.transition.config-shape]] The configuration returned by `fade`, `blur`, `fly`, `slide`, `scale` and `draw` MUST have the properties `delay`, `duration`, `easing` and `css` and MUST NOT have a `tick` property.
- [[req:lib.transition.computed-at-call]] The computed styles of the target MUST be read when the transition function is called: changing the target's styles afterwards does not change the strings returned by `css`.

### SplitCssUnit ( value ) {#sec-splitcssunit}

```algorithm
SplitCssUnit(value)
1. If value is a String, then
   a. Let match be the result of matching value against the ECMAScript regular expression /^\s*(-?[\d.]+)([^\s]*)\s*$/.
   b. If match is not null, then
      i. Let number be parseFloat(the first capture of match).
      ii. Let unit be the second capture of match; if it is the empty String, set unit to "px".
      iii. Return « number, unit ».
2. Return « value, "px" ».
```

- [[req:lib.transition.css-unit]] A length parameter of `fly` (`x`, `y`) or `blur` (`amount`) that is a Number MUST be used in pixels; a String consisting of a number followed by a unit (optionally surrounded by white space) MUST be used with that unit, and a String consisting of a number alone MUST be used in pixels. In this requirement, a number in a String is what the first capture of the regular expression of [[ref:sec-splitcssunit]] matches as a decimal numeral: an optional `-` followed by decimal digits with an optional decimal point. An exponent is read as part of the unit, so `"1e3"` is the number 1 with the unit `e3`, and a String with a leading `+` does not match.

The result for a String that does not match the regular expression is implementation-defined (Annex E).

## fade ( node, params ) {#sec-transition-fade}

Parameters: `delay` (default `0`), `duration` (default `400`), `easing` (default `linear`, [[ref:sec-svelte-easing]]).

Let *o* be ToNumber of the computed `opacity` of node. `css(t)` returns the declarations:

1. `opacity`: `t * o`.

- [[req:lib.transition.fade.config]] `fade` MUST return a configuration with the parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and the identity function.
- [[req:lib.transition.fade.css]] The `css` function of `fade` MUST return the declaration `opacity: ` followed by `t * o`, where *o* is the computed opacity of the target.

## blur ( node, params ) {#sec-transition-blur}

Parameters: `delay` (default `0`), `duration` (default `400`), `easing` (default `cubicInOut`), `amount` (default `5`), `opacity` (default `0`).

Let *o* be ToNumber of the computed `opacity` of node, *f* the computed `filter` of node or the empty String if it is `none`, *od* be `o * (1 - opacity)`, and « *value*, *unit* » be SplitCssUnit(amount). `css(t, u)` returns:

1. `opacity`: `o - od * u`;
2. `filter`: *f*, a space, then `blur(` `u * value` *unit* `)`.

- [[req:lib.transition.blur.config]] `blur` MUST return a configuration with the parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicInOut`.
- [[req:lib.transition.blur.css]] The `css` function of `blur` MUST return the declarations given above, with `amount` defaulting to `5` and `opacity` to `0`.

## fly ( node, params ) {#sec-transition-fly}

Parameters: `delay` (default `0`), `duration` (default `400`), `easing` (default `cubicOut`), `x` (default `0`), `y` (default `0`), `opacity` (default `0`).

Let *o* be ToNumber of the computed `opacity` of node, *b* the base transform of node, *od* be `o * (1 - opacity)`, « *xv*, *xu* » be SplitCssUnit(x) and « *yv*, *yu* » be SplitCssUnit(y). `css(t, u)` returns:

1. `transform`: *b*, a space, then `translate(` `(1 - t) * xv` *xu* `, ` `(1 - t) * yv` *yu* `)`;
2. `opacity`: `o - od * u`.

- [[req:lib.transition.fly.config]] `fly` MUST return a configuration with the parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicOut`.
- [[req:lib.transition.fly.css]] The `css` function of `fly` MUST return the declarations given above, keeping the base transform of the target before the translation.

## slide ( node, params ) {#sec-transition-slide}

Parameters: `delay` (default `0`), `duration` (default `400`), `easing` (default `cubicOut`), `axis` (default `"y"`).

If axis is `"y"`, let the primary property be `height` and the secondary sides be `top` and `bottom`; otherwise let the primary property be `width` and the secondary sides be `left` and `right`. Let *o* be ToNumber of the computed `opacity` of node. For each property *p* of the list « primary, `padding-` side1, `padding-` side2, `margin-` side1, `margin-` side2, `border-` side1 `-width`, `border-` side2 `-width` », let *v(p)* be ParseFloat of the computed value of *p* of node. `css(t)` returns:

1. `overflow`: `hidden`;
2. `opacity`: `Math.min(t * 20, 1) * o`;
3. for each *p* of the list above, in order, if *v(p)* is not NaN: *p*: `t * v(p)` followed by `px`;
4. `min-` primary: `0`.

- [[req:lib.transition.slide.config]] `slide` MUST return a configuration with the parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicOut`.
- [[req:lib.transition.slide.css]] The `css` function of `slide` with `axis` `"y"` (or omitted) MUST return the declarations given above for `height`, `padding-top`, `padding-bottom`, `margin-top`, `margin-bottom`, `border-top-width`, `border-bottom-width` and `min-height`.
- [[req:lib.transition.slide.axis-x]] With any `axis` other than `"y"`, the `css` function of `slide` MUST use `width`, `left`, `right` and `min-width` instead.
- [[req:lib.transition.slide.unresolved]] A dimension whose computed value does not start with a number (for example `auto`) MUST be omitted from the declarations.

### Runtime warning of slide {#sec-transition-slide-warning}

- [[req:lib.transition.slide.warning]] In development mode ([[ref:sec-term-development-mode]]), when `slide` is called for a node whose computed `display` contains `contents`, `inline` or `table` (as a substring), the runtime MUST emit the runtime warning `transition_slide_display`, except as specified by [[ref:lib.transition.slide.warning-once]]. In production mode it MUST NOT emit it.
- [[req:lib.transition.slide.warning-once]] After emitting `transition_slide_display`, the runtime MUST NOT emit it again for calls of `slide` made before a microtask that the call that emitted it has queued runs; it MUST emit it again for a call made after that. A call made in a microtask that was queued earlier than that one therefore does not emit it.

## scale ( node, params ) {#sec-transition-scale}

Parameters: `delay` (default `0`), `duration` (default `400`), `easing` (default `cubicOut`), `start` (default `0`), `opacity` (default `0`).

Let *o* be ToNumber of the computed `opacity` of node, *b* the base transform of node, *sd* be `1 - start` and *od* be `o * (1 - opacity)`. `css(t, u)` returns:

1. `transform`: *b*, a space, then `scale(` `1 - sd * u` `)`;
2. `opacity`: `o - od * u`.

- [[req:lib.transition.scale.config]] `scale` MUST return a configuration with the parameters `delay`, `duration` and `easing`, with defaults `0`, `400` and an easing function equal to `cubicOut`.
- [[req:lib.transition.scale.css]] The `css` function of `scale` MUST return the declarations given above.

## draw ( node, params ) {#sec-transition-draw}

Parameters: `delay` (default `0`), `speed` (no default), `duration` (no default), `easing` (default `cubicInOut`).

```algorithm
DrawLength(node)
1. Let len be ? Call(Get(node, "getTotalLength"), node).
2. If the computed `stroke-linecap` of node is not "butt", set len to len + parseInt(the computed `stroke-width` of node).
3. Return len.
```

The duration of the configuration is determined as follows, with *len* the result of DrawLength(node):

1. If `duration` is `undefined`: if `speed` is `undefined`, the duration is `800`; otherwise it is `len / speed`.
2. Otherwise, if `duration` is a function, the duration is the result of calling it with *len*.
3. Otherwise the duration is `duration`.

`css(t, u)` returns:

1. `stroke-dasharray`: *len*;
2. `stroke-dashoffset`: `u * len`.

- [[req:lib.transition.draw.config]] `draw` MUST return a configuration with `delay` (default `0`) and `easing` (default equal to `cubicInOut`) and the duration given above.
- [[req:lib.transition.draw.length]] The length used by `draw` MUST be the result of the node's `getTotalLength()`, plus the integer part of its computed stroke width when its computed `stroke-linecap` is not `butt`.
- [[req:lib.transition.draw.duration]] The duration of a `draw` configuration MUST be `800` when neither `duration` nor `speed` is given, `len / speed` when only `speed` is given, and `duration(len)` when `duration` is a function; a `duration` that is not `undefined` takes precedence over `speed`.
- [[req:lib.transition.draw.css]] The `css` function of `draw` MUST return the declarations given above.

## crossfade ( params ) {#sec-transition-crossfade}

`crossfade` creates a pair of transition functions, `send` and `receive`, that share state. When an element leaves with `send` and an element with the same key enters with `receive` in the same flush, each is animated from the position and size of the other; an element without a counterpart uses the `fallback` transition.

```algorithm
crossfade(params)
1. Let fallback be ? Get(params, "fallback").
2. Let defaults be a new ordinary object with the own enumerable properties of params other than "fallback" (as by object rest destructuring).
3. Let toSend and toReceive be new empty Maps (keys compared with SameValueZero).
4. Let send be MakeCrossfadeTransition(toSend, toReceive, false, fallback, defaults).
5. Let receive be MakeCrossfadeTransition(toReceive, toSend, true, fallback, defaults).
6. Return CreateArrayFromList(« send, receive »).
```

### MakeCrossfadeTransition ( items, counterparts, intro, fallback, defaults ) {#sec-makecrossfadetransition}

```algorithm
MakeCrossfadeTransition(items, counterparts, intro, fallback, defaults)
1. Return a new function that, called with arguments node and transitionParams, performs:
   a. Let key be ? Get(transitionParams, "key").
   b. Set items[key] to node.
   c. Return a new function (a deferred configuration) that, called with any arguments, performs:
      i. If counterparts has an entry for key, then
         1. Let other be counterparts[key].
         2. Remove the entry for key from counterparts.
         3. Return ? CrossfadeConfiguration(other, node, transitionParams, defaults).
      ii. Remove the entry for key from items.
      iii. If ToBoolean(fallback) is false, return fallback.
      iv. Return ? Call(fallback, undefined, « node, transitionParams, intro »).
```

### CrossfadeConfiguration ( fromNode, node, transitionParams, defaults ) {#sec-crossfadeconfiguration}

```algorithm
CrossfadeConfiguration(fromNode, node, transitionParams, defaults)
1. Let merged be a new ordinary object. Copy into merged every enumerable property (own or inherited, as by for-in) of defaults, then of transitionParams.
2. Let delay be merged.delay, or 0 if it is undefined. Let duration be merged.duration, or the function d => Math.sqrt(d) * 30 if it is undefined. Let easing be merged.easing, or cubicOut if it is undefined.
3. Let from be ? Call(fromNode.getBoundingClientRect, fromNode) and to be ? Call(node.getBoundingClientRect, node).
4. Let dx be from.left - to.left, dy be from.top - to.top, dw be from.width / to.width, dh be from.height / to.height.
5. Let d be Math.sqrt(dx * dx + dy * dy).
6. Let b be the base transform of node and o be ToNumber of the computed opacity of node.
7. If duration is a function, set duration to ? Call(duration, undefined, « d »).
8. Return a new configuration { delay, duration, easing, css } where css(t, u) returns the declarations:
   a. opacity: t * o;
   b. transform-origin: top left;
   c. transform: b, a space, then translate(u * dx px, u * dy px) scale(t + (1 - t) * dw, t + (1 - t) * dh).
```

In step 8.c the numbers are formatted as in `translate(10px,20px) scale(0.5, 2)`; white space after the commas is insignificant ([[ref:sec-stdlib-motion-conventions]]).

- [[req:lib.transition.crossfade.pair]] `crossfade` MUST return an Array of two functions, `send` and `receive`, each of which, when called with a node and a parameters object with a `key` property, records the node under that key and returns a deferred configuration (a function), without reading the layout of any element.
- [[req:lib.transition.crossfade.counterpart]] When the deferred configuration of a node recorded by `send` (or `receive`) is called and a node is recorded under the same key by the other function, that entry MUST be removed, and the result MUST be CrossfadeConfiguration of the other node (the `fromNode`) and this node.
- [[req:lib.transition.crossfade.css]] The configuration produced for a counterpart MUST have the `delay`, `easing` and `duration` given by CrossfadeConfiguration (by default `0`, an easing function equal to `cubicOut`, and `Math.sqrt(d) * 30`), and a `css` function that returns the declarations of step 8.
- [[req:lib.transition.crossfade.params]] Parameters given to `send` or `receive` MUST take precedence over the parameters given to `crossfade`; a `duration` function MUST be called with the distance `d`. The parameters given to `crossfade` MUST be its argument's own enumerable properties other than `fallback` (crossfade step 2: an inherited property other than `fallback` is ignored, while `fallback` itself is read with Get, so an inherited `fallback` is used), and the parameters given to `send` or `receive` MUST include their inherited enumerable properties (CrossfadeConfiguration step 1).
- [[req:lib.transition.crossfade.fallback]] When no node is recorded under the key by the other function, the deferred configuration MUST remove the node's own entry and return the result of calling `fallback` with the node, the parameters given to `send` or `receive` (not merged with the parameters of `crossfade`), and `false` for `send` or `true` for `receive`.
- [[req:lib.transition.crossfade.no-fallback]] When there is no counterpart and `fallback` is not given, the deferred configuration MUST return `undefined` (so the transition has no duration and no CSS, [[ref:transition.config.defaults]]); when `fallback` is given but is falsy (for example `null`, `false` or `0`), it MUST return that value unchanged (MakeCrossfadeTransition step 1.c.iii).

## Use with transition directives {#sec-transition-directive-use}

- [[req:lib.transition.directive]] When a function of this module is used by a transition directive, the transition MUST run as specified by [[ref:sec-transition-run]] with the configuration that the function returns: for example, an intro with `transition:fade` sets the target's `opacity` to `t * o` for the current progress *t*.
- [[req:lib.transition.crossfade.directive]] When, in one flush, `send` is called as the `out:` transition of exactly one element that is removed, with a key, and `receive` of the same `crossfade` call as the `in:` transition of exactly one element that is inserted, with the same key, each transition MUST use the counterpart configuration. A transition of `send` or `receive` for whose key the other function is not called in that flush MUST use the `fallback` transition.

> NOTE: A function is not called for an outro that reuses the configuration of an aborted outro ([[ref:sec-transition-config-reuse]], implementation-defined), so an element with `receive` and the same key then uses the fallback. When several elements use a function with the same key in one flush, [[ref:sec-makecrossfadetransition]] determines which of them are counterparts: each entry is used once, so of two elements inserted with the key of one removed element, one uses the fallback.
