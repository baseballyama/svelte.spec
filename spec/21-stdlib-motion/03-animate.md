---
id: sec-svelte-animate
title: The svelte/animate module
---

The module `svelte/animate` exports animation functions for use with the `animate:` directive ([[ref:sec-animate-directive]]). An animation function is called with the item's element, an object with the `from` and `to` bounding rectangles of the element, and the parameters of the directive, and returns an animation configuration (the format of [[ref:sec-transition-configuration]]).

- [[req:lib.animate.exports]] The module `svelte/animate` MUST export the function `flip`.

## flip ( node, fromTo, params ) {#sec-animate-flip}

`flip` implements the FLIP technique (First, Last, Invert, Play): it returns a configuration whose `css` translates and scales the element from its old box to its new box.

Parameters (read from params, which is treated as an empty object when it is `undefined`; a parameter whose value is `undefined` takes its default): `delay` (default `0`), `duration` (default the function `d => Math.sqrt(d) * 120`), `easing` (default `cubicOut`, [[ref:sec-svelte-easing]]).

```algorithm
flip(node, fromTo, params)
1. Let from be ? Get(fromTo, "from") and to be ? Get(fromTo, "to").
2. Let b be the base transform of node ([[ref:sec-transition-common]]).
3. Let ox and oy be the results of parseFloat applied to the first and second space-separated components of the computed `transform-origin` of node.
4. Set ox to ox / node.clientWidth and oy to oy / node.clientHeight.
5. Let zoom be EffectiveZoom(node).
6. Let sx be node.clientWidth / to.width / zoom and sy be node.clientHeight / to.height / zoom.
7. Let fx be from.left + from.width * ox and fy be from.top + from.height * oy.
8. Let tx be to.left + to.width * ox and ty be to.top + to.height * oy.
9. Let dx be (fx - tx) * sx and dy be (fy - ty) * sy.
10. Let dsx be from.width / to.width and dsy be from.height / to.height.
11. If duration is a function, set duration to ? Call(duration, undefined, « Math.sqrt(dx * dx + dy * dy) »).
12. Return a new configuration { delay, duration, easing, css } where css(t, u) returns the declaration:
    a. transform: b, a space, then translate(u * dx px, u * dy px) scale(t + u * dsx, t + u * dsy).
```

### EffectiveZoom ( element ) {#sec-effectivezoom}

```algorithm
EffectiveZoom(element)
1. If element has a property "currentCSSZoom" (the HasProperty operation), return element.currentCSSZoom.
2. Let zoom be 1.
3. Let current be element.
4. While current is not null:
   a. Set zoom to zoom * ToNumber(the computed `zoom` of current).
   b. Set current to current.parentElement.
5. Return zoom.
```

EffectiveZoom returns the effective zoom of the element ([CSS Viewport](https://drafts.csswg.org/css-viewport/#effective-zoom)); steps 2 to 5 compute it in hosts that do not implement `currentCSSZoom`.

- [[req:lib.animate.flip.config]] `flip` MUST return a configuration with exactly the properties `delay`, `duration`, `easing` and `css` (no `tick`), with `delay` defaulting to `0` and `easing` to a function equal to `cubicOut`.
- [[req:lib.animate.flip.translate]] The translation of the `css` function of `flip` at *u* = 1 MUST be the offset (dx, dy) of steps 3 to 9: the distance between the positions of the transform origin in the `from` and `to` rectangles, scaled by the ratio of the element's client size to the `to` rectangle's size.
- [[req:lib.animate.flip.scale]] The scale of the `css` function of `flip` MUST be `t + u * (from.width / to.width)` horizontally and `t + u * (from.height / to.height)` vertically.
- [[req:lib.animate.flip.zoom]] The translation MUST be divided by the effective zoom of the element (EffectiveZoom).
- [[req:lib.animate.flip.duration]] When `duration` is a function (by default `d => Math.sqrt(d) * 120`), it MUST be called with the length of the translation, `Math.sqrt(dx * dx + dy * dy)`, and its result used as the duration; otherwise `duration` MUST be used as given.
- [[req:lib.animate.flip.css]] The `css` function of `flip` MUST return a single `transform` declaration that keeps the element's base transform before the translation and the scale.

## Use with the animate directive {#sec-animate-directive-use}

- [[req:lib.animate.flip.directive]] When `flip` is used by an `animate:` directive of a keyed each block, the animation MUST run as specified by [[ref:sec-animate-directive]] with the configuration that `flip` returns for the item's element and its `from` and `to` rectangles: while it runs, the element's `transform` is the translation and scale of [[ref:lib.animate.flip.css]] for the current progress, and when it finishes the styles applied by the animation are removed ([[ref:animate.play]]). The DOM order of the items after the update is that of the each block ([[ref:sec-each-block]]), whether or not an animation runs.
