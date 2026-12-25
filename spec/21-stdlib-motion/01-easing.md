---
id: sec-svelte-easing
title: The svelte/easing module
---

An **easing function** is a function of one Number argument *t*, the linear time fraction of a transition, animation or tween, that returns the corresponding progress fraction. The functions of this module are defined for every Number *t*; the implementation calls them with values from 0 to 1, for which every function except the `back` and `elastic` families returns values from 0 to 1, up to rounding (`bounceOut(1)` is `1.0000000000000018`), and returns approximately 0 for 0 and approximately 1 for 1.

- [[req:lib.easing.exports]] The module `svelte/easing` MUST export exactly the following 31 functions: `linear`, `backIn`, `backOut`, `backInOut`, `bounceIn`, `bounceOut`, `bounceInOut`, `circIn`, `circOut`, `circInOut`, `cubicIn`, `cubicOut`, `cubicInOut`, `elasticIn`, `elasticOut`, `elasticInOut`, `expoIn`, `expoOut`, `expoInOut`, `quadIn`, `quadOut`, `quadInOut`, `quartIn`, `quartOut`, `quartInOut`, `quintIn`, `quintOut`, `quintInOut`, `sineIn`, `sineOut`, `sineInOut`.

Each function, called with a Number *t*, returns the value of the formula given below for that function, under the number conventions of [[ref:sec-stdlib-motion-conventions]]. In the formulas, `PI` is `Math.PI`.

## Linear {#sec-easing-linear}

- [[req:lib.easing.linear]] `linear(t)` MUST return *t*.

## Polynomial families {#sec-easing-polynomial}

| Function | Result |
|---|---|
| `quadIn` | `t * t` |
| `quadOut` | `-t * (t - 2)` |
| `quadInOut` | let `v = 2 * t`; if `v < 1`: `0.5 * v * v`; otherwise let `w = v - 1`: `-0.5 * (w * (w - 2) - 1)` |
| `cubicIn` | `t * t * t` |
| `cubicOut` | let `f = t - 1`: `f * f * f + 1` |
| `cubicInOut` | if `t < 0.5`: `4 * t * t * t`; otherwise `0.5 * (2 * t - 2) ** 3 + 1` |
| `quartIn` | `t ** 4` |
| `quartOut` | `(t - 1) ** 3 * (1 - t) + 1` |
| `quartInOut` | if `t < 0.5`: `8 * t ** 4`; otherwise `-8 * (t - 1) ** 4 + 1` |
| `quintIn` | `t * t * t * t * t` |
| `quintOut` | let `f = t - 1`: `f * f * f * f * f + 1` |
| `quintInOut` | let `v = 2 * t`; if `v < 1`: `0.5 * v * v * v * v * v`; otherwise let `w = v - 2`: `0.5 * (w * w * w * w * w + 2)` |

- [[req:lib.easing.quad]] `quadIn`, `quadOut` and `quadInOut` MUST return the values given in the table above.
- [[req:lib.easing.cubic]] `cubicIn`, `cubicOut` and `cubicInOut` MUST return the values given in the table above.
- [[req:lib.easing.quart]] `quartIn`, `quartOut` and `quartInOut` MUST return the values given in the table above.
- [[req:lib.easing.quint]] `quintIn`, `quintOut` and `quintInOut` MUST return the values given in the table above.

## Sine, exponential and circular families {#sec-easing-sine-expo-circ}

| Function | Result |
|---|---|
| `sineIn` | let `v = Math.cos(t * PI * 0.5)`; if `Math.abs(v) < 1e-14`: `1`; otherwise `1 - v` |
| `sineOut` | `Math.sin(t * PI / 2)` |
| `sineInOut` | `-0.5 * (Math.cos(PI * t) - 1)` |
| `expoIn` | if `t === 0`: `t`; otherwise `2 ** (10 * (t - 1))` |
| `expoOut` | if `t === 1`: `t`; otherwise `1 - 2 ** (-10 * t)` |
| `expoInOut` | if `t === 0` or `t === 1`: `t`; otherwise if `t < 0.5`: `0.5 * 2 ** (20 * t - 10)`; otherwise `-0.5 * 2 ** (10 - 20 * t) + 1` |
| `circIn` | `1 - Math.sqrt(1 - t * t)` |
| `circOut` | let `f = t - 1`: `Math.sqrt(1 - f * f)` |
| `circInOut` | let `v = 2 * t`; if `v < 1`: `-0.5 * (Math.sqrt(1 - v * v) - 1)`; otherwise let `w = v - 2`: `0.5 * (Math.sqrt(1 - w * w) + 1)` |

- [[req:lib.easing.sine]] `sineIn`, `sineOut` and `sineInOut` MUST return the values given in the table above. In particular `sineIn(1)` MUST be exactly `1` and `sineIn(0)` exactly `0`.
- [[req:lib.easing.expo]] `expoIn`, `expoOut` and `expoInOut` MUST return the values given in the table above. In particular `expoIn(0)` and `expoInOut(0)` MUST be exactly `0` and `expoOut(1)`, `expoInOut(1)` MUST be exactly `1`.
- [[req:lib.easing.circ]] `circIn`, `circOut` and `circInOut` MUST return the values given in the table above. For arguments outside the interval from 0 to 1 the result is NaN where the argument of the square root, as computed in double precision arithmetic, is negative.

> NOTE: `circOut` is sensitive to rounding near 0, where `t - 1` rounds to `-1`: `circOut(1e-17)` and `circOut(-1e-17)` are `0`, although in real arithmetic the first is about 4.5e-9, which is outside the tolerance of [[ref:sec-stdlib-motion-conventions]], and the second is undefined. An implementation that computes the result more accurately than the formula therefore does not conform there.

## Back, elastic and bounce families {#sec-easing-back-elastic-bounce}

| Function | Result |
|---|---|
| `backIn` | let `s = 1.70158`: `t * t * ((s + 1) * t - s)` |
| `backOut` | let `s = 1.70158` and `f = t - 1`: `f * f * ((s + 1) * f + s) + 1` |
| `backInOut` | let `s = 1.70158 * 1.525` and `v = 2 * t`; if `v < 1`: `0.5 * (v * v * ((s + 1) * v - s))`; otherwise let `w = v - 2`: `0.5 * (w * w * ((s + 1) * w + s) + 2)` |
| `elasticIn` | `Math.sin(13 * t * PI / 2) * 2 ** (10 * (t - 1))` |
| `elasticOut` | `Math.sin(-13 * (t + 1) * PI / 2) * 2 ** (-10 * t) + 1` |
| `elasticInOut` | if `t < 0.5`: `0.5 * Math.sin(13 * PI / 2 * 2 * t) * 2 ** (10 * (2 * t - 1))`; otherwise `0.5 * Math.sin(-13 * PI / 2 * (2 * t)) * 2 ** (-10 * (2 * t - 1)) + 1` |
| `bounceOut` | see below |
| `bounceIn` | `1 - bounceOut(1 - t)` |
| `bounceInOut` | if `t < 0.5`: `0.5 * (1 - bounceOut(1 - 2 * t))`; otherwise `0.5 * bounceOut(2 * t - 1) + 0.5` |

`bounceOut(t)` is defined piecewise with `t2 = t * t`:

| Condition (first that holds) | Result |
|---|---|
| `t < 4 / 11` | `7.5625 * t2` |
| `t < 8 / 11` | `9.075 * t2 - 9.9 * t + 3.4` |
| `t < 9 / 10` | `4356 / 361 * t2 - 35442 / 1805 * t + 16061 / 1805` |
| otherwise | `10.8 * t2 - 20.52 * t + 10.72` |

- [[req:lib.easing.back]] `backIn`, `backOut` and `backInOut` MUST return the values given in the table above.
- [[req:lib.easing.elastic]] `elasticIn`, `elasticOut` and `elasticInOut` MUST return the values given in the table above.
- [[req:lib.easing.bounce]] `bounceOut`, `bounceIn` and `bounceInOut` MUST return the values given in the tables above.

> NOTE: The formulas are those of the [eases](https://github.com/mattdesl/eases) package. `quartOut` equals `1 - (t - 1) ** 4` and `quintIn` equals `t ** 5` in real arithmetic; the forms above are normative only up to the rounding tolerance of [[ref:sec-stdlib-motion-conventions]].

## Use by other modules {#sec-easing-use}

The default easing functions of `svelte/transition`, `svelte/animate` and `svelte/motion` compute the same values as functions of this module ([[ref:sec-svelte-transition]], [[ref:sec-svelte-animate]], [[ref:sec-tween]]); whether they are the same function objects as the exports of `svelte/easing` is implementation-defined (Annex E).
