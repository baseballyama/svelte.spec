/-
  Annex D (SvelteStdlib): `svelte/easing` (sec-svelte-easing), the number interpolation of `Tween`
  (sec-getinterpolator, sec-tween-set) and the step of `Spring` (sec-springstep), over an ordered
  field `F` (for example `Rat`). The functions of the host's `Math` object that the spec uses
  (sin, cos, sqrt, powers of 2, PI) are a parameter (`MathOracle`); IEEE-754 rounding is not
  modelled (sec-annex-d-stdlib-simplifications).
-/

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Motion

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- Math.abs. -/
def fabs (x : F) : F := if x < 0 then -x else x

/-! ### Easing (sec-svelte-easing) -/

/-- linear (sec-easing-linear). -/
def linear (t : F) : F := t

/-- The polynomial families (sec-easing-polynomial). `**` with an integer exponent is a product. -/
def quadIn (t : F) : F := t * t
def quadOut (t : F) : F := -t * (t - 2)
def quadInOut (t : F) : F :=
  let v := 2 * t
  if v < 1 then 1/2 * v * v else let w := v - 1; -(1/2) * (w * (w - 2) - 1)
def cubicIn (t : F) : F := t * t * t
def cubicOut (t : F) : F := let f := t - 1; f * f * f + 1
def cubicInOut (t : F) : F :=
  if t < 1/2 then 4 * t * t * t else 1/2 * ((2 * t - 2) * (2 * t - 2) * (2 * t - 2)) + 1
def quartIn (t : F) : F := t * t * t * t
def quartOut (t : F) : F := (t - 1) * (t - 1) * (t - 1) * (1 - t) + 1
def quartInOut (t : F) : F :=
  if t < 1/2 then 8 * (t * t * t * t) else -8 * ((t - 1) * (t - 1) * (t - 1) * (t - 1)) + 1
def quintIn (t : F) : F := t * t * t * t * t
def quintOut (t : F) : F := let f := t - 1; f * f * f * f * f + 1
def quintInOut (t : F) : F :=
  let v := 2 * t
  if v < 1 then 1/2 * v * v * v * v * v else let w := v - 2; 1/2 * (w * w * w * w * w + 2)

/-- The back family (sec-easing-back-elastic-bounce), with s = 1.70158. -/
def backS : F := 170158 / 100000
def backIn (t : F) : F := t * t * ((backS + 1) * t - backS)
def backOut (t : F) : F := let f := t - 1; f * f * ((backS + 1) * f + backS) + 1
def backInOut (t : F) : F :=
  let s : F := backS * (1525 / 1000)
  let v := 2 * t
  if v < 1 then 1/2 * (v * v * ((s + 1) * v - s)) else let w := v - 2; 1/2 * (w * w * ((s + 1) * w + s) + 2)

/-- bounceOut, piecewise (sec-easing-back-elastic-bounce). -/
def bounceOut (t : F) : F :=
  let t2 := t * t
  if t < 4/11 then 75625/10000 * t2
  else if t < 8/11 then 9075/1000 * t2 - 99/10 * t + 34/10
  else if t < 9/10 then 4356/361 * t2 - 35442/1805 * t + 16061/1805
  else 108/10 * t2 - 2052/100 * t + 1072/100
def bounceIn (t : F) : F := 1 - bounceOut (1 - t)
def bounceInOut (t : F) : F :=
  if t < 1/2 then 1/2 * (1 - bounceOut (1 - 2 * t)) else 1/2 * bounceOut (2 * t - 1) + 1/2

/-- The functions of the host's `Math` object used by the easing functions: a parameter. -/
structure MathOracle (F : Type) where
  sin : F → F
  cos : F → F
  sqrt : F → F
  /-- `2 ** x`. -/
  pow2 : F → F
  pi : F

/-- The sine, exponential and circular families (sec-easing-sine-expo-circ), and the elastic
    family (sec-easing-back-elastic-bounce). -/
def sineIn (M : MathOracle F) (t : F) : F :=
  let v := M.cos (t * M.pi * (1/2))
  if fabs v < 1 / 100000000000000 then 1 else 1 - v
def sineOut (M : MathOracle F) (t : F) : F := M.sin (t * M.pi / 2)
def sineInOut (M : MathOracle F) (t : F) : F := -(1/2) * (M.cos (M.pi * t) - 1)
def expoIn (M : MathOracle F) (t : F) : F := if t = 0 then t else M.pow2 (10 * (t - 1))
def expoOut (M : MathOracle F) (t : F) : F := if t = 1 then t else 1 - M.pow2 (-10 * t)
def expoInOut (M : MathOracle F) (t : F) : F :=
  if t = 0 ∨ t = 1 then t
  else if t < 1/2 then 1/2 * M.pow2 (20 * t - 10) else -(1/2) * M.pow2 (10 - 20 * t) + 1
def circIn (M : MathOracle F) (t : F) : F := 1 - M.sqrt (1 - t * t)
def circOut (M : MathOracle F) (t : F) : F := let f := t - 1; M.sqrt (1 - f * f)
def elasticIn (M : MathOracle F) (t : F) : F := M.sin (13 * t * M.pi / 2) * M.pow2 (10 * (t - 1))
def elasticOut (M : MathOracle F) (t : F) : F := M.sin (-13 * (t + 1) * M.pi / 2) * M.pow2 (-10 * t) + 1
def circInOut (M : MathOracle F) (t : F) : F :=
  let v := 2 * t
  if v < 1 then -(1/2) * (M.sqrt (1 - v * v) - 1) else let w := v - 2; 1/2 * (M.sqrt (1 - w * w) + 1)
def elasticInOut (M : MathOracle F) (t : F) : F :=
  if t < 1/2 then 1/2 * M.sin (13 * M.pi / 2 * 2 * t) * M.pow2 (10 * (2 * t - 1))
  else 1/2 * M.sin (-13 * M.pi / 2 * (2 * t)) * M.pow2 (-10 * (2 * t - 1)) + 1

/-- lib.easing.linear: the linear easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem linear_endpoints : linear (0 : F) = 0 ∧ linear (1 : F) = 1 := by
  simp only [linear]
  refine ⟨?_, ?_⟩ <;> (repeat' split) <;> grind

/-- lib.easing.quad: the quad easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem quad_endpoints : quadIn (0 : F) = 0 ∧ quadIn (1 : F) = 1 ∧ quadOut (0 : F) = 0 ∧ quadOut (1 : F) = 1 ∧ quadInOut (0 : F) = 0 ∧ quadInOut (1 : F) = 1 := by
  simp only [quadIn, quadOut, quadInOut]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> grind

/-- lib.easing.cubic: the cubic easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem cubic_endpoints : cubicIn (0 : F) = 0 ∧ cubicIn (1 : F) = 1 ∧ cubicOut (0 : F) = 0 ∧ cubicOut (1 : F) = 1 ∧ cubicInOut (0 : F) = 0 ∧ cubicInOut (1 : F) = 1 := by
  simp only [cubicIn, cubicOut, cubicInOut]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> grind

/-- lib.easing.quart: the quart easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem quart_endpoints : quartIn (0 : F) = 0 ∧ quartIn (1 : F) = 1 ∧ quartOut (0 : F) = 0 ∧ quartOut (1 : F) = 1 ∧ quartInOut (0 : F) = 0 ∧ quartInOut (1 : F) = 1 := by
  simp only [quartIn, quartOut, quartInOut]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> grind

/-- lib.easing.quint: the quint easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem quint_endpoints : quintIn (0 : F) = 0 ∧ quintIn (1 : F) = 1 ∧ quintOut (0 : F) = 0 ∧ quintOut (1 : F) = 1 ∧ quintInOut (0 : F) = 0 ∧ quintInOut (1 : F) = 1 := by
  simp only [quintIn, quintOut, quintInOut]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> grind

/-- lib.easing.back: the back easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem back_endpoints : backIn (0 : F) = 0 ∧ backIn (1 : F) = 1 ∧ backOut (0 : F) = 0 ∧ backOut (1 : F) = 1 ∧ backInOut (0 : F) = 0 ∧ backInOut (1 : F) = 1 := by
  simp only [backIn, backOut, backInOut, backS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (repeat' split) <;> grind

theorem bounceOut_zero : bounceOut (0 : F) = 0 := by
  have h : (0 : F) < 4/11 := by grind
  simp only [bounceOut, h, ite_true]; grind

theorem bounceOut_one : bounceOut (1 : F) = 1 := by
  have h1 : ¬ (1 : F) < 4/11 := by grind
  have h2 : ¬ (1 : F) < 8/11 := by grind
  have h3 : ¬ (1 : F) < 9/10 := by grind
  simp only [bounceOut, h1, h2, h3, ite_false]; grind

/-- lib.easing.bounce: the bounce easing functions map 0 to 0 and 1 to 1 (in exact arithmetic). -/
theorem bounce_endpoints : bounceOut (0 : F) = 0 ∧ bounceOut (1 : F) = 1 ∧ bounceIn (0 : F) = 0 ∧
    bounceIn (1 : F) = 1 ∧ bounceInOut (0 : F) = 0 ∧ bounceInOut (1 : F) = 1 := by
  have a1 : (1 : F) - 0 = 1 := by grind
  have a2 : (1 : F) - 1 = 0 := by grind
  have a3 : (1 : F) - 2 * 0 = 1 := by grind
  have a4 : (2 : F) * 1 - 1 = 1 := by grind
  have l0 : (0 : F) < 1/2 := by grind
  have l1 : ¬ (1 : F) < 1/2 := by grind
  refine ⟨bounceOut_zero, bounceOut_one, ?_, ?_, ?_, ?_⟩
  · simp only [bounceIn, a1, bounceOut_one]; grind
  · simp only [bounceIn, a2, bounceOut_zero]; grind
  · simp only [bounceInOut, l0, ite_true, a3, bounceOut_one]; grind
  · simp only [bounceInOut, l1, ite_false, a4, bounceOut_one]; grind

/-- lib.easing.bounce: the pieces of bounceOut agree at the points 4/11, 8/11 and 9/10 where
    the table switches from one to the next, so bounceOut is continuous. -/
theorem bounceOut_continuous :
    (75625/10000 * ((4:F)/11 * (4/11)) = 9075/1000 * ((4:F)/11 * (4/11)) - 99/10 * (4/11) + 34/10) ∧
    (9075/1000 * ((8:F)/11 * (8/11)) - 99/10 * (8/11) + 34/10 =
      4356/361 * ((8:F)/11 * (8/11)) - 35442/1805 * (8/11) + 16061/1805) ∧
    (4356/361 * ((9:F)/10 * (9/10)) - 35442/1805 * (9/10) + 16061/1805 =
      108/10 * ((9:F)/10 * (9/10)) - 2052/100 * (9/10) + 1072/100) := by
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- lib.easing.expo: `expoIn(0)` and `expoInOut(0)` are exactly 0, and `expoOut(1)` and
    `expoInOut(1)` are exactly 1, whatever the `Math` functions return. -/
theorem expo_endpoints (M : MathOracle F) :
    expoIn M 0 = 0 ∧ expoOut M 1 = 1 ∧ expoInOut M 0 = 0 ∧ expoInOut M 1 = 1 := by
  simp [expoIn, expoOut, expoInOut]

/-- lib.easing.sine: `sineIn(0)` is exactly 0 when `Math.cos(0)` is 1, and `sineIn(1)` is exactly
    1 when `Math.cos(PI * 0.5)` is below 1e-14 in absolute value (both hold for IEEE-754 doubles:
    `Math.cos(Math.PI / 2)` is about 6.1e-17). -/
theorem sine_endpoints (M : MathOracle F) (h0 : M.cos 0 = 1)
    (h1 : fabs (M.cos (M.pi * (1/2))) < 1 / 100000000000000) :
    sineIn M 0 = 0 ∧ sineIn M 1 = 1 := by
  have e0 : (0 : F) * M.pi * (1/2) = 0 := by grind
  have e1 : (1 : F) * M.pi * (1/2) = M.pi * (1/2) := by grind
  have hf : ¬ fabs (1 : F) < 1 / 100000000000000 := by simp only [fabs]; split <;> grind
  refine ⟨?_, ?_⟩
  · simp only [sineIn, e0, h0, hf, ite_false]; grind
  · simp only [sineIn, e1, h1, ite_true]

/-! ### Tween (sec-tween-set, sec-getinterpolator) -/

/-- The interpolator of two Numbers (sec-getinterpolator, lib.motion.interpolate.number). -/
def lerp (a b t : F) : F := a + t * (b - a)

/-- The value that a frame of a movement writes to `current` (step 8.c–8.e of
    Tween.prototype.set): the target itself after the duration, and otherwise the interpolation
    of the eased time fraction. `elapsed` is `now - start`. -/
def tweenFrame (ease : F → F) (a b duration elapsed : F) : F :=
  if duration < elapsed then b else lerp a b (ease (elapsed / duration))

/-- lib.motion.tween.end: a frame later than the duration writes the target value itself. -/
theorem tween_end (ease : F → F) (a b d e : F) (h : d < e) : tweenFrame ease a b d e = b := by
  simp [tweenFrame, h]

/-- lib.motion.tween.frames: the first frame of a movement (elapsed 0) writes the start value when
    the easing maps 0 to 0, and the frame at the end of the duration writes the target when the
    easing maps 1 to 1: the frames meet the final value continuously. -/
theorem tween_start_end (ease : F → F) (a b d : F) (hd : 0 < d) (h0 : ease 0 = 0) (h1 : ease 1 = 1) :
    tweenFrame ease a b d 0 = a ∧ tweenFrame ease a b d d = b := by
  have n0 : ¬ d < 0 := by grind
  have n1 : ¬ d < d := by grind
  have q0 : (0 : F) / d = 0 := by grind
  have q1 : d / d = 1 := by grind
  simp only [tweenFrame, n0, n1, ite_false, q0, q1, h0, h1, lerp]
  constructor <;> grind

/-- lib.motion.tween.frames: with an easing whose values lie between 0 and 1 (every polynomial
    In/Out easing on [0, 1], for example), every frame lies between the start value and the
    target. -/
theorem tween_between (ease : F → F) (a b d e : F) (hab : a ≤ b) (he : 0 ≤ ease (e / d)) (he1 : ease (e / d) ≤ 1) :
    a ≤ tweenFrame ease a b d e ∧ tweenFrame ease a b d e ≤ b := by
  simp only [tweenFrame]
  split
  · constructor <;> grind
  · have h1 : 0 ≤ ease (e / d) * (b - a) := OrderedRing.mul_nonneg he (by grind)
    have h2 : 0 ≤ (1 - ease (e / d)) * (b - a) := OrderedRing.mul_nonneg (by grind) (by grind)
    simp only [lerp]; constructor <;> grind

/-- lib.motion.interpolate.same, in exact arithmetic only: the formula of step 5 of
    GetInterpolator (sec-getinterpolator) is constant when its two numbers are equal, so step 1
    changes nothing for the numbers of `F`. Step 1 itself is not modelled: the cases it is there
    for (a first value NaN, or two equal infinities, for which `a + t * (b - a)` is NaN in
    IEEE 754) are not numbers of `F` (sec-annex-d-stdlib-simplifications). -/
theorem lerp_same (a t : F) : lerp a a t = a := by simp only [lerp]; grind

/-! ### Spring (sec-springstep) -/

/-- The record ctx of SpringFrame (step 3): inverse mass, stiffness, damping, precision, and the
    time step in frames of 1/60 second. -/
structure SCtx (F : Type) where
  im : F
  k : F
  c : F
  p : F
  dt : F

/-- The step `d` of SpringStep for a Number (sec-springstep, steps 1.a–1.g). -/
def springD (ctx : SCtx F) (last cur tgt : F) : F :=
  let delta := tgt - cur
  let dt := if ctx.dt = 0 then 1/60 else ctx.dt
  let velocity := (cur - last) / dt
  let acc := (ctx.k * delta - ctx.c * velocity) * ctx.im
  (velocity + acc) * ctx.dt

/-- SpringStep for a Number (sec-springstep, step 1): the next value and whether it settled
    (ctx.[[Settled]] stays true, step 1.h). -/
def springStep (ctx : SCtx F) (last cur tgt : F) : F × Bool :=
  let d := springD ctx last cur tgt
  if fabs d < ctx.p ∧ fabs (tgt - cur) < ctx.p then (tgt, true) else (cur + d, false)

/-- lib.motion.spring.settle: a step that settles returns the target itself. -/
theorem spring_settle (ctx : SCtx F) (last cur tgt : F) (h : (springStep ctx last cur tgt).2 = true) :
    (springStep ctx last cur tgt).1 = tgt := by
  simp only [springStep] at h ⊢; split <;> simp_all

/-- lib.motion.spring.dt-zero: with a time step of 0 the value does not move, unless the step
    settles (the distance to the target is below the precision), in which case it becomes the
    target. -/
theorem spring_dt_zero (ctx : SCtx F) (last cur tgt : F) (h : ctx.dt = 0) :
    springStep ctx last cur tgt = (if 0 < ctx.p ∧ fabs (tgt - cur) < ctx.p then (tgt, true) else (cur, false)) := by
  have hd : springD ctx last cur tgt = 0 := by simp only [springD, h]; grind
  have hf : fabs (0 : F) = 0 := by simp only [fabs]; split <;> grind
  have hc : cur + 0 = cur := by grind
  simp only [springStep, hd, hf, hc]

/-- The default parameters of a `Spring` (lib.motion.spring.defaults: stiffness 0.15, damping
    0.8), with inverse mass 1 (no momentum) and frames exactly 1/60 second apart (dt = 1). -/
def dflt (p : F) : SCtx F := ⟨1, 3/20, 4/5, p, 1⟩

/-- With the default parameters, a step that does not settle maps the errors e(n-1) = last - tgt
    and e(n) = cur - tgt to e(n+1) = 21/20 e(n) - 1/5 e(n-1). -/
theorem spring_dflt_step (p last cur tgt : F) (h : (springStep (dflt p) last cur tgt).2 = false) :
    (springStep (dflt p) last cur tgt).1 - tgt = 21/20 * (cur - tgt) - 1/5 * (last - tgt) := by
  have hd : springD (dflt p) last cur tgt = (1/5) * (cur - last) - 3/20 * (cur - tgt) := by
    simp only [springD, dflt]; grind
  simp only [springStep] at h ⊢
  split
  · simp_all
  · simp only [hd]; grind

end Motion
end SvelteStdlib
