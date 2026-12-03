/-
  Annex D (SvelteStdlib, area "full"): the easing functions of svelte/easing that use the host's
  `Math` object (sec-easing-sine-expo-circ, sec-easing-back-elastic-bounce): the endpoints of the
  sine, circular and elastic families for any `Math` oracle with the stated values, and an
  executable `Math` oracle over the rationals (`ratMath`), so that every easing function has an
  executable form.

  `ratMath` is not a model of `Math`: it is one instance of the parameter `MathOracle`
  (sec-annex-d-stdlib-javascript) that approximates the functions of the host (Taylor series at a
  working precision of 10^-100 rounded to the nearest 10^-40, Newton's method and exp rounded down
  to 10^-40), within much less than the tolerance of sec-stdlib-motion-conventions. The endpoint
  theorems hold for any oracle with the stated values; `ratMath_circ_hyps`, `ratMath_sine_hyps`
  and `ratMath_elastic_hyps` check, by evaluation in the kernel, that `ratMath` has them, so
  none of the endpoint theorems is vacuous.
-/
import SvelteStdlib.Motion

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace FullEasing

open Lean.Grind Motion

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- lib.easing.circ: the circular easing functions map 0 to 0 and 1 to 1 when `Math.sqrt(0)` is 0
    and `Math.sqrt(1)` is 1 (as for IEEE 754 doubles). -/
theorem circ_endpoints (M : MathOracle F) (h0 : M.sqrt 0 = 0) (h1 : M.sqrt 1 = 1) :
    circIn M 0 = 0 ∧ circIn M 1 = 1 ∧ circOut M 0 = 0 ∧ circOut M 1 = 1 ∧
      circInOut M 0 = 0 ∧ circInOut M 1 = 1 := by
  have a1 : (1 : F) - 0 * 0 = 1 := by grind
  have a2 : (1 : F) - 1 * 1 = 0 := by grind
  have a3 : (1 : F) - (0 - 1) * (0 - 1) = 0 := by grind
  have a4 : (1 : F) - (1 - 1) * (1 - 1) = 1 := by grind
  have l0 : (2 : F) * 0 < 1 := by grind
  have l1 : ¬ (2 : F) * 1 < 1 := by grind
  have a5 : (1 : F) - 2 * 0 * (2 * 0) = 1 := by grind
  have a6 : (1 : F) - (2 * 1 - 2) * (2 * 1 - 2) = 1 := by grind
  simp only [circIn, circOut, circInOut, a1, a2, a3, a4, l0, l1, ite_true, ite_false, a5, a6, h0, h1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-- lib.easing.sine: `sineOut` and `sineInOut` map 0 to 0 and 1 to 1 when `Math.sin(0)` is 0,
    `Math.sin(PI / 2)` is 1, `Math.cos(0)` is 1 and `Math.cos(PI)` is -1 (as for IEEE 754 doubles). -/
theorem sine_out_endpoints (M : MathOracle F) (hs0 : M.sin 0 = 0) (hs1 : M.sin (M.pi / 2) = 1)
    (hc0 : M.cos 0 = 1) (hcp : M.cos M.pi = -1) :
    sineOut M 0 = 0 ∧ sineOut M 1 = 1 ∧ sineInOut M 0 = 0 ∧ sineInOut M 1 = 1 := by
  have a1 : (0 : F) * M.pi / 2 = 0 := by grind
  have a2 : (1 : F) * M.pi / 2 = M.pi / 2 := by grind
  have a3 : M.pi * (0 : F) = 0 := by grind
  have a4 : M.pi * (1 : F) = M.pi := by grind
  simp only [sineOut, sineInOut, a1, a2, a3, a4, hs0, hs1, hc0, hcp]
  refine ⟨trivial, trivial, ?_, ?_⟩ <;> grind

/-- lib.easing.elastic: the elastic easing functions map 0 to 0 and 1 to 1 when `Math.sin` is 0 at
    0 and at -13 PI, 1 at 13 PI / 2 and -1 at -13 PI / 2, and `2 ** 0` is 1. For IEEE 754 doubles
    these values hold only within about 1e-15, which is why the requirement says
    "approximately". -/
theorem elastic_endpoints (M : MathOracle F) (hs0 : M.sin 0 = 0) (hp0 : M.pow2 0 = 1)
    (h1 : M.sin (13 * 1 * M.pi / 2) = 1) (h2 : M.sin (-13 * (0 + 1) * M.pi / 2) = -1)
    (h3 : M.sin (-13 * (1 + 1) * M.pi / 2) = 0) (h4 : M.sin (-13 * M.pi / 2 * (2 * 1)) = 0) :
    elasticIn M 0 = 0 ∧ elasticIn M 1 = 1 ∧ elasticOut M 0 = 0 ∧ elasticOut M 1 = 1 ∧
      elasticInOut M 0 = 0 ∧ elasticInOut M 1 = 1 := by
  have a1 : (13 : F) * 0 * M.pi / 2 = 0 := by grind
  have a2 : (10 : F) * (1 - 1) = 0 := by grind
  have a3 : (-10 : F) * 0 = 0 := by grind
  have a4 : (13 : F) * M.pi / 2 * 2 * 0 = 0 := by grind
  have l0 : (0 : F) < 1 / 2 := by grind
  have l1 : ¬ (1 : F) < 1 / 2 := by grind
  have a5 : (-10 : F) * (2 * 1 - 1) = -10 := by grind
  simp only [elasticIn, elasticOut, elasticInOut, a1, a2, a3, a4, l0, l1, ite_true, ite_false,
    hs0, hp0, h1, h2, h3, h4, a5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

/-! ### An executable `Math` oracle over the rationals -/

/-- Rounding down to a multiple of 10^-40 (used by `sqrtQ` and `pow2Q`). (sec-annex-d-stdlib-javascript) -/
def rnd (q : Rat) : Rat := ((q * 10 ^ 40).floor : Rat) / 10 ^ 40

/-- Rounding down to a multiple of 10^-100: the working precision of the Taylor series. (sec-annex-d-stdlib-javascript) -/
def rndW (q : Rat) : Rat := ((q * 10 ^ 100).floor : Rat) / 10 ^ 100

/-- Rounding to the nearest multiple of 10^-40, as IEEE 754 rounds a result to the nearest
    double: a value within 10^-41 of 1, 0 or -1 gives exactly that value. (sec-annex-d-stdlib-javascript) -/
def rndN (q : Rat) : Rat := ((q * 10 ^ 40 + 1 / 2).floor : Rat) / 10 ^ 40

/-- π to 80 decimal places: much finer than the output precision, so that sin and cos of exact
    multiples of π / 2 round to the exact values. (sec-annex-d-stdlib-javascript) -/
def piQ : Rat := 314159265358979323846264338327950288419716939937510582097494459230781640628620899 / 10 ^ 80

/-- The Taylor series of sin and cos from `x`: terms x^k / k! from k = `k`, `n` terms, every second
    term, at the working precision. (sec-annex-d-stdlib-javascript) -/
def taylor (x : Rat) : Nat → Nat → Rat → Rat → Rat
  | 0, _, _, acc => acc
  | n + 1, k, term, acc =>
    let acc := rndW (acc + term)
    taylor x n (k + 2) (rndW (-term * x * x / ((k + 1 : Nat) * (k + 2 : Nat) : Rat))) acc

/-- Reduction of the argument to [-π, π], exactly (a multiple of `piQ` stays one). (sec-annex-d-stdlib-javascript) -/
def reduce (x : Rat) : Rat := x - 2 * piQ * ((x / (2 * piQ) + 1 / 2).floor : Rat)

/-- `Math.sin` of the executable oracle (sec-annex-d-stdlib-javascript). -/
def sinQ (x : Rat) : Rat := let y := reduce x; rndN (taylor y 45 1 y 0)
/-- `Math.cos` of the executable oracle (sec-annex-d-stdlib-javascript). -/
def cosQ (x : Rat) : Rat := let y := reduce x; rndN (taylor y 45 0 1 0)

/-- Newton's method for the square root (NaN, for a negative argument, is not represented: the
    executable is only used on [0, 1]). (sec-annex-d-stdlib-javascript) -/
def sqrtQ (x : Rat) : Rat :=
  if x ≤ 0 then 0
  else (List.range 200).foldl (fun y _ => rnd ((y + x / y) / 2)) (if x < 1 then 1 else x)

/-- ln 2 to 40 decimal places. (sec-annex-d-stdlib-javascript) -/
def ln2Q : Rat := 6931471805599453094172321214581765680755 / 10 ^ 40

/-- exp by its Taylor series. (sec-annex-d-stdlib-javascript) -/
def expQ (x : Rat) : Rat :=
  ((List.range 60).foldl (fun (p : Rat × Rat) k => (rnd (p.1 + p.2), rnd (p.2 * x / ((k + 1 : Nat) : Rat)))) (0, 1)).1

/-- 2 ** x = 2 ** floor(x) * exp((x - floor(x)) ln 2). (sec-annex-d-stdlib-javascript) -/
def pow2Q (x : Rat) : Rat :=
  let n := x.floor
  let f := x - n
  let p : Rat := if 0 ≤ n then (2 : Rat) ^ n.toNat else 1 / (2 : Rat) ^ (-n).toNat
  rnd (p * expQ (f * ln2Q))

/-- The executable instance of the parameter `MathOracle`. -/
def ratMath : MathOracle Rat := ⟨sinQ, cosQ, sqrtQ, pow2Q, piQ⟩

/-- `ratMath` has the values that `circ_endpoints` assumes (as IEEE 754 doubles do). -/
theorem ratMath_circ_hyps : ratMath.sqrt 0 = 0 ∧ ratMath.sqrt 1 = 1 := by decide +kernel

/-- `ratMath` has the values that `sine_out_endpoints` assumes (as IEEE 754 doubles do:
    `Math.sin(Math.PI / 2) === 1` and `Math.cos(Math.PI) === -1`). -/
theorem ratMath_sine_hyps :
    ratMath.sin 0 = 0 ∧ ratMath.sin (ratMath.pi / 2) = 1 ∧ ratMath.cos 0 = 1 ∧ ratMath.cos ratMath.pi = -1 := by
  decide +kernel

/-- `ratMath` has the values that `elastic_endpoints` assumes. IEEE 754 doubles do not:
    `Math.sin(-13 * Math.PI)` is about 2e-15, not 0, which is why lib.easing.elastic says
    "approximately". -/
theorem ratMath_elastic_hyps :
    ratMath.sin 0 = 0 ∧ ratMath.pow2 0 = 1 ∧ ratMath.sin (13 * 1 * ratMath.pi / 2) = 1 ∧
      ratMath.sin (-13 * (0 + 1) * ratMath.pi / 2) = -1 ∧ ratMath.sin (-13 * (1 + 1) * ratMath.pi / 2) = 0 ∧
      ratMath.sin (-13 * ratMath.pi / 2 * (2 * 1)) = 0 := by
  decide +kernel

/-- The endpoints of the circular, sine and elastic families for the executable oracle. -/
theorem ratMath_endpoints :
    (circIn ratMath 0 = 0 ∧ circIn ratMath 1 = 1 ∧ circOut ratMath 0 = 0 ∧ circOut ratMath 1 = 1 ∧
      circInOut ratMath 0 = 0 ∧ circInOut ratMath 1 = 1) ∧
    (sineOut ratMath 0 = 0 ∧ sineOut ratMath 1 = 1 ∧ sineInOut ratMath 0 = 0 ∧ sineInOut ratMath 1 = 1) ∧
    (elasticIn ratMath 0 = 0 ∧ elasticIn ratMath 1 = 1 ∧ elasticOut ratMath 0 = 0 ∧ elasticOut ratMath 1 = 1 ∧
      elasticInOut ratMath 0 = 0 ∧ elasticInOut ratMath 1 = 1) := by
  obtain ⟨c0, c1⟩ := ratMath_circ_hyps
  obtain ⟨s0, s1, k0, k1⟩ := ratMath_sine_hyps
  obtain ⟨_, p0, e1, e2, e3, e4⟩ := ratMath_elastic_hyps
  exact ⟨circ_endpoints ratMath c0 c1, sine_out_endpoints ratMath s0 s1 k0 k1,
    elastic_endpoints ratMath s0 p0 e1 e2 e3 e4⟩

end FullEasing
end SvelteStdlib
