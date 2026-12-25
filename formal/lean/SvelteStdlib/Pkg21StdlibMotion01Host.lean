/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: a computable instance of the
  parameter `Host`, which the subcommand `easing-double` uses, and the proofs that it satisfies the
  hypotheses of the theorems (so none of them is vacuous, and they apply to what the subcommand
  runs). It is not a model of a host: the results of `Math.sin`, `Math.cos`, `Math.sqrt` and `**` are
  implementation-approximated in ECMA-262.
-/
import SvelteStdlib.FullEasing
import SvelteStdlib.Pkg21StdlibMotion01

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-- A number moved into the interval from -1 to 1 (the range of the sine). (lib.easing.elastic) -/
def clamp1 (x : Rat) : Rat := if x < -1 then -1 else if 1 < x then 1 else x

/-- `Math.sin`: the rounded value of the series of FullEasing.lean. (sec-annex-d-stdlib-javascript) -/
def sinD : Dbl → Dbl
  | .num q => toDbl (decide (q < 0)) (clamp1 (FullEasing.sinQ q))
  | .zero s => .zero s
  | _ => .nan

/-- `Math.cos`; exactly 1 for a zero (ECMA-262). (sec-annex-d-stdlib-javascript) -/
def cosD : Dbl → Dbl
  | .num q => toDbl false (clamp1 (FullEasing.cosQ q))
  | .zero _ => .num 1
  | _ => .nan

/-- `Math.sqrt`: NaN for the numbers below 0. (lib.easing.circ) -/
def sqrtD : Dbl → Dbl
  | .num q => if q < 0 then .nan else toDbl false (FullEasing.sqrtQ q)
  | .zero s => .zero s
  | .inf s => if s then .nan else .inf false
  | .nan => .nan

/-- `2 ** q`; at most 2 ** -60 for `q <= -100`, 0 where the power is below the subnormal doubles.
    (lib.easing.expo) -/
def pow2D (q : Rat) : Dbl :=
  if 1024 ≤ q then .inf false else if q ≤ -1100 then .zero false
  else if q ≤ -100 then toDbl false (max 0 (min (FullEasing.pow2Q q) (two (-60))))
  else toDbl false (FullEasing.pow2Q q)

/-- `**` for the bases and exponents of the tables: `x ** 3`, `x ** 4` (correctly rounded) and
    `2 ** x`. (sec-stdlib-motion-conventions) -/
def powD (x y : Dbl) : Dbl :=
  if y = .num 3 ∨ y = .num 4 then
    match x with
    | .nan => .nan
    | .inf s => .inf (s && decide (y = .num 3))
    | _ => toDbl (x.isNeg && decide (y = .num 3)) (x.val ^ (if y = .num 3 then 3 else 4))
  else if x = .num 2 then
    match y with
    | .nan => .nan
    | .inf s => if s then .zero false else .inf false
    | .zero _ => .num 1
    | .num q => pow2D q
  else .nan

/-- The computable instance of `Host`. (sec-annex-d-stdlib-javascript) -/
def execHost : Host := ⟨sinD, cosD, sqrtD, powD⟩

theorem clamp1_le (x : Rat) : fabs (clamp1 x) ≤ 1 := by simp only [clamp1, fabs]; grind

theorem toDbl_le {s : Bool} {q d : Rat} (hd : Grid d) (h : fabs q ≤ d) (h1 : d < two 1024) :
    (toDbl s q).fin = true ∧ fabs (toDbl s q).val ≤ d := by
  have a := fabs_rnd_le hd h
  obtain ⟨b, c⟩ := toDbl_has s (q := q) (by grind)
  exact ⟨b, by rw [c]; exact a⟩

theorem one_lt_two1024 : (1 : Rat) < two 1024 := by decide +kernel

/-- `SinRange` holds for the instance. -/
theorem exec_sinRange : SinRange execHost := by
  intro x hx
  cases x with
  | nan => simp [Dbl.fin] at hx
  | inf s => simp [Dbl.fin] at hx
  | zero s => exact ⟨rfl, by simp only [execHost, sinD, Dbl.val]; decide +kernel⟩
  | num q => exact toDbl_le grid_one (clamp1_le _) one_lt_two1024

/-- `PowSmall` holds for the instance. -/
theorem exec_powSmall : PowSmall execHost := by
  intro q hq
  have e : execHost.pow (.num 2) (.num q) = pow2D q := by
    have a : ¬ (Dbl.num q = .num 3 ∨ Dbl.num q = .num 4) := by
      intro h; simp only [Dbl.num.injEq] at h; grind
    simp only [execHost, powD, a, ite_false, ite_true]
  rw [e, pow2D, ite_eq_right (by grind)]
  split
  · exact ⟨rfl, by simp only [Dbl.val]; decide +kernel⟩
  · have g : Grid (two (-60)) := ⟨1, -60, by decide, by decide, by decide +kernel⟩
    have p := two_pos (-60)
    obtain ⟨a, b⟩ := toDbl_le (s := false) (q := max 0 (min (FullEasing.pow2Q q) (two (-60)))) g
      (by simp only [fabs]; grind) (by decide +kernel)
    exact ⟨a, Rat.le_trans b (by decide +kernel)⟩

/-- `PowAccurate` holds for the instance. -/
theorem exec_powAccurate : PowAccurate execHost := by
  intro x n hx hle hn
  have key : execHost.pow x (litD n 0) = toDbl (x.isNeg && decide (litD n 0 = .num 3)) (x.val ^ n) := by
    rcases hn with rfl | rfl
    · have l : litD 3 0 = .num 3 := by decide +kernel
      rw [l]
      cases x <;> first | (simp [Dbl.fin] at hx; done) | simp [execHost, powD]
    · have l : litD 4 0 = .num 4 := by decide +kernel
      have m : ¬ (Dbl.num 4 = Dbl.num 3) := by decide +kernel
      rw [l]
      cases x <;> first | (simp [Dbl.fin] at hx; done) | simp [execHost, powD, m]
  have b : fabs (x.val ^ n) ≤ two 800 := by
    rw [fabs_pow]
    have a := pow_mono (fabs_nonneg _) hle n
    have c := pow_le_pow (m := two 200) (by decide +kernel) (show n ≤ 4 by omega)
    have d : two 200 ^ 4 = two 800 := by decide +kernel
    grind
  have f : fabs (rnd (x.val ^ n)) < two 1024 := rnd_fin (by
    have : two 800 < two 1024 - two 970 := by decide +kernel
    grind)
  obtain ⟨h1, h2⟩ := toDbl_has (x.isNeg && decide (litD n 0 = .num 3)) f
  rw [key]
  refine ⟨h1, ?_⟩
  rw [h2]
  have e : eps ≤ peps := by decide +kernel
  have := Rat.mul_le_mul_of_nonneg_right e (show 0 ≤ mag (x.val ^ n) by have := mag_one (x.val ^ n); grind)
  exact Rat.le_trans (rnd_err _) this

/-- `SqrtNaN` holds for the instance. -/
theorem exec_sqrtNaN : SqrtNaN execHost := by
  intro x
  cases x with
  | nan => simp [execHost, sqrtD]
  | inf s => cases s <;> simp [execHost, sqrtD, Dbl.lt]
  | zero s => simp [execHost, sqrtD, Dbl.lt, Dbl.val]
  | num q =>
    have e : (Dbl.num q).lt (.zero false) = decide (q < 0) := rfl
    simp only [execHost, sqrtD, e]
    split <;> simp_all [toDbl_ne_nan]

/-- `CosValues` holds for the instance. -/
theorem exec_cosValues : CosValues execHost where
  zero _ := rfl
  halfPi := by decide +kernel

/-- `MathClose` is satisfiable: functions that are constant are close to themselves. (The functions of
    a real host are close to the rounded values of the real functions; that is not proved here.) -/
theorem mathClose_satisfiable : ∃ H M, MathClose H M := by
  refine ⟨⟨fun _ => .zero false, fun _ => .num 1, fun x => x, fun _ _ => .num 1⟩,
    ⟨fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 1, piD.val⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · decide +kernel
  · intros; exact ⟨rfl, by simp only [Dbl.val]; decide +kernel⟩
  · intros; exact ⟨rfl, by simp only [Dbl.val]; decide +kernel⟩
  · intros; exact ⟨rfl, by simp only [Dbl.val]; decide +kernel⟩
  · intros; simp only []; decide +kernel
  · intros; simp only []; decide +kernel
  · intros; simp only []; decide +kernel

/-! ### Examples -/

/-- A double and its value satisfy `Arg`: `t = 0.3`. -/
example : Arg (litD 3 1) (litD 3 1).val :=
  .of (isDbl_toDbl _ _) (by decide +kernel) (by decide +kernel)

/-- The square root of 0 is 0 (the hypothesis of `circOut_exact_not_conforming`). -/
example : execHost.sqrt (.zero false) = .zero false := rfl

/-- The two groupings of the last piece of `bounceOut` do give different doubles, so
    `bounce_conforms` is not an equality in disguise: at 0.93 and other times. -/
example : run execHost reference "bounceOut" (litD 93 2) ≠ run execHost table "bounceOut" (litD 93 2) := by
  decide +kernel

/-- `Conforms` tells functions apart: 0.25 is not a conforming result of `linear(0.5)`. -/
example : ¬ Conforms (run execHost table "quadIn" (.num (1/2))) (run execHost table "linear" (.num (1/2))) := by
  have a : run execHost table "quadIn" (.num (1/2)) = .num (1/4) := by decide +kernel
  have b : run execHost table "linear" (.num (1/2)) = .num (1/2) := rfl
  rw [a, b]
  rintro ⟨_, h⟩
  exact absurd h (by simp only [Close, Dbl.val]; decide +kernel)

end Pkg21StdlibMotion01
end SvelteStdlib
