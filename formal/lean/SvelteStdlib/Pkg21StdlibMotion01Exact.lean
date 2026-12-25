/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the values of the tables in Number
  arithmetic against the exact functions of Motion.lean (over the rational numbers), for the
  linear, polynomial, back and bounce families: for every double `t` up to 2 ** 188 in magnitude the
  exact value is within the tolerance of sec-stdlib-motion-conventions, so an implementation that
  computed exactly, or with fewer rounding errors, would conform. This is also what makes the
  expected values of the subcommands `easing` and `tween`, which are exact, conforming ones.
-/
import SvelteStdlib.Pkg21StdlibMotion01Error

set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### Variables of the expressions -/

theorem Near.close {k r v : Rat} (h : Near k r v) (hk : k ≤ 1 / 2000000000) : Close v r := by
  have m := mag_le_add v r
  have e : fabs (v - r) = fabs (r - v) := by rw [← fabs_neg]; congr 1; grind
  have a := Rat.mul_le_mul_of_nonneg_right hk (show 0 ≤ mag v by have := mag_one v; grind)
  simp only [Near, Close] at *
  have := mag_one r
  rw [e] at m ⊢; grind

/-- A finite double `t` with value `q`, up to 2 ** 188 in magnitude (sec-svelte-easing). -/
structure Arg (t : Dbl) (q : Rat) : Prop where
  has : Has t q
  grid : Grid q
  le : fabs q ≤ two 188

theorem Arg.of {t : Dbl} (h : IsDbl t) (hf : t.fin = true) (hle : fabs t.val ≤ two 188) : Arg t t.val :=
  ⟨⟨hf, rfl⟩, (isDbl_val h).1, hle⟩

theorem mag_le {x B : Rat} (h : fabs x ≤ B) (hB : 1 ≤ B) : mag x ≤ B := by simp only [mag]; split <;> grind

theorem Arg.two_mul {t : Dbl} {q : Rat} (h : Arg t q) : Has ((litD 2 0).mul t) (2 * q) := by
  have g := grid_two h.grid
  rw [lit_two]
  have e : fabs (2 * q) ≤ 2 * two 188 := by have := h.le; simp only [fabs] at *; grind
  have b : 2 * two 188 < two 1024 := by decide +kernel
  have := has_mul (has_num 2) h.has (by rw [rnd_fix g]; grind)
  rw [rnd_fix g] at this; exact this

/-- `y - k` for a double `y` and a small literal `k`: one rounding. -/
theorem has_shift {Y K : Dbl} {y k : Rat} (hy : Has Y y) (hK : Has K k) (hk : fabs k ≤ 2) (hle : fabs y ≤ two 189) :
    ∃ r, Has (Y.sub K) r ∧ fabs (r - (y - k)) ≤ eps * mag (y - k) := by
  refine ⟨_, has_sub hy hK (rnd_fin ?_), rnd_err _⟩
  have b : two 189 + 2 < two 1024 - two 970 := by decide +kernel
  simp only [fabs] at *; grind

theorem has_lt {a b : Dbl} {x y : Rat} (ha : Has a x) (hb : Has b y) : a.lt b = decide (x < y) := by
  obtain ⟨h1, rfl⟩ := ha; obtain ⟨h2, rfl⟩ := hb
  cases a <;> cases b <;> first | (simp [Dbl.fin] at h1 h2; done) | rfl

theorem has_half : Has (litD 5 1) (1/2) := by rw [lit_half]; exact has_num _
theorem has_one : Has (litD 1 0) 1 := by rw [lit_one]; exact has_num _
theorem has_two : Has (litD 2 0) 2 := by rw [lit_two]; exact has_num _

/-- An expression in a variable `X` with one rounding against `v`. -/
theorem leaf {H : Host} (hH : PowAccurate H) {X : Dbl} {xv v : Rat} (p : PE) (K k : Rat) (hX : Has X xv)
    (eX : fabs (xv - v) ≤ eps * mag v) (hv : fabs v ≤ two 190) (hp : p.check K k = true) :
    ∃ r, Has (p.dbl H X X.neg) r ∧ Near k r (p.rat v) :=
  p.close hH hX (has_neg hX) eX (by rw [← fabs_neg]; rw [show -(-xv + v) = xv - v by grind]; exact eX)
    (mag_le hv (by decide +kernel)) hp

theorem err_zero (v : Rat) : fabs (v - v) ≤ eps * mag v := by
  have a := Rat.mul_nonneg (Rat.le_of_lt eps_pos) (show 0 ≤ mag v by have := mag_one v; grind)
  rw [show v - v = 0 by grind, show fabs (0 : Rat) = 0 by decide +kernel]; exact a

/-! ### The polynomial families and the back family -/

/-- The result of `f(t)` by the tables is a finite Number, and the exact value `g` is a conforming one
    (sec-stdlib-motion-conventions). -/
def ExactConforms (H : Host) (f : String) (t : Dbl) (g : Rat) : Prop :=
  ∃ v, Has (run H table f t) v ∧ Close g v

/-- Unfolds the entry of the table for the function. -/
macro "easing_unfold" : tactic => `(tactic|
  simp only [ExactConforms, run, callFn, table, evalBody, Ex.eval, Cnd.eval, Env.get, ite_true, String.reduceEq, ite_false])

theorem finish {d : Dbl} {k v g : Rat} (h : ∃ r, Has d r ∧ Near k r v) (hk : k ≤ 1 / 2000000000) (e : g = v) :
    ∃ r, Has d r ∧ Close g r := by
  obtain ⟨r, a, b⟩ := h
  exact ⟨r, a, by rw [e]; exact b.close hk⟩

theorem Arg.le190 {t : Dbl} {q : Rat} (h : Arg t q) : fabs q ≤ two 190 := Rat.le_trans h.le (two_le (by decide))

theorem Arg.le2 {t : Dbl} {q : Rat} (h : Arg t q) : fabs (2 * q) ≤ two 189 := by
  have e : two 189 = 2 * two 188 := by decide +kernel
  have := h.le
  rw [e]; simp only [fabs] at *; grind

theorem Arg.le1 {t : Dbl} {q : Rat} (h : Arg t q) : fabs q ≤ two 189 := Rat.le_trans h.le (two_le (by decide))

theorem shift_le {y k : Rat} (h : fabs y ≤ two 189) (hk : fabs k ≤ 2) : fabs (y - k) ≤ two 190 := by
  have e : two 189 + 2 ≤ two 190 := by decide +kernel
  simp only [fabs] at *; grind

theorem le_two_one : fabs (1 : Rat) ≤ 2 := by decide +kernel
theorem le_two_two : fabs (2 : Rat) ≤ 2 := by decide +kernel

/-- lib.easing.linear, in exact arithmetic. -/
theorem exact_linear {H : Host} {t : Dbl} {q : Rat} (h : Arg t q) : ExactConforms H "linear" t (linear q) := by
  easing_unfold; exact ⟨q, h.has, Close.refl _⟩

/-- lib.easing.quad: the exact value of `quadIn` conforms. -/
theorem exact_quadIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quadIn" t (quadIn q) := by
  easing_unfold
  refine finish (leaf hH (.mul .x .x) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [quadIn, PE.rat] <;> grind

/-- lib.easing.quad: the exact value of `quadOut` conforms. -/
theorem exact_quadOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quadOut" t (quadOut q) := by
  easing_unfold
  refine finish (leaf hH (.mul (.neg .x) (.sub .x (.c 2 0))) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [quadOut, PE.rat] <;> grind

/-- lib.easing.quad: the exact value of `quadInOut` conforms. -/
theorem exact_quadInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quadInOut" t (quadInOut q) := by
  easing_unfold
  rw [has_lt h.two_mul has_one]
  by_cases hc : 2 * q < 1
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    refine finish (leaf hH (.mul (.mul (.c 5 1) .x) .x) 100 (1 / 10000000000) h.two_mul (err_zero (2 * q)) (Rat.le_trans h.le2 (two_le (by decide))) (by decide +kernel)) (by decide +kernel) ?_
    simp only [quadInOut, PE.rat, hc, ite_true, ite_false] <;> grind
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    obtain ⟨x, hx, ex⟩ := has_shift h.two_mul has_one le_two_one h.le2
    refine finish (leaf hH (.mul (.neg (.c 5 1)) (.sub (.mul .x (.sub .x (.c 2 0))) (.c 1 0))) 100 (1 / 10000000000) hx ex (shift_le h.le2 le_two_one) (by decide +kernel)) (by decide +kernel) ?_
    simp only [quadInOut, PE.rat, hc, ite_true, ite_false] <;> grind

/-- lib.easing.cubic: the exact value of `cubicIn` conforms. -/
theorem exact_cubicIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "cubicIn" t (cubicIn q) := by
  easing_unfold
  refine finish (leaf hH (.mul (.mul .x .x) .x) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [cubicIn, PE.rat] <;> grind

/-- lib.easing.cubic: the exact value of `cubicOut` conforms. -/
theorem exact_cubicOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "cubicOut" t (cubicOut q) := by
  easing_unfold
  obtain ⟨x, hx, ex⟩ := has_shift h.has has_one le_two_one h.le1
  refine finish (leaf hH (.add (.mul (.mul .x .x) .x) (.c 1 0)) 100 (1 / 10000000000) hx ex (shift_le h.le1 le_two_one) (by decide +kernel)) (by decide +kernel) ?_
  simp only [cubicOut, PE.rat] <;> grind

/-- lib.easing.cubic: the exact value of `cubicInOut` conforms. -/
theorem exact_cubicInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "cubicInOut" t (cubicInOut q) := by
  easing_unfold
  rw [has_lt h.has has_half]
  by_cases hc : q < 1/2
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    refine finish (leaf hH (.mul (.mul (.mul (.c 4 0) .x) .x) .x) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
    simp only [cubicInOut, PE.rat, hc, ite_true, ite_false] <;> grind
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    obtain ⟨x, hx, ex⟩ := has_shift h.two_mul has_two le_two_two h.le2
    refine finish (leaf hH (.add (.mul (.c 5 1) (.pw 3)) (.c 1 0)) 100 (1 / 10000000000) hx ex (shift_le h.le2 le_two_two) (by decide +kernel)) (by decide +kernel) ?_
    simp only [cubicInOut, PE.rat, hc, ite_true, ite_false] <;> grind

/-- lib.easing.quart: the exact value of `quartIn` conforms. -/
theorem exact_quartIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quartIn" t (quartIn q) := by
  easing_unfold
  refine finish (leaf hH (.pw 4) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [quartIn, PE.rat] <;> grind

/-- lib.easing.quart: the exact value of `quartInOut` conforms. -/
theorem exact_quartInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quartInOut" t (quartInOut q) := by
  easing_unfold
  rw [has_lt h.has has_half]
  by_cases hc : q < 1/2
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    refine finish (leaf hH (.mul (.c 8 0) (.pw 4)) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
    simp only [quartInOut, PE.rat, hc, ite_true, ite_false] <;> grind
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    obtain ⟨x, hx, ex⟩ := has_shift h.has has_one le_two_one h.le1
    refine finish (leaf hH (.add (.mul (.neg (.c 8 0)) (.pw 4)) (.c 1 0)) 100 (1 / 10000000000) hx ex (shift_le h.le1 le_two_one) (by decide +kernel)) (by decide +kernel) ?_
    simp only [quartInOut, PE.rat, hc, ite_true, ite_false] <;> grind

/-- lib.easing.quint: the exact value of `quintIn` conforms. -/
theorem exact_quintIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quintIn" t (quintIn q) := by
  easing_unfold
  refine finish (leaf hH (.mul (.mul (.mul (.mul .x .x) .x) .x) .x) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [quintIn, PE.rat] <;> grind

/-- lib.easing.quint: the exact value of `quintOut` conforms. -/
theorem exact_quintOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quintOut" t (quintOut q) := by
  easing_unfold
  obtain ⟨x, hx, ex⟩ := has_shift h.has has_one le_two_one h.le1
  refine finish (leaf hH (.add (.mul (.mul (.mul (.mul .x .x) .x) .x) .x) (.c 1 0)) 100 (1 / 10000000000) hx ex (shift_le h.le1 le_two_one) (by decide +kernel)) (by decide +kernel) ?_
  simp only [quintOut, PE.rat] <;> grind

/-- lib.easing.quint: the exact value of `quintInOut` conforms. -/
theorem exact_quintInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quintInOut" t (quintInOut q) := by
  easing_unfold
  rw [has_lt h.two_mul has_one]
  by_cases hc : 2 * q < 1
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    refine finish (leaf hH (.mul (.mul (.mul (.mul (.mul (.c 5 1) .x) .x) .x) .x) .x) 100 (1 / 10000000000) h.two_mul (err_zero (2 * q)) (Rat.le_trans h.le2 (two_le (by decide))) (by decide +kernel)) (by decide +kernel) ?_
    simp only [quintInOut, PE.rat, hc, ite_true, ite_false] <;> grind
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    obtain ⟨x, hx, ex⟩ := has_shift h.two_mul has_two le_two_two h.le2
    refine finish (leaf hH (.mul (.c 5 1) (.add (.mul (.mul (.mul (.mul .x .x) .x) .x) .x) (.c 2 0))) 1100 (1 / 10000000000) hx ex (shift_le h.le2 le_two_two) (by decide +kernel)) (by decide +kernel) ?_
    simp only [quintInOut, PE.rat, hc, ite_true, ite_false] <;> grind

/-- lib.easing.back: the exact value of `backIn` conforms. -/
theorem exact_backIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "backIn" t (backIn q) := by
  easing_unfold
  refine finish (leaf hH (.mul (.mul .x .x) (.sub (.mul (.add (.c 170158 5) (.c 1 0)) .x) (.c 170158 5))) 100 (1 / 10000000000) h.has (err_zero q) h.le190 (by decide +kernel)) (by decide +kernel) ?_
  simp only [backIn, backS, PE.rat] <;> grind

/-- lib.easing.back: the exact value of `backOut` conforms. -/
theorem exact_backOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "backOut" t (backOut q) := by
  easing_unfold
  obtain ⟨x, hx, ex⟩ := has_shift h.has has_one le_two_one h.le1
  refine finish (leaf hH (.add (.mul (.mul .x .x) (.add (.mul (.add (.c 170158 5) (.c 1 0)) .x) (.c 170158 5))) (.c 1 0)) 100 (1 / 10000000000) hx ex (shift_le h.le1 le_two_one) (by decide +kernel)) (by decide +kernel) ?_
  simp only [backOut, backS, PE.rat] <;> grind

/-- lib.easing.back: the exact value of `backInOut` conforms. -/
theorem exact_backInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "backInOut" t (backInOut q) := by
  easing_unfold
  rw [has_lt h.two_mul has_one]
  by_cases hc : 2 * q < 1
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    refine finish (leaf hH (.mul (.c 5 1) (.mul (.mul .x .x) (.sub (.mul (.add (.mul (.c 170158 5) (.c 1525 3)) (.c 1 0)) .x) (.mul (.c 170158 5) (.c 1525 3))))) 100 (1 / 10000000000) h.two_mul (err_zero (2 * q)) (Rat.le_trans h.le2 (two_le (by decide))) (by decide +kernel)) (by decide +kernel) ?_
    simp only [backInOut, backS, PE.rat, hc, ite_true, ite_false] <;> grind
  · simp only [hc, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false]
    obtain ⟨x, hx, ex⟩ := has_shift h.two_mul has_two le_two_two h.le2
    refine finish (leaf hH (.mul (.c 5 1) (.add (.mul (.mul .x .x) (.add (.mul (.add (.mul (.c 170158 5) (.c 1525 3)) (.c 1 0)) .x) (.mul (.c 170158 5) (.c 1525 3)))) (.c 2 0))) 100 (1 / 10000000000) hx ex (shift_le h.le2 le_two_two) (by decide +kernel)) (by decide +kernel) ?_
    simp only [backInOut, backS, PE.rat, hc, ite_true, ite_false] <;> grind

/-- lib.easing.quart: the exact value of `quartOut` conforms. `1 - t` and `t - 1` are rounded
    separately. -/
theorem exact_quartOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "quartOut" t (quartOut q) := by
  easing_unfold
  obtain ⟨x, hx, ex⟩ := has_shift h.has has_one le_two_one h.le1
  have hn : Has ((litD 1 0).sub t) (rnd (1 - q)) := has_sub has_one h.has (rnd_fin (by
    have b : two 189 + 2 < two 1024 - two 970 := by decide +kernel
    have := h.le1
    simp only [fabs] at *; grind))
  have en : fabs (rnd (1 - q) + (q - 1)) ≤ eps * mag (q - 1) := by
    have a := rnd_err (1 - q)
    have m : mag (1 - q) = mag (q - 1) := by
      simp only [mag]; rw [← fabs_neg, show -(1 - q) = q - 1 by grind]
    rw [m] at a
    rw [show rnd (1 - q) + (q - 1) = rnd (1 - q) - (1 - q) by grind]; exact a
  have l := PE.close (K := 100) (k := 1 / 10000000000) (p := .add (.mul (.pw 3) .nx) (.c 1 0)) hH hx hn ex en
    (mag_le (shift_le h.le1 le_two_one) (by decide +kernel)) (by decide +kernel)
  refine finish l (by decide +kernel) ?_
  simp only [quartOut, PE.rat] <;> grind

end Pkg21StdlibMotion01
end SvelteStdlib
