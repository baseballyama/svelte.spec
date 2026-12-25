/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the exact results that
  sec-easing-sine-expo-circ states, and the arguments for which the circular functions return NaN.
  The theorems are about `reference`; `same_*` of Pkg21StdlibMotion01Conform.lean transports them to
  `table`.
-/
import SvelteStdlib.Pkg21StdlibMotion01Bounce

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### Exact values -/

/-- lib.easing.expo: `expoIn(0)` and `expoInOut(0)` are exactly 0 (the argument itself, also `-0`), and
    `expoOut(1)` and `expoInOut(1)` are exactly 1, whatever `**` returns. -/
theorem expo_exact (H : Host) (s : Bool) :
    run H reference "expoIn" (.zero s) = .zero s ∧ run H reference "expoInOut" (.zero s) = .zero s ∧
    run H reference "expoOut" (.num 1) = .num 1 ∧ run H reference "expoInOut" (.num 1) = .num 1 := by
  have z : (Dbl.zero s).seq (.zero false) = true := by cases s <;> decide +kernel
  have o : (Dbl.num 1).seq (.num 1) = true := by decide +kernel
  have oz : (Dbl.num 1).seq (.zero false) = false := by decide +kernel
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [run, callFn, reference, evalBody, Ex.eval, Cnd.eval, Env.get, lit_zero, lit_one, z, o, oz]

/-- What ECMA-262 says of `Math.cos` at the two arguments that matter: 1 for a zero (exactly), and an
    approximation of the cosine of the double `Math.PI * 0.5`, which is 6.1e-17, that is off by less
    than 9e-15. (lib.easing.sine) -/
structure CosValues (H : Host) : Prop where
  zero : ∀ s, H.cos (.zero s) = .num 1
  halfPi : (H.cos (.num (piD.val / 2))).fin = true ∧ fabs (H.cos (.num (piD.val / 2))).val < 1 / 110000000000000

/-- lib.easing.sine: `sineIn(0)` is exactly 0 and `sineIn(1)` exactly 1, although `Math.cos(PI * 0.5)`
    is not 0. -/
theorem sineIn_exact (H : Host) (h : CosValues H) (s : Bool) :
    run H reference "sineIn" (.zero s) = .zero false ∧ run H reference "sineIn" (.num 1) = .num 1 := by
  have l14 : ∃ e, litD 1 14 = .num e ∧ 1 / 110000000000000 < e ∧ e < 1 := ⟨(litD 1 14).val, by decide +kernel⟩
  obtain ⟨e, he, e1, e2⟩ := l14
  constructor
  · have a : ((Dbl.zero s).mul piD).mul (litD 5 1) = .zero s := by cases s <;> decide +kernel
    have b : ((Dbl.num 1).sub (.num 1)) = .zero false := by decide +kernel
    have c : (Dbl.num 1).abs.lt (.num e) = false := by
      have : fabs (1 : Rat) = 1 := by decide +kernel
      simp [Dbl.abs, Dbl.lt, Dbl.val, this]; grind
    simp [run, callFn, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Host.fn, a, h.zero, he, lit_one, b, c]
  · have a : ((Dbl.num 1).mul piD).mul (litD 5 1) = .num (piD.val / 2) := by decide +kernel
    obtain ⟨h1, h2⟩ := h.halfPi
    have c : (H.cos (.num (piD.val / 2))).abs.lt (.num e) = true := by
      generalize H.cos (.num (piD.val / 2)) = d at *
      cases d with
      | nan => simp [Dbl.fin] at h1
      | inf s => simp [Dbl.fin] at h1
      | zero s => simp [Dbl.abs, Dbl.lt, Dbl.val]; grind
      | num q => simp [Dbl.abs, Dbl.lt, Dbl.val] at *; grind
    simp [run, callFn, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Host.fn, a, he, lit_one, c]

/-! ### NaN of the circular functions -/

/-- `Math.sqrt` returns NaN exactly for NaN and the numbers below 0, `-Infinity` included (ECMA-262,
    Math.sqrt; `-0` is not below 0). (lib.easing.circ) -/
def SqrtNaN (H : Host) : Prop := ∀ x : Dbl, H.sqrt x = .nan ↔ x = .nan ∨ x.lt (.zero false) = true

theorem toDbl_ne_nan (s : Bool) (q : Rat) : toDbl s q ≠ .nan := by
  simp only [toDbl]; split <;> (try split) <;> simp

theorem add_num_nan (a : Dbl) (k : Rat) : a.add (.num k) = .nan ↔ a = .nan := by
  cases a <;> simp [Dbl.add, toDbl_ne_nan]
theorem sub_num_nan (a : Dbl) (k : Rat) : a.sub (.num k) = .nan ↔ a = .nan := add_num_nan a _
theorem num_sub_nan (a : Dbl) (k : Rat) : (Dbl.num k).sub a = .nan ↔ a = .nan := by
  cases a <;> simp [Dbl.sub, Dbl.neg, Dbl.add, toDbl_ne_nan]
theorem num_mul_nan (a : Dbl) (k : Rat) : (Dbl.num k).mul a = .nan ↔ a = .nan := by
  cases a <;> simp [Dbl.mul, toDbl_ne_nan]

theorem num_lt (a b : Rat) : (Dbl.num a).lt (.num b) = true ↔ a < b := by
  rw [show (Dbl.num a).lt (.num b) = decide (a < b) from rfl, decide_eq_true_eq]

theorem toDbl_lt_zero (s : Bool) (q : Rat) : (toDbl s q).lt (.zero false) = true ↔ rnd q < 0 := by
  simp only [toDbl]
  split
  · rename_i h; rw [h]; simp [Dbl.lt, Dbl.val]
  · split
    · simp [Dbl.lt]
    · rw [show (Dbl.num (rnd q)).lt (.zero false) = decide (rnd q < 0) from rfl, decide_eq_true_eq]

/-- A double above 1 is at least `1 + 2 ** -52`. -/
theorem above_one {q : Rat} (hq : Grid q) (h : 1 < q) : 1 + two (-52) ≤ q := by
  obtain ⟨n, hn⟩ := grid_multiple hq (-52) (.inl (by
    have := le_fabs q
    rw [show two (-52 + 52) = 1 from two_zero]; grind))
  have hu := two_pos (-52)
  have e1 : (1 : Rat) = ((2 ^ 52 : Int) : Rat) * two (-52) := by decide +kernel
  have e2 : 1 + two (-52) = ((2 ^ 52 + 1 : Int) : Rat) * two (-52) := by decide +kernel
  rw [hn, e1] at h
  have h2 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hu))
  rw [hn, e2]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)

/-- A double above 2 is at least `2 + 2 ** -51`. -/
theorem above_two {q : Rat} (hq : Grid q) (h : 2 < q) : 2 + two (-51) ≤ q := by
  obtain ⟨n, hn⟩ := grid_multiple hq (-51) (.inl (by
    have := le_fabs q
    rw [show two (-51 + 52) = 2 from two_one]; grind))
  have hu := two_pos (-51)
  have e1 : (2 : Rat) = ((2 ^ 52 : Int) : Rat) * two (-51) := by decide +kernel
  have e2 : 2 + two (-51) = ((2 ^ 52 + 1 : Int) : Rat) * two (-51) := by decide +kernel
  rw [hn, e1] at h
  have h2 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hu))
  rw [hn, e2]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)

/-- `1 - x * x` is NaN or negative exactly when `x` is NaN or outside the interval from -1 to 1. -/
theorem circ_arg (x : Dbl) (hx : IsDbl x) :
    ((Dbl.num 1).sub (x.mul x) = .nan ∨ ((Dbl.num 1).sub (x.mul x)).lt (.zero false) = true) ↔
      x = .nan ∨ x.lt (.num (-1)) = true ∨ (Dbl.num 1).lt x = true := by
  cases x with
  | nan => simp [Dbl.mul, Dbl.sub, Dbl.neg, Dbl.add]
  | inf s => cases s <;> simp [Dbl.mul, Dbl.isNeg, Dbl.sub, Dbl.neg, Dbl.add, Dbl.lt]
  | zero s => cases s <;> decide +kernel
  | num q =>
    obtain ⟨_, hq, hq1⟩ := hx
    have key : (Dbl.num 1).sub ((Dbl.num q).mul (.num q)) ≠ .nan ∧
        (((Dbl.num 1).sub ((Dbl.num q).mul (.num q))).lt (.zero false) = true ↔ 1 < fabs q) := by
      have sq : q * q = fabs q * fabs q := by simp only [fabs]; split <;> grind
      by_cases h : 1 < fabs q
      · -- the square is at least 1 + 2 ** -51
        have a := above_one (grid_abs hq) h
        have b := mul_le_mul' a a (by decide +kernel) (by grind)
        have g : Grid (1 + two (-51)) := ⟨2 ^ 51 + 1, -51, by decide, by decide, by decide +kernel⟩
        have c : 1 + two (-51) ≤ q * q := by
          rw [sq]; exact Rat.le_trans (by decide +kernel) b
        have p := rnd_ge g c
        have pp := two_pos (-51)
        rw [mul_num (show 1/2 ≤ q * q by grind)]
        split
        · simp [Dbl.sub, Dbl.neg, Dbl.add, Dbl.lt, h]
        · have g2 : Grid (-two (-51)) := ⟨-1, -51, by decide, by decide, by decide +kernel⟩
          have r := rnd_le g2 (show 1 + -rnd (q * q) ≤ -two (-51) by grind)
          have e : (Dbl.num 1).sub (.num (rnd (q * q))) = toDbl ((Dbl.num 1).isNeg && (Dbl.num (-rnd (q * q))).isNeg)
              (1 + -rnd (q * q)) := rfl
          rw [e, toDbl_lt_zero]
          exact ⟨toDbl_ne_nan _ _, by constructor <;> intro <;> grind⟩
      · have b := mul_le_mul' (show fabs q ≤ 1 by grind) (show fabs q ≤ 1 by grind) (fabs_nonneg q) (by decide)
        rw [← sq] at b
        have p0 : 0 ≤ q * q := by rw [sq]; exact Rat.mul_nonneg (fabs_nonneg _) (fabs_nonneg _)
        have g0 : Grid 0 := grid_nat 0 (by decide)
        have p := rnd_le grid_one (show q * q ≤ 1 by grind)
        have p' := rnd_ge g0 p0
        have m := has_mul (has_num q) (has_num q) (by
          have : (2 : Rat) < two 1024 := by decide +kernel
          simp only [fabs]; grind)
        generalize (Dbl.num q).mul (.num q) = d at *
        obtain ⟨m1, m2⟩ := m
        have r := rnd_ge g0 (show 0 ≤ 1 + -rnd (q * q) by grind)
        have r2 := rnd_ge g0 (show 0 ≤ 1 + -(0 : Rat) by decide +kernel)
        cases d with
        | nan => simp [Dbl.fin] at m1
        | inf s => simp [Dbl.fin] at m1
        | zero s =>
          have e : (Dbl.num 1).sub (.zero s) = toDbl ((Dbl.num 1).isNeg && (Dbl.zero s).neg.isNeg) (1 + 0) := by
            cases s <;> rfl
          rw [e, toDbl_lt_zero]
          have r3 := rnd_ge g0 (show 0 ≤ 1 + (0 : Rat) by decide +kernel)
          exact ⟨toDbl_ne_nan _ _, by constructor <;> intro <;> grind⟩
        | num z =>
          have e : (Dbl.num 1).sub (.num z) = toDbl ((Dbl.num 1).isNeg && (Dbl.num (-z)).isNeg) (1 + -z) := rfl
          have m2 : z = rnd (q * q) := m2
          rw [e, toDbl_lt_zero, m2]
          exact ⟨toDbl_ne_nan _ _, by constructor <;> intro <;> grind⟩
    rw [num_lt, num_lt, key.2]
    simp only [key.1, false_or, reduceCtorEq]
    simp only [fabs]; grind

/-- The square root of `1 - x * x`. -/
theorem circ_sqrt {H : Host} (hs : SqrtNaN H) (x : Dbl) (hx : IsDbl x) :
    H.sqrt ((Dbl.num 1).sub (x.mul x)) = .nan ↔ x = .nan ∨ x.lt (.num (-1)) = true ∨ (Dbl.num 1).lt x = true := by
  rw [hs, circ_arg x hx]

/-- lib.easing.circ: `circIn(t)` is NaN exactly when `t` is NaN, below -1 or above 1: exactly where the
    exact value of `1 - t * t` is negative. -/
theorem circIn_nan (H : Host) (hs : SqrtNaN H) (t : Dbl) (ht : IsDbl t) :
    run H reference "circIn" t = .nan ↔ t = .nan ∨ t.lt (.num (-1)) = true ∨ (Dbl.num 1).lt t = true := by
  have e : run H reference "circIn" t = (Dbl.num 1).sub (H.sqrt ((Dbl.num 1).sub (t.mul t))) := by
    simp [run, callFn, reference, evalBody, Ex.eval, Env.get, Host.fn, lit_one]
  rw [e, num_sub_nan, circ_sqrt hs t ht]

theorem half_ulp : Grid (-two (-53)) := ⟨-1, -53, by decide, by decide, by decide +kernel⟩

/-- `t - 1` is below -1 exactly when `t` is below `-2 ** -53`. -/
theorem pred_lt {q : Rat} : rnd (q + -1) < -1 ↔ q < -two (-53) := by
  have hu := two_pos (-53)
  have g1 : Grid (-1) := grid_neg grid_one
  have e : two (-52) = 2 * two (-53) := by decide +kernel
  constructor
  · intro h
    by_cases c : q < -two (-53)
    · exact c
    exfalso
    by_cases d : q = -two (-53)
    · subst d
      have : ¬ rnd (-two (-53) + -1) < -1 := by decide +kernel
      exact this h
    · -- no double lies strictly between -1 - 2 ** -52 and -1
      have a := rnd_nearest (q + -1) g1
      have lo : -1 - two (-52) < rnd (q + -1) := by rw [e]; simp only [fabs] at a; grind
      obtain ⟨n, hn⟩ := grid_multiple (rnd_grid (q + -1)) (-52) (.inl (by
        rw [show two (-52 + 52) = 1 from two_zero]
        have := neg_le_fabs (rnd (q + -1)); grind))
      have e1 : (-1 : Rat) = ((-2 ^ 52 : Int) : Rat) * two (-52) := by decide +kernel
      have e2 : -1 - two (-52) = ((-2 ^ 52 - 1 : Int) : Rat) * two (-52) := by decide +kernel
      have hp := Rat.le_of_lt (two_pos (-52))
      rw [hn, e1] at h
      rw [hn, e2] at lo
      have x1 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h hp)
      have x2 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right lo hp)
      omega
  · intro h
    have g : Grid (-1 - two (-52)) := ⟨-(2 ^ 52 + 1), -52, by decide, by decide, by decide +kernel⟩
    have a := rnd_nearest (q + -1) g
    have b := rnd_le g1 (show q + -1 ≤ -1 by grind)
    rw [e] at a
    simp only [fabs] at a; grind

/-- lib.easing.circ: `circOut(t)` is NaN exactly when `t` is NaN, above 2, or below `-2 ** -53`. For the
    doubles from `-2 ** -53` to 0 the exact value of `1 - f * f` is negative, but `f = t - 1` rounds to
    -1, so the formula evaluated in Number arithmetic, which is what the requirement means
    (sec-stdlib-motion-conventions), takes the square root of 0. -/
theorem circOut_nan (H : Host) (hs : SqrtNaN H) (t : Dbl) (ht : IsDbl t) :
    run H reference "circOut" t = .nan ↔ t = .nan ∨ t.lt (.num (-two (-53))) = true ∨ (Dbl.num 2).lt t = true := by
  have e : run H reference "circOut" t = H.sqrt ((Dbl.num 1).sub ((t.sub (.num 1)).mul (t.sub (.num 1)))) := by
    simp [run, callFn, reference, evalBody, Ex.eval, Env.get, Host.fn, lit_one]
  rw [e, circ_sqrt hs _ (isDbl_sub _ _), sub_num_nan]
  cases t with
  | nan => simp
  | inf s => cases s <;> decide +kernel
  | zero s => cases s <;> decide +kernel
  | num q =>
    obtain ⟨_, hq, hq1⟩ := ht
    have m := grid_le_max hq (by have := le_fabs q; grind)
    have m' := grid_le_max (grid_neg hq) (by have := neg_le_fabs q; grind)
    have e1 : maxD = two 1024 - 2 * two 970 := by decide +kernel
    have e2 : 2 < two 970 := by decide +kernel
    have e3 : 4 * two 970 < two 1024 := by decide +kernel
    have a := has_add (has_num q) (has_num (-1)) (rnd_fin (by simp only [fabs]; grind))
    have a : Has ((Dbl.num q).sub (.num 1)) (rnd (q + -1)) := a
    have l : ∀ d, Has d (rnd (q + -1)) → (d.lt (.num (-1)) = true ↔ rnd (q + -1) < -1) ∧
        ((Dbl.num 1).lt d = true ↔ 1 < rnd (q + -1)) := by
      intro d ⟨h1, h2⟩
      cases d <;> first | (simp [Dbl.fin] at h1; done) | (simp only [Dbl.lt, decide_eq_true_eq, ← h2]; exact ⟨Iff.rfl, Iff.rfl⟩)
    obtain ⟨l1, l2⟩ := l _ a
    have up : 1 < rnd (q + -1) ↔ 2 < q := by
      constructor
      · intro h
        by_cases c : 2 < q
        · exact c
        · have := rnd_le grid_one (show q + -1 ≤ 1 by grind); grind
      · intro h
        have b := above_two hq h
        have g : Grid (1 + two (-51)) := ⟨2 ^ 51 + 1, -51, by decide, by decide, by decide +kernel⟩
        have := rnd_ge g (show 1 + two (-51) ≤ q + -1 by grind)
        have := two_pos (-51)
        grind
    rw [l1, l2, pred_lt, up, num_lt, num_lt]

/-- lib.easing.circ: `circInOut(t)` is NaN exactly when `t` is NaN, below -0.5 or above 1.5. -/
theorem circInOut_nan (H : Host) (hs : SqrtNaN H) (t : Dbl) (ht : IsDbl t) :
    run H reference "circInOut" t = .nan ↔ t = .nan ∨ t.lt (.num (-1/2)) = true ∨ (Dbl.num (3/2)).lt t = true := by
  have hm : (Dbl.num (1/2)).neg = .num (-(1/2)) := rfl
  have e : run H reference "circInOut" t =
      if ((Dbl.num 2).mul t).lt (.num 1) = true then
        (Dbl.num (-(1/2))).mul ((H.sqrt ((Dbl.num 1).sub (((Dbl.num 2).mul t).mul ((Dbl.num 2).mul t)))).sub (.num 1))
      else (Dbl.num (1/2)).mul ((H.sqrt ((Dbl.num 1).sub ((((Dbl.num 2).mul t).sub (.num 2)).mul (((Dbl.num 2).mul t).sub (.num 2))))).add (.num 1)) := by
    simp [run, callFn, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Host.fn, lit_one, lit_two, lit_half,
      Dbl.mul_comm t (.num 2), hm]
  have full : run H reference "circInOut" t = .nan ↔
      if ((Dbl.num 2).mul t).lt (.num 1) = true then
        (Dbl.num 2).mul t = .nan ∨ ((Dbl.num 2).mul t).lt (.num (-1)) = true ∨ (Dbl.num 1).lt ((Dbl.num 2).mul t) = true
      else (Dbl.num 2).mul t = .nan ∨ (((Dbl.num 2).mul t).sub (.num 2)).lt (.num (-1)) = true ∨
        (Dbl.num 1).lt (((Dbl.num 2).mul t).sub (.num 2)) = true := by
    rw [e]
    split
    · rw [num_mul_nan, sub_num_nan, circ_sqrt hs _ (isDbl_mul _ _)]
    · rw [num_mul_nan, add_num_nan, circ_sqrt hs _ (isDbl_sub _ _), sub_num_nan]
  rw [full]
  cases t with
  | nan => simp [Dbl.mul]
  | inf s => cases s <;> decide +kernel
  | zero s => cases s <;> decide +kernel
  | num q =>
    obtain ⟨h0, hq, hq1⟩ := ht
    have b1 : (4 : Rat) < two 1024 := by decide +kernel
    have m : (Dbl.num 2).mul (.num q) = if two 1024 ≤ fabs (2 * q) then .inf (decide (2 * q < 0)) else .num (2 * q) := by
      have x : (Dbl.num 2).mul (.num q) = toDbl ((Dbl.num 2).isNeg ^^ (Dbl.num q).isNeg) (2 * q) := rfl
      rw [x, toDbl, rnd_fix (grid_two hq), ite_eq_right (by grind)]
    rw [m]
    by_cases c : two 1024 ≤ fabs (2 * q)
    · rw [ite_eq_left c]
      by_cases d : 2 * q < 0
      · have : q < -1/2 := by simp only [fabs] at c; grind
        simp [d, Dbl.lt, Dbl.val, this]
      · have : 3/2 < q := by simp only [fabs] at c; grind
        simp [d, Dbl.lt, Dbl.val, Dbl.sub, Dbl.neg, Dbl.add, this]
    · rw [ite_eq_right c]
      by_cases d : 2 * q < 1
      · simp [d, Dbl.lt, Dbl.val]; grind
      · have hfin : fabs (rnd (2 * q + -2)) < two 1024 := by
          have m1 := grid_le_max (grid_two hq) (by have := le_fabs (2 * q); grind)
          have e1 : maxD = two 1024 - 2 * two 970 := by decide +kernel
          have e2 : 2 < two 970 := by decide +kernel
          have e3 : 4 * two 970 < two 1024 := by decide +kernel
          exact rnd_fin (by simp only [fabs]; grind)
        have a := has_add (has_num (2 * q)) (has_num (-2)) hfin
        have a : Has ((Dbl.num (2 * q)).sub (.num 2)) (rnd (2 * q + -2)) := a
        have l : ∀ d, Has d (rnd (2 * q + -2)) → (d.lt (.num (-1)) = true ↔ rnd (2 * q + -2) < -1) ∧
            ((Dbl.num 1).lt d = true ↔ 1 < rnd (2 * q + -2)) := by
          intro d ⟨h1, h2⟩
          cases d <;> first | (simp [Dbl.fin] at h1; done) | (simp only [Dbl.lt, decide_eq_true_eq, ← h2]; exact ⟨Iff.rfl, Iff.rfl⟩)
        obtain ⟨l1, l2⟩ := l _ a
        have lo := rnd_ge (grid_neg grid_one) (show -1 ≤ 2 * q + -2 by grind)
        have up : 1 < rnd (2 * q + -2) ↔ 3/2 < q := by
          constructor
          · intro h
            by_cases c : 3/2 < q
            · exact c
            · have := rnd_le grid_one (show 2 * q + -2 ≤ 1 by grind); grind
          · intro h
            -- 2 q is a multiple of 2 ** -51 above 3
            obtain ⟨n, hn⟩ := grid_multiple (grid_two hq) (-51) (.inl (by
              have := le_fabs (2 * q)
              rw [show two (-51 + 52) = 2 from two_one]; grind))
            have hu := two_pos (-51)
            have e1 : (3 : Rat) = ((3 * 2 ^ 51 : Int) : Rat) * two (-51) := by decide +kernel
            have e2 : 3 + two (-51) = ((3 * 2 ^ 51 + 1 : Int) : Rat) * two (-51) := by decide +kernel
            have h3 : (3 : Rat) < 2 * q := by grind
            rw [hn, e1] at h3
            have h2 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h3 (Rat.le_of_lt hu))
            have h4 : 3 + two (-51) ≤ 2 * q := by
              rw [hn, e2]
              exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)
            have g : Grid (1 + two (-51)) := ⟨2 ^ 51 + 1, -51, by decide, by decide, by decide +kernel⟩
            have := rnd_ge g (show 1 + two (-51) ≤ 2 * q + -2 by grind)
            grind
        have nd : (Dbl.num (2 * q)).lt (.num 1) = false := by simp [Dbl.lt, Dbl.val]; grind
        simp only [nd, Bool.false_eq_true, ite_false]
        rw [l1, l2, up, num_lt, num_lt]
        simp; grind

end Pkg21StdlibMotion01
end SvelteStdlib
