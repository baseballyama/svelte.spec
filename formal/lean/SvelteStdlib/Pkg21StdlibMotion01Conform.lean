/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the functions of the reference
  implementation (`reference`) return conforming results of the tables of sec-svelte-easing
  (`table`), for every Number `t`, NaN, the infinities, the zeros and the subnormal numbers
  included.

  The two transcriptions differ: the reference assigns to its parameter (`t *= 2`, `--t`,
  `t /= 0.5`), and it computes `10.8 * t * t` where the table has `10.8 * t2` and
  `2 * t - 1 + 1` where it has `2 * t`. The last two change the rounding.
-/
import SvelteStdlib.Pkg21StdlibMotion01Tables

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### Number arithmetic -/

theorem lit_half : litD 5 1 = .num (1/2) := by decide +kernel
theorem lit_two : litD 2 0 = .num 2 := by decide +kernel
theorem lit_one : litD 1 0 = .num 1 := by decide +kernel
theorem lit_zero : litD 0 0 = .zero false := by decide +kernel

theorem Dbl.mul_comm (a b : Dbl) : a.mul b = b.mul a := by
  cases a <;> cases b <;> simp [Dbl.mul, Dbl.isNeg, Bool.xor_comm, Rat.mul_comm]

/-- Division by 0.5 is multiplication by 2, for every Number. -/
theorem Dbl.div_half (t : Dbl) : t.div (litD 5 1) = (litD 2 0).mul t := by
  rw [lit_half, lit_two]
  have h1 : ¬ ((1:Rat)/2 < 0) := by decide +kernel
  have h2 : ¬ ((2:Rat) < 0) := by decide +kernel
  have h3 : ∀ q : Rat, q / (1/2) = 2 * q := by intro q; grind
  have h4 : (0 : Rat) * 2 = 0 := by decide +kernel
  cases t <;> simp [Dbl.mul, Dbl.div, Dbl.isNeg, Dbl.val, h1, h2, h3, Bool.xor_comm]

/-! ### The families whose results are equal -/

/-- Evaluation of the bodies of a table entry and of a reference function. -/
macro "easing_eval" : tactic => `(tactic|
  simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get])

theorem same_linear (H : Host) (t : Dbl) : run H reference "linear" t = run H table "linear" t := by easing_eval
theorem same_quadIn (H : Host) (t : Dbl) : run H reference "quadIn" t = run H table "quadIn" t := by easing_eval
theorem same_quadOut (H : Host) (t : Dbl) : run H reference "quadOut" t = run H table "quadOut" t := by easing_eval
theorem same_quadInOut (H : Host) (t : Dbl) : run H reference "quadInOut" t = run H table "quadInOut" t := by
  simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Dbl.div_half]
theorem same_cubicIn (H : Host) (t : Dbl) : run H reference "cubicIn" t = run H table "cubicIn" t := by easing_eval
theorem same_cubicOut (H : Host) (t : Dbl) : run H reference "cubicOut" t = run H table "cubicOut" t := by easing_eval
theorem same_cubicInOut (H : Host) (t : Dbl) : run H reference "cubicInOut" t = run H table "cubicInOut" t := by easing_eval
theorem same_quartIn (H : Host) (t : Dbl) : run H reference "quartIn" t = run H table "quartIn" t := by easing_eval
theorem same_quartOut (H : Host) (t : Dbl) : run H reference "quartOut" t = run H table "quartOut" t := by easing_eval
theorem same_quartInOut (H : Host) (t : Dbl) : run H reference "quartInOut" t = run H table "quartInOut" t := by easing_eval
theorem same_quintIn (H : Host) (t : Dbl) : run H reference "quintIn" t = run H table "quintIn" t := by easing_eval
theorem same_quintOut (H : Host) (t : Dbl) : run H reference "quintOut" t = run H table "quintOut" t := by easing_eval
theorem same_quintInOut (H : Host) (t : Dbl) : run H reference "quintInOut" t = run H table "quintInOut" t := by
  simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Dbl.mul_comm t (litD 2 0)]
theorem same_sineIn (H : Host) (t : Dbl) : run H reference "sineIn" t = run H table "sineIn" t := by easing_eval
theorem same_sineOut (H : Host) (t : Dbl) : run H reference "sineOut" t = run H table "sineOut" t := by easing_eval
theorem same_sineInOut (H : Host) (t : Dbl) : run H reference "sineInOut" t = run H table "sineInOut" t := by easing_eval
theorem same_expoIn (H : Host) (t : Dbl) : run H reference "expoIn" t = run H table "expoIn" t := by easing_eval
theorem same_expoOut (H : Host) (t : Dbl) : run H reference "expoOut" t = run H table "expoOut" t := by easing_eval
theorem same_expoInOut (H : Host) (t : Dbl) : run H reference "expoInOut" t = run H table "expoInOut" t := by
  by_cases h : t.seq (litD 0 0) = true <;>
    simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, h, Dbl.mul_comm t (litD 20 0)]
theorem same_circIn (H : Host) (t : Dbl) : run H reference "circIn" t = run H table "circIn" t := by easing_eval
theorem same_circOut (H : Host) (t : Dbl) : run H reference "circOut" t = run H table "circOut" t := by easing_eval
theorem same_circInOut (H : Host) (t : Dbl) : run H reference "circInOut" t = run H table "circInOut" t := by
  simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Dbl.mul_comm t (litD 2 0)]
theorem same_backIn (H : Host) (t : Dbl) : run H reference "backIn" t = run H table "backIn" t := by easing_eval
theorem same_backOut (H : Host) (t : Dbl) : run H reference "backOut" t = run H table "backOut" t := by easing_eval
theorem same_backInOut (H : Host) (t : Dbl) : run H reference "backInOut" t = run H table "backInOut" t := by
  simp [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Dbl.mul_comm t (litD 2 0)]
theorem same_elasticIn (H : Host) (t : Dbl) : run H reference "elasticIn" t = run H table "elasticIn" t := by easing_eval
theorem same_elasticOut (H : Host) (t : Dbl) : run H reference "elasticOut" t = run H table "elasticOut" t := by easing_eval

/-! ### Finite results -/

/-- `d` is a finite Number with the value `r` (sec-stdlib-motion-conventions). -/
def Has (d : Dbl) (r : Rat) : Prop := d.fin = true ∧ d.val = r

theorem has_num (q : Rat) : Has (.num q) q := ⟨rfl, rfl⟩
theorem has_zero (s : Bool) : Has (.zero s) 0 := ⟨rfl, rfl⟩

/-- The largest double. (sec-stdlib-motion-conventions) -/
def maxD : Rat := two 1024 - two 971

theorem maxD_grid : Grid maxD := ⟨2 ^ 53 - 1, 971, by decide, by decide, by decide +kernel⟩

theorem grid_neg {d : Rat} (h : Grid d) : Grid (-d) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := h
  exact ⟨-m, e, by omega, h2, by rw [Rat.intCast_neg]; grind⟩

/-- A double is at most `maxD`. -/
theorem grid_le_max {d : Rat} (hd : Grid d) (h : d < two 1024) : d ≤ maxD := by
  by_cases h1 : two (971 + 52) ≤ fabs d
  · obtain ⟨n, hn⟩ := grid_multiple hd 971 (.inl h1)
    have e1 : two 1024 = (((2 ^ 53 : Nat) : Int) : Rat) * two 971 := by decide +kernel
    have e2 : maxD = (((2 ^ 53 - 1 : Nat) : Int) : Rat) * two 971 := by decide +kernel
    have hu := two_pos 971
    rw [hn, e1] at h
    have h2 : n < ((2 ^ 53 : Nat) : Int) := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hu))
    have h3 : (n : Rat) ≤ (((2 ^ 53 - 1 : Nat) : Int) : Rat) := Rat.intCast_le_intCast.mpr (by omega)
    rw [hn, e2]
    exact Rat.mul_le_mul_of_nonneg_right h3 (Rat.le_of_lt hu)
  · have e : two (971 + 52) ≤ maxD := by decide +kernel
    have := le_fabs d
    grind

theorem grid_abs {d : Rat} (hd : Grid d) : Grid (fabs d) := by
  simp only [fabs]; split
  · exact grid_neg hd
  · exact hd

/-- A number below the midpoint after the largest double does not overflow. -/
theorem rnd_fin {q : Rat} (h : fabs q < two 1024 - two 970) : fabs (rnd q) < two 1024 := by
  have a := rnd_nearest q maxD_grid
  have b := rnd_nearest q (grid_neg maxD_grid)
  have e : maxD = two 1024 - 2 * two 970 := by decide +kernel
  have p := two_pos 970
  have p2 : 4 * two 970 < two 1024 := by decide +kernel
  rw [e] at a b
  generalize two 970 = u at *
  generalize two 1024 = M at *
  generalize rnd q = r at *
  simp only [fabs] at *
  grind

theorem toDbl_has (s : Bool) {q : Rat} (h : fabs (rnd q) < two 1024) : Has (toDbl s q) (rnd q) := by
  simp only [toDbl]
  split
  · rename_i h0; rw [h0]; exact has_zero s
  · split
    · grind
    · exact has_num _

/-- The Number for a rational number of at least 1/2: the sign of a zero plays no part. -/
theorem toDbl_pos (s : Bool) {q : Rat} (h : 1/2 ≤ q) :
    1/2 ≤ rnd q ∧ toDbl s q = if two 1024 ≤ rnd q then .inf false else .num (rnd q) := by
  have g : Grid (1/2) := ⟨1, -1, by decide, by decide, by decide +kernel⟩
  have h1 := rnd_ge g h
  refine ⟨h1, ?_⟩
  have h2 : ¬ rnd q = 0 := by grind
  have h3 : ¬ rnd q < 0 := by grind
  simp [toDbl, h2, h3, fabs]

theorem has_add {a b : Dbl} {x y : Rat} (ha : Has a x) (hb : Has b y) (h : fabs (rnd (x + y)) < two 1024) :
    Has (a.add b) (rnd (x + y)) := by
  obtain ⟨h1, rfl⟩ := ha; obtain ⟨h2, rfl⟩ := hb
  cases a <;> cases b <;> first | (simp [Dbl.fin] at h1 h2; done) | exact toDbl_has _ h

theorem has_neg {a : Dbl} {x : Rat} (ha : Has a x) : Has a.neg (-x) := by
  obtain ⟨h1, rfl⟩ := ha
  cases a <;> first | (simp [Dbl.fin] at h1; done) | simp [Has, Dbl.neg, Dbl.fin, Dbl.val]

theorem has_sub {a b : Dbl} {x y : Rat} (ha : Has a x) (hb : Has b y) (h : fabs (rnd (x - y)) < two 1024) :
    Has (a.sub b) (rnd (x - y)) := by
  rw [Rat.sub_eq_add_neg] at *
  exact has_add ha (has_neg hb) h

theorem has_mul {a b : Dbl} {x y : Rat} (ha : Has a x) (hb : Has b y) (h : fabs (rnd (x * y)) < two 1024) :
    Has (a.mul b) (rnd (x * y)) := by
  obtain ⟨h1, rfl⟩ := ha; obtain ⟨h2, rfl⟩ := hb
  cases a <;> cases b <;> first | (simp [Dbl.fin] at h1 h2; done) | exact toDbl_has _ h

theorem isDbl_toDbl (s : Bool) (q : Rat) : IsDbl (toDbl s q) := by
  simp only [toDbl]
  split
  · trivial
  · split
    · trivial
    · exact ⟨by assumption, rnd_grid q, by grind⟩

theorem isDbl_add (a b : Dbl) : IsDbl (a.add b) := by
  cases a <;> cases b <;> simp only [Dbl.add] <;> (try split) <;> first | trivial | exact isDbl_toDbl _ _
theorem isDbl_mul (a b : Dbl) : IsDbl (a.mul b) := by
  cases a <;> cases b <;> simp only [Dbl.mul] <;> first | trivial | exact isDbl_toDbl _ _

theorem isDbl_val {d : Dbl} (h : IsDbl d) : Grid d.val ∧ fabs d.val < two 1024 := by
  have g0 : Grid 0 := ⟨0, 0, by decide, by decide, by decide +kernel⟩
  have p := two_pos 1024
  cases d <;> first | exact ⟨h.2.1, h.2.2⟩ | exact ⟨g0, by simp only [Dbl.val, fabs]; grind⟩

/-! ### Results that differ by a rounding -/

/-- Equal, or both finite and closer than `k` times the larger of 1 and the magnitude of `v`
    (sec-stdlib-motion-conventions). -/
def Within (k : Rat) (r v : Dbl) : Prop :=
  r = v ∨ r.fin = true ∧ v.fin = true ∧ fabs (r.val - v.val) ≤ k * mag v.val

theorem Within.conforms {k : Rat} {r v : Dbl} (hk : k ≤ 1 / 1000000000) (h : Within k r v) : Conforms r v := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .of_eq h
  · have := Rat.mul_le_mul_of_nonneg_right hk (Rat.le_trans (by decide) (mag_one v.val))
    cases v <;> first | (simp [Dbl.fin] at h2; done) | exact ⟨h1, Rat.le_trans h3 this⟩

/-! ### `elasticInOut`: `2 * t - 1 + 1` for `2 * t` -/

/-- `Math.sin` of a finite Number is finite and between -1 and 1 (ECMA-262, Math.sin, with the
    mathematical range of the sine). (lib.easing.elastic) -/
def SinRange (H : Host) : Prop := ∀ x : Dbl, x.fin = true → (H.sin x).fin = true ∧ fabs (H.sin x).val ≤ 1

/-- `2 ** q` for `q <= -100` is a finite Number of at most 1e-10 (the exact value is below 1e-30).
    (lib.easing.elastic) -/
def PowSmall (H : Host) : Prop :=
  ∀ q : Rat, q ≤ -100 → (H.pow (.num 2) (.num q)).fin = true ∧ fabs (H.pow (.num 2) (.num q)).val ≤ 1 / 10000000000

theorem grid_two {q : Rat} (h : Grid q) : Grid (2 * q) := by
  obtain ⟨m, e, h1, h2, rfl⟩ := h
  exact ⟨m, e + 1, h1, by omega, by rw [two_add, two_one]; grind⟩

/-- `v - 1` is exact for a double `v` from 1 to 2 ** 53. -/
theorem grid_pred {v : Rat} (hv : Grid v) (h1 : 1 ≤ v) (h2 : v ≤ two 53) : Grid (v - 1) := by
  obtain ⟨m, e, hm, he, rfl⟩ := hv
  have hp := two_pos e
  have m0 : 0 < m := by
    rcases Int.lt_or_le 0 m with h | h
    · exact h
    · have a : (m : Rat) ≤ ((0 : Int) : Rat) := Rat.intCast_le_intCast.mpr h
      have := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt hp)
      have z : ((0 : Int) : Rat) = 0 := rfl
      grind
  rcases Int.lt_or_le 0 e with h | h
  · obtain ⟨j, hj⟩ : ∃ j : Nat, e = j := ⟨e.toNat, by omega⟩
    subst hj
    have ev : (m : Rat) * two (j : Int) = ((m * ((2 ^ j : Nat) : Int) : Int) : Rat) := by
      rw [two_nat, Rat.intCast_mul, Rat.intCast_natCast]
    rw [ev] at h1 h2 ⊢
    generalize m * ((2 ^ j : Nat) : Int) = n at *
    have e53 : two 53 = (((2 ^ 53 : Nat) : Int) : Rat) := by decide +kernel
    have e1 : (1 : Rat) = ((1 : Int) : Rat) := rfl
    rw [e53] at h2; rw [e1] at h1
    have a := Rat.intCast_le_intCast.mp h1
    have b := Rat.intCast_le_intCast.mp h2
    refine ⟨n - 1, 0, by omega, by omega, ?_⟩
    rw [two_zero, Rat.intCast_sub, ← e1]; grind
  · obtain ⟨j, hj⟩ : ∃ j : Nat, e = -(j : Int) := ⟨(-e).toNat, by omega⟩
    have e1 : ((2 ^ j : Nat) : Rat) * two e = 1 := by
      rw [hj, ← two_nat, ← two_add]
      have : (j : Int) + -(j : Int) = 0 := by omega
      rw [this, two_zero]
    have hle : ((2 ^ j : Nat) : Int) ≤ m := by
      apply Rat.intCast_le_intCast.mp
      apply Rat.le_of_mul_le_mul_right (c := two e) _ hp
      rw [Rat.intCast_natCast]; grind
    refine ⟨m - ((2 ^ j : Nat) : Int), e, by have := Nat.two_pow_pos j; omega, he, ?_⟩
    rw [Rat.intCast_sub, Rat.intCast_natCast]; grind

/-- For a double from 2 ** 54, subtracting 1 changes nothing: the distance between doubles is
    at least 4. -/
theorem rnd_pred_big {v : Rat} (hv : Grid v) (h : two 54 ≤ v) : rnd (v - 1) = v := by
  have a := rnd_nearest (v - 1) hv
  have hr : v - 2 ≤ rnd (v - 1) ∧ rnd (v - 1) ≤ v := by
    generalize rnd (v - 1) = r at *; simp only [fabs] at a; grind
  have p : (0 : Rat) < two 54 := two_pos _
  have g53 : two (2 + 52) = two 54 := rfl
  have b1 : ∃ n : Int, v = (n : Rat) * two 2 := grid_multiple hv 2 (.inl (by rw [g53]; exact Rat.le_trans h (le_fabs v)))
  have lo : two 54 ≤ rnd (v - 1) := by
    -- otherwise it is at most 2 ** 54 - 2, and a multiple of 2, so the tie goes to the even one
    rcases Rat.le_total (a := two 54 + 1) (b := v) with h1 | h1
    · exact rnd_ge ⟨1, 54, by decide, by decide, by decide +kernel⟩ (by grind)
    · obtain ⟨n, hn⟩ := b1
      have e2 : two 2 = ((4 : Int) : Rat) := by decide +kernel
      have e54 : two 54 = ((2 ^ 54 : Int) : Rat) := by decide +kernel
      have e54' : two 54 + 1 = ((2 ^ 54 + 1 : Int) : Rat) := by decide +kernel
      rw [e2, ← Rat.intCast_mul] at hn
      rw [hn, e54] at h; rw [hn, e54'] at h1
      have h := Rat.intCast_le_intCast.mp h
      have h1 := Rat.intCast_le_intCast.mp h1
      have : n * 4 = 2 ^ 54 := by omega
      have hv2 : v = two 54 := by rw [hn, this, e54]
      rw [hv2]
      decide +kernel
  obtain ⟨n, hn⟩ := b1
  obtain ⟨m, hm⟩ := grid_multiple (rnd_grid (v - 1)) 2 (.inl (by rw [g53]; exact Rat.le_trans lo (le_fabs _)))
  have e2 : two 2 = ((4 : Int) : Rat) := by decide +kernel
  rw [e2, ← Rat.intCast_mul] at hn hm
  obtain ⟨h3, h4⟩ := hr
  rw [hm, hn] at h3 h4 ⊢
  have e22 : ((n * 4 : Int) : Rat) - 2 = ((n * 4 - 2 : Int) : Rat) := by rw [Rat.intCast_sub]; rfl
  rw [e22] at h3
  have h3 := Rat.intCast_le_intCast.mp h3
  have h4 := Rat.intCast_le_intCast.mp h4
  congr 1; omega

theorem rnd_succ_big {v : Rat} (hv : Grid v) (h : two 54 ≤ v) : rnd (v + 1) = v := by
  have a := rnd_nearest (v + 1) hv
  have hr : v ≤ rnd (v + 1) ∧ rnd (v + 1) ≤ v + 2 := by
    generalize rnd (v + 1) = r at *; simp only [fabs] at a; grind
  have g53 : two (2 + 52) = two 54 := rfl
  obtain ⟨n, hn⟩ := grid_multiple hv 2 (.inl (by rw [g53]; exact Rat.le_trans h (le_fabs v)))
  obtain ⟨m, hm⟩ := grid_multiple (rnd_grid (v + 1)) 2 (.inl (by
    rw [g53]; exact Rat.le_trans (Rat.le_trans h hr.1) (le_fabs _)))
  have e2 : two 2 = ((4 : Int) : Rat) := by decide +kernel
  rw [e2, ← Rat.intCast_mul] at hn hm
  obtain ⟨h3, h4⟩ := hr
  rw [hm, hn] at h3 h4 ⊢
  have e22 : ((n * 4 : Int) : Rat) + 2 = ((n * 4 + 2 : Int) : Rat) := by rw [Rat.intCast_add]; rfl
  rw [e22] at h4
  have h3 := Rat.intCast_le_intCast.mp h3
  have h4 := Rat.intCast_le_intCast.mp h4
  congr 1; omega

end Pkg21StdlibMotion01
end SvelteStdlib
