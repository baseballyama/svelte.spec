/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: `elasticInOut` of the reference
  implementation conforms to its entry in the table of sec-easing-back-elastic-bounce
  (lib.easing.elastic). The reference has `2 * t - 1 + 1` where the table has `2 * t`. The two are
  the same double unless `2 * t` lies between 2 ** 53 and 2 ** 54, where the factor
  `2 ** (-10 * (2 * t - 1))` makes the argument of the sine irrelevant.
-/
import SvelteStdlib.Pkg21StdlibMotion01Conform

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

theorem grid_nat (n : Nat) (h : n < 2 ^ 53) : Grid (n : Rat) :=
  ⟨n, 0, by omega, by decide, by rw [two_zero, Rat.intCast_natCast]; grind⟩

theorem grid_100 : Grid 100 := grid_nat 100 (by decide)
theorem grid_1000 : Grid 1000 := grid_nat 1000 (by decide)

/-- From `t >= 0.5` on, `2 * t` is NaN, Infinity or exact. -/
theorem two_mul_cases {t : Dbl} (ht : IsDbl t) (h : t.lt (.num (1/2)) = false) :
    (Dbl.num 2).mul t = .nan ∨ (Dbl.num 2).mul t = .inf false ∨
      ∃ v, (Dbl.num 2).mul t = .num v ∧ Grid v ∧ 1 ≤ v := by
  cases t with
  | nan => simp [Dbl.mul]
  | inf s =>
    cases s
    · right; left; decide +kernel
    · simp [Dbl.lt] at h
  | zero s =>
    have : (Dbl.zero s).lt (.num (1/2)) = true := by cases s <;> decide +kernel
    rw [this] at h; cases h
  | num q =>
    obtain ⟨_, hg, _⟩ := ht
    have hq : 1/2 ≤ q := by simp [Dbl.lt, Dbl.val] at h; grind
    have e := (toDbl_pos ((Dbl.num 2).isNeg ^^ (Dbl.num q).isNeg) (q := 2 * q) (by grind)).2
    rw [rnd_fix (grid_two hg)] at e
    have e' : (Dbl.num 2).mul (.num q) = toDbl ((Dbl.num 2).isNeg ^^ (Dbl.num q).isNeg) (2 * q) := rfl
    rw [e', e]
    split
    · right; left; rfl
    · right; right; exact ⟨2 * q, rfl, grid_two hg, by grind⟩

/-- Subtracting 1 and adding 1 gives the double back, except between 2 ** 53 and 2 ** 54. -/
theorem pred_succ {v : Rat} (hv : Grid v) (hfin : fabs v < two 1024) (h1 : 1 ≤ v) (h : v ≤ two 53 ∨ two 54 ≤ v) :
    ((Dbl.num v).sub (.num 1)).add (.num 1) = .num v := by
  have r1 : rnd (v - 1) = v - 1 ∨ rnd (v - 1) = v := by
    rcases h with h | h
    · left; exact rnd_fix (grid_pred hv h1 h)
    · right; exact rnd_pred_big hv h
  have r2 : rnd (rnd (v - 1) + 1) = v := by
    rcases h with h | h
    · rw [rnd_fix (grid_pred hv h1 h), show v - 1 + 1 = v by grind]; exact rnd_fix hv
    · rw [rnd_pred_big hv h]; exact rnd_succ_big hv h
  have hv' : v < two 1024 := by simp only [fabs] at hfin; grind
  have a : Has ((Dbl.num v).sub (.num 1)) (rnd (v - 1)) := by
    refine has_sub (has_num _) (has_num _) ?_
    rcases r1 with r | r <;> rw [r] <;> simp only [fabs] <;> grind
  have key : ∀ d : Dbl, Has d (rnd (v - 1)) → d.add (.num 1) = .num v := by
    intro d ⟨d1, d2⟩
    have e : ∀ s, toDbl s (d.val + 1) = .num v := by
      intro s
      have := (toDbl_pos s (q := d.val + 1) (by rw [d2]; rcases r1 with r | r <;> rw [r] <;> grind)).2
      rw [this, d2, r2]; simp; grind
    cases d <;> first | (simp [Dbl.fin] at d1; done) | exact e _
  exact key _ a

theorem fabs_two_mul {c x B C : Rat} (h1 : fabs c ≤ C) (h2 : fabs x ≤ B) : fabs (c * x) ≤ C * B := by
  rw [fabs_mul]
  have a := Rat.mul_le_mul_of_nonneg_right h1 (fabs_nonneg x)
  have b := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_trans (fabs_nonneg c) h1)
  grind

theorem fabs_rnd_le {q d : Rat} (hd : Grid d) (h : fabs q ≤ d) : fabs (rnd q) ≤ d := by
  have a := rnd_le hd (Rat.le_trans (le_fabs q) h)
  have b := rnd_ge (grid_neg hd) (show -d ≤ q by have := neg_le_fabs q; grind)
  exact fabs_le a (by grind)

/-- `0.5 * Math.sin(c * x) * p + 1` is within 3e-10 of 1 when `p` is at most 1e-10. -/
theorem elastic_tail {H : Host} (hs : SinRange H) {c x p : Dbl} {cv xv pv : Rat} (hc : Has c cv) (hx : Has x xv)
    (hp : Has p pv) (c1 : fabs cv ≤ 32) (x1 : fabs xv ≤ two 60) (p1 : fabs pv ≤ 1 / 10000000000) :
    ∃ r, Has ((((Dbl.num (1/2)).mul (H.sin (c.mul x))).mul p).add (.num 1)) r ∧ fabs (r - 1) ≤ 3 / 10000000000 := by
  have big : (100 : Rat) < two 1024 := by decide +kernel
  have a := has_mul hc hx (rnd_fin (q := cv * xv) (by
    have := fabs_two_mul c1 x1
    have e : 32 * two 60 < two 1024 - two 970 := by decide +kernel
    grind))
  obtain ⟨s1, s2⟩ := hs _ a.1
  generalize hS : H.sin (c.mul x) = s at *
  have hs' : Has s s.val := ⟨s1, rfl⟩
  have g1 : Grid (1/2) := ⟨1, -1, by decide, by decide, by decide +kernel⟩
  have m1 : fabs (1/2 * s.val) ≤ 1/2 := by
    have := fabs_two_mul (c := 1/2) (x := s.val) (C := 1/2) (B := 1) (by decide +kernel) s2
    grind
  have m2 := fabs_rnd_le g1 m1
  have b := has_mul (has_num (1/2)) hs' (by grind)
  have m3 : fabs (rnd (1/2 * s.val) * pv) ≤ 1 / 10000000000 := by
    have := fabs_two_mul m2 p1
    grind
  have er := rnd_err (rnd (1/2 * s.val) * pv)
  have m4 : fabs (rnd (rnd (1/2 * s.val) * pv)) ≤ 2 / 10000000000 := by
    generalize rnd (1/2 * s.val) * pv = z at *
    rw [eps_val] at er
    simp only [mag] at er
    have : fabs z < 1 := by grind
    rw [ite_eq_left this] at er
    generalize rnd z = r at *
    simp only [fabs] at *; grind
  have d := has_mul b hp (by grind)
  generalize rnd (rnd (1/2 * s.val) * pv) = z at *
  have er := rnd_err (z + 1)
  have m5 : fabs (rnd (z + 1) - 1) ≤ 3 / 10000000000 := by
    rw [eps_val] at er
    have : mag (z + 1) ≤ 2 := by simp only [mag, fabs] at *; grind
    generalize rnd (z + 1) = r at *
    simp only [fabs] at *; grind
  refine ⟨_, has_add d (has_num 1) ?_, m5⟩
  generalize rnd (z + 1) = r at *
  simp only [fabs] at *; grind

/-- The constant `-13 * Math.PI / 2`. -/
theorem elastic_const : ∃ c, Has (((litD 13 0).neg.mul piD).div (litD 2 0)) c ∧ fabs c ≤ 32 := by
  refine ⟨(((litD 13 0).neg.mul piD).div (litD 2 0)).val, ⟨?_, rfl⟩, ?_⟩ <;> decide +kernel

/-- lib.easing.elastic: for every Number `t`, `elasticInOut(t)` of the reference implementation is
    a conforming result of the table. -/
theorem elasticInOut_conforms (H : Host) (hs : SinRange H) (hp : PowSmall H) (t : Dbl) (ht : IsDbl t) :
    Conforms (run H reference "elasticInOut" t) (run H table "elasticInOut" t) := by
  simp only [run, callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, Host.fn, ite_true]
  cases hlt : t.lt (litD 5 1) with
  | true => exact .refl _
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨c, hc, hc1⟩ := elastic_const
    generalize ((litD 13 0).neg.mul piD).div (litD 2 0) = C at *
    rw [lit_half] at hlt
    rw [lit_two, lit_one, lit_half]
    rcases two_mul_cases ht hlt with h | h | ⟨v, h, hv, h1⟩
    · rw [h]; exact .refl _
    · rw [h]; exact .refl _
    · have hfin : fabs v < two 1024 := by
        have := isDbl_mul (.num 2) t
        rw [h] at this; exact this.2.2
      rw [h]
      by_cases hm : v ≤ two 53 ∨ two 54 ≤ v
      · rw [pred_succ hv hfin h1 hm]; exact .refl _
      · have m1 : two 53 < v := by grind
        have m2 : v < two 54 := by grind
        have l1 : (1001 : Rat) < two 53 := by decide +kernel
        have l2 : two 54 + 3 < two 60 := by decide +kernel
        have l3 : 20 * two 60 < two 1024 - two 970 := by decide +kernel
        have p60 := two_pos 60
        have p970 := two_pos 970
        -- v - 1
        have r1 := rnd_ge grid_1000 (show 1000 ≤ v - 1 by grind)
        have r2 := rnd_le hv (show v - 1 ≤ v by grind)
        have a : (Dbl.num v).sub (.num 1) = .num (rnd (v - 1)) := by
          have e : (Dbl.num v).sub (.num 1) = toDbl ((Dbl.num v).isNeg && (Dbl.num (-1)).isNeg) (v - 1) := by
            rw [Rat.sub_eq_add_neg]; rfl
          rw [e, (toDbl_pos _ (by grind)).2, ite_eq_right (by grind)]
        rw [a]
        generalize rnd (v - 1) = u at *
        -- u + 1
        have b : Has ((Dbl.num u).add (.num 1)) (rnd (u + 1)) := by
          refine has_add (has_num _) (has_num _) (rnd_fin ?_)
          simp only [fabs]; grind
        have b1 : fabs (rnd (u + 1)) ≤ two 60 := by
          refine fabs_rnd_le ⟨1, 60, by decide, by decide, by decide +kernel⟩ ?_
          simp only [fabs]; grind
        -- the exponent of the power of 2
        have l10 : litD 10 0 = .num 10 := by decide +kernel
        have d : ∃ q, ((litD 10 0).neg.mul (.num u)) = .num q ∧ q ≤ -100 := by
          have g : Grid (-1000) := grid_neg grid_1000
          have q1 := rnd_le g (show -10 * u ≤ -1000 by grind)
          have q2 := rnd_fin (q := -10 * u) (by simp only [fabs]; grind)
          refine ⟨rnd (-10 * u), ?_, by grind⟩
          rw [l10]
          have e : (Dbl.num 10).neg.mul (.num u) = toDbl ((Dbl.num (-10)).isNeg ^^ (Dbl.num u).isNeg) (-10 * u) := rfl
          rw [e, toDbl, ite_eq_right (by grind), ite_eq_right (by grind)]
        obtain ⟨q, hq, hq1⟩ := d
        rw [hq]
        obtain ⟨p1, p2⟩ := hp q hq1
        obtain ⟨x1, ⟨f1, rfl⟩, e1⟩ := elastic_tail hs hc b ⟨p1, rfl⟩ hc1 b1 p2
        obtain ⟨x2, ⟨f2, rfl⟩, e2⟩ := elastic_tail hs hc (has_num v) ⟨p1, rfl⟩ hc1 (by simp only [fabs]; grind) p2
        refine Within.conforms (k := 1 / 1000000000) Rat.le_refl (.inr ⟨f1, f2, ?_⟩)
        generalize Dbl.val (Dbl.add (Dbl.mul (Dbl.mul _ (H.sin (C.mul (Dbl.add _ _)))) _) _) = y1 at *
        generalize Dbl.val (Dbl.add (Dbl.mul (Dbl.mul _ (H.sin (C.mul _))) _) _) = y2 at *
        have := mag_one y2
        simp only [fabs] at *; grind

end Pkg21StdlibMotion01
end SvelteStdlib
