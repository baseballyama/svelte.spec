/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the bounce family of the tables in
  Number arithmetic against the exact functions of Motion.lean (lib.easing.bounce). Two things are
  added to the error of a polynomial: the doubles for 4 / 11, 8 / 11 and 9 / 10 are not those
  numbers, so a double at the switch can take the other piece, and `bounceIn` and `bounceInOut`
  call `bounceOut` with a rounded argument.
-/
import SvelteStdlib.Pkg21StdlibMotion01Exact

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### The pieces of `bounceOut` -/

/-- The first piece of `bounceOut`, as an expression of the table. (sec-easing-back-elastic-bounce) -/
def bp1 : PE := .mul (.c 75625 4) (.mul .x .x)
/-- The second piece. (sec-easing-back-elastic-bounce) -/
def bp2 : PE := .add (.sub (.mul (.c 9075 3) (.mul .x .x)) (.mul (.c 99 1) .x)) (.c 34 1)
/-- The third piece. (sec-easing-back-elastic-bounce) -/
def bp3 : PE := .add (.sub (.mul (.dv 4356 361) (.mul .x .x)) (.mul (.dv 35442 1805) .x)) (.dv 16061 1805)
/-- The last piece. (sec-easing-back-elastic-bounce) -/
def bp4 : PE := .add (.sub (.mul (.c 108 1) (.mul .x .x)) (.mul (.c 2052 2) .x)) (.c 1072 2)

theorem bounceOut_pieces (q : Rat) :
    bounceOut q = if q < 4/11 then bp1.rat q else if q < 8/11 then bp2.rat q else if q < 9/10 then bp3.rat q else bp4.rat q := by
  simp only [bounceOut, bp1, bp2, bp3, bp4, PE.rat]
  split
  · grind
  split
  · grind
  split
  · grind
  · grind

/-- A double is below the double nearest to `c` exactly when it is below `c`, unless it is that double. -/
theorem threshold {q c : Rat} (hq : Grid q) : (q < rnd c ↔ q < c) ∨ q = rnd c := by
  have := rnd_nearest c hq
  simp only [fabs] at this; grind

/-- The first threshold of the table, 4 / 11, as a double. (sec-easing-back-elastic-bounce) -/
def th1 : Rat := rnd (4/11)
/-- The second threshold, 8 / 11. (sec-easing-back-elastic-bounce) -/
def th2 : Rat := rnd (8/11)
/-- The third threshold, 9 / 10. (sec-easing-back-elastic-bounce) -/
def th3 : Rat := rnd (9/10)

theorem has_th1 : Has ((litD 4 0).div (litD 11 0)) th1 := by constructor <;> decide +kernel
theorem has_th2 : Has ((litD 8 0).div (litD 11 0)) th2 := by constructor <;> decide +kernel
theorem has_th3 : Has ((litD 9 0).div (litD 10 0)) th3 := by constructor <;> decide +kernel

/-- The piece that the doubles select is the exact one, or differs from it by less than 1e-14. -/
theorem bounce_select {q : Rat} (hq : Grid q) :
    fabs ((if q < th1 then bp1.rat q else if q < th2 then bp2.rat q else if q < th3 then bp3.rat q else bp4.rat q)
      - bounceOut q) ≤ 1 / 100000000000000 := by
  have z : fabs (bounceOut q - bounceOut q) ≤ 1 / 100000000000000 := by
    rw [show bounceOut q - bounceOut q = 0 by grind]; decide +kernel
  by_cases h1 : q = th1
  · subst h1; decide +kernel
  by_cases h2 : q = th2
  · subst h2; decide +kernel
  by_cases h3 : q = th3
  · subst h3; decide +kernel
  have e1 : q < th1 ↔ q < 4/11 := (threshold hq).resolve_right h1
  have e2 : q < th2 ↔ q < 8/11 := (threshold hq).resolve_right h2
  have e3 : q < th3 ↔ q < 9/10 := (threshold hq).resolve_right h3
  simp only [e1, e2, e3, ← bounceOut_pieces]; exact z

/-- `bounceOut(t)` by the table, for a double `t`: within 2e-11 of the exact value. -/
theorem bounceOut_near {H : Host} (hH : PowAccurate H) (n : Nat) {t : Dbl} {q : Rat} (ht : Has t q) (hq : Grid q)
    (hle : fabs q ≤ two 190) : ∃ r, Has (callFn H table (n + 1) "bounceOut" t) r ∧ Near (2 / 100000000000) r (bounceOut q) := by
  simp only [callFn, table, evalBody, Ex.eval, Cnd.eval, Env.get, ite_true, String.reduceEq, ite_false]
  rw [has_lt ht has_th1, has_lt ht has_th2, has_lt ht has_th3]
  simp only [decide_eq_true_eq]
  have s := bounce_select hq
  have fin : ∀ d v, (∃ r, Has d r ∧ Near (1 / 100000000000) r v) → fabs (v - bounceOut q) ≤ 1 / 100000000000000 →
      ∃ r, Has d r ∧ Near (2 / 100000000000) r (bounceOut q) := by
    intro d v ⟨r, a, b⟩ c
    refine ⟨r, a, ?_⟩
    have m := mag_le_add v (bounceOut q)
    have m1 := mag_one (bounceOut q)
    have t := fabs_add (r - v) (v - bounceOut q)
    rw [show r - v + (v - bounceOut q) = r - bounceOut q by grind] at t
    simp only [Near] at *; grind
  split
  · rename_i c; simp only [c, ite_true] at s
    exact fin _ _ (leaf hH bp1 100 _ ht (err_zero q) hle (by decide +kernel)) s
  rename_i c1
  split
  · rename_i c; simp only [c, c1, ite_true, ite_false] at s
    exact fin _ _ (leaf hH bp2 100 _ ht (err_zero q) hle (by decide +kernel)) s
  rename_i c2
  split
  · rename_i c; simp only [c, c1, c2, ite_true, ite_false] at s
    exact fin _ _ (leaf hH bp3 100 _ ht (err_zero q) hle (by decide +kernel)) s
  · rename_i c; simp only [c, c1, c2, ite_false] at s
    exact fin _ _ (leaf hH bp4 100 _ ht (err_zero q) hle (by decide +kernel)) s

/-! ### `bounceOut` is Lipschitz -/

theorem quad_lip (a b c x y M : Rat) (hx : fabs x ≤ M) (hy : fabs y ≤ M) (ha : fabs a ≤ 13) (hb : fabs b ≤ 21) (hM : 1 ≤ M) :
    fabs ((a * (x * x) - b * x + c) - (a * (y * y) - b * y + c)) ≤ 50 * M * fabs (x - y) := by
  have e : (a * (x * x) - b * x + c) - (a * (y * y) - b * y + c) = (a * (x + y) - b) * (x - y) := by grind
  rw [e, fabs_mul]
  refine Rat.mul_le_mul_of_nonneg_right ?_ (fabs_nonneg _)
  have h1 := fabs_add x y
  have h2 := fabs_two_mul ha (show fabs (x + y) ≤ 2 * M by grind)
  have h3 := fabs_add (a * (x + y)) (-b)
  rw [fabs_neg, ← Rat.sub_eq_add_neg] at h3
  grind

/-- The four pieces are Lipschitz. -/
theorem piece_lip {x y M : Rat} (hx : fabs x ≤ M) (hy : fabs y ≤ M) (hM : 1 ≤ M) :
    fabs (bp1.rat x - bp1.rat y) ≤ 50 * M * fabs (x - y) ∧ fabs (bp2.rat x - bp2.rat y) ≤ 50 * M * fabs (x - y) ∧
    fabs (bp3.rat x - bp3.rat y) ≤ 50 * M * fabs (x - y) ∧ fabs (bp4.rat x - bp4.rat y) ≤ 50 * M * fabs (x - y) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := quad_lip (75625 / 10 ^ 4) 0 0 x y M hx hy (by decide +kernel) (by decide +kernel) hM
    refine cast ?_ this
    simp only [bp1, PE.rat]; congr 2; grind
  · exact quad_lip (9075 / 10 ^ 3) (99 / 10 ^ 1) (34 / 10 ^ 1) x y M hx hy (by decide +kernel) (by decide +kernel) hM
  · exact quad_lip (4356 / 361) (35442 / 1805) (16061 / 1805) x y M hx hy (by decide +kernel) (by decide +kernel) hM
  · exact quad_lip (108 / 10 ^ 1) (2052 / 10 ^ 2) (1072 / 10 ^ 2) x y M hx hy (by decide +kernel) (by decide +kernel) hM

theorem bounceOut_lip {x y M : Rat} (hx : fabs x ≤ M) (hy : fabs y ≤ M) (hM : 1 ≤ M) :
    fabs (bounceOut x - bounceOut y) ≤ 50 * M * fabs (x - y) := by
  -- first for x <= y
  have key : ∀ x y : Rat, fabs x ≤ M → fabs y ≤ M → x ≤ y → fabs (bounceOut x - bounceOut y) ≤ 50 * M * (y - x) := by
    intro x y hx hy hxy
    have j1 : bp1.rat (4/11) = bp2.rat (4/11) := by decide +kernel
    have j2 : bp2.rat (8/11) = bp3.rat (8/11) := by decide +kernel
    have j3 : bp3.rat (9/10) = bp4.rat (9/10) := by decide +kernel
    -- one step inside each piece, over the switches between x and y
    have step : ∀ a b : Rat, x ≤ a → a ≤ b → b ≤ y →
        fabs (bp1.rat a - bp1.rat b) ≤ 50 * M * (b - a) ∧ fabs (bp2.rat a - bp2.rat b) ≤ 50 * M * (b - a) ∧
        fabs (bp3.rat a - bp3.rat b) ≤ 50 * M * (b - a) ∧ fabs (bp4.rat a - bp4.rat b) ≤ 50 * M * (b - a) := by
      intro a b h1 h2 h3
      have ha : fabs a ≤ M := by simp only [fabs] at *; grind
      have hb : fabs b ≤ M := by simp only [fabs] at *; grind
      have := piece_lip ha hb hM
      rwa [show fabs (a - b) = b - a by simp only [fabs]; grind] at this
    have tri : ∀ u v w s r : Rat, fabs (u - v) ≤ s → fabs (v - w) ≤ r → fabs (u - w) ≤ s + r := by
      intro u v w s r h1 h2; simp only [fabs] at *; grind
    have r : ∀ z : Rat, z ≤ z := fun z => Rat.le_refl
    rw [bounceOut_pieces x, bounceOut_pieces y]
    by_cases x1 : x < 4/11
    · by_cases y1 : y < 4/11
      · simp only [x1, y1, ite_true]; exact (step x y (r _) hxy (r _)).1
      have s1 := (step x (4/11) (r _) (by grind) (by grind)).1
      rw [j1] at s1
      by_cases y2 : y < 8/11
      · simp only [x1, y1, y2, ite_true, ite_false]
        have := tri _ _ _ _ _ s1 (step (4/11) y (by grind) (by grind) (r _)).2.1
        grind
      have s2 := tri _ _ _ _ _ s1 (step (4/11) (8/11) (by grind) (by grind) (by grind)).2.1
      rw [j2] at s2
      by_cases y3 : y < 9/10
      · simp only [x1, y1, y2, y3, ite_true, ite_false]
        have := tri _ _ _ _ _ s2 (step (8/11) y (by grind) (by grind) (r _)).2.2.1
        grind
      have s3 := tri _ _ _ _ _ s2 (step (8/11) (9/10) (by grind) (by grind) (by grind)).2.2.1
      rw [j3] at s3
      simp only [x1, y1, y2, y3, ite_true, ite_false]
      have := tri _ _ _ _ _ s3 (step (9/10) y (by grind) (by grind) (r _)).2.2.2
      grind
    have y1 : ¬ y < 4/11 := by grind
    by_cases x2 : x < 8/11
    · by_cases y2 : y < 8/11
      · simp only [x1, x2, y1, y2, ite_true, ite_false]; exact (step x y (r _) hxy (r _)).2.1
      have s2 := (step x (8/11) (r _) (by grind) (by grind)).2.1
      rw [j2] at s2
      by_cases y3 : y < 9/10
      · simp only [x1, x2, y1, y2, y3, ite_true, ite_false]
        have := tri _ _ _ _ _ s2 (step (8/11) y (by grind) (by grind) (r _)).2.2.1
        grind
      have s3 := tri _ _ _ _ _ s2 (step (8/11) (9/10) (by grind) (by grind) (by grind)).2.2.1
      rw [j3] at s3
      simp only [x1, x2, y1, y2, y3, ite_true, ite_false]
      have := tri _ _ _ _ _ s3 (step (9/10) y (by grind) (by grind) (r _)).2.2.2
      grind
    have y2 : ¬ y < 8/11 := by grind
    by_cases x3 : x < 9/10
    · by_cases y3 : y < 9/10
      · simp only [x1, x2, x3, y1, y2, y3, ite_true, ite_false]; exact (step x y (r _) hxy (r _)).2.2.1
      have s3 := (step x (9/10) (r _) (by grind) (by grind)).2.2.1
      rw [j3] at s3
      simp only [x1, x2, x3, y1, y2, y3, ite_true, ite_false]
      have := tri _ _ _ _ _ s3 (step (9/10) y (by grind) (by grind) (r _)).2.2.2
      grind
    have y3 : ¬ y < 9/10 := by grind
    simp only [x1, x2, x3, y1, y2, y3, ite_false]; exact (step x y (r _) hxy (r _)).2.2.2
  rcases Rat.le_total (a := x) (b := y) with h | h
  · have := key x y hx hy h
    rwa [show fabs (x - y) = y - x by simp only [fabs]; grind]
  · have := key y x hy hx h
    rw [show bounceOut x - bounceOut y = -(bounceOut y - bounceOut x) by grind, fabs_neg,
      show fabs (x - y) = x - y by simp only [fabs]; grind]
    exact this

/-- `max(1, |x|) ** 2` is at most 100 times the larger of 1 and `|bounceOut(x)|`. -/
theorem bounceOut_growth (x : Rat) : mag x * mag x ≤ 100 * mag (bounceOut x) := by
  have g : ∀ p : PE, growth p.coefs 2 100 = true → mag x * mag x ≤ 100 * mag (p.rat x) := by
    intro p hp
    have := growth_sound hp x
    rw [peval_coefs] at this
    rwa [show mag x ^ 2 = mag x * mag x by grind] at this
  rw [bounceOut_pieces]
  split
  · exact g _ (by decide +kernel)
  split
  · exact g _ (by decide +kernel)
  split
  · exact g _ (by decide +kernel)
  · exact g _ (by decide +kernel)

/-- `bounceOut` by the table of an argument with one rounding. -/
theorem bounceOut_arg {H : Host} (hH : PowAccurate H) {X : Dbl} {y : Rat} (hx : Has X (rnd y)) (hy : fabs y ≤ two 189 + 1) :
    ∃ r, Has (callFn H table 1 "bounceOut" X) r ∧ Near (3 / 100000000000) r (bounceOut y) := by
  have e := rnd_err y
  have m := mag_one y
  have a := mag_abs y
  have m2 : mag y ≤ two 189 + 1 := mag_le hy (by decide +kernel)
  have l : fabs (rnd y) ≤ 2 * mag y := by
    rw [eps_val] at e
    generalize rnd y = r at *; simp only [fabs] at *; grind
  have b : two 189 + 1 + eps * (two 189 + 1) ≤ two 190 := by decide +kernel
  have l0 : fabs (rnd y) ≤ two 190 := by
    have d := Rat.mul_le_mul_of_nonneg_left m2 (Rat.le_of_lt eps_pos)
    have d2 : fabs (rnd y) ≤ mag y + eps * mag y := by
      generalize rnd y = r at *; simp only [fabs] at *; grind
    grind
  obtain ⟨r, h1, h2⟩ := bounceOut_near hH 0 hx (rnd_grid y) l0
  refine ⟨r, h1, ?_⟩
  have lip := bounceOut_lip l (show fabs y ≤ 2 * mag y by grind) (by grind)
  have g := bounceOut_growth y
  have k := Rat.mul_le_mul_of_nonneg_left e (show 0 ≤ 50 * (2 * mag y) by grind)
  have k2 : 50 * (2 * mag y) * (eps * mag y) = 100 * eps * (mag y * mag y) := by grind
  have k3 := Rat.mul_le_mul_of_nonneg_left g (show 0 ≤ 100 * eps by decide +kernel)
  have t := fabs_add (r - bounceOut (rnd y)) (bounceOut (rnd y) - bounceOut y)
  rw [show r - bounceOut (rnd y) + (bounceOut (rnd y) - bounceOut y) = r - bounceOut y by grind] at t
  have m3 := mag_le_add (bounceOut (rnd y)) (bounceOut y)
  have m4 := mag_one (bounceOut y)
  simp only [Near] at *
  rw [eps_val] at *
  grind

/-- One more operation after a value near `v`: `g` does not enlarge differences, and does not
    shrink large values by more than a factor of 3. -/
theorem near_step {k r v : Rat} (g : Rat → Rat) (h : Near k r v) (k0 : 1 / 100000000000 ≤ k) (k1 : k ≤ 1 / 1000000000)
    (g1 : ∀ x y, fabs (g x - g y) ≤ fabs (x - y)) (g2 : ∀ x, mag x ≤ 3 * mag (g x)) : Near (4 * k) (rnd (g r)) (g v) := by
  have a := g1 r v
  have b := rnd_err (g r)
  have c := mag_le_add (g r) (g v)
  have m := mag_one (g v)
  have m' := mag_one v
  have d := Rat.mul_le_mul_of_nonneg_left (g2 v) (show 0 ≤ k by grind)
  have d1 := Rat.mul_le_mul_of_nonneg_right k0 (show 0 ≤ mag (g v) by grind)
  have d2 := Rat.mul_le_mul_of_nonneg_right k1 (show 0 ≤ mag (g v) by grind)
  have t := fabs_add (rnd (g r) - g r) (g r - g v)
  rw [show rnd (g r) - g r + (g r - g v) = rnd (g r) - g v by grind] at t
  simp only [Near] at *
  rw [eps_val] at *
  grind

/-- lib.easing.bounce: the exact values of `bounceOut`, `bounceIn` and `bounceInOut` conform. -/
theorem exact_bounceOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "bounceOut" t (bounceOut q) :=
  finish (bounceOut_near hH 1 h.has h.grid h.le190) (by decide +kernel) rfl

theorem bounce_size {x : Rat} (hx : fabs x ≤ two 190) : mag (bounceOut x) ≤ two 1000 := by
  have m := mag_one x
  have a := bounceOut_lip (y := 0) (M := two 190) hx (by decide +kernel) (by decide +kernel)
  rw [show x - 0 = x by grind] at a
  have b := Rat.mul_le_mul_of_nonneg_left hx (show 0 ≤ 50 * two 190 by decide +kernel)
  have c := mag_le_add (bounceOut x) (bounceOut 0)
  have d : mag (bounceOut 0) + 50 * two 190 * two 190 ≤ two 1000 := by decide +kernel
  grind

theorem near_fin {k r v : Rat} (h : Near k r v) (hk : k ≤ 1 / 1000000000) (hv : mag v ≤ two 1000) : fabs r ≤ two 1001 := by
  have a := Rat.mul_le_mul_of_nonneg_right hk (show 0 ≤ mag v by have := mag_one v; grind)
  have b := mag_abs v
  have e : two 1001 = 2 * two 1000 := by decide +kernel
  have t := fabs_add (r - v) v
  rw [show r - v + v = r by grind] at t
  have := mag_one v
  simp only [Near] at h; grind

theorem rnd_fin1 {x : Rat} (h : fabs x ≤ two 1002 + 1) : fabs (rnd x) < two 1024 := by
  have b : two 1002 + 1 < two 1024 - two 970 := by decide +kernel
  exact rnd_fin (by grind)

theorem sub1_g1 (x y : Rat) : fabs (1 - x - (1 - y)) ≤ fabs (x - y) := by simp only [fabs]; grind
theorem sub1_g2 (x : Rat) : mag x ≤ 3 * mag (1 - x) := by simp only [mag, fabs]; grind
theorem half_g1 (x y : Rat) : fabs (1/2 * x - 1/2 * y) ≤ fabs (x - y) := by simp only [fabs]; grind
theorem half_g2 (x : Rat) : mag x ≤ 3 * mag (1/2 * x) := by simp only [mag, fabs]; grind
theorem addh_g1 (x y : Rat) : fabs (x + 1/2 - (y + 1/2)) ≤ fabs (x - y) := by simp only [fabs]; grind
theorem addh_g2 (x : Rat) : mag x ≤ 3 * mag (x + 1/2) := by simp only [mag, fabs]; grind

theorem bounceOut_arg' {H : Host} (hH : PowAccurate H) {X : Dbl} {y : Rat} (hx : Has X (rnd y)) (hy : fabs y ≤ two 189 + 1) :
    ∃ r, Has (callFn H table 1 "bounceOut" X) r ∧ Near (3 / 100000000000) r (bounceOut y) ∧ fabs r ≤ two 1001 := by
  obtain ⟨r, a, b⟩ := bounceOut_arg hH hx hy
  exact ⟨r, a, b, near_fin b (by decide +kernel) (bounce_size (Rat.le_trans hy (by decide +kernel)))⟩

/-- `1 - r` for a value `r` near `v`: no overflow, near `1 - v`, and still small. -/
theorem step_sub {k r v : Rat} (h : Near k r v) (hr : fabs r ≤ two 1001) (k0 : 1 / 100000000000 ≤ k) (k1 : k ≤ 1 / 1000000000) :
    fabs (rnd (1 - r)) < two 1024 ∧ Near (4 * k) (rnd (1 - r)) (1 - v) ∧ fabs (rnd (1 - r)) ≤ two 1002 := by
  have b : two 1001 + 1 ≤ two 1002 := by decide +kernel
  have f : fabs (1 - r) ≤ two 1002 := by simp only [fabs] at *; grind
  exact ⟨rnd_fin1 (by grind), near_step (fun x => 1 - x) h k0 k1 sub1_g1 sub1_g2,
    fabs_rnd_le ⟨1, 1002, by decide, by decide, by decide +kernel⟩ f⟩

/-- The same for `0.5 * r`. -/
theorem step_half {k r v : Rat} (h : Near k r v) (hr : fabs r ≤ two 1002) (k0 : 1 / 100000000000 ≤ k) (k1 : k ≤ 1 / 1000000000) :
    fabs (rnd (1/2 * r)) < two 1024 ∧ Near (4 * k) (rnd (1/2 * r)) (1/2 * v) ∧ fabs (rnd (1/2 * r)) ≤ two 1002 := by
  have f : fabs (1/2 * r) ≤ two 1002 := by simp only [fabs] at *; grind
  exact ⟨rnd_fin1 (by grind), near_step (fun x => 1/2 * x) h k0 k1 half_g1 half_g2,
    fabs_rnd_le ⟨1, 1002, by decide, by decide, by decide +kernel⟩ f⟩

/-- The same for `r + 0.5`. -/
theorem step_add {k r v : Rat} (h : Near k r v) (hr : fabs r ≤ two 1002) (k0 : 1 / 100000000000 ≤ k) (k1 : k ≤ 1 / 1000000000) :
    fabs (rnd (r + 1/2)) < two 1024 ∧ Near (4 * k) (rnd (r + 1/2)) (v + 1/2) := by
  have f : fabs (r + 1/2) ≤ two 1002 + 1 := by simp only [fabs] at *; grind
  exact ⟨rnd_fin1 f, near_step (fun x => x + 1/2) h k0 k1 addh_g1 addh_g2⟩

@[inherit_doc exact_bounceOut]
theorem exact_bounceIn {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "bounceIn" t (bounceIn q) := by
  have hy : fabs (1 - q) ≤ two 189 := by
    have e : two 188 + 1 ≤ two 189 := by decide +kernel
    have := h.le
    simp only [fabs] at *; grind
  have b1 : two 189 ≤ two 1001 := two_le (by decide)
  have b2 : two 1001 ≤ two 1002 := two_le (by decide)
  have hx := has_sub has_one h.has (rnd_fin1 (by grind))
  obtain ⟨r, a, b, f⟩ := bounceOut_arg' hH hx (Rat.le_trans hy (by decide +kernel))
  obtain ⟨c, d, _⟩ := step_sub b f (by decide +kernel) (by decide +kernel)
  have run_eq : run H table "bounceIn" t = (litD 1 0).sub (callFn H table 1 "bounceOut" ((litD 1 0).sub t)) := by
    simp only [run]; rw [callFn]; simp [table, evalBody, Ex.eval, Env.get]
  rw [ExactConforms, run_eq]
  exact finish ⟨_, has_sub has_one a c, d⟩ (by decide +kernel) rfl

@[inherit_doc exact_bounceOut]
theorem exact_bounceInOut {H : Host} (hH : PowAccurate H) {t : Dbl} {q : Rat} (h : Arg t q) :
    ExactConforms H "bounceInOut" t (bounceInOut q) := by
  have b2 : two 189 + 1 ≤ two 1002 := by decide +kernel
  have hle := h.le2
  have run_eq : run H table "bounceInOut" t = if t.lt (litD 5 1) = true then
      (litD 5 1).mul ((litD 1 0).sub (callFn H table 1 "bounceOut" ((litD 1 0).sub ((litD 2 0).mul t))))
      else ((litD 5 1).mul (callFn H table 1 "bounceOut" (((litD 2 0).mul t).sub (litD 1 0)))).add (litD 5 1) := by
    simp only [run]; rw [callFn]; simp [table, evalBody, Ex.eval, Cnd.eval, Env.get]
  rw [ExactConforms, run_eq, has_lt h.has has_half]
  by_cases hc : q < 1/2
  · simp only [hc, decide_true, ite_true]
    have hy : fabs (1 - 2 * q) ≤ two 189 + 1 := by simp only [fabs] at *; grind
    obtain ⟨r, a, b, f⟩ := bounceOut_arg' hH (has_sub has_one h.two_mul (rnd_fin1 (by grind))) hy
    obtain ⟨c, d, e⟩ := step_sub b f (by decide +kernel) (by decide +kernel)
    obtain ⟨c', d', _⟩ := step_half d e (by decide +kernel) (by decide +kernel)
    exact finish ⟨_, has_mul has_half (has_sub has_one a c) c', d'⟩ (by decide +kernel) (by simp only [bounceInOut, hc, ite_true])
  · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
    have hy : fabs (2 * q - 1) ≤ two 189 + 1 := by simp only [fabs] at *; grind
    obtain ⟨r, a, b, f⟩ := bounceOut_arg' hH (has_sub h.two_mul has_one (rnd_fin1 (by grind))) hy
    obtain ⟨c, d, e⟩ := step_half b (Rat.le_trans f (two_le (by decide))) (by decide +kernel) (by decide +kernel)
    obtain ⟨c', d'⟩ := step_add d e (by decide +kernel) (by decide +kernel)
    exact finish ⟨_, has_add (has_mul has_half a c) has_half c', d'⟩ (by decide +kernel) (by simp only [bounceInOut, hc, ite_false])

end Pkg21StdlibMotion01
end SvelteStdlib
