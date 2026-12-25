/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: `bounceOut`, `bounceIn` and
  `bounceInOut` of the reference implementation conform to the tables of
  sec-easing-back-elastic-bounce (lib.easing.bounce). In the last piece the reference computes
  `10.8 * t * t` where the table has `10.8 * t2`: the results differ by a few roundings, and
  they overflow for the same doubles (`bounce_last`), so the results conform for every Number.
-/
import SvelteStdlib.Pkg21StdlibMotion01Elastic

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-- The value of the double for 10.8. (sec-easing-back-elastic-bounce) -/
def c108 : Rat := (litD 108 1).val

theorem lit_108 : litD 108 1 = .num c108 := by decide +kernel

theorem grid_half : Grid (1/2) := ⟨1, -1, by decide, by decide, by decide +kernel⟩
theorem grid_one : Grid 1 := grid_nat 1 (by decide)

/-- The relative error of a rounding of a number of at least 1/2. -/
theorem rnd_rel {q : Rat} (h : 1/2 ≤ q) : q - eps * q ≤ rnd q ∧ rnd q ≤ q + eps * q := by
  have a : two (-1022) ≤ fabs q := by
    have : two (-1022) ≤ 1/2 := by decide +kernel
    have := le_fabs q
    grind
  have b := rnd_err_rel a
  generalize rnd q = r at *
  have : fabs q = q := by simp only [fabs]; split <;> grind
  rw [this] at b
  simp only [fabs] at b; grind

/-- The last double `t` for which `10.8 * t * t` is finite. (sec-easing-back-elastic-bounce) -/
def bounceMax : Rat := 5481606901961513 * two 458
/-- The double after `bounceMax`. (sec-easing-back-elastic-bounce) -/
def bounceNext : Rat := 5481606901961514 * two 458

theorem bounce_next {q : Rat} (hq : Grid q) (h : bounceMax < q) : bounceNext ≤ q := by
  have h0 : two (458 + 52) ≤ bounceMax := by decide +kernel
  obtain ⟨n, hn⟩ := grid_multiple hq 458 (.inl (by have := le_fabs q; grind))
  have hu := two_pos 458
  have e1 : bounceMax = ((5481606901961513 : Int) : Rat) * two 458 := rfl
  have e2 : bounceNext = ((5481606901961514 : Int) : Rat) * two 458 := rfl
  rw [hn, e1] at h
  have h2 := Rat.intCast_lt_intCast.mp (Rat.lt_of_mul_lt_mul_right h (Rat.le_of_lt hu))
  rw [hn, e2]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (by omega)) (Rat.le_of_lt hu)

/-- Multiplication of positive Numbers of at least 1/2 whose product is one, too. -/
theorem mul_num {x y : Rat} (h : 1/2 ≤ x * y) :
    (Dbl.num x).mul (.num y) = if two 1024 ≤ rnd (x * y) then .inf false else .num (rnd (x * y)) :=
  (toDbl_pos ((Dbl.num x).isNeg ^^ (Dbl.num y).isNeg) h).2

theorem mul_le_mul' {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) (h3 : 0 ≤ c) (h4 : 0 ≤ b) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 h3) (Rat.mul_le_mul_of_nonneg_left h2 h4)

theorem c108_bounds : 10 ≤ c108 ∧ c108 ≤ 11 := by constructor <;> decide +kernel

/-- `10.8 * t * t` and `10.8 * (t * t)` for a double `t >= 0.9`: both are Infinity, or both are finite
    and within a relative error of 5 roundings of the exact product. -/
theorem bounce_products {q : Rat} (hq : Grid q) (h : 9/10 ≤ q + 1/1000) :
    (((Dbl.num c108).mul (.num q)).mul (.num q) = .inf false ∧ (Dbl.num c108).mul ((Dbl.num q).mul (.num q)) = .inf false) ∨
    ∃ a b, ((Dbl.num c108).mul (.num q)).mul (.num q) = .num a ∧ (Dbl.num c108).mul ((Dbl.num q).mul (.num q)) = .num b ∧
      Grid a ∧ Grid b ∧ a < two 1024 ∧ b < two 1024 ∧ q < two 520 ∧
      fabs (a - c108 * q * q) ≤ 3 * eps * (c108 * q * q) ∧ fabs (b - c108 * q * q) ≤ 3 * eps * (c108 * q * q) := by
  obtain ⟨c1, c2⟩ := c108_bounds
  have q0 : (8:Rat)/10 ≤ q := by grind
  have hqq : 64/100 ≤ q * q := by
    have := mul_le_mul' q0 q0 (by decide +kernel) (by grind)
    grind
  have hcq : 8 ≤ c108 * q := by
    have := mul_le_mul' c1 q0 (by decide +kernel) (by grind)
    grind
  have r1 := rnd_ge (grid_nat 8 (by decide)) (show ((8:Nat):Rat) ≤ c108 * q by exact hcq)
  have r1 : 8 ≤ rnd (c108 * q) := r1
  have r2 := rnd_ge grid_half (show 1/2 ≤ q * q by grind)
  have p1 : 1/2 ≤ rnd (c108 * q) * q := by
    have := mul_le_mul' r1 q0 (by decide +kernel) (by grind)
    grind
  have p2 : 1/2 ≤ c108 * rnd (q * q) := by
    have := mul_le_mul' c1 r2 (by decide +kernel) (by grind)
    grind
  rcases (show bounceMax < q ∨ q ≤ bounceMax by grind) with hb | hb
  · left
    have hn := bounce_next hq hb
    have n0 : 0 ≤ bounceNext := by decide +kernel
    have c0 : 0 ≤ c108 := by grind
    constructor
    · rw [mul_num (by grind)]
      split
      · have : ¬ q < 0 := by grind
        simp [Dbl.mul, Dbl.isNeg, this]
      · rw [mul_num p1, ite_eq_left]
        have a1 := rnd_mono (mul_le_mul' (Rat.le_refl (a := c108)) hn n0 c0)
        have a2 := rnd_mono (mul_le_mul' a1 hn n0 (by grind))
        exact Rat.le_trans (by decide +kernel) a2
    · rw [mul_num (show 1/2 ≤ q * q by grind)]
      split
      · have : ¬ c108 < 0 := by grind
        simp [Dbl.mul, Dbl.isNeg, this]
      · rw [mul_num p2, ite_eq_left]
        have a1 := rnd_mono (mul_le_mul' hn hn n0 (by grind))
        have a2 := rnd_mono (mul_le_mul' (Rat.le_refl (a := c108)) a1 (by decide +kernel) c0)
        exact Rat.le_trans (by decide +kernel) a2
  · right
    have c0 : 0 ≤ c108 := by grind
    have a1 := rnd_mono (mul_le_mul' (Rat.le_refl (a := c108)) hb (by grind) c0)
    have a2 := rnd_mono (mul_le_mul' a1 hb (by grind) (by decide +kernel))
    have b1 := rnd_mono (mul_le_mul' hb hb (by grind) (by decide +kernel))
    have b2 := rnd_mono (mul_le_mul' (Rat.le_refl (a := c108)) b1 (by grind) c0)
    have t1 : rnd (c108 * bounceMax) < two 1024 := by decide +kernel
    have t2 : rnd (rnd (c108 * bounceMax) * bounceMax) < two 1024 := by decide +kernel
    have t3 : rnd (bounceMax * bounceMax) < two 1024 := by decide +kernel
    have t4 : rnd (c108 * rnd (bounceMax * bounceMax)) < two 1024 := by decide +kernel
    have t5 : bounceMax < two 520 := by decide +kernel
    refine ⟨rnd (rnd (c108 * q) * q), rnd (c108 * rnd (q * q)), ?_, ?_, rnd_grid _, rnd_grid _, by grind, by grind,
      by grind, ?_, ?_⟩
    · rw [mul_num (by grind), ite_eq_right (by grind), mul_num p1, ite_eq_right (by grind)]
    · rw [mul_num (show 1/2 ≤ q * q by grind), ite_eq_right (by grind), mul_num p2, ite_eq_right (by grind)]
    · have e1 := rnd_rel (show 1/2 ≤ c108 * q by grind)
      have e2 := rnd_rel p1
      have e3 := Rat.mul_le_mul_of_nonneg_right e1.1 (show 0 ≤ q by grind)
      have e4 := Rat.mul_le_mul_of_nonneg_right e1.2 (show 0 ≤ q by grind)
      have z0 : 0 ≤ c108 * q * q := Rat.mul_nonneg (by grind) (by grind)
      rw [eps_val] at *
      generalize rnd (rnd (c108 * q) * q) = r at *
      generalize rnd (c108 * q) * q = s at *
      have : (c108 * q - 1 / 9007199254740992 * (c108 * q)) * q = (1 - 1/9007199254740992) * (c108 * q * q) := by grind
      have : (c108 * q + 1 / 9007199254740992 * (c108 * q)) * q = (1 + 1/9007199254740992) * (c108 * q * q) := by grind
      generalize c108 * q * q = z at *
      apply fabs_le <;> grind
    · have e1 := rnd_rel (show 1/2 ≤ q * q by grind)
      have e2 := rnd_rel p2
      have e3 := Rat.mul_le_mul_of_nonneg_left e1.1 c0
      have e4 := Rat.mul_le_mul_of_nonneg_left e1.2 c0
      have z0 : 0 ≤ c108 * q * q := Rat.mul_nonneg (by grind) (by grind)
      rw [eps_val] at *
      generalize rnd (c108 * rnd (q * q)) = r at *
      generalize c108 * rnd (q * q) = s at *
      have : c108 * (q * q - 1 / 9007199254740992 * (q * q)) = (1 - 1/9007199254740992) * (c108 * q * q) := by grind
      have : c108 * (q * q + 1 / 9007199254740992 * (q * q)) = (1 + 1/9007199254740992) * (c108 * q * q) := by grind
      generalize c108 * q * q = z at *
      apply fabs_le <;> grind

/-- `x - y + k` for two close Numbers `x`, `y` far enough above `q`: the last piece of bounceOut. -/
theorem bounce_sum {a b y k q z : Rat} (ga : Grid a) (gb : Grid b) (a1 : a < two 1024) (b1 : b < two 1024)
    (q0 : (8:Rat)/10 ≤ q) (hz : 10 * (q * q) ≤ z) (hz2 : z ≤ 11 * (q * q))
    (ha : fabs (a - z) ≤ 3 * eps * z) (hb : fabs (b - z) ≤ 3 * eps * z)
    (hy0 : 11 ≤ y) (hy : y ≤ 21 * q) (hk0 : 0 ≤ k) (hk : k ≤ 11) :
    Within (1 / 100000000000) (((Dbl.num a).sub (.num y)).add (.num k)) (((Dbl.num b).sub (.num y)).add (.num k)) := by
  have M1 : 1000 ≤ two 970 := by decide +kernel
  have M2 : maxD = two 1024 - 2 * two 970 := by decide +kernel
  have M3 : 100000 * two 970 < two 1024 := by decide +kernel
  have qq : 8/10 * q ≤ q * q := Rat.mul_le_mul_of_nonneg_right q0 (by grind)
  have a2 := grid_le_max ga a1
  have b2 := grid_le_max gb b1
  have z0 : 0 ≤ z := by grind
  -- 21 q <= z / 2 + 42
  have hyz : y ≤ z / 2 + 42 := by
    rcases (show q ≤ 2 ∨ 2 ≤ q by grind) with h | h
    · grind
    · have : 2 * q ≤ q * q := Rat.mul_le_mul_of_nonneg_right h (by grind)
      rcases (show q ≤ 4.2 ∨ 4.2 ≤ q by grind) with h | h
      · have := Rat.mul_le_mul_of_nonneg_right (show 0 ≤ q * q by grind) (show (0:Rat) ≤ 1 by decide)
        have h3 : 0 ≤ (q - 21/10) * (q - 21/10) := by
          rcases Rat.le_total (a := 0) (b := q - 21/10) with h4 | h4
          · exact Rat.mul_nonneg h4 h4
          · have := Rat.mul_nonneg (show 0 ≤ -(q - 21/10) by grind) (show 0 ≤ -(q - 21/10) by grind)
            grind
        grind
      · have : 4.2 * q ≤ q * q := Rat.mul_le_mul_of_nonneg_right h (by grind)
        grind
  have key : ∀ x, Grid x → x < two 1024 → x ≤ maxD → fabs (x - z) ≤ 3 * eps * z →
      ∃ r, Has (((Dbl.num x).sub (.num y)).add (.num k)) r ∧ fabs (r - (z - y + k)) ≤ 20 * eps * (z + 100) := by
    intro x gx x1 x2 hx
    have x0 : 0 ≤ x := by rw [eps_val] at hx; simp only [fabs] at hx; grind
    have l0 : -100 ≤ x - y := by rw [eps_val] at hx; simp only [fabs] at hx; grind
    have f1 : fabs (rnd (x - y)) < two 1024 := rnd_fin (by simp only [fabs]; grind)
    have s1 := has_sub (has_num x) (has_num y) f1
    have u1 := rnd_le gx (show x - y ≤ x by grind)
    have l1 := rnd_err (x - y)
    have f2 : fabs (rnd (rnd (x - y) + k)) < two 1024 := by
      apply rnd_fin
      have := rnd_ge (grid_neg grid_100) l0
      simp only [fabs]; grind
    refine ⟨_, has_add s1 (has_num k) f2, ?_⟩
    have l2 := rnd_err (rnd (x - y) + k)
    have m1 : mag (x - y) ≤ 2 * (z + 100) := by
      rw [eps_val] at hx; simp only [mag, fabs] at *; grind
    have m2 : mag (rnd (x - y) + k) ≤ 3 * (z + 100) := by
      rw [eps_val] at hx l1; generalize rnd (x - y) = p at *; generalize mag (x - y) = m at *
      simp only [mag, fabs] at *; grind
    rw [eps_val] at *
    generalize rnd (rnd (x - y) + k) = r at *
    generalize mag (rnd (x - y) + k) = m' at *
    generalize mag (x - y) = m at *
    generalize rnd (x - y) = p at *
    clear f1 f2 s1 u1
    simp only [fabs] at *
    grind
  obtain ⟨r1, ⟨f1, rfl⟩, e1⟩ := key a ga a1 a2 ha
  obtain ⟨r2, ⟨f2, rfl⟩, e2⟩ := key b gb b1 b2 hb
  refine .inr ⟨f1, f2, ?_⟩
  generalize (((Dbl.num a).sub (.num y)).add (.num k)).val = r1 at *
  generalize (((Dbl.num b).sub (.num y)).add (.num k)).val = r2 at *
  have m : z + 100 ≤ 1000 * mag r2 := by
    have := mag_one r2; have := mag_abs r2
    rw [eps_val] at e2
    generalize mag r2 = m at *
    simp only [fabs] at *; grind
  rw [eps_val] at *
  generalize mag r2 = m at *
  simp only [fabs] at *; grind

/-- `bounceOut` of the reference implementation against its table, with a tolerance of 1e-11. -/
theorem bounceOut_within (H : Host) (n : Nat) (t : Dbl) (ht : IsDbl t) :
    Within (1 / 100000000000) (callFn H reference (n + 1) "bounceOut" t) (callFn H table (n + 1) "bounceOut" t) := by
  simp only [callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, ite_true, String.reduceEq, ite_false]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  rename_i h
  rw [lit_108]
  cases t with
  | nan => exact .inl rfl
  | inf s =>
    cases s
    · exact .inl (by simp [Dbl.mul, Dbl.isNeg])
    · exact absurd (by decide +kernel) h
  | zero s => cases s <;> exact absurd (by decide +kernel) h
  | num q =>
    obtain ⟨_, hq, _⟩ := ht
    have h9 : ∃ c, (litD 9 0).div (litD 10 0) = .num c ∧ 9/10 ≤ c + 1/1000 := ⟨((litD 9 0).div (litD 10 0)).val, by decide +kernel⟩
    obtain ⟨c9, h9, h9'⟩ := h9
    rw [h9] at h
    have hq9 : 9/10 ≤ q + 1/1000 := by simp [Dbl.lt, Dbl.val] at h; grind
    have q0 : (8:Rat)/10 ≤ q := by grind
    have hy : ∃ c, litD 2052 2 = .num c ∧ 205/10 ≤ c ∧ c ≤ 206/10 := ⟨(litD 2052 2).val, by decide +kernel⟩
    obtain ⟨c, hc, hc1, hc2⟩ := hy
    have hk : ∃ k, litD 1072 2 = .num k ∧ 0 ≤ k ∧ k ≤ 11 := ⟨(litD 1072 2).val, by decide +kernel⟩
    obtain ⟨k, hk, hk1, hk2⟩ := hk
    rw [hc, hk]
    rcases bounce_products hq hq9 with ⟨e1, e2⟩ | ⟨a, b, e1, e2, ga, gb, a1, b1, q1, ea, eb⟩
    · rw [e1, e2]; exact .inl rfl
    · rw [e1, e2]
      have y1 := Rat.mul_le_mul_of_nonneg_right hc1 (show 0 ≤ q by grind)
      have y2 := Rat.mul_le_mul_of_nonneg_right hc2 (show 0 ≤ q by grind)
      have y3 := rnd_rel (show 1/2 ≤ c * q by grind)
      rw [eps_val] at y3
      have big : 21 * two 520 < two 1024 := by decide +kernel
      rw [mul_num (show 1/2 ≤ c * q by grind), ite_eq_right (by grind)]
      obtain ⟨c1, c2⟩ := c108_bounds
      have qq : 0 ≤ q * q := Rat.mul_nonneg (by grind) (by grind)
      have z1 := Rat.mul_le_mul_of_nonneg_right c1 qq
      have z2 := Rat.mul_le_mul_of_nonneg_right c2 qq
      exact bounce_sum ga gb a1 b1 q0 (by grind) (by grind) ea eb (by grind) (by grind) hk1 hk2

/-! ### `bounceIn` and `bounceInOut` -/

theorem mag_le_add (x y : Rat) : mag x ≤ mag y + fabs (x - y) := by
  simp only [mag, fabs]; grind

/-- Rounding keeps two close numbers close. -/
theorem rnd_pair {u w k : Rat} (k1 : 1 / 1000000000000 ≤ k) (k2 : k ≤ 1 / 1000000000)
    (h : fabs (u - w) ≤ 3 * k * mag w) : fabs (rnd u - rnd w) ≤ 4 * k * mag (rnd w) := by
  have a := rnd_err u
  have b := rnd_err w
  have c := mag_le_add u w
  have d := mag_le_add w (rnd w)
  have m := mag_one w
  have e1 := Rat.mul_le_mul_of_nonneg_right k1 (show 0 ≤ mag w by grind)
  have e2 := Rat.mul_le_mul_of_nonneg_right k2 (show 0 ≤ mag w by grind)
  have f : fabs (w - rnd w) = fabs (rnd w - w) := by rw [← fabs_neg]; congr 1; grind
  rw [f] at d
  have e3 := Rat.mul_le_mul_of_nonneg_left (show mag w - eps * mag w ≤ mag (rnd w) by grind) (show 0 ≤ k by grind)
  have e4 := Rat.mul_le_mul_of_nonneg_right e2 (show 0 ≤ eps by decide +kernel)
  rw [eps_val] at *
  generalize mag (rnd w) = m' at *
  generalize mag w = m0 at *
  generalize mag u = m1 at *
  generalize rnd u = r at *
  generalize rnd w = r' at *
  simp only [fabs] at *
  grind

/-- An operation that does not enlarge differences and does not shrink large values by more than
    a factor of 2 keeps results close. -/
theorem within_op {k : Rat} {r v : Dbl} (f : Dbl → Dbl) (g : Rat → Rat) (hr : IsDbl r) (hv : IsDbl v)
    (k1 : 1 / 1000000000000 ≤ k) (k2 : k ≤ 1 / 1000000000) (h : Within k r v)
    (hf : ∀ d x, Has d x → fabs (rnd (g x)) < two 1024 → Has (f d) (rnd (g x)))
    (hg : ∀ x, Grid x → fabs x < two 1024 → fabs (rnd (g x)) < two 1024)
    (g1 : ∀ x y, fabs (g x - g y) ≤ fabs (x - y)) (g2 : ∀ x, mag x ≤ 3 * mag (g x)) :
    Within (4 * k) (f r) (f v) := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact .inl (by rw [h])
  · obtain ⟨a1, a2⟩ := isDbl_val hr
    obtain ⟨b1, b2⟩ := isDbl_val hv
    obtain ⟨c1, c2⟩ := hf r _ ⟨h1, rfl⟩ (hg _ a1 a2)
    obtain ⟨d1, d2⟩ := hf v _ ⟨h2, rfl⟩ (hg _ b1 b2)
    refine .inr ⟨c1, d1, ?_⟩
    rw [c2, d2]
    refine rnd_pair k1 k2 (Rat.le_trans (g1 _ _) (Rat.le_trans h3 ?_))
    have := Rat.mul_le_mul_of_nonneg_left (g2 v.val) (show 0 ≤ k by grind)
    grind

theorem within_sub_one {k : Rat} {r v : Dbl} (hr : IsDbl r) (hv : IsDbl v)
    (k1 : 1 / 1000000000000 ≤ k) (k2 : k ≤ 1 / 1000000000) (h : Within k r v) :
    Within (4 * k) ((Dbl.num 1).sub r) ((Dbl.num 1).sub v) := by
  refine within_op (fun d => (Dbl.num 1).sub d) (fun x => 1 - x) hr hv k1 k2 h
    (fun d x hd hx => has_sub (has_num 1) hd hx) ?_ ?_ ?_
  · intro x gx hx
    have a := grid_le_max gx (by have := le_fabs x; grind)
    have b := grid_le_max (grid_neg gx) (by have := neg_le_fabs x; grind)
    have e : maxD = two 1024 - 2 * two 970 := by decide +kernel
    have e2 : 2 < two 970 := by decide +kernel
    have e3 : 4 * two 970 < two 1024 := by decide +kernel
    exact rnd_fin (by simp only [fabs]; grind)
  · intro x y; simp only [fabs]; grind
  · intro x; simp only [mag, fabs]; grind

theorem within_half {k : Rat} {r v : Dbl} (hr : IsDbl r) (hv : IsDbl v)
    (k1 : 1 / 1000000000000 ≤ k) (k2 : k ≤ 1 / 1000000000) (h : Within k r v) :
    Within (4 * k) ((Dbl.num (1/2)).mul r) ((Dbl.num (1/2)).mul v) := by
  refine within_op (fun d => (Dbl.num (1/2)).mul d) (fun x => 1/2 * x) hr hv k1 k2 h
    (fun d x hd hx => has_mul (has_num (1/2)) hd hx) ?_ ?_ ?_
  · intro x gx hx
    have e : 4 * two 970 < two 1024 := by decide +kernel
    exact rnd_fin (by simp only [fabs] at *; grind)
  · intro x y; simp only [fabs]; grind
  · intro x; simp only [mag, fabs]; grind

theorem within_add_half {k : Rat} {r v : Dbl} (hr : IsDbl r) (hv : IsDbl v)
    (k1 : 1 / 1000000000000 ≤ k) (k2 : k ≤ 1 / 1000000000) (h : Within k r v) :
    Within (4 * k) (r.add (.num (1/2))) (v.add (.num (1/2))) := by
  refine within_op (fun d => d.add (.num (1/2))) (fun x => x + 1/2) hr hv k1 k2 h
    (fun d x hd hx => has_add hd (has_num (1/2)) hx) ?_ ?_ ?_
  · intro x gx hx
    have a := grid_le_max gx (by have := le_fabs x; grind)
    have b := grid_le_max (grid_neg gx) (by have := neg_le_fabs x; grind)
    have e : maxD = two 1024 - 2 * two 970 := by decide +kernel
    have e2 : 2 < two 970 := by decide +kernel
    have e3 : 4 * two 970 < two 1024 := by decide +kernel
    exact rnd_fin (by simp only [fabs]; grind)
  · intro x y; simp only [fabs]; grind
  · intro x; simp only [mag, fabs]; grind

theorem isDbl_neg {d : Dbl} (h : IsDbl d) : IsDbl d.neg := by
  cases d <;> first | trivial | exact ⟨by have := h.1; grind, grid_neg h.2.1, by rw [fabs_neg]; exact h.2.2⟩
theorem isDbl_sub (a b : Dbl) : IsDbl (a.sub b) := isDbl_add _ _

/-- The results of `bounceOut`, of the table and of the reference, are Numbers. -/
theorem bounceOut_isDbl (H : Host) (n : Nat) (t : Dbl) :
    IsDbl (callFn H reference (n + 1) "bounceOut" t) ∧ IsDbl (callFn H table (n + 1) "bounceOut" t) := by
  simp only [callFn, table, reference, evalBody, Ex.eval, Cnd.eval, Env.get, ite_true, String.reduceEq, ite_false]
  constructor <;> (repeat' split) <;> first | exact isDbl_mul _ _ | exact isDbl_add _ _

/-- lib.easing.bounce: for every Number `t`, `bounceOut(t)`, `bounceIn(t)` and `bounceInOut(t)` of
    the reference implementation are conforming results of the tables. -/
theorem bounce_conforms (H : Host) (t : Dbl) (ht : IsDbl t) :
    Conforms (run H reference "bounceOut" t) (run H table "bounceOut" t) ∧
    Conforms (run H reference "bounceIn" t) (run H table "bounceIn" t) ∧
    Conforms (run H reference "bounceInOut" t) (run H table "bounceInOut" t) := by
  refine ⟨(bounceOut_within H 1 t ht).conforms (by decide +kernel), ?_, ?_⟩
  · have e : ∀ M : Module, M "bounceIn" = some [.ret (.sub (.lit 1 0) (.call "bounceOut" (.sub (.lit 1 0) (.var "t"))))] →
        run H M "bounceIn" t = (litD 1 0).sub (callFn H M 1 "bounceOut" ((litD 1 0).sub t)) := by
      intro M h; simp only [run]; rw [callFn, h]; simp [evalBody, Ex.eval, Env.get]
    rw [e reference rfl, e table rfl, lit_one]
    have w := bounceOut_within H 0 ((Dbl.num 1).sub t) (isDbl_sub _ _)
    obtain ⟨d1, d2⟩ := bounceOut_isDbl H 0 ((Dbl.num 1).sub t)
    exact (within_sub_one d1 d2 (by decide +kernel) (by decide +kernel) w).conforms (by decide +kernel)
  · simp only [run]
    rw [callFn, callFn]
    simp only [reference, table, evalBody, Ex.eval, Cnd.eval, Env.get, ite_true]
    rw [lit_one, lit_half, lit_two, Dbl.mul_comm t (.num 2)]
    split
    · have w := bounceOut_within H 0 ((Dbl.num 1).sub ((Dbl.num 2).mul t)) (isDbl_sub _ _)
      obtain ⟨d1, d2⟩ := bounceOut_isDbl H 0 ((Dbl.num 1).sub ((Dbl.num 2).mul t))
      have w := within_sub_one d1 d2 (by decide +kernel) (by decide +kernel) w
      exact (within_half (isDbl_sub _ _) (isDbl_sub _ _) (by decide +kernel) (by decide +kernel) w).conforms (by decide +kernel)
    · have w := bounceOut_within H 0 (((Dbl.num 2).mul t).sub (.num 1)) (isDbl_sub _ _)
      obtain ⟨d1, d2⟩ := bounceOut_isDbl H 0 (((Dbl.num 2).mul t).sub (.num 1))
      have w := within_half d1 d2 (by decide +kernel) (by decide +kernel) w
      exact (within_add_half (isDbl_mul _ _) (isDbl_mul _ _) (by decide +kernel) (by decide +kernel) w).conforms (by decide +kernel)

end Pkg21StdlibMotion01
end SvelteStdlib
