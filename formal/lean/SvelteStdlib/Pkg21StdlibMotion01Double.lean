/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the Number values of ECMAScript and
  their arithmetic (IEEE 754 binary64, rounding to nearest, ties to even), which
  sec-stdlib-motion-conventions names as the arithmetic of the formulas of chapter 21.

  A finite nonzero double is the rational number that it stands for; zeros have a sign. `rnd` is
  the rounding of a rational number with an unbounded exponent above, `toDbl` adds the overflow to
  an infinity. `rnd_nearest` proves that no double is closer than `rnd q`, `rnd_double` that every
  double is its own rounding, and `rnd_err` gives the error of one operation.
-/
import SvelteStdlib.Motion

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-! ### Absolute values and powers of 2 -/

theorem fabs_nonneg (x : Rat) : 0 ≤ fabs x := by simp only [fabs]; split <;> grind
theorem le_fabs (x : Rat) : x ≤ fabs x := by simp only [fabs]; split <;> grind
theorem neg_le_fabs (x : Rat) : -x ≤ fabs x := by simp only [fabs]; split <;> grind
theorem fabs_le {x b : Rat} (h1 : x ≤ b) (h2 : -x ≤ b) : fabs x ≤ b := by
  simp only [fabs]; split <;> grind
theorem fabs_neg (x : Rat) : fabs (-x) = fabs x := by simp only [fabs]; split <;> split <;> grind
theorem fabs_add (x y : Rat) : fabs (x + y) ≤ fabs x + fabs y := by
  simp only [fabs]; split <;> split <;> split <;> grind
theorem fabs_mul (x y : Rat) : fabs (x * y) = fabs x * fabs y := by
  have key : ∀ x y : Rat, 0 ≤ x → 0 ≤ y → fabs (x * y) = fabs x * fabs y := by
    intro x y hx hy
    have := Rat.mul_nonneg hx hy
    simp only [fabs]; split <;> split <;> split <;> grind
  rcases Rat.le_total (a := 0) (b := x) with hx | hx <;> rcases Rat.le_total (a := 0) (b := y) with hy | hy
  · exact key x y hx hy
  · have := key x (-y) hx (by grind)
    rw [fabs_neg] at this; rw [← this, ← fabs_neg]; congr 1; grind
  · have := key (-x) y (by grind) hy
    rw [fabs_neg] at this; rw [← this, ← fabs_neg]; congr 1; grind
  · have := key (-x) (-y) (by grind) (by grind)
    rw [fabs_neg, fabs_neg] at this; rw [← this]; congr 1; grind

/-- `2 ** k` for an integer `k` (sec-stdlib-motion-conventions). -/
def two (k : Int) : Rat := (2 : Rat) ^ k

theorem two_pos (k : Int) : 0 < two k := Rat.zpow_pos (by decide)
theorem two_add (a b : Int) : two (a + b) = two a * two b := Rat.zpow_add (by decide) a b
theorem two_nat (n : Nat) : two n = ((2 ^ n : Nat) : Rat) := by
  simp only [two, Rat.zpow_natCast]; simp
theorem two_one : two 1 = 2 := by decide +kernel
theorem two_zero : two 0 = 1 := by decide +kernel
theorem two_le {a b : Int} (h : a ≤ b) : two a ≤ two b := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + n := ⟨(b - a).toNat, by omega⟩
  subst hn
  rw [two_add, two_nat]
  have h1 : (1 : Rat) ≤ ((2 ^ n : Nat) : Rat) := by
    have : ((1 : Nat) : Rat) ≤ ((2 ^ n : Nat) : Rat) := Rat.natCast_le_natCast.mpr Nat.one_le_two_pow
    simpa using this
  have := Rat.mul_le_mul_of_nonneg_left h1 (Rat.le_of_lt (two_pos a))
  grind
theorem two_lt {a b : Int} (h : a < b) : two a < two b := by
  have h1 := two_le (show a + 1 ≤ b by omega)
  rw [two_add, two_one] at h1
  have := two_pos a
  grind
theorem two_split (a b : Int) : two a = two b * two (a - b) := by
  rw [← two_add]; congr 1; omega

/-! ### Rounding -/

/-- The exponent of a nonzero rational number: `2 ** lg q <= |q| < 2 ** (lg q + 1)`
    (sec-stdlib-motion-conventions). -/
def lg (q : Rat) : Int :=
  let e : Int := (q.num.natAbs.log2 : Int) - (q.den.log2 : Int)
  if two e ≤ fabs q then e else e - 1

theorem fabs_num_den (q : Rat) : fabs q * (q.den : Rat) = (q.num.natAbs : Rat) := by
  have h : q * (q.den : Rat) = (q.num : Rat) := by
    have h1 := Rat.num_divInt_den q
    have h2 := Rat.divInt_eq_div q.num q.den
    rw [h1] at h2
    have h3 : ((q.den : Int) : Rat) ≠ 0 := by
      have := q.den_nz
      simpa using this
    have h4 := Rat.div_mul_cancel (a := (q.num : Rat)) h3
    rw [← h2] at h4
    exact h4
  have hd : 0 ≤ (q.den : Rat) := Rat.natCast_nonneg
  have hf : fabs (q.den : Rat) = (q.den : Rat) := by simp only [fabs]; split <;> grind
  rw [← hf, ← fabs_mul, h]
  have : (q.num.natAbs : Rat) = ((q.num.natAbs : Int) : Rat) := rfl
  rw [this]
  simp only [fabs]
  split
  · rename_i hn
    have hn' : q.num < 0 := by
      rw [← Rat.intCast_neg_iff]; exact hn
    have : ((q.num.natAbs : Int)) = -q.num := by omega
    rw [this]; simp
  · rename_i hn
    have hn' : ¬ q.num < 0 := by
      rw [← Rat.intCast_neg_iff]; exact hn
    have : ((q.num.natAbs : Int)) = q.num := by omega
    rw [this]

theorem lg_spec {q : Rat} (hq : q ≠ 0) : two (lg q) ≤ fabs q ∧ fabs q < two (lg q + 1) := by
  have hn : q.num.natAbs ≠ 0 := by
    have : q.num ≠ 0 := fun h => hq (Rat.num_eq_zero.mp h)
    omega
  have hnd := fabs_num_den q
  have n1 : ((2 ^ q.num.natAbs.log2 : Nat) : Rat) ≤ (q.num.natAbs : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.log2_self_le hn)
  have n2 : (q.num.natAbs : Rat) < ((2 ^ (q.num.natAbs.log2 + 1) : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr Nat.lt_log2_self
  have d1 : ((2 ^ q.den.log2 : Nat) : Rat) ≤ (q.den : Rat) :=
    Rat.natCast_le_natCast.mpr (Nat.log2_self_le q.den_nz)
  have d2 : (q.den : Rat) < ((2 ^ (q.den.log2 + 1) : Nat) : Rat) :=
    Rat.natCast_lt_natCast.mpr Nat.lt_log2_self
  rw [← two_nat] at n1 n2 d1 d2
  generalize ha : q.num.natAbs.log2 = a at *
  generalize hb : q.den.log2 = b at *
  generalize hN : (q.num.natAbs : Rat) = N at *
  generalize hD : (q.den : Rat) = D at *
  have hD0 : 0 < D := by rw [← hD]; exact Rat.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
  have hq0 := fabs_nonneg q
  -- |q| < 2 ** (a - b + 1)
  have up : fabs q < two ((a : Int) - b + 1) := by
    apply Rat.lt_of_mul_lt_mul_right (c := D) _ (Rat.le_of_lt hD0)
    have e1 : two (((a + 1 : Nat) : Int)) = two ((a : Int) - b + 1) * two (b : Int) := by
      rw [← two_add]; congr 1; omega
    have := Rat.mul_le_mul_of_nonneg_left d1 (Rat.le_of_lt (two_pos ((a : Int) - b + 1)))
    grind
  have lo : two ((a : Int) - b - 1) ≤ fabs q := by
    apply Rat.le_of_mul_le_mul_right (c := D) _ hD0
    have e1 : two ((a : Int)) = two ((a : Int) - b - 1) * two (((b + 1 : Nat) : Int)) := by
      rw [← two_add]; congr 1; omega
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt d2) (Rat.le_of_lt (two_pos ((a : Int) - b - 1)))
    grind
  simp only [lg, ha, hb]
  split
  · exact ⟨by assumption, up⟩
  · refine ⟨lo, ?_⟩
    have : (a : Int) - b - 1 + 1 = a - b := by omega
    rw [this]; grind

/-- The nearest integer, a tie going to the even one (sec-stdlib-motion-conventions). -/
def roundEven (x : Rat) : Int :=
  let f := x.floor
  let d := x - (f : Rat)
  if d < 1/2 then f else if 1/2 < d then f + 1 else if f % 2 = 0 then f else f + 1

theorem roundEven_near (x : Rat) (n : Int) : fabs ((roundEven x : Rat) - x) ≤ fabs ((n : Rat) - x) := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  rw [Rat.intCast_add] at h2
  have h3 : ((1 : Int) : Rat) = 1 := rfl
  rw [h3] at h2
  have hc : ((n : Rat) ≤ (x.floor : Rat)) ∨ ((x.floor : Rat) + 1 ≤ (n : Rat)) := by
    rcases Int.lt_or_le x.floor n with h | h
    · right
      have : ((x.floor + 1 : Int) : Rat) ≤ (n : Rat) := Rat.intCast_le_intCast.mpr h
      rw [Rat.intCast_add] at this; exact this
    · left; exact Rat.intCast_le_intCast.mpr h
  have hr : (roundEven x : Rat) = (x.floor : Rat) ∧ x - (x.floor : Rat) ≤ 1/2 ∨
      (roundEven x : Rat) = (x.floor : Rat) + 1 ∧ 1/2 ≤ x - (x.floor : Rat) := by
    simp only [roundEven]
    split
    · left; exact ⟨rfl, by grind⟩
    · split
      · right; exact ⟨by rw [Rat.intCast_add]; rfl, by grind⟩
      · split
        · left; exact ⟨rfl, by grind⟩
        · right; exact ⟨by rw [Rat.intCast_add]; rfl, by grind⟩
  rcases hr with ⟨e, hr⟩ | ⟨e, hr⟩ <;> rw [e] <;> rcases hc with hc | hc <;> simp only [fabs] <;>
    split <;> split <;> grind

theorem roundEven_half (x : Rat) : fabs ((roundEven x : Rat) - x) ≤ 1/2 := by
  have h1 := Rat.floor_le x
  have h2 := Rat.lt_floor_add_one x
  rw [Rat.intCast_add] at h2
  have h3 : ((1 : Int) : Rat) = 1 := rfl
  rw [h3] at h2
  have a := roundEven_near x x.floor
  have b := roundEven_near x (x.floor + 1)
  rw [Rat.intCast_add, h3] at b
  simp only [fabs] at *
  grind

/-- The exponent of the distance between the doubles around `q`: 53 significant bits, and never
    below the subnormal spacing `2 ** -1074` (sec-stdlib-motion-conventions). -/
def ulpExp (q : Rat) : Int := max (lg q - 52) (-1074)

/-- Rounding to the nearest number with 53 significant bits, ties to even
    (sec-stdlib-motion-conventions). -/
def rnd (q : Rat) : Rat := if q = 0 then 0 else (roundEven (q / two (ulpExp q)) : Rat) * two (ulpExp q)

/-- The numbers `m * 2 ** e` with `|m| < 2 ** 53` and `e >= -1074`: the finite doubles, with an
    exponent that is not bounded above (sec-stdlib-motion-conventions). -/
def Grid (r : Rat) : Prop := ∃ m e : Int, m.natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ r = (m : Rat) * two e

/-- The error of `rnd` is at most half of the distance between the doubles around `q`. -/
theorem rnd_half (q : Rat) : fabs (rnd q - q) ≤ two (ulpExp q) / 2 := by
  simp only [rnd]
  split
  · subst_vars
    have := two_pos (ulpExp 0)
    simp only [fabs]; split <;> grind
  · have hu := two_pos (ulpExp q)
    have hne : two (ulpExp q) ≠ 0 := by grind
    generalize two (ulpExp q) = u at *
    have h := roundEven_half (q / u)
    have e : (roundEven (q / u) : Rat) * u - q = ((roundEven (q / u) : Rat) - q / u) * u := by grind
    rw [e, fabs_mul]
    have hf : fabs u = u := by simp only [fabs]; split <;> grind
    rw [hf]
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hu)
    grind

/-- Every `m * 2 ** e` at or above the binade of the exponent `k + 52` is a multiple of `2 ** k`. -/
theorem grid_multiple {d : Rat} (hd : Grid d) (k : Int) (h : two (k + 52) ≤ fabs d ∨ k = -1074) :
    ∃ n : Int, d = (n : Rat) * two k := by
  obtain ⟨m, e, hm, he, rfl⟩ := hd
  have key : k ≤ e → ∃ n : Int, (m : Rat) * two e = (n : Rat) * two k := by
    intro hke
    obtain ⟨j, hj⟩ : ∃ j : Nat, e = k + j := ⟨(e - k).toNat, by omega⟩
    subst hj
    refine ⟨m * ((2 ^ j : Nat) : Int), ?_⟩
    rw [two_add, two_nat, Rat.intCast_mul, Rat.intCast_natCast]
    grind
  rcases h with h | h
  · rcases Int.lt_or_le e k with hlt | hge
    · -- the number is below the binade, or 0
      exfalso
      have h1 : fabs ((m : Rat) * two e) < two (k + 52) := by
        rw [fabs_mul]
        have e2 : fabs (two e) = two e := by have := two_pos e; simp only [fabs]; split <;> grind
        have e1 : fabs (m : Rat) ≤ two 53 := by
          rw [show (53 : Int) = ((53 : Nat) : Int) from rfl, two_nat]
          have hh : ((m.natAbs : Int)) ≤ ((2 ^ 53 : Nat) : Int) := by omega
          have hh2 := Rat.intCast_le_intCast.mpr hh
          apply fabs_le
          · exact Rat.le_trans (Rat.intCast_le_intCast.mpr (by omega)) hh2
          · rw [← Rat.intCast_neg]; exact Rat.le_trans (Rat.intCast_le_intCast.mpr (by omega)) hh2
        have e1' : fabs (m : Rat) < two 53 := by
          have hh : ((m.natAbs : Nat) : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr hm
          rw [show (53 : Int) = ((53 : Nat) : Int) from rfl, two_nat]
          rcases Int.le_total 0 m with h0 | h0
          · have : (m : Rat) = ((m.natAbs : Nat) : Rat) := by
              rw [← Rat.intCast_natCast]; congr 1; omega
            rw [this]
            have hn : (0 : Rat) ≤ ((m.natAbs : Nat) : Rat) := Rat.natCast_nonneg
            generalize ((m.natAbs : Nat) : Rat) = z at *
            simp only [fabs]; split <;> grind
          · have : (m : Rat) = -((m.natAbs : Nat) : Rat) := by
              rw [← Rat.intCast_natCast, ← Rat.intCast_neg]; congr 1; omega
            rw [this, fabs_neg]
            have hn : (0 : Rat) ≤ ((m.natAbs : Nat) : Rat) := Rat.natCast_nonneg
            generalize ((m.natAbs : Nat) : Rat) = z at *
            simp only [fabs]; split <;> grind
        rw [e2]
        have := Rat.mul_lt_mul_of_pos_right e1' (two_pos e)
        rw [← two_add] at this
        have h3 := two_le (show 53 + e ≤ k + 52 by omega)
        grind
      grind
    · exact key hge
  · exact key (by omega)

/-- The result of `rnd` has 53 significant bits. -/
theorem rnd_grid (q : Rat) : Grid (rnd q) := by
  by_cases hq : q = 0
  · exact ⟨0, 0, by decide, by decide, by simp [rnd, hq]⟩
  · have hr : rnd q = (roundEven (q / two (ulpExp q)) : Rat) * two (ulpExp q) := by simp [rnd, hq]
    have hhalf := rnd_half q
    have hu := two_pos (ulpExp q)
    have hE : -1074 ≤ ulpExp q := by simp only [ulpExp]; omega
    have hE2 : lg q + 1 ≤ 53 + ulpExp q := by simp only [ulpExp]; omega
    -- the quotient has at most 53 bits
    have hlt : fabs q < two 53 * two (ulpExp q) := by
      rw [← two_add]
      have := (lg_spec hq).2
      have := two_le hE2
      grind
    generalize hm : roundEven (q / two (ulpExp q)) = m at *
    have hx : fabs (q / two (ulpExp q)) < two 53 := by
      apply Rat.lt_of_mul_lt_mul_right (c := two (ulpExp q)) _ (Rat.le_of_lt hu)
      have hf : fabs (two (ulpExp q)) = two (ulpExp q) := by simp only [fabs]; split <;> grind
      rw [← hf, ← fabs_mul, hf]
      have : q / two (ulpExp q) * two (ulpExp q) = q := Rat.div_mul_cancel (by grind)
      rw [this]; exact hlt
    have hm1 := roundEven_near (q / two (ulpExp q)) ((2 ^ 53 : Nat) : Int)
    have hm2 := roundEven_near (q / two (ulpExp q)) (-((2 ^ 53 : Nat) : Int))
    rw [hm] at hm1 hm2
    rw [Rat.intCast_neg] at hm2
    have ht : ((((2 ^ 53 : Nat) : Int)) : Rat) = two 53 := by decide +kernel
    rw [ht] at hm1 hm2
    generalize q / two (ulpExp q) = x at *
    have hb : fabs (m : Rat) ≤ two 53 := by
      simp only [fabs] at *; grind
    have hb' : m.natAbs ≤ 2 ^ 53 := by
      rw [← ht] at hb
      have h1 : ((m : Int) : Rat) ≤ (((2 ^ 53 : Nat) : Int) : Rat) := Rat.le_trans (le_fabs _) hb
      have h2 : ((-m : Int) : Rat) ≤ (((2 ^ 53 : Nat) : Int) : Rat) := by
        rw [Rat.intCast_neg]; exact Rat.le_trans (neg_le_fabs _) hb
      have h1 := Rat.intCast_le_intCast.mp h1
      have h2 := Rat.intCast_le_intCast.mp h2
      omega
    rcases Nat.lt_or_ge m.natAbs (2 ^ 53) with h | h
    · exact ⟨m, ulpExp q, h, hE, hr⟩
    · -- 2 ** 53 * 2 ** e = 2 ** 52 * 2 ** (e + 1)
      have : m = 2 ^ 53 ∨ m = -(2 ^ 53) := by omega
      rcases this with rfl | rfl
      · refine ⟨2 ^ 52, ulpExp q + 1, by decide, by omega, ?_⟩
        rw [hr, two_add, two_one]
        have a : (((2 : Int) ^ 53 : Int) : Rat) = 2 * (((2 : Int) ^ 52 : Int) : Rat) := by decide +kernel
        rw [a]; grind
      · refine ⟨-(2 ^ 52), ulpExp q + 1, by decide, by omega, ?_⟩
        rw [hr, two_add, two_one]
        have a : ((-((2 : Int) ^ 53) : Int) : Rat) = 2 * ((-((2 : Int) ^ 52) : Int) : Rat) := by decide +kernel
        rw [a]; grind

/-- `rnd` rounds to nearest: no number with 53 significant bits is closer to `q`. -/
theorem rnd_nearest (q : Rat) {d : Rat} (hd : Grid d) : fabs (rnd q - q) ≤ fabs (d - q) := by
  by_cases hq : q = 0
  · have : rnd q = 0 := by simp [rnd, hq]
    rw [this, hq]
    have := fabs_nonneg (d - 0)
    simp only [fabs] at *; grind
  · have hr : rnd q = (roundEven (q / two (ulpExp q)) : Rat) * two (ulpExp q) := by simp [rnd, hq]
    have hu := two_pos (ulpExp q)
    have hf : fabs (two (ulpExp q)) = two (ulpExp q) := by simp only [fabs]; split <;> grind
    have hE : -1074 ≤ ulpExp q := by simp only [ulpExp]; omega
    have mult : ∀ n : Int, fabs (rnd q - q) ≤ fabs ((n : Rat) * two (ulpExp q) - q) := by
      intro n
      have h := roundEven_near (q / two (ulpExp q)) n
      have hne : two (ulpExp q) ≠ 0 := by grind
      have e : ∀ k : Rat, k * two (ulpExp q) - q = (k - q / two (ulpExp q)) * two (ulpExp q) := by
        intro k; grind
      rw [hr, e, e, fabs_mul, fabs_mul, hf]
      exact Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hu)
    by_cases hbig : two (ulpExp q + 52) ≤ fabs d ∨ ulpExp q = -1074
    · obtain ⟨n, hn⟩ := grid_multiple hd _ hbig
      rw [hn]; exact mult n
    · -- `d` is below the binade of `q`, whose lower end is a multiple of the spacing
      have hE2 : ulpExp q + 52 = lg q := by simp only [ulpExp] at *; omega
      have hlo := (lg_spec hq).1
      rw [← hE2] at hlo
      have hd' : fabs d < two (ulpExp q + 52) := by grind
      have ht : two (ulpExp q + 52) = (((2 ^ 52 : Nat) : Int) : Rat) * two (ulpExp q) := by
        rw [two_add]
        have : two 52 = (((2 ^ 52 : Nat) : Int) : Rat) := by decide +kernel
        rw [this]; grind
      rcases Rat.le_total (a := 0) (b := q) with h0 | h0
      · have m := mult ((2 ^ 52 : Nat) : Int)
        rw [← ht] at m
        generalize two (ulpExp q + 52) = B at *
        simp only [fabs] at *; grind
      · have m := mult (-((2 ^ 52 : Nat) : Int))
        rw [Rat.intCast_neg] at m
        have : -(((2 ^ 52 : Nat) : Int) : Rat) * two (ulpExp q) = -two (ulpExp q + 52) := by rw [ht]; grind
        rw [this] at m
        generalize two (ulpExp q + 52) = B at *
        simp only [fabs] at *; grind

/-- A number with 53 significant bits is its own rounding. -/
theorem rnd_fix {d : Rat} (hd : Grid d) : rnd d = d := by
  have := rnd_nearest d hd
  simp only [fabs] at this; grind

/-- The relative error of one rounding, 2 ** -53. (sec-stdlib-motion-conventions) -/
def eps : Rat := two (-53)

theorem eps_val : eps = 1 / 9007199254740992 := by decide +kernel

/-- The larger of 1 and the magnitude of a number (sec-stdlib-motion-conventions). -/
def mag (x : Rat) : Rat := if fabs x < 1 then 1 else fabs x

theorem mag_one (x : Rat) : 1 ≤ mag x := by simp only [mag]; split <;> grind
theorem mag_abs (x : Rat) : fabs x ≤ mag x := by simp only [mag]; split <;> grind

/-- The error of one rounding: 2 ** -53 of the larger of 1 and the magnitude; relative if the
    number is not in the range of the subnormal doubles. -/
theorem rnd_err_rel {q : Rat} (h : two (-1022) ≤ fabs q) : fabs (rnd q - q) ≤ eps * fabs q := by
  have hq : q ≠ 0 := by
    intro h0; subst h0; have := two_pos (-1022); simp only [fabs] at h; grind
  have hh := rnd_half q
  have ⟨h1, h2⟩ := lg_spec hq
  have : -1022 < lg q + 1 := by
    rcases Int.lt_or_le (-1022) (lg q + 1) with h3 | h3
    · exact h3
    · have := two_le h3; grind
  have hu : ulpExp q = lg q + -52 := by simp only [ulpExp]; omega
  rw [hu, two_add] at hh
  have e : eps = two (-52) / 2 := by decide +kernel
  have := Rat.mul_le_mul_of_nonneg_right h1 (Rat.le_of_lt (two_pos (-52)))
  rw [e]; grind

theorem rnd_err (q : Rat) : fabs (rnd q - q) ≤ eps * mag q := by
  have he : 0 < eps := two_pos _
  by_cases h : two (-1022) ≤ fabs q
  · have := rnd_err_rel h
    have := Rat.mul_le_mul_of_nonneg_left (mag_abs q) (Rat.le_of_lt he)
    grind
  · have hh := rnd_half q
    by_cases hq : q = 0
    · subst hq
      have : rnd 0 = 0 := by simp [rnd]
      rw [this]
      have a := Rat.mul_le_mul_of_nonneg_left (mag_one 0) (Rat.le_of_lt he)
      simp only [fabs]; grind
    · have h1 := (lg_spec hq).1
      have : lg q < -1022 := by
        rcases Int.lt_or_le (lg q) (-1022) with h3 | h3
        · exact h3
        · have := two_le h3; grind
      have hu : ulpExp q = -1074 := by simp only [ulpExp]; omega
      rw [hu] at hh
      have a := Rat.mul_le_mul_of_nonneg_left (mag_one q) (Rat.le_of_lt he)
      have b : two (-1074) / 2 ≤ eps := by decide +kernel
      grind

/-- Rounding does not cross a double: it is monotone against the doubles. -/
theorem rnd_ge {q d : Rat} (hd : Grid d) (h : d ≤ q) : d ≤ rnd q := by
  have := rnd_nearest q hd
  simp only [fabs] at this; grind

theorem rnd_le {q d : Rat} (hd : Grid d) (h : q ≤ d) : rnd q ≤ d := by
  have := rnd_nearest q hd
  simp only [fabs] at this; grind

theorem rnd_mono {p q : Rat} (h : p ≤ q) : rnd p ≤ rnd q := by
  rcases Rat.le_total (a := rnd p) (b := q) with h1 | h1
  · exact rnd_ge (rnd_grid p) h1
  · -- q < rnd p: `rnd q` is as close to q as `rnd p`, and `rnd p` as close to p as `rnd q`
    have a := rnd_nearest q (rnd_grid p)
    have b := rnd_nearest p (rnd_grid q)
    by_cases e : p = q
    · subst e; exact Rat.le_refl
    · simp only [fabs] at a b; grind

end Pkg21StdlibMotion01
end SvelteStdlib
