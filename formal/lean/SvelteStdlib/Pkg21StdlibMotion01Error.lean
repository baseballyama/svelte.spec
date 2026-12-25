/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the rounding errors of polynomial
  expressions. `PE` is the part of the expressions of the tables that is a polynomial in one
  variable; `PE.bd` computes a bound `C * max(1, |x|) ** d` for its size and a relative error `e`,
  and `PE.coefs` its coefficients. `PE.close` proves that an expression that passes the computed
  check `PE.check` evaluates, in Number arithmetic, to within `k` of its exact value, relative
  to the larger of 1 and that value, for every `x` up to 2 ** 190 in magnitude.
-/
import SvelteStdlib.Pkg21StdlibMotion01Bounce

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-- Polynomial expressions of the tables (sec-easing-polynomial, sec-easing-back-elastic-bounce) in a
    variable `x`: `nx` is a Number that approximates `-x` (the `1 - t` of `quartOut`), `c m p` the
    literal `m * 10 ** -p`, `dv a b` the quotient of two integer literals, `pw n` is `x ** n`. -/
inductive PE where
  | x | nx
  | c (m p : Nat)
  | dv (a b : Nat)
  | neg (a : PE)
  | add (a b : PE)
  | sub (a b : PE)
  | mul (a b : PE)
  | pw (n : Nat)

namespace PE

/-- The value in Number arithmetic, for Numbers `X` near `x` and `N` near `-x`. (sec-stdlib-motion-conventions) -/
def dbl (H : Host) (X N : Dbl) : PE → Dbl
  | x => X
  | nx => N
  | c m p => litD m p
  | dv a b => (litD a 0).div (litD b 0)
  | neg a => (a.dbl H X N).neg
  | add a b => (a.dbl H X N).add (b.dbl H X N)
  | sub a b => (a.dbl H X N).sub (b.dbl H X N)
  | mul a b => (a.dbl H X N).mul (b.dbl H X N)
  | pw n => H.pow X (litD n 0)

/-- The exact value. (sec-stdlib-motion-conventions) -/
def rat (v : Rat) : PE → Rat
  | x => v
  | nx => -v
  | c m p => (m : Rat) / 10 ^ p
  | dv a b => (a : Rat) / (b : Rat)
  | neg a => -a.rat v
  | add a b => a.rat v + b.rat v
  | sub a b => a.rat v - b.rat v
  | mul a b => a.rat v * b.rat v
  | pw n => v ^ n

end PE

/-- The accuracy assumed of `**` with an integer exponent: 2 ** -45, 256 times the error of one
    rounding (sec-stdlib-motion-conventions). -/
def peps : Rat := two (-45)

/-- `x ** 3` and `x ** 4` are accurate to 2 ** -45 of the larger of 1 and the exact power, for a finite
    `x` up to 2 ** 200 in magnitude. ECMA-262 leaves the result of Number::exponentiate to the
    implementation ("implementation-approximated"), so this is an assumption on the host.
    (sec-stdlib-motion-conventions) -/
def PowAccurate (H : Host) : Prop :=
  ∀ (x : Dbl) (n : Nat), x.fin = true → fabs x.val ≤ two 200 → (n = 3 ∨ n = 4) →
    (H.pow x (litD n 0)).fin = true ∧ fabs ((H.pow x (litD n 0)).val - x.val ^ n) ≤ peps * mag (x.val ^ n)

/-- Size constant, degree and relative error of a polynomial expression. (sec-stdlib-motion-conventions) -/
structure Bd where
  C : Rat
  d : Nat
  e : Rat

/-- One more rounding. (sec-stdlib-motion-conventions) -/
def up (e : Rat) : Rat := e + eps * (1 + e)

/-- The bound of an expression. (sec-stdlib-motion-conventions) -/
def PE.bd : PE → Bd
  | .x => ⟨1, 1, eps⟩
  | .nx => ⟨1, 1, eps⟩
  | .c m p => ⟨mag ((m : Rat) / 10 ^ p), 0, eps⟩
  | .dv a b => ⟨mag ((a : Rat) / (b : Rat)), 0, eps⟩
  | .neg a => a.bd
  | .add a b => ⟨a.bd.C + b.bd.C, max a.bd.d b.bd.d, up (max a.bd.e b.bd.e)⟩
  | .sub a b => ⟨a.bd.C + b.bd.C, max a.bd.d b.bd.d, up (max a.bd.e b.bd.e)⟩
  | .mul a b => ⟨a.bd.C * b.bd.C, a.bd.d + b.bd.d, up (a.bd.e * (1 + b.bd.e) + b.bd.e)⟩
  | .pw n => ⟨1, n, (1 + peps) * (1 + eps) ^ n - 1⟩

/-- The size of an expression at `max(1, |x|) = 2 ** 190`, with its error, is below 2 ** 1000.
    (sec-stdlib-motion-conventions) -/
def PE.fit (p : PE) : Bool := decide ((1 + p.bd.e) * (p.bd.C * two 190 ^ p.bd.d) ≤ two 1000)

/-- No overflow in any subexpression; the operands of `dv` are exact; the powers are those of
    `PowAccurate`. (sec-stdlib-motion-conventions) -/
def PE.ok : PE → Bool
  | .x => PE.fit .x
  | .nx => PE.fit .nx
  | .c m p => PE.fit (.c m p)
  | .dv a b => PE.fit (.dv a b) && decide (0 < a ∧ a < 2 ^ 53 ∧ 0 < b ∧ b < 2 ^ 53)
  | .neg a => PE.fit (.neg a) && a.ok
  | .add a b => PE.fit (.add a b) && (a.ok && b.ok)
  | .sub a b => PE.fit (.sub a b) && (a.ok && b.ok)
  | .mul a b => PE.fit (.mul a b) && (a.ok && b.ok)
  | .pw n => PE.fit (.pw n) && decide (n = 3 ∨ n = 4)

theorem PE.ok_fit {p : PE} (h : p.ok = true) : p.fit = true := by
  cases p <;> simp only [PE.ok, Bool.and_eq_true] at h <;> first | exact h | exact h.1

theorem pow_ge_one {m : Rat} (h : 1 ≤ m) (n : Nat) : 1 ≤ m ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Rat.pow_succ]
    have := mul_le_mul' ih h (by decide) (by grind)
    grind

theorem rat_pow_add (m : Rat) (a b : Nat) : m ^ (a + b) = m ^ a * m ^ b := by
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem pow_le_pow {m : Rat} (h : 1 ≤ m) {a b : Nat} (hab : a ≤ b) : m ^ a ≤ m ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [rat_pow_add]
  have := mul_le_mul' (Rat.le_refl (a := m ^ a)) (pow_ge_one h c) (by decide) (Rat.pow_nonneg (by grind))
  grind

theorem pow_mono {a b : Rat} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ]; exact mul_le_mul' ih h h0 (Rat.pow_nonneg (by grind))

theorem fabs_pow (x : Rat) (n : Nat) : fabs (x ^ n) = fabs x ^ n := by
  induction n with
  | zero => simp; decide +kernel
  | succ n ih => rw [Rat.pow_succ, Rat.pow_succ, fabs_mul, ih]

theorem eps_pos : 0 < eps := two_pos _

theorem PE.bd_pos (p : PE) : 1 ≤ p.bd.C ∧ 0 ≤ p.bd.e := by
  have e0 := eps_pos
  have u : ∀ e, 0 ≤ e → 0 ≤ up e := by
    intro e h
    have := Rat.mul_nonneg (Rat.le_of_lt e0) (show 0 ≤ 1 + e by grind)
    simp only [up]; grind
  induction p with
  | x => exact ⟨Rat.le_refl, Rat.le_of_lt e0⟩
  | nx => exact ⟨Rat.le_refl, Rat.le_of_lt e0⟩
  | c m p => exact ⟨mag_one _, Rat.le_of_lt e0⟩
  | dv a b => exact ⟨mag_one _, Rat.le_of_lt e0⟩
  | neg a ih => exact ih
  | add a b iha ihb => exact ⟨by simp only [PE.bd]; grind, u _ (by grind)⟩
  | sub a b iha ihb => exact ⟨by simp only [PE.bd]; grind, u _ (by grind)⟩
  | mul a b iha ihb =>
    refine ⟨?_, u _ ?_⟩
    · have := mul_le_mul' iha.1 ihb.1 (by decide) (by grind)
      simp only [PE.bd]; grind
    · have := Rat.mul_nonneg iha.2 (show 0 ≤ 1 + b.bd.e by grind)
      grind
  | pw n =>
    refine ⟨Rat.le_refl, ?_⟩
    have a := pow_ge_one (show 1 ≤ 1 + eps by grind) n
    have b := mul_le_mul' (show 1 ≤ 1 + peps by have := two_pos (-45); simp only [peps]; grind) a (by decide)
      (by have := two_pos (-45); simp only [peps]; grind)
    simp only [PE.bd]; grind

/-- One rounding: a number `v'` within `e * M` of `v`, with `|v| <= M` and `1 <= M`, rounds to one
    within `up e * M`. -/
theorem round_step {v v' M e : Rat} (hM : 1 ≤ M) (he : 0 ≤ e) (hv : fabs v ≤ M) (h : fabs (v' - v) ≤ e * M) :
    fabs (rnd v' - v) ≤ up e * M ∧ fabs v' ≤ (1 + e) * M := by
  have a := rnd_err v'
  have eM := Rat.mul_nonneg he (show 0 ≤ M by grind)
  have b : fabs v' ≤ (1 + e) * M := by simp only [fabs] at *; grind
  have c : mag v' ≤ (1 + e) * M := by simp only [mag]; split <;> grind
  have d := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt eps_pos)
  refine ⟨?_, b⟩
  have : up e * M = e * M + eps * ((1 + e) * M) := by simp only [up]; grind
  rw [this]
  generalize eps * ((1 + e) * M) = y at *
  generalize eps * mag v' = z at *
  simp only [fabs] at *; grind

attribute [local irreducible] two eps peps in
/-- A polynomial expression is evaluated without overflow, and its error is within its bound. -/
theorem PE.sound (H : Host) (hH : PowAccurate H) {X N : Dbl} {xv nv v : Rat} (hX : Has X xv) (hN : Has N nv)
    (eX : fabs (xv - v) ≤ eps * mag v) (eN : fabs (nv + v) ≤ eps * mag v) (hv : mag v ≤ two 190) (p : PE) (hp : p.ok = true) :
    ∃ r, Has (p.dbl H X N) r ∧ fabs (p.rat v) ≤ p.bd.C * mag v ^ p.bd.d ∧
      fabs (r - p.rat v) ≤ p.bd.e * (p.bd.C * mag v ^ p.bd.d) := by
  have m1 := mag_one v
  have m2 := mag_abs v
  have e0 := eps_pos
  have big : two 1000 < two 1024 - two 970 := by decide +kernel
  -- the size at `v`
  have size : ∀ q : PE, 1 ≤ q.bd.C * mag v ^ q.bd.d := by
    intro q
    have := mul_le_mul' q.bd_pos.1 (pow_ge_one m1 q.bd.d) (by decide) (by have := q.bd_pos.1; grind)
    grind
  have fits : ∀ q : PE, q.ok = true → ∀ z, fabs z ≤ (1 + q.bd.e) * (q.bd.C * mag v ^ q.bd.d) → fabs (rnd z) < two 1024 := by
    intro q hq z hz
    have h1 : (1 + q.bd.e) * (q.bd.C * two 190 ^ q.bd.d) ≤ two 1000 := by
      exact of_decide_eq_true (PE.ok_fit hq)
    obtain ⟨c1, c2⟩ := q.bd_pos
    have h2 := Rat.mul_le_mul_of_nonneg_left (pow_mono (show 0 ≤ mag v by grind) hv q.bd.d) (show 0 ≤ q.bd.C by grind)
    have h3 := Rat.mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 + q.bd.e by grind)
    exact rnd_fin (by grind)
  -- a size without the last rounding is below the size with it
  have grow : ∀ e M : Rat, 0 ≤ e → 1 ≤ M → (1 + e) * M ≤ (1 + up e) * M := by
    intro e M h1 h2
    have := Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt e0) (show 0 ≤ 1 + e by grind)) (show 0 ≤ M by grind)
    simp only [up]; grind
  induction p with
  | x =>
    refine ⟨xv, hX, ?_, ?_⟩ <;> simp only [PE.bd, PE.rat, Rat.pow_one] <;> grind
  | nx =>
    refine ⟨nv, hN, ?_, ?_⟩ <;> simp only [PE.bd, PE.rat, Rat.pow_one, fabs_neg]
    · grind
    · have : nv - -v = nv + v := by grind
      rw [this]; grind
  | c m p =>
    have h := rnd_err ((m : Rat) / 10 ^ p)
    have s := size (.c m p)
    have f := fits _ hp ((m : Rat) / 10 ^ p) (by
      have a := mag_abs ((m : Rat) / 10 ^ p)
      simp only [PE.bd, Rat.pow_zero] at s ⊢
      have := Rat.mul_nonneg (Rat.le_of_lt e0) (show 0 ≤ mag ((m : Rat) / 10 ^ p) * 1 by grind)
      grind)
    refine ⟨_, toDbl_has _ f, ?_, ?_⟩ <;> simp only [PE.bd, PE.rat, Rat.pow_zero, Rat.mul_one]
    · exact mag_abs _
    · exact h
  | dv a b =>
    have h := rnd_err ((a : Rat) / (b : Rat))
    have s := size (.dv a b)
    have f := fits _ hp ((a : Rat) / (b : Rat)) (by
      have a' := mag_abs ((a : Rat) / (b : Rat))
      simp only [PE.bd, Rat.pow_zero] at s ⊢
      have := Rat.mul_nonneg (Rat.le_of_lt e0) (show 0 ≤ mag ((a : Rat) / (b : Rat)) * 1 by grind)
      grind)
    simp only [PE.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨_, a0, a1, b0, b1⟩ := hp
    have lit : ∀ n : Nat, 0 < n → n < 2 ^ 53 → litD n 0 = .num n := by
      intro n n0 n1
      have e : (n : Rat) / 10 ^ 0 = n := by rw [Rat.pow_zero]; grind
      have n0' : ((1 : Nat) : Rat) ≤ n := Rat.natCast_le_natCast.mpr n0
      have n1' : (n : Rat) < ((2 ^ 53 : Nat) : Rat) := Rat.natCast_lt_natCast.mpr n1
      have one : ((1 : Nat) : Rat) = 1 := rfl
      have b : ((2 ^ 53 : Nat) : Rat) < two 1024 := by decide +kernel
      rw [litD, e, (toDbl_pos _ (by grind)).2, rnd_fix (grid_nat n n1), ite_eq_right (by grind)]
    refine ⟨rnd ((a : Rat) / (b : Rat)), ?_, ?_, ?_⟩
    · simp only [PE.dbl]
      rw [lit a a0 a1, lit b b0 b1]
      exact toDbl_has _ f
    · simp only [PE.bd, PE.rat, Rat.pow_zero, Rat.mul_one]; exact mag_abs _
    · simp only [PE.bd, PE.rat, Rat.pow_zero, Rat.mul_one]; exact h
  | neg a ih =>
    have hp' : a.ok = true := by
      simp only [PE.ok, Bool.and_eq_true] at hp; exact hp.2
    obtain ⟨r, h1, h2, h3⟩ := ih hp'
    refine ⟨-r, has_neg h1, ?_, ?_⟩ <;> simp only [PE.bd, PE.rat]
    · rw [fabs_neg]; exact h2
    · rw [← fabs_neg]
      have : -(-r - -a.rat v) = r - a.rat v := by grind
      rw [this]; exact h3
  | add a b iha ihb =>
    have hp0 := hp
    simp only [PE.ok, Bool.and_eq_true] at hp
    obtain ⟨ra, a1, a2, a3⟩ := iha hp.2.1
    obtain ⟨rb, b1, b2, b3⟩ := ihb hp.2.2
    have sa := size a
    have sb := size b
    have pa := a.bd_pos
    have pb := b.bd_pos
    have s := size (.add a b)
    have q1 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow m1 (Nat.le_max_left a.bd.d b.bd.d)) (show 0 ≤ a.bd.C by grind)
    have q2 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow m1 (Nat.le_max_right a.bd.d b.bd.d)) (show 0 ≤ b.bd.C by grind)
    have f1 := mul_le_mul' (show a.bd.e ≤ max a.bd.e b.bd.e by grind) q1 (by grind) (by grind)
    have f2 := mul_le_mul' (show b.bd.e ≤ max a.bd.e b.bd.e by grind) q2 (by grind) (by grind)
    have me : 0 ≤ max a.bd.e b.bd.e := by grind
    have st := round_step (v := a.rat v + b.rat v) (v' := ra + rb) (M := (a.bd.C + b.bd.C) * mag v ^ max a.bd.d b.bd.d) s me
      (by have := fabs_add (a.rat v) (b.rat v); grind)
      (by
        have := fabs_add (ra - a.rat v) (rb - b.rat v)
        have e : ra - a.rat v + (rb - b.rat v) = ra + rb - (a.rat v + b.rat v) := by grind
        rw [e] at this; grind)
    refine ⟨_, has_add a1 b1 (fits _ hp0 _ (Rat.le_trans st.2 (grow _ _ me s))), ?_, st.1⟩
    simp only [PE.bd, PE.rat]
    have := fabs_add (a.rat v) (b.rat v); grind
  | sub a b iha ihb =>
    have hp0 := hp
    simp only [PE.ok, Bool.and_eq_true] at hp
    obtain ⟨ra, a1, a2, a3⟩ := iha hp.2.1
    obtain ⟨rb, b1, b2, b3⟩ := ihb hp.2.2
    have sa := size a
    have sb := size b
    have pa := a.bd_pos
    have pb := b.bd_pos
    have s := size (.sub a b)
    have q1 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow m1 (Nat.le_max_left a.bd.d b.bd.d)) (show 0 ≤ a.bd.C by grind)
    have q2 := Rat.mul_le_mul_of_nonneg_left (pow_le_pow m1 (Nat.le_max_right a.bd.d b.bd.d)) (show 0 ≤ b.bd.C by grind)
    have f1 := mul_le_mul' (show a.bd.e ≤ max a.bd.e b.bd.e by grind) q1 (by grind) (by grind)
    have f2 := mul_le_mul' (show b.bd.e ≤ max a.bd.e b.bd.e by grind) q2 (by grind) (by grind)
    have me : 0 ≤ max a.bd.e b.bd.e := by grind
    have hb : fabs (a.rat v - b.rat v) ≤ (a.bd.C + b.bd.C) * mag v ^ max a.bd.d b.bd.d := by
      have := fabs_add (a.rat v) (-b.rat v)
      rw [fabs_neg, ← Rat.sub_eq_add_neg] at this; grind
    have st := round_step (v := a.rat v - b.rat v) (v' := ra - rb) (M := (a.bd.C + b.bd.C) * mag v ^ max a.bd.d b.bd.d) s me hb
      (by
        have := fabs_add (ra - a.rat v) (-(rb - b.rat v))
        have e : ra - a.rat v + -(rb - b.rat v) = ra - rb - (a.rat v - b.rat v) := by grind
        rw [e, fabs_neg] at this; grind)
    exact ⟨_, has_sub a1 b1 (fits _ hp0 _ (Rat.le_trans st.2 (grow _ _ me s))), hb, st.1⟩
  | mul a b iha ihb =>
    have hp0 := hp
    simp only [PE.ok, Bool.and_eq_true] at hp
    obtain ⟨ra, a1, a2, a3⟩ := iha hp.2.1
    obtain ⟨rb, b1, b2, b3⟩ := ihb hp.2.2
    have sa := size a
    have sb := size b
    have pa := a.bd_pos
    have pb := b.bd_pos
    have s := size (.mul a b)
    have eM : (a.bd.C * b.bd.C) * mag v ^ (a.bd.d + b.bd.d) = (a.bd.C * mag v ^ a.bd.d) * (b.bd.C * mag v ^ b.bd.d) := by
      rw [rat_pow_add]; grind
    simp only [PE.bd] at s
    rw [eM] at s
    have me : 0 ≤ a.bd.e * (1 + b.bd.e) + b.bd.e := by
      have := Rat.mul_nonneg pa.2 (show 0 ≤ 1 + b.bd.e by grind); grind
    have hb : fabs (a.rat v * b.rat v) ≤ (a.bd.C * mag v ^ a.bd.d) * (b.bd.C * mag v ^ b.bd.d) := by
      rw [fabs_mul]; exact mul_le_mul' a2 b2 (fabs_nonneg _) (by grind)
    have st := round_step (v := a.rat v * b.rat v) (v' := ra * rb) s me hb (by
      have e : ra * rb - a.rat v * b.rat v = (ra - a.rat v) * rb + a.rat v * (rb - b.rat v) := by grind
      have := fabs_add ((ra - a.rat v) * rb) (a.rat v * (rb - b.rat v))
      rw [← e, fabs_mul, fabs_mul] at this
      have rb' : fabs rb ≤ (1 + b.bd.e) * (b.bd.C * mag v ^ b.bd.d) := by
        have := fabs_add (rb - b.rat v) (b.rat v)
        rw [show rb - b.rat v + b.rat v = rb by grind] at this
        grind
      have ea := Rat.mul_nonneg pa.2 (show 0 ≤ a.bd.C * mag v ^ a.bd.d by grind)
      have t1 := mul_le_mul' a3 rb' (fabs_nonneg _) ea
      have t2 := mul_le_mul' a2 b3 (fabs_nonneg _) (by grind)
      generalize a.bd.C * mag v ^ a.bd.d = A at *
      generalize b.bd.C * mag v ^ b.bd.d = B at *
      grind)
    have f := grow _ _ me s
    refine ⟨_, has_mul a1 b1 (fits _ hp0 _ ?_), ?_, ?_⟩
    · simp only [PE.bd]; rw [eM]; exact Rat.le_trans st.2 f
    · simp only [PE.bd, PE.rat]; rw [eM]; exact hb
    · simp only [PE.bd, PE.rat]; rw [eM]; exact st.1
  | pw n =>
    simp only [PE.ok, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hX1, rfl⟩ := hX
    have em := Rat.mul_nonneg (Rat.le_of_lt e0) (show 0 ≤ mag v by grind)
    have x1 : fabs X.val ≤ (1 + eps) * mag v := by
      have := fabs_add (X.val - v) v
      rw [show X.val - v + v = X.val by grind] at this
      grind
    have x2 : fabs X.val ≤ two 200 := by
      have a := Rat.mul_le_mul_of_nonneg_left hv (show 0 ≤ 1 + eps by grind)
      have b : (1 + eps) * two 190 ≤ two 200 := by decide +kernel
      grind
    obtain ⟨p1, p2⟩ := hH X n hX1 x2 hp.2
    refine ⟨_, ⟨p1, rfl⟩, ?_, ?_⟩
    · simp only [PE.bd, PE.rat]
      rw [fabs_pow]
      have := pow_mono (fabs_nonneg v) m2 n
      grind
    · -- the power of the Number against the power of `v`
      have key : ∀ k : Nat, fabs (X.val ^ k - v ^ k) ≤ ((1 + eps) ^ k - 1) * mag v ^ k := by
        intro k
        induction k with
        | zero => simp; decide +kernel
        | succ k ih =>
          have e : X.val ^ (k + 1) - v ^ (k + 1) = (X.val ^ k - v ^ k) * X.val + v ^ k * (X.val - v) := by
            rw [Rat.pow_succ, Rat.pow_succ]; grind
          have t := fabs_add ((X.val ^ k - v ^ k) * X.val) (v ^ k * (X.val - v))
          rw [← e, fabs_mul, fabs_mul] at t
          have g0 := pow_ge_one (show 1 ≤ 1 + eps by grind) k
          have g1 := pow_ge_one m1 k
          have g2 := Rat.mul_nonneg (show 0 ≤ (1 + eps) ^ k - 1 by grind) (show 0 ≤ mag v ^ k by grind)
          have t1 := mul_le_mul' ih x1 (fabs_nonneg _) g2
          have t2 : fabs (v ^ k) * fabs (X.val - v) ≤ mag v ^ k * (eps * mag v) := by
            refine mul_le_mul' ?_ eX (fabs_nonneg _) (by grind)
            rw [fabs_pow]; exact pow_mono (fabs_nonneg v) m2 k
          have e2 : ((1 + eps) ^ (k + 1) - 1) * mag v ^ (k + 1) = ((1 + eps) ^ k * (1 + eps) - 1) * (mag v ^ k * mag v) := by
            rw [Rat.pow_succ, Rat.pow_succ]
          rw [e2]
          generalize mag v ^ k = A at *
          generalize (1 + eps) ^ k = B at *
          generalize mag v = D at *
          grind
      have k1 := key n
      have g1 := pow_ge_one m1 n
      have g0 := pow_ge_one (show 1 ≤ 1 + eps by grind) n
      have k2 : mag (X.val ^ n) ≤ (1 + eps) ^ n * mag v ^ n := by
        have a : fabs (X.val ^ n) ≤ (1 + eps) ^ n * mag v ^ n := by
          have h1 := fabs_add (X.val ^ n - v ^ n) (v ^ n)
          rw [show X.val ^ n - v ^ n + v ^ n = X.val ^ n by grind] at h1
          have h2 := pow_mono (fabs_nonneg v) m2 n
          rw [← fabs_pow] at h2
          grind
        have b := mul_le_mul' g0 g1 (by decide) (by grind)
        simp only [mag] at *; split <;> grind
      have k3 := Rat.mul_le_mul_of_nonneg_left k2 (show 0 ≤ peps by simp only [peps]; exact Rat.le_of_lt (two_pos _))
      have t := fabs_add ((H.pow X (litD n 0)).val - X.val ^ n) (X.val ^ n - v ^ n)
      rw [show (H.pow X (litD n 0)).val - X.val ^ n + (X.val ^ n - v ^ n) = (H.pow X (litD n 0)).val - v ^ n by grind] at t
      simp only [PE.bd, PE.rat, PE.dbl]
      generalize (1 + eps) ^ n = B at *
      generalize mag v ^ n = A at *
      grind

/-! ### Growth of a polynomial -/

/-- The value of a polynomial from its coefficients, the constant one first. (sec-easing-polynomial) -/
def peval (v : Rat) : List Rat → Rat
  | [] => 0
  | c :: r => c + v * peval v r

/-- Addition of polynomials. (sec-easing-polynomial) -/
def padd : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiplication by a number. (sec-easing-polynomial) -/
def pscale (k : Rat) (p : List Rat) : List Rat := p.map (k * ·)

/-- Multiplication of polynomials. (sec-easing-polynomial) -/
def pmul : List Rat → List Rat → List Rat
  | [], _ => []
  | [a], q => pscale a q
  | a :: p, q => padd (pscale a q) (0 :: pmul p q)

theorem peval_padd (v : Rat) (p q : List Rat) : peval v (padd p q) = peval v p + peval v q := by
  induction p generalizing q with
  | nil => simp [padd, peval, Rat.zero_add]
  | cons a p ih =>
    cases q with
    | nil => simp [padd, peval, Rat.add_zero]
    | cons b q => simp only [padd, peval, ih]; grind

theorem peval_pscale (v k : Rat) (p : List Rat) : peval v (pscale k p) = k * peval v p := by
  induction p with
  | nil => simp [pscale, peval]
  | cons a p ih => simp only [pscale, List.map, peval] at *; rw [ih]; grind

theorem peval_pmul (v : Rat) (p q : List Rat) : peval v (pmul p q) = peval v p * peval v q := by
  induction p with
  | nil => simp [pmul, peval]
  | cons a p ih =>
    cases p with
    | nil => simp only [pmul, peval, peval_pscale]; grind
    | cons b p => rw [pmul, peval_padd, peval_pscale]; simp only [peval] at *; rw [ih]; grind; simp

/-- The coefficients of an expression. (sec-easing-polynomial) -/
def PE.coefs : PE → List Rat
  | .x => [0, 1]
  | .nx => [0, -1]
  | .c m p => [(m : Rat) / 10 ^ p]
  | .dv a b => [(a : Rat) / (b : Rat)]
  | .neg a => pscale (-1) a.coefs
  | .add a b => padd a.coefs b.coefs
  | .sub a b => padd a.coefs (pscale (-1) b.coefs)
  | .mul a b => pmul a.coefs b.coefs
  | .pw n => List.replicate n 0 ++ [1]

theorem peval_coefs (v : Rat) (p : PE) : peval v p.coefs = p.rat v := by
  induction p with
  | x => simp only [PE.coefs, peval, PE.rat]; grind
  | nx => simp only [PE.coefs, peval, PE.rat]; grind
  | c m p => simp only [PE.coefs, peval, PE.rat]; grind
  | dv a b => simp only [PE.coefs, peval, PE.rat]; grind
  | neg a ih => simp only [PE.coefs, peval_pscale, PE.rat, ih]; grind
  | add a b iha ihb => simp only [PE.coefs, peval_padd, PE.rat, iha, ihb]
  | sub a b iha ihb => simp only [PE.coefs, peval_padd, peval_pscale, PE.rat, iha, ihb]; grind
  | mul a b iha ihb => simp only [PE.coefs, peval_pmul, PE.rat, iha, ihb]
  | pw n =>
    simp only [PE.coefs, PE.rat]
    induction n with
    | zero => simp [peval, Rat.add_zero]
    | succ n ih => rw [List.replicate_succ, List.cons_append, peval, ih, Rat.pow_succ]; grind

/-- The sum of the magnitudes of the coefficients. (sec-easing-polynomial) -/
def psum : List Rat → Rat
  | [] => 0
  | c :: r => fabs c + psum r

theorem psum_nonneg (l : List Rat) : 0 ≤ psum l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons c r ih => have := fabs_nonneg c; simp only [psum]; grind

theorem peval_le (v : Rat) (h : 1 ≤ fabs v) (l : List Rat) (n : Nat) (hn : l.length = n + 1) :
    fabs (peval v l) ≤ psum l * fabs v ^ n := by
  induction l generalizing n with
  | nil => simp at hn
  | cons c r ih =>
    simp only [peval, psum]
    have a := fabs_add c (v * peval v r)
    rw [fabs_mul] at a
    have g := pow_ge_one h n
    have b := Rat.mul_le_mul_of_nonneg_left g (fabs_nonneg c)
    cases n with
    | zero =>
      have : r = [] := by simpa using hn
      subst this
      simp only [peval, psum] at *
      have : fabs (0 : Rat) = 0 := by decide +kernel
      grind
    | succ n =>
      have i := Rat.mul_le_mul_of_nonneg_left (ih n (by simpa using hn)) (fabs_nonneg v)
      rw [Rat.pow_succ] at *
      grind

theorem peval_append (v : Rat) (l r : List Rat) : peval v (l ++ r) = peval v l + v ^ l.length * peval v r := by
  induction l with
  | nil => simp [peval, Rat.zero_add]
  | cons c l ih => simp only [List.cons_append, peval, ih, List.length_cons, Rat.pow_succ]; grind

/-- The largest coefficient sum of the lower terms that the leading one dominates from `|v| = R` on:
    the check that `max(1, |v|) ** n` is at most `K` times the larger of 1 and the magnitude of the
    polynomial. (sec-easing-polynomial) -/
def growth (l : List Rat) (n : Nat) (K : Rat) : Bool :=
  let lead := l.getLast?.getD 0
  let S := psum l.dropLast
  let R := max 1 (2 * S / fabs lead)
  decide (l.length = n + 1 ∧ 0 < fabs lead ∧ R ^ n ≤ K ∧ 2 / fabs lead ≤ K)

theorem growth_sound {l : List Rat} {n : Nat} {K : Rat} (h : growth l n K = true) (v : Rat) :
    mag v ^ n ≤ K * mag (peval v l) := by
  simp only [growth, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have ne : l ≠ [] := by intro h; simp [h] at h1
  have hl : l = l.dropLast ++ [l.getLast ne] := (List.dropLast_concat_getLast ne).symm
  have hg : l.getLast?.getD 0 = l.getLast ne := by rw [List.getLast?_eq_some_getLast ne]; rfl
  rw [hg] at h2 h3 h4
  have hlen : l.dropLast.length = n := by simp [h1]
  have hv : peval v l = peval v l.dropLast + v ^ n * l.getLast ne := by
    conv => lhs; rw [hl]
    rw [peval_append, hlen]; simp only [peval]; grind
  have s0 := psum_nonneg l.dropLast
  rw [hv]
  generalize l.getLast ne = c at *
  generalize hd : l.dropLast = r at *
  generalize hR : max 1 (2 * psum r / fabs c) = R at *
  have R1 : 1 ≤ R := by grind
  have R2 : 2 * psum r ≤ R * fabs c := by
    have a : 2 * psum r / fabs c ≤ R := by grind
    have b := Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt h2)
    rw [Rat.div_mul_cancel (by grind)] at b; exact b
  have K1 : 0 ≤ K := Rat.le_trans (Rat.pow_nonneg (show 0 ≤ R by grind)) h3
  generalize hp : peval v r + v ^ n * c = p
  by_cases hv1 : mag v ≤ R
  · have a := pow_mono (show 0 ≤ mag v by have := mag_one v; grind) hv1 n
    have b := Rat.mul_le_mul_of_nonneg_left (mag_one p) K1
    grind
  · have hm : mag v = fabs v := by simp only [mag] at *; grind
    have v1 : 1 ≤ fabs v := by rw [← hm]; exact mag_one v
    have v2 : R ≤ fabs v := by grind
    rw [hm]
    -- the lower terms are at most half of the leading one
    have low : fabs (peval v r) ≤ fabs v ^ n * fabs c / 2 := by
      cases n with
      | zero =>
        have : r = [] := by simpa using hlen
        subst this
        simp only [peval, Rat.pow_zero]
        have : fabs (0 : Rat) = 0 := by decide +kernel
        grind
      | succ n =>
        have a := peval_le v v1 r n hlen
        have pn := Rat.pow_nonneg (n := n) (fabs_nonneg v)
        have b := Rat.mul_le_mul_of_nonneg_right R2 pn
        have d := Rat.mul_le_mul_of_nonneg_right v2 (Rat.mul_nonneg (Rat.le_of_lt h2) pn)
        rw [Rat.pow_succ]
        grind
    have t := fabs_add p (-peval v r)
    rw [fabs_neg, show p + -peval v r = v ^ n * c by grind, fabs_mul, fabs_pow] at t
    have m := mag_abs p
    have u := Rat.mul_le_mul_of_nonneg_left (show fabs v ^ n * fabs c ≤ 2 * mag p by grind) (show 0 ≤ (1:Rat) / fabs c by
      have := (Rat.inv_pos (a := fabs c)).mpr h2; grind)
    have e : 1 / fabs c * (fabs v ^ n * fabs c) = fabs v ^ n := by grind
    rw [e] at u
    have w := Rat.mul_le_mul_of_nonneg_right h4 (show 0 ≤ mag p by have := mag_one p; grind)
    grind

/-- The computed check: no overflow, and the error of the expression, with the growth `K` of its
    polynomial, is below `k`. (sec-stdlib-motion-conventions) -/
def PE.check (p : PE) (K k : Rat) : Bool :=
  p.ok && growth p.coefs p.bd.d K && decide (p.bd.e * p.bd.C * K ≤ k)

/-- `r` is within `k` of `v`, relative to the larger of 1 and the magnitude of `v`
    (sec-stdlib-motion-conventions). -/
def Near (k r v : Rat) : Prop := fabs (r - v) ≤ k * mag v

/-- An expression that passes the check evaluates to a finite Number near its exact value. -/
theorem PE.close {H : Host} (hH : PowAccurate H) {X N : Dbl} {xv nv v K k : Rat} (hX : Has X xv) (hN : Has N nv)
    (eX : fabs (xv - v) ≤ eps * mag v) (eN : fabs (nv + v) ≤ eps * mag v) (hv : mag v ≤ two 190) {p : PE}
    (hp : p.check K k = true) : ∃ r, Has (p.dbl H X N) r ∧ Near k r (p.rat v) := by
  simp only [PE.check, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  obtain ⟨r, a, _, b⟩ := p.sound H hH hX hN eX eN hv h1
  refine ⟨r, a, Rat.le_trans b ?_⟩
  have g := growth_sound h2 v
  rw [peval_coefs] at g
  obtain ⟨c1, c2⟩ := p.bd_pos
  have ec : 0 ≤ p.bd.e * p.bd.C := Rat.mul_nonneg c2 (by grind)
  have u := Rat.mul_le_mul_of_nonneg_left g ec
  have w := Rat.mul_le_mul_of_nonneg_right h3 (show 0 ≤ mag (p.rat v) by have := mag_one (p.rat v); grind)
  grind

end Pkg21StdlibMotion01
end SvelteStdlib
