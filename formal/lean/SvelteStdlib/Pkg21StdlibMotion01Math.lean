/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-01: the values of the tables of the sine,
  exponential and elastic families in Number arithmetic against the functions of Motion.lean over
  the rational numbers, for the times that the implementation uses, 0 to 1. The exact functions of
  `Math` are the parameter `M`, and `MathClose` says how close the functions of the host are to it.

  For `circOut` there is no such theorem: `circOut_exact_not_conforming` shows that the exact value
  is not a conforming result near 0.
-/
import SvelteStdlib.Pkg21StdlibMotion01ExactBounce
import SvelteStdlib.Pkg21StdlibMotion01Special

namespace SvelteStdlib
namespace Pkg21StdlibMotion01

open Motion

/-- The functions of the host's `Math` are close to those of `M`: `Math.PI` to 1e-15; `Math.sin`,
    `Math.cos` to 1e-11 when their argument is off by at most 1e-12, up to 100 in magnitude; `2 ** x` to
    1e-11 for exponents from -11 to 0. The values of `M` have the range of the sine, the cosine and
    the powers of 2 there. For the real functions the left sides are about 1e-12, since they are
    Lipschitz with constant 1. (lib.easing.sine, lib.easing.expo, lib.easing.elastic) -/
structure MathClose (H : Host) (M : MathOracle Rat) : Prop where
  pi : fabs (piD.val - M.pi) ≤ 1 / 10 ^ 15
  sin : ∀ (x : Dbl) (y : Rat), x.fin = true → fabs y ≤ 100 → fabs (x.val - y) ≤ 1 / 10 ^ 12 →
    (H.sin x).fin = true ∧ fabs ((H.sin x).val - M.sin y) ≤ 1 / 10 ^ 11
  cos : ∀ (x : Dbl) (y : Rat), x.fin = true → fabs y ≤ 100 → fabs (x.val - y) ≤ 1 / 10 ^ 12 →
    (H.cos x).fin = true ∧ fabs ((H.cos x).val - M.cos y) ≤ 1 / 10 ^ 11
  pow : ∀ (x : Dbl) (y : Rat), x.fin = true → -11 ≤ y → y ≤ 0 → fabs (x.val - y) ≤ 1 / 10 ^ 12 →
    (H.pow (.num 2) x).fin = true ∧ fabs ((H.pow (.num 2) x).val - M.pow2 y) ≤ 1 / 10 ^ 11
  sinRange : ∀ y, fabs (M.sin y) ≤ 1
  cosRange : ∀ y, fabs (M.cos y) ≤ 1
  powRange : ∀ y, y ≤ 0 → fabs (M.pow2 y) ≤ 1

/-- `d` is a finite Number within `e` of `v` (sec-stdlib-motion-conventions). -/
def Ap (d : Dbl) (v e : Rat) : Prop := ∃ r, Has d r ∧ fabs (r - v) ≤ e

theorem rnd_100 {x : Rat} (h : fabs x ≤ 100) : fabs (rnd x) < two 1024 ∧ fabs (rnd x - x) ≤ 12 / 10 ^ 15 := by
  have a := rnd_err x
  have m := mag_le h (by decide)
  have b := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt eps_pos)
  have c : eps * 100 ≤ 12 / 10 ^ 15 := by decide +kernel
  have d : 100 < two 1024 - two 970 := by decide +kernel
  exact ⟨rnd_fin (by grind), by grind⟩

theorem Ap.mono {d : Dbl} {v e e' : Rat} (h : Ap d v e) (he : e ≤ e') : Ap d v e' := by
  obtain ⟨r, a, b⟩ := h; exact ⟨r, a, Rat.le_trans b he⟩

theorem Ap.has {d : Dbl} {v : Rat} (h : Has d v) : Ap d v 0 :=
  ⟨v, h, by rw [show v - v = 0 by grind]; decide +kernel⟩

theorem Ap.add {a b : Dbl} {x y e1 e2 : Rat} (ha : Ap a x e1) (hb : Ap b y e2) (h : fabs (x + y) + e1 + e2 ≤ 100) :
    Ap (a.add b) (x + y) (e1 + e2 + 12 / 10 ^ 15) := by
  obtain ⟨r, a1, a2⟩ := ha; obtain ⟨s, b1, b2⟩ := hb
  have c : fabs (r + s) ≤ 100 := by simp only [fabs] at *; grind
  have ⟨c1, c2⟩ := rnd_100 c
  refine ⟨_, has_add a1 b1 c1, ?_⟩
  generalize rnd (r + s) = z at *; simp only [fabs] at *; grind

theorem Ap.neg {a : Dbl} {x e : Rat} (ha : Ap a x e) : Ap a.neg (-x) e := by
  obtain ⟨r, a1, a2⟩ := ha
  exact ⟨-r, has_neg a1, by rw [← fabs_neg]; rw [show -(-r - -x) = r - x by grind]; exact a2⟩

theorem Ap.sub {a b : Dbl} {x y e1 e2 : Rat} (ha : Ap a x e1) (hb : Ap b y e2) (h : fabs (x - y) + e1 + e2 ≤ 100) :
    Ap (a.sub b) (x - y) (e1 + e2 + 12 / 10 ^ 15) := by
  rw [Rat.sub_eq_add_neg] at *; exact Ap.add ha hb.neg h

theorem Ap.mul {a b : Dbl} {x y e1 e2 : Rat} (X Y : Rat) (ha : Ap a x e1) (hb : Ap b y e2) (hx : fabs x ≤ X) (hy : fabs y ≤ Y)
    (h : (X + e1) * (Y + e2) ≤ 100) : Ap (a.mul b) (x * y) ((X + e1) * e2 + e1 * Y + 12 / 10 ^ 15) := by
  obtain ⟨r, a1, a2⟩ := ha; obtain ⟨s, b1, b2⟩ := hb
  have r1 : fabs r ≤ X + e1 := by simp only [fabs] at *; grind
  have s1 : fabs s ≤ Y + e2 := by simp only [fabs] at *; grind
  have ⟨c1, c2⟩ := rnd_100 (Rat.le_trans (fabs_two_mul r1 s1) h)
  refine ⟨_, has_mul a1 b1 c1, ?_⟩
  have t1 := fabs_two_mul r1 b2
  have t2 := fabs_two_mul a2 hy
  have t := fabs_add (r * (s - y)) ((r - x) * y)
  rw [show r * (s - y) + (r - x) * y = r * s - x * y by grind] at t
  generalize rnd (r * s) = z at *
  generalize fabs (r * (s - y)) = u1 at *
  generalize fabs ((r - x) * y) = u2 at *
  simp only [fabs] at *; grind

theorem has_div_two {a : Dbl} {x : Rat} (ha : Has a x) (h : fabs (rnd (x / 2)) < two 1024) : Has (a.div (litD 2 0)) (rnd (x / 2)) := by
  rw [lit_two]
  obtain ⟨h1, rfl⟩ := ha
  cases a <;> first | (simp [Dbl.fin] at h1; done) | exact toDbl_has _ h

theorem Ap.half {a : Dbl} {x e : Rat} (ha : Ap a x e) (h : fabs x + e ≤ 100) : Ap (a.div (litD 2 0)) (x / 2) (e + 12 / 10 ^ 15) := by
  obtain ⟨r, a1, a2⟩ := ha
  have ⟨c1, c2⟩ := rnd_100 (x := r / 2) (by simp only [fabs] at *; grind)
  refine ⟨_, has_div_two a1 c1, ?_⟩
  generalize rnd (r / 2) = z at *; simp only [fabs] at *; grind

theorem Ap.close {d : Dbl} {v e : Rat} (h : Ap d v e) (he : e ≤ 1 / 2000000000) : ∃ r, Has d r ∧ Close v r := by
  obtain ⟨r, a, b⟩ := h
  have m := mag_one v
  exact ⟨r, a, Near.close (k := 1 / 2000000000) (by simp only [Near]; grind) Rat.le_refl⟩

theorem lit_has {m p : Nat} {v : Rat} (h : (litD m p).fin = true ∧ (litD m p).val = v) : Ap (litD m p) v 0 := Ap.has h

section
variable {H : Host} {M : MathOracle Rat} (hM : MathClose H M) {t : Dbl} {q : Rat} (ht : Has t q) (q0 : 0 ≤ q) (q1 : q ≤ 1)
include hM

/-- `Math.PI`, and its size. -/
theorem pi_ap : Ap piD M.pi (1 / 10 ^ 15) ∧ fabs M.pi ≤ 4 := by
  have h := hM.pi
  have b : fabs piD.val ≤ 39/10 := by decide +kernel
  exact ⟨⟨piD.val, ⟨by decide +kernel, rfl⟩, h⟩, by simp only [fabs] at *; grind⟩

theorem pi_small : fabs M.pi ≤ 7/2 := by
  have h := hM.pi
  have b : fabs piD.val ≤ 34/10 := by decide +kernel
  simp only [fabs] at *; grind

theorem sin_ap {x : Dbl} {y e : Rat} (h : Ap x y e) (he : e ≤ 1 / 10 ^ 12) (hy : fabs y ≤ 100) : Ap (H.sin x) (M.sin y) (1 / 10 ^ 11) := by
  obtain ⟨r, ⟨a, rfl⟩, b⟩ := h
  obtain ⟨c, d⟩ := hM.sin x y a hy (Rat.le_trans b he)
  exact ⟨_, ⟨c, rfl⟩, d⟩

theorem cos_ap {x : Dbl} {y e : Rat} (h : Ap x y e) (he : e ≤ 1 / 10 ^ 12) (hy : fabs y ≤ 100) : Ap (H.cos x) (M.cos y) (1 / 10 ^ 11) := by
  obtain ⟨r, ⟨a, rfl⟩, b⟩ := h
  obtain ⟨c, d⟩ := hM.cos x y a hy (Rat.le_trans b he)
  exact ⟨_, ⟨c, rfl⟩, d⟩

theorem pow_ap {x : Dbl} {y e : Rat} (h : Ap x y e) (he : e ≤ 1 / 10 ^ 12) (h0 : -11 ≤ y) (h1 : y ≤ 0) :
    Ap (H.pow (litD 2 0) x) (M.pow2 y) (1 / 10 ^ 11) := by
  obtain ⟨r, ⟨a, rfl⟩, b⟩ := h
  rw [lit_two]
  obtain ⟨c, d⟩ := hM.pow x y a h0 h1 (Rat.le_trans b he)
  exact ⟨_, ⟨c, rfl⟩, d⟩

include ht q0 q1

/-- lib.easing.sine: the exact values of the sine family conform, for times from 0 to 1. -/
theorem exact_sineOut : ExactConforms H "sineOut" t (sineOut M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have a := (Ap.has ht).mul 1 4 p hq p4 (by decide +kernel)
  have a4 := fabs_two_mul hq p4
  exact (sin_ap hM (a.half (by grind)) (by decide +kernel) (by simp only [fabs] at *; grind)).close (by decide +kernel)

@[inherit_doc exact_sineOut]
theorem exact_sineInOut : ExactConforms H "sineInOut" t (sineInOut M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have a := p.mul 4 1 (Ap.has ht) p4 hq (by decide +kernel)
  have a4 := fabs_two_mul p4 hq
  have c := cos_ap hM a (by decide +kernel) (by grind)
  have r := hM.cosRange (M.pi * q)
  have s := c.sub (Ap.has has_one) (by simp only [fabs] at *; grind)
  have f := (Ap.has has_half).neg.mul 1 2 s (by decide +kernel) (by simp only [fabs] at *; grind) (by decide +kernel)
  exact f.close (by decide +kernel)

@[inherit_doc exact_sineOut]
theorem exact_sineIn : ExactConforms H "sineIn" t (sineIn M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have a := (Ap.has ht).mul 1 4 p hq p4 (by decide +kernel)
  have a4 := fabs_two_mul hq p4
  have b := a.mul 4 1 (Ap.has has_half) (by grind) (by decide +kernel) (by decide +kernel)
  have b4 := fabs_two_mul a4 (show fabs (1/2 : Rat) ≤ 1 by decide +kernel)
  obtain ⟨v, hv, ev⟩ := cos_ap hM b (by decide +kernel) (by grind)
  have r := hM.cosRange (q * M.pi * (1/2))
  have l14 : ∃ e, Has (litD 1 14) e ∧ 0 < e ∧ e ≤ 2 / 10 ^ 14 := ⟨(litD 1 14).val, by simp only [Has]; decide +kernel⟩
  obtain ⟨e, he, e0, e1⟩ := l14
  have ab : Has (H.fn .abs (H.fn .cos ((t.mul piD).mul (litD 5 1)))) (fabs v) := by
    obtain ⟨h1, rfl⟩ := hv
    simp only [Host.fn]
    generalize H.cos ((t.mul piD).mul (litD 5 1)) = d at *
    cases d <;> first | (simp [Dbl.fin] at h1; done) | exact ⟨rfl, rfl⟩ | exact ⟨rfl, by simp only [Dbl.val, Dbl.abs]; decide +kernel⟩
  rw [has_lt ab he]
  have goal : ∀ d, Ap d (1 - M.cos (q * M.pi * (1/2))) (2 / 10 ^ 11) → ∃ r, Has d r ∧ Close (sineIn M q) r := by
    intro d ⟨r, h1, h2⟩
    refine Ap.close (e := 3 / 10 ^ 11) ⟨r, h1, ?_⟩ (by decide +kernel)
    simp only [sineIn]
    split
    · simp only [fabs] at *; grind
    · grind
  by_cases c : fabs v < e
  · simp only [c, decide_true, ite_true]
    exact goal _ ⟨1, has_one, by simp only [fabs] at *; grind⟩
  · simp only [c, decide_false, Bool.false_eq_true, ite_false]
    have s := (Ap.has has_one).sub ⟨v, hv, ev⟩ (by simp only [fabs] at *; grind)
    exact goal _ (s.mono (by decide +kernel))

/-- lib.easing.expo: the exact values of the exponential family conform, for times from 0 to 1. -/
theorem exact_expoIn : ExactConforms H "expoIn" t (expoIn M q) := by
  easing_unfold
  have sq : t.seq (litD 0 0) = decide (q = 0) := by
    rw [lit_zero]
    obtain ⟨h1, rfl⟩ := ht
    cases t <;> first | (simp [Dbl.fin] at h1; done) | rfl
  rw [sq]
  by_cases c : q = 0
  · simp only [c, decide_true, ite_true, expoIn]
    exact ⟨0, c ▸ ht, Close.refl _⟩
  · simp only [c, decide_false, Bool.false_eq_true, ite_false, expoIn]
    have a := (Ap.has ht).sub (Ap.has has_one) (by simp only [fabs]; grind)
    have b := (lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)).mul 10 1 a (by decide +kernel) (by simp only [fabs]; grind) (by decide +kernel)
    exact (pow_ap hM b (by decide +kernel) (by grind) (by grind)).close (by decide +kernel)

@[inherit_doc exact_expoIn]
theorem exact_expoOut : ExactConforms H "expoOut" t (expoOut M q) := by
  easing_unfold
  have sq : t.seq (litD 1 0) = decide (q = 1) := by
    rw [lit_one]
    obtain ⟨h1, rfl⟩ := ht
    cases t <;> first | (simp [Dbl.fin] at h1; done) | rfl
  rw [sq]
  by_cases c : q = 1
  · simp only [c, decide_true, ite_true, expoOut]
    exact ⟨1, c ▸ ht, Close.refl _⟩
  · simp only [c, decide_false, Bool.false_eq_true, ite_false, expoOut]
    have b := (lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)).neg.mul 10 1 (Ap.has ht) (by decide +kernel) (by simp only [fabs]; grind) (by decide +kernel)
    have d := pow_ap hM b (by decide +kernel) (by grind) (by grind)
    have r := hM.powRange (-10 * q) (by grind)
    exact ((Ap.has has_one).sub d (by simp only [fabs] at *; grind)).close (by decide +kernel)

@[inherit_doc exact_expoIn]
theorem exact_expoInOut : ExactConforms H "expoInOut" t (expoInOut M q) := by
  easing_unfold
  have s0 : t.seq (litD 0 0) = decide (q = 0) := by
    rw [lit_zero]
    obtain ⟨h1, rfl⟩ := ht
    cases t <;> first | (simp [Dbl.fin] at h1; done) | rfl
  have s1 : t.seq (litD 1 0) = decide (q = 1) := by
    rw [lit_one]
    obtain ⟨h1, rfl⟩ := ht
    cases t <;> first | (simp [Dbl.fin] at h1; done) | rfl
  rw [s0, s1]
  by_cases c : q = 0
  · simp only [c, decide_true, ite_true, expoInOut, true_or, Env.get]
    exact ⟨0, c ▸ ht, Close.refl _⟩
  by_cases c' : q = 1
  · simp only [c', decide_true, ite_true, expoInOut, or_true]
    split <;> exact ⟨1, c' ▸ ht, Close.refl _⟩
  simp only [c, c', decide_false, Bool.false_eq_true, ite_false, expoInOut, or_self, Env.get, ite_true]
  rw [has_lt ht has_half]
  have h20 := (lit_has (m := 20) (p := 0) (v := 20) (by decide +kernel)).mul 20 1 (Ap.has ht) (by decide +kernel) (by simp only [fabs]; grind) (by decide +kernel)
  have h10 := lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)
  by_cases d : q < 1/2
  · simp only [d, decide_true, ite_true]
    have a := pow_ap hM (h20.sub h10 (by simp only [fabs]; grind)) (by decide +kernel) (by grind) (by grind)
    have r := hM.powRange (20 * q - 10) (by grind)
    exact ((Ap.has has_half).mul 1 1 a (by decide +kernel) r (by decide +kernel)).close (by decide +kernel)
  · simp only [d, decide_false, Bool.false_eq_true, ite_false]
    have a := pow_ap hM (h10.sub h20 (by simp only [fabs]; grind)) (by decide +kernel) (by grind) (by grind)
    have r := hM.powRange (10 - 20 * q) (by grind)
    have b := (Ap.has has_half).neg.mul 1 1 a (by decide +kernel) r (by decide +kernel)
    have b1 := fabs_two_mul (show fabs (-(1/2) : Rat) ≤ 1 by decide +kernel) r
    exact (b.add (Ap.has has_one) (by simp only [fabs] at *; grind)).close (by decide +kernel)

/-- lib.easing.elastic: the exact values of the elastic family conform, for times from 0 to 1. -/
theorem exact_elasticIn : ExactConforms H "elasticIn" t (elasticIn M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have h13 := lit_has (m := 13) (p := 0) (v := 13) (by decide +kernel)
  have h10 := lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)
  have f13 : fabs (13 : Rat) ≤ 13 := by decide +kernel
  have a := (h13.mul 13 1 (Ap.has ht) f13 hq (by decide +kernel)).mul 13 4 p (by have := fabs_two_mul f13 hq; grind) p4 (by decide +kernel)
  have a4 : fabs (13 * q * M.pi) ≤ 52 := by
    have := fabs_two_mul (show fabs (13 * q) ≤ 13 by have := fabs_two_mul f13 hq; grind) p4; grind
  have s := sin_ap hM (a.half (by grind)) (by decide +kernel) (by simp only [fabs] at *; grind)
  have e := (Ap.has ht).sub (Ap.has has_one) (by simp only [fabs]; grind)
  have b := h10.mul 10 1 e (by decide +kernel) (by simp only [fabs]; grind) (by decide +kernel)
  have w := pow_ap hM b (by decide +kernel) (by grind) (by grind)
  exact (s.mul 1 1 w (hM.sinRange _) (hM.powRange _ (by grind)) (by decide +kernel)).close (by decide +kernel)

@[inherit_doc exact_elasticIn]
theorem exact_elasticOut : ExactConforms H "elasticOut" t (elasticOut M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have h13 := (lit_has (m := 13) (p := 0) (v := 13) (by decide +kernel)).neg
  have h10 := (lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)).neg
  have f13 : fabs (-13 : Rat) ≤ 13 := by decide +kernel
  have q2 : fabs (q + 1) ≤ 2 := by simp only [fabs]; grind
  have t1 := (Ap.has ht).add (Ap.has has_one) (by grind)
  have f26 : fabs (-13 * (q + 1)) ≤ 26 := by have := fabs_two_mul f13 q2; grind
  have p35 := pi_small hM
  have a := (h13.mul 13 2 t1 f13 q2 (by decide +kernel)).mul 26 (7/2) p f26 p35 (by decide +kernel)
  have a4 := fabs_two_mul f26 p35
  have s := sin_ap hM (a.half (by grind)) (by decide +kernel) (by simp only [fabs] at *; grind)
  have b := h10.mul 10 1 (Ap.has ht) (by decide +kernel) hq (by decide +kernel)
  have r := hM.powRange (-10 * q) (by grind)
  have w := pow_ap hM b (by decide +kernel) (by grind) (by grind)
  have z := s.mul 1 1 w (hM.sinRange _) r (by decide +kernel)
  have z1 := fabs_two_mul (hM.sinRange (-13 * (q + 1) * M.pi / 2)) r
  exact (z.add (Ap.has has_one) (by simp only [fabs] at *; grind)).close (by decide +kernel)

@[inherit_doc exact_elasticIn]
theorem exact_elasticInOut : ExactConforms H "elasticInOut" t (elasticInOut M q) := by
  easing_unfold
  obtain ⟨p, p4⟩ := pi_ap hM
  have p35 := pi_small hM
  have hq : fabs q ≤ 1 := by simp only [fabs]; grind
  have h13 := lit_has (m := 13) (p := 0) (v := 13) (by decide +kernel)
  have h10 := lit_has (m := 10) (p := 0) (v := 10) (by decide +kernel)
  have f13 : fabs (13 : Rat) ≤ 13 := by decide +kernel
  have f13' : fabs (-13 : Rat) ≤ 13 := by decide +kernel
  have f10 : fabs (10 : Rat) ≤ 10 := by decide +kernel
  have f10' : fabs (-10 : Rat) ≤ 10 := by decide +kernel
  have f2 : fabs (2 : Rat) ≤ 2 := by decide +kernel
  have fh : fabs (1/2 : Rat) ≤ 1 := by decide +kernel
  have q2 := fabs_two_mul f2 hq
  have t2 := (Ap.has has_two).mul 2 1 (Ap.has ht) f2 hq (by decide +kernel)
  have e := t2.sub (Ap.has has_one) (by simp only [fabs]; grind)
  have e1 : fabs (2 * q - 1) ≤ 1 := by simp only [fabs]; grind
  rw [has_lt ht has_half]
  by_cases d : q < 1/2
  · simp only [d, decide_true, ite_true, elasticInOut]
    have c1 := fabs_two_mul f13 p35
    have a := (h13.mul 13 (7/2) p f13 p35 (by decide +kernel)).half (by grind)
    have c2 : fabs (13 * M.pi / 2) ≤ 23 := by simp only [fabs] at *; grind
    have a2 := a.mul 23 2 (Ap.has has_two) c2 f2 (by decide +kernel)
    have c3 := fabs_two_mul c2 f2
    have a3 := a2.mul 46 1 (Ap.has ht) (by grind) hq (by decide +kernel)
    have c4 := fabs_two_mul c3 hq
    have s := sin_ap hM a3 (by decide +kernel) (by grind)
    have s2 := (Ap.has has_half).mul 1 1 s fh (hM.sinRange _) (by decide +kernel)
    have w := pow_ap hM (h10.mul 10 1 e f10 e1 (by decide +kernel)) (by decide +kernel) (by grind) (by grind)
    have s3 := fabs_two_mul fh (hM.sinRange (13 * M.pi / 2 * 2 * q))
    exact (s2.mul 1 1 w (by grind) (hM.powRange _ (by grind)) (by decide +kernel)).close (by decide +kernel)
  · simp only [d, decide_false, Bool.false_eq_true, ite_false, elasticInOut]
    have c1 := fabs_two_mul f13' p35
    have a := (h13.neg.mul 13 (7/2) p f13' p35 (by decide +kernel)).half (by grind)
    have c2 : fabs (-13 * M.pi / 2) ≤ 23 := by simp only [fabs] at *; grind
    have a2 := a.mul 23 2 t2 c2 (by grind) (by decide +kernel)
    have c3 := fabs_two_mul c2 q2
    have s := sin_ap hM a2 (by decide +kernel) (by grind)
    have s2 := (Ap.has has_half).mul 1 1 s fh (hM.sinRange _) (by decide +kernel)
    have w := pow_ap hM (h10.neg.mul 10 1 e f10' e1 (by decide +kernel)) (by decide +kernel) (by grind) (by grind)
    have s3 := fabs_two_mul fh (hM.sinRange (-13 * M.pi / 2 * (2 * q)))
    have r := hM.powRange (-10 * (2 * q - 1)) (by grind)
    have z := s2.mul 1 1 w (by grind) r (by decide +kernel)
    have z1 := fabs_two_mul s3 r
    exact (z.add (Ap.has has_one) (by simp only [fabs] at *; grind)).close (by decide +kernel)

end

/-- lib.easing.circ: near 0 the exact value of `circOut` is not a conforming result. At `t = 2 ** -60`
    the formula, evaluated in Number arithmetic, is the square root of 0, since `t - 1` rounds to -1;
    the exact value `s`, the square root of `1 - (t - 1) * (t - 1)`, is above 1e-9. So an
    implementation that computed `sqrt(t * (2 - t))`, which is more accurate, would not conform
    (sec-stdlib-motion-conventions). -/
theorem circOut_exact_not_conforming (H : Host) (h0 : H.sqrt (.zero false) = .zero false) {s : Rat} (hs : 0 ≤ s)
    (hv : s * s = 1 - (two (-60) - 1) * (two (-60) - 1)) :
    run H table "circOut" (.num (two (-60))) = .zero false ∧ ¬ Close s 0 := by
  constructor
  · easing_unfold
    have : (litD 1 0).sub (((Dbl.num (two (-60))).sub (litD 1 0)).mul ((Dbl.num (two (-60))).sub (litD 1 0))) = .zero false := by
      decide +kernel
    rw [this]; exact h0
  · intro h
    have m : mag 0 = 1 := by decide +kernel
    simp only [Close, m] at h
    have h : s ≤ 1 / 1000000000 := by have := le_fabs (s - 0); grind
    have a := mul_le_mul' h h hs (by decide +kernel)
    rw [hv] at a
    exact absurd a (by decide +kernel)

end Pkg21StdlibMotion01
end SvelteStdlib
