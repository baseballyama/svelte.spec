/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: lib.motion.spring.dt-zero, an animation frame at the time of the
  previous one. In IEEE 754 arithmetic the velocity has to be finite for the step *d* to be 0, so the proof bounds the
  magnitudes: `Bd x k` says that `x` is finite and at most `2 ** k` in magnitude.

  `Comp P` lifts a relation between Numbers or Date objects to Arrays and objects, component by component, as SpringStep does.
-/
import SvelteStdlib.Pkg21StdlibMotion07Frames

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-! ### Magnitudes -/

/-- A finite Number of magnitude at most `2 ** k`. (sec-stdlib-motion-conventions) -/
def Bd (x : Dbl) (k : Int) : Prop := x.fin = true ∧ fabs x.val ≤ two k

theorem bd_toDbl (s : Bool) {q : Rat} {k : Int} (h : fabs q ≤ two k) (h1 : -1074 ≤ k) (h2 : k < 1024) : Bd (toDbl s q) k := by
  have g : Grid (two k) := ⟨1, k, by decide, h1, by grind⟩
  have a := rnd_le (q := q) g (Rat.le_trans (le_fabs q) h)
  have b := rnd_ge (q := q) (grid_neg g) (by have := neg_le_fabs q; grind)
  have c : fabs (rnd q) ≤ two k := fabs_le a (by grind)
  have d := two_lt h2
  have e := toDbl_has s (q := q) (by grind)
  exact ⟨e.1, by rw [e.2]; exact c⟩

theorem bd_add {a b : Dbl} {j k m : Int} (ha : Bd a j) (hb : Bd b k) (h1 : j < m) (h2 : k < m) (h3 : -1074 ≤ m) (h4 : m < 1024) :
    Bd (a.add b) m := by
  have e : fabs (a.val + b.val) ≤ two m := by
    have t := two_split m (m - 1)
    rw [show m - (m - 1) = 1 by omega, two_one] at t
    have := fabs_add a.val b.val
    have := two_le (show j ≤ m - 1 by omega)
    have := two_le (show k ≤ m - 1 by omega)
    have := ha.2; have := hb.2
    grind
  obtain ⟨h1, _⟩ := ha; obtain ⟨h2, _⟩ := hb
  cases a <;> cases b <;> first | (simp [Dbl.fin] at h1 h2; done) | exact bd_toDbl _ e h3 h4

theorem bd_neg {a : Dbl} {k : Int} (ha : Bd a k) : Bd a.neg k := by
  obtain ⟨h1, h2⟩ := ha
  cases a <;> first | (simp [Dbl.fin] at h1; done) | exact ⟨rfl, by simp only [Dbl.neg, Dbl.val, fabs_neg] at *; exact h2⟩

theorem bd_sub {a b : Dbl} {j k m : Int} (ha : Bd a j) (hb : Bd b k) (h1 : j < m) (h2 : k < m) (h3 : -1074 ≤ m) (h4 : m < 1024) :
    Bd (a.sub b) m := bd_add ha (bd_neg hb) h1 h2 h3 h4

theorem bd_mul {a b : Dbl} {j k m : Int} (ha : Bd a j) (hb : Bd b k) (h : j + k ≤ m) (h3 : -1074 ≤ m) (h4 : m < 1024) :
    Bd (a.mul b) m := by
  have e : fabs (a.val * b.val) ≤ two m := by
    rw [fabs_mul]
    have a1 := Rat.mul_le_mul_of_nonneg_right ha.2 (fabs_nonneg b.val)
    have a2 := Rat.mul_le_mul_of_nonneg_left hb.2 (Rat.le_of_lt (two_pos j))
    rw [← two_add] at a2
    have := two_le h
    grind
  obtain ⟨h1, _⟩ := ha; obtain ⟨h2, _⟩ := hb
  cases a <;> cases b <;> first | (simp [Dbl.fin] at h1 h2; done) | exact bd_toDbl _ e h3 h4

/-- The Number `1 / 60`. (sec-springstep step 1.b) -/
theorem sixtieth : ∃ q, (litD 1 0).div (litD 60 0) = .num q ∧ two (-6) ≤ q :=
  ⟨((litD 1 0).div (litD 60 0)).val, by decide +kernel, by decide +kernel⟩

theorem bd_div_sixtieth {a : Dbl} {j : Int} (ha : Bd a j) (h1 : -1074 ≤ j) (h2 : j + 6 < 1024) :
    Bd (a.div ((litD 1 0).div (litD 60 0))) (j + 6) := by
  obtain ⟨q, hq, hl⟩ := sixtieth
  rw [hq]
  have p := two_pos (-6)
  have q0 : 0 < q := by grind
  have e : fabs (a.val / q) ≤ two (j + 6) := by
    apply Rat.le_of_mul_le_mul_right (c := q) _ q0
    have f : fabs q = q := by simp only [fabs]; split <;> grind
    have g : fabs (a.val / q) * q = fabs a.val := by
      have h := fabs_mul (a.val / q) q
      rw [f, Rat.div_mul_cancel (by grind)] at h
      exact h.symm
    rw [g]
    have b1 := Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt (two_pos (j + 6)))
    rw [← two_add, show j + 6 + -6 = j by omega] at b1
    exact Rat.le_trans ha.2 b1
  obtain ⟨h, _⟩ := ha
  cases a <;> first
    | (simp [Dbl.fin] at h; done)
    | exact bd_toDbl _ e (by omega) h2
    | exact bd_toDbl _ (by simpa [Dbl.val] using e) (by omega) h2

theorem toDbl_zero (s : Bool) : toDbl s 0 = .zero s := by simp [toDbl, show rnd 0 = 0 by decide +kernel]

/-- A finite Number times `+0` is a zero. -/
theorem mul_zero_fin {a : Dbl} (h : a.fin = true) : ∃ s, a.mul (.zero false) = .zero s := by
  cases a with
  | nan => cases h
  | inf s => cases h
  | zero s => exact ⟨_, (congrArg (toDbl _) (by decide +kernel : (0 * 0 : Rat) = 0)).trans (toDbl_zero _)⟩
  | num q => exact ⟨_, (congrArg (toDbl _) (by grind : q * 0 = 0)).trans (toDbl_zero _)⟩

/-- With a time step of 0, the step *d* is a zero, for Numbers up to `2 ** 1000` in magnitude. (lib.motion.spring.dt-zero) -/
theorem stepD_zero {x : Ctx} (hdt : x.dt = .zero false) (hk : Bd x.k 0) (hc : Bd x.c 0) (hi : Bd x.im 0) {l c t : Dbl}
    (hl : Bd l 1000) (hcu : Bd c 1000) (ht : Bd t 1000) : ∃ s, stepD x l c t = .zero s := by
  have v : Bd (velocity x.dt l c) 1007 := by
    simp only [velocity, hdt, truthyD, Bool.false_eq_true, ite_false]
    exact bd_div_sixtieth (j := 1001) (bd_sub hcu hl (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega)
  have a1 : Bd (x.k.mul (t.sub c)) 1001 :=
    bd_mul hk (bd_sub (m := 1001) ht hcu (by omega) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
  have a2 : Bd (x.c.mul (velocity x.dt l c)) 1007 := bd_mul hc v (by omega) (by omega) (by omega)
  have a3 := bd_sub (m := 1008) a1 a2 (by omega) (by omega) (by omega) (by omega)
  have a4 := bd_mul (m := 1008) a3 hi (by omega) (by omega) (by omega)
  have a5 := bd_add (m := 1009) v a4 (by omega) (by omega) (by omega) (by omega)
  simp only [stepD]
  rw [hdt] at a5 ⊢
  exact mul_zero_fin a5.1

/-- Adding a zero does not change a Number, except that `-0` can become `+0`. -/
theorem add_zero_num {a : Dbl} (h : IsDbl a) (hf : a.fin = true) (s : Bool) :
    (a.add (.zero s)).seq a = true ∧ (a ≠ .zero true → a.add (.zero s) = a) := by
  cases a with
  | nan => cases hf
  | inf s => cases hf
  | zero z => cases z <;> cases s <;> decide +kernel
  | num q =>
    have r : rnd (q + 0) = q := by rw [show q + 0 = q by grind]; exact rnd_fix h.2.1
    have : (Dbl.num q).add (.zero s) = .num q := by
      simp only [Dbl.add, toDbl, Dbl.val, r, h.1, ite_false]
      have := h.2.2
      split
      · grind
      · rfl
    rw [this]; exact ⟨by simp [Dbl.seq], fun _ => rfl⟩

/-! ### The states in which the parameters are in their interval -/

/-- A Number from 0 to 1. (sec-spring, the slot [[InverseMass]]) -/
def Unit01 (x : Dbl) : Prop := Bd x 0 ∧ 0 ≤ x.val

/-- A Number that is positive, `+0` or infinite. (lib.motion.spring.momentum) -/
def Nonneg (x : Dbl) : Prop := x ≠ .nan ∧ x.isNeg = false

theorem unit_one : Unit01 (litD 1 0) := by rw [lit_one]; exact ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩
theorem unit_zero : Unit01 (litD 0 0) := by rw [lit_zero]; exact ⟨⟨rfl, by decide +kernel⟩, by decide +kernel⟩

theorem toDbl_nonneg {q : Rat} (h : 0 ≤ q) : Nonneg (toDbl false q) := by
  have g : Grid 0 := ⟨0, 0, by decide, by decide, by decide +kernel⟩
  have := rnd_ge g h
  simp only [toDbl]
  split
  · exact ⟨by simp, rfl⟩
  · split <;> exact ⟨by simp, by simp [Dbl.isNeg]; grind⟩

theorem nonneg_val {x : Dbl} (h : Nonneg x) : 0 ≤ x.val := by
  cases x with
  | num q => have := h.2; simp [Dbl.isNeg] at this; simp only [Dbl.val]; grind
  | _ => exact Rat.le_refl

theorem inv_nn {q : Rat} (h : 0 ≤ q) : 0 ≤ q⁻¹ := by
  by_cases h0 : q = 0
  · subst h0; decide +kernel
  · exact Rat.le_of_lt (Lean.Grind.Field.IsOrdered.inv_pos_iff.mpr (by grind))

theorem rate_nonneg {m : Dbl} (h : Nonneg m) : Nonneg (rate m) := by
  have h60 : ∃ q, litD 60 0 = .num q ∧ 0 < q := ⟨(litD 60 0).val, by decide +kernel, by decide +kernel⟩
  have h1000 : ∃ q, litD 1000 0 = .num q ∧ 0 < q := ⟨(litD 1000 0).val, by decide +kernel, by decide +kernel⟩
  obtain ⟨a, ha, a0⟩ := h60
  obtain ⟨b, hb, b0⟩ := h1000
  have n60 : (Dbl.num a).isNeg = false := by simp [Dbl.isNeg]; grind
  have n1000 : (Dbl.num b).isNeg = false := by simp [Dbl.isNeg]; grind
  have pr : Nonneg (m.mul (litD 60 0)) := by
    rw [ha]
    have hv := nonneg_val h
    have hp := Rat.mul_nonneg hv (Rat.le_of_lt a0)
    cases m with
    | nan => exact absurd rfl h.1
    | inf s => have := h.2; simp only [Dbl.isNeg] at this; subst this; simp only [Dbl.mul, n60]; exact ⟨by simp, rfl⟩
    | zero s => have := h.2; simp only [Dbl.isNeg] at this; subst this; simp only [Dbl.mul, n60]; exact toDbl_nonneg hp
    | num q => simp only [Dbl.mul, n60, h.2]; exact toDbl_nonneg hp
  simp only [rate, hb]
  generalize m.mul (litD 60 0) = x at pr
  cases x with
  | nan => exact absurd rfl pr.1
  | inf s => have := pr.2; simp only [Dbl.isNeg] at this; subst this; simp only [Dbl.div, n1000]; exact ⟨by simp, rfl⟩
  | zero s => have := pr.2; simp only [Dbl.isNeg] at this; subst this; simp only [Dbl.div, n1000]; exact ⟨by simp, rfl⟩
  | num q =>
    simp only [Dbl.div, n1000, pr.2]
    refine toDbl_nonneg ?_
    have := nonneg_val pr
    simp only [Dbl.val] at this ⊢
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt b0) (inv_nn this)

theorem recover_unit {r im : Dbl} (hr : Nonneg r) (hi : Unit01 im) : Unit01 (recover r im) := by
  have hs : (im.add r) ≠ .nan ∧ 0 ≤ (im.add r).val ∧ im.add r ≠ .inf true := by
    have g : Grid 0 := ⟨0, 0, by decide, by decide, by decide +kernel⟩
    have nn : ∀ s (q : Rat), 0 ≤ q → toDbl s q ≠ .nan ∧ 0 ≤ (toDbl s q).val ∧ toDbl s q ≠ .inf true := by
      intro s q hq
      have := rnd_ge g hq
      simp only [toDbl]
      split
      · exact ⟨by simp, Rat.le_refl, by simp⟩
      · split
        · exact ⟨by simp, Rat.le_refl, by simp; grind⟩
        · exact ⟨by simp, this, by simp⟩
    have hv := nonneg_val hr
    have hs := Rat.add_nonneg hi.2 hv
    have hf := hi.1.1
    cases r with
    | nan => exact absurd rfl hr.1
    | inf s =>
      have := hr.2; simp only [Dbl.isNeg] at this; subst this
      cases im <;> first | (simp [Dbl.fin] at hf; done) | exact ⟨by simp [Dbl.add], Rat.le_refl, by simp [Dbl.add]⟩
    | _ => cases im <;> first | (simp [Dbl.fin] at hf; done) | exact nn _ _ hs
  obtain ⟨a, b⟩ := recover_spec r im
  by_cases h : (im.add r).lt (litD 1 0) = true
  · rw [a h]
    rw [lit_one] at h
    generalize im.add r = x at hs h
    cases x with
    | nan => exact absurd rfl hs.1
    | inf s => cases s <;> first | (cases h; done) | exact absurd rfl hs.2.2
    | zero s => exact ⟨⟨rfl, by simp only [Dbl.val]; decide +kernel⟩, Rat.le_refl⟩
    | num q =>
      have h2 : q < 1 := of_decide_eq_true h
      have h3 := hs.2.1
      simp only [Dbl.val] at h3
      exact ⟨⟨rfl, by rw [two_zero]; simp only [Dbl.val]; exact fabs_le (by grind) (by grind)⟩, h3⟩
  · rw [b (by simpa using h) hs.1]; exact unit_one

/-- NaN or a Number from 0 to 1. (sec-spring-clamp) -/
theorem clamp_unit (x : Dbl) : clamp x (litD 0 0) (litD 1 0) = .nan ∨ Unit01 (clamp x (litD 0 0) (litD 1 0)) := by
  obtain ⟨a, b, c, d⟩ := clamp_spec x
  by_cases h1 : x = .nan
  · exact .inl (a h1)
  · by_cases h2 : (litD 1 0).lt x = true
    · rw [c h2]; exact .inr unit_one
    · by_cases h3 : (litD 0 0).lt x = true
      · rw [d h3 (by simpa using h2)]
        rw [lit_one] at h2; rw [lit_zero] at h3
        cases x with
        | nan => exact absurd rfl h1
        | inf s => cases s <;> simp [Dbl.lt] at h2 h3
        | zero s => simp [Dbl.lt, Dbl.val] at h3
        | num q =>
          simp [Dbl.lt, Dbl.val] at h2 h3
          exact .inr ⟨⟨rfl, by rw [two_zero]; simp only [Dbl.val]; exact fabs_le (by grind) (by grind)⟩, by simp only [Dbl.val]; grind⟩
      · rw [b ?_]
        · exact .inr unit_zero
        · rw [lit_zero] at h3 ⊢
          cases x with
          | nan => exact absurd rfl h1
          | inf s => cases s <;> simp [Dbl.lt] at h3 ⊢
          | zero s => right; simp [Dbl.seq, Dbl.val]
          | num q => simp [Dbl.lt, Dbl.seq, Dbl.val] at h3 ⊢; grind

/-- Every momentum that a program gives is a Number that is not negative. (lib.motion.spring.momentum) -/
def MomentaOk (J : Js) (ops : List Op) : Prop :=
  ∀ op ∈ ops, ∀ now v o, op = .set now v o → (o.get "preserveMomentum").truthy = true → Nonneg (J.num (o.get "preserveMomentum"))

/-- The slots that are Numbers from 0 to 1; `stiffness` and `damping` can be NaN, if NaN was assigned. (sec-spring) -/
structure Tame (J : Js) (w : St) : Prop where
  im : Unit01 w.im
  mom : Nonneg (J.num w.mom)
  k : w.k = .nan ∨ Unit01 w.k
  c : w.c = .nan ∨ Unit01 w.c

theorem tame_step {J : Js} {w : St} (h : Inv w) (ht : Tame J w) (op : Op)
    (hop : ∀ now v o, op = .set now v o → (o.get "preserveMomentum").truthy = true → Nonneg (J.num (o.get "preserveMomentum"))) :
    Tame J (step J w op).1 := by
  have key : ∀ now v o, ((o.get "preserveMomentum").truthy = true → Nonneg (J.num (o.get "preserveMomentum"))) → Tame J (set w now v o) := by
    intro now v o ho
    obtain ⟨p1, p2, _⟩ := set_params w now v o
    cases hi : isInstant w o
    · refine ⟨?_, ?_, p1 ▸ ht.k, p2 ▸ ht.c⟩ <;> rw [set_eq hi] <;> simp only [momentumOf] <;> split
      · exact unit_zero
      · exact ht.im
      · rename_i hm; exact ho hm
      · exact ht.mom
    · refine ⟨?_, ?_, p1 ▸ ht.k, p2 ▸ ht.c⟩ <;> rw [set_instant_eq hi]
      · exact ht.im
      · exact ht.mom
  cases op with
  | set now v o => exact key now v o (hop now v o rfl)
  | assign a now v =>
    cases a
    · exact ht
    · exact key now v .undef (fun h => by cases h)
    · exact ⟨ht.im, ht.mom, clamp_unit _, ht.c⟩
    · exact ⟨ht.im, ht.mom, ht.k, clamp_unit _⟩
    · exact ⟨ht.im, ht.mom, ht.k, ht.c⟩
  | read a => exact ht
  | micro => simp only [step, microtasks_eq]; exact ⟨ht.im, ht.mom, ht.k, ht.c⟩
  | frame now =>
    obtain ⟨_, a, b, _, c, _, _, d⟩ := frame_keeps (J := J) h now
    rw [step_frame_state]
    refine ⟨?_, c ▸ ht.mom, a ▸ ht.k, b ▸ ht.c⟩
    rw [d]; split
    · exact recover_unit (rate_nonneg ht.mom) ht.im
    · exact ht.im

theorem tame_run {J : Js} {w : St} (h : Inv w) (ht : Tame J w) {ops : List Op} (hop : MomentaOk J ops) : Tame J (run J w ops) := by
  induction ops generalizing w with
  | nil => exact ht
  | cons o os ih =>
    exact ih (inv_step h o) (tame_step h ht o (hop o (by simp))) fun x hx => hop x (by simp [hx])

theorem tame_construct {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) : Tame J w0 := by
  have dk : ∀ v m p, Unit01 (litD m p) → (numberOr v (litD m p) (fun x => clamp x (litD 0 0) (litD 1 0)) = .nan ∨
      Unit01 (numberOr v (litD m p) (fun x => clamp x (litD 0 0) (litD 1 0)))) := by
    intro v m p h
    cases v <;> first | exact .inr h | exact clamp_unit _
  have u1 : Unit01 (litD 15 2) := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have u2 : Unit01 (litD 8 1) := ⟨⟨by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
  have m0 : Nonneg (litD 0 0) := by rw [lit_zero]; exact ⟨by simp, rfl⟩
  cases o <;> simp only [construct] at h0 <;> first
    | (cases h0; done)
    | (injection h0 with h0; subst h0; refine ⟨unit_one, m0, ?_, ?_⟩ <;> dsimp only
       · exact dk _ 15 2 u1
       · exact dk _ 8 1 u2)

/-! ### Components -/

/-- The relation `P` between the last value, the current value, the target and the next value holds for the value itself, or, for an
    Array and an object, component by component as in steps 2 and 3 of SpringStep: a component that the current value does not have is
    that of the target, and the last value of a component that the last value does not have is the current one. (sec-springstep) -/
inductive Comp (P : Val → Val → Val → Val → Prop) : Val → Val → Val → Val → Prop where
  | leaf {l c t n : Val} (h : P l c t n) : Comp P l c t n
  | arr {l : Val} {cs ts ns : List Val} (hl : ns.length = ts.length)
      (h0 : ∀ (i : Nat) t n, ts[i]? = some t → ns[i]? = some n → cs[i]? = none → n = t)
      (h1 : ∀ (i : Nat) t n c, ts[i]? = some t → ns[i]? = some n → cs[i]? = some c → Comp P ((idx? l i).getD c) c t n) :
      Comp P l (.arr cs) (.arr ts) (.arr ns)
  | obj {l c : Val} {ts ns : List (String × Val)} (hc : c = .null ∨ ∃ cs, c = .obj cs) (hl : ns.map (·.1) = ts.map (·.1))
      (h0 : ∀ (i : Nat) t n, ts[i]? = some t → ns[i]? = some n → key? c t.1 = none → n.2 = t.2)
      (h1 : ∀ (i : Nat) t n a, ts[i]? = some t → ns[i]? = some n → key? c t.1 = some a → Comp P ((key? l t.1).getD a) a t.2 n.2) :
      Comp P l c (.obj ts) (.obj ns)

section
variable {J : Js} {x : Ctx} {P : Val → Val → Val → Val → Prop}
  (hP : ∀ l c t n s, leaf J x l c t = .ok (n, s) → P l c t n)
include hP

mutual
/-- What holds for every result of SpringStep on a Number or Date object holds for every component of a result.
    (sec-springstep) -/
theorem stepV_comp : ∀ (t l c n : Val) (s : Bool), stepV J x l c t = .ok (n, s) → Comp P l c t n
  | .arr ts, l, c, n, s, h => by
    simp only [stepV] at h
    split at h
    · rename_i cs
      cases hr : stepArr J x l (.arr cs) 0 ts with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
        obtain ⟨a, b⟩ := stepArr_comp ts l (.arr cs) 0 r.1 r.2 hr
        refine .arr a (fun i t n h1 h2 h3 => (b i t n h1 h2).1 (by simpa [idx?] using h3)) (fun i t n c h1 h2 h3 => ?_)
        have := (b i t n h1 h2).2 c (by simpa [idx?] using h3)
        simpa using this
    · exact .leaf (hP _ _ _ _ _ h)
  | .obj ts, l, c, n, s, h => by
    have key : ∀ c, (c = .null ∨ ∃ cs, c = .obj cs) → (stepObj J x l c ts).map (fun r => (Val.obj r.1, r.2)) = .ok (n, s) → Comp P l c (.obj ts) n := by
      intro c hc h
      cases hr : stepObj J x l c ts with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
        obtain ⟨a, b⟩ := stepObj_comp ts l c r.1 r.2 hr
        exact .obj hc a (fun i t n h1 h2 h3 => (b i t n h1 h2).1 h3) (fun i t n a h1 h2 h3 => (b i t n h1 h2).2 a h3)
    simp only [stepV] at h
    split at h
    · exact key _ (.inr ⟨_, rfl⟩) h
    · exact key _ (.inl rfl) h
    · exact .leaf (hP _ _ _ _ _ h)
  | .undef, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .null, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .bool _, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .num _, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .str _, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .fn _, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))
  | .date _, l, c, n, s, h => .leaf (hP _ _ _ _ _ (by simpa only [stepV] using h))

theorem stepArr_comp : ∀ (ts : List Val) (l c : Val) (i : Nat) (ns : List Val) (s : Bool), stepArr J x l c i ts = .ok (ns, s) →
    ns.length = ts.length ∧ ∀ (j : Nat) t n, ts[j]? = some t → ns[j]? = some n →
      (idx? c (i + j) = none → n = t) ∧ (∀ a, idx? c (i + j) = some a → Comp P ((idx? l (i + j)).getD a) a t n)
  | [], l, c, i, ns, s, h => by
    simp only [stepArr] at h; injection h with h; injection h with h _; subst h
    exact ⟨rfl, fun j t n h => by simp at h⟩
  | t :: ts, l, c, i, ns, s, h => by
    simp only [stepArr] at h
    split at h
    · rename_i hc
      cases hr : stepArr J x l c (i + 1) ts with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
        obtain ⟨a, b⟩ := stepArr_comp ts l c (i + 1) r.1 r.2 hr
        refine ⟨by simp [a], fun j t' n h1 h2 => ?_⟩
        cases j with
        | zero => simp at h1 h2; subst h1; subst h2; simp [hc]
        | succ j => have := b j t' n (by simpa using h1) (by simpa using h2); rwa [show i + 1 + j = i + (j + 1) by omega] at this
    · rename_i a0 hc
      split at h
      · cases h
      · rename_i v hv
        cases hr : stepArr J x l c (i + 1) ts with
        | error e => rw [hr] at h; cases h
        | ok r =>
          rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
          obtain ⟨a, b⟩ := stepArr_comp ts l c (i + 1) r.1 r.2 hr
          have hd := stepV_comp t _ _ v.1 v.2 hv
          refine ⟨by simp [a], fun j t' n h1 h2 => ?_⟩
          cases j with
          | zero =>
            simp at h1 h2; subst h1; subst h2
            refine ⟨fun h => by simp [hc] at h, fun a' h => ?_⟩
            simp only [Nat.add_zero] at h ⊢
            rw [hc] at h; injection h with h; subst h; exact hd
          | succ j => have := b j t' n (by simpa using h1) (by simpa using h2); rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem stepObj_comp : ∀ (ts : List (String × Val)) (l c : Val) (ns : List (String × Val)) (s : Bool), stepObj J x l c ts = .ok (ns, s) →
    ns.map (·.1) = ts.map (·.1) ∧ ∀ (j : Nat) t n, ts[j]? = some t → ns[j]? = some n →
      (key? c t.1 = none → n.2 = t.2) ∧ (∀ a, key? c t.1 = some a → Comp P ((key? l t.1).getD a) a t.2 n.2)
  | [], l, c, ns, s, h => by
    simp only [stepObj] at h; injection h with h; injection h with h _; subst h
    exact ⟨rfl, fun j t n h => by simp at h⟩
  | (k, t) :: ts, l, c, ns, s, h => by
    simp only [stepObj] at h
    split at h
    · rename_i hc
      cases hr : stepObj J x l c ts with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
        obtain ⟨a, b⟩ := stepObj_comp ts l c r.1 r.2 hr
        refine ⟨by simp [a], fun j t' n h1 h2 => ?_⟩
        cases j with
        | zero => simp at h1 h2; subst h1; subst h2; simp [hc]
        | succ j => exact b j t' n (by simpa using h1) (by simpa using h2)
    · rename_i a0 hc
      split at h
      · cases h
      · rename_i v hv
        cases hr : stepObj J x l c ts with
        | error e => rw [hr] at h; cases h
        | ok r =>
          rw [hr] at h; simp only [Except.map] at h; injection h with h; injection h with h _; subst h
          obtain ⟨a, b⟩ := stepObj_comp ts l c r.1 r.2 hr
          have hd := stepV_comp t _ _ v.1 v.2 hv
          refine ⟨by simp [a], fun j t' n h1 h2 => ?_⟩
          cases j with
          | zero =>
            simp at h1 h2; subst h1; subst h2
            refine ⟨fun h => by simp [hc] at h, fun a' h => ?_⟩
            simp only at h ⊢
            rw [hc] at h; injection h with h; subst h; exact hd
          | succ j => exact b j t' n (by simpa using h1) (by simpa using h2)
end
end

/-! ### The requirement -/

/-- What lib.motion.spring.dt-zero says of a Number or a Date object `cur` of value `a`, with the precision `p`, if the values are finite and at most
    `2 ** 1000` in magnitude: the next value is the target if the distance is below the precision (and 0 is), and otherwise
    the value has not moved: an equal Number, or a Date object of the same time value. -/
def Rest (J : Js) (p last cur tgt next : Val) : Prop :=
  ∀ a, cur = .num a ∨ cur = .date a → IsDbl a → Bd a 1000 → Bd (J.num last) 1000 → Bd (J.num tgt) 1000 →
    if (litD 0 0).lt (J.num p) && ((J.num tgt).sub a).abs.lt (J.num p) then next = tgt
    else (cur = .num a → ∃ b, next = .num b ∧ b.seq a = true ∧ (a ≠ .zero true → b = a)) ∧
      (cur = .date a → timeClip a = a → next = .date a)

theorem leaf_rest {J : Js} {x : Ctx} (hdt : x.dt = .zero false) (hk : Bd x.k 0) (hc : Bd x.c 0) (hi : Bd x.im 0)
    (l c t n : Val) (s : Bool) (h : leaf J x l c t = .ok (n, s)) : Rest J x.p l c t n := by
  intro a hca ha ba bl bt
  obtain ⟨z, hz⟩ := stepD_zero hdt hk hc hi bl ba bt
  obtain ⟨z1, z2⟩ := add_zero_num ha ba.1 z
  have hset : settles J x (J.num l) a (J.num t) = ((litD 0 0).lt (J.num x.p) && ((J.num t).sub a).abs.lt (J.num x.p)) := by
    simp only [settles, hz, Dbl.abs, lit_zero]
  rcases hca with rfl | rfl <;> simp only [leaf, hset] at h <;> split at h <;> injection h with h <;> injection h with h _ <;> subst h
  · simp only [*, ite_true]
  · rename_i hn _
    rw [ite_eq_right hn]
    exact ⟨fun _ => ⟨_, rfl, by rw [hz]; exact z1, fun h => by rw [hz]; exact z2 h⟩, fun h => by cases h⟩
  · simp only [*, ite_true]
  · rename_i hn _
    rw [ite_eq_right hn]
    refine ⟨fun h => (by cases h), fun _ hclip => ?_⟩
    have : a ≠ .zero true := by rintro rfl; cases hclip
    rw [hz, z2 this, hclip]

theorem zero_step {t : Dbl} (ht : t.fin = true) : timeStep (dmin (t.sub t) maxElapsed) = .zero false := by
  have : t.sub t = .zero false := by
    cases t with
    | nan => cases ht
    | inf s => cases ht
    | zero s => cases s <;> decide +kernel
    | num q =>
      have e : (Dbl.num q).sub (.num q) = toDbl (decide (q < 0) && decide (-q < 0)) (q + -q) := rfl
      rw [e, show q + -q = 0 by grind, toDbl_zero, show (decide (q < 0) && decide (-q < 0)) = false by simp; grind]
  rw [this]; decide +kernel

/-- lib.motion.spring.dt-zero: after every program on a new spring whose momenta are not negative and whose `stiffness` and `damping` are
    not NaN, an animation frame at the time `t` of the previous frame (or of the `set` that started the animation) has a time step of 0. The velocity is computed with
    a time step of `1 / 60`, for all Numbers; the step *d* is 0, for Numbers up to `2 ** 1000` in magnitude; and `current` keeps
    its value, in every component, unless the distance to the target is below `precision` (`Rest`). -/
theorem spring_dt_zero {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) (ops : List Op) (hmom : MomentaOk J ops)
    {t : Dbl} {l : Val} (hs : Since J w0 ops t l) (ht : t.fin = true) (hk : (run J w0 ops).k ≠ .nan) (hc : (run J w0 ops).c ≠ .nan) :
    let w := run J w0 ops
    let x := ctxOf w (recover (rate (J.num w.mom)) w.im) t t
    FrameIs J w t x l (w.read .target) ∧ x.dt = .zero false ∧
    (∀ a b, velocity x.dt a b = (b.sub a).div ((litD 1 0).div (litD 60 0))) ∧
    (∀ a b c, Bd a 1000 → Bd b 1000 → Bd c 1000 → ∃ s, stepD x a b c = .zero s) ∧
    ((step J w (.frame t)).2 = .none →
      Comp (Rest J (w.read .precision)) l (w.read .current) (w.read .target) ((step J w (.frame t)).1.read .current)) := by
  have hf := (spring_step (J := J) h0 ops).2 t l hs t
  have hr : Reach J w0 := ⟨v, o, w0, [], h0, rfl⟩
  have tm := tame_run (J := J) hr.inv (tame_construct h0) hmom
  have dt : (ctxOf (run J w0 ops) (recover (rate (J.num (run J w0 ops).mom)) (run J w0 ops).im) t t).dt = .zero false := zero_step ht
  have b1 := (tm.k.resolve_left hk).1
  have b2 := (tm.c.resolve_left hc).1
  have b3 := (recover_unit (rate_nonneg tm.mom) tm.im).1
  refine ⟨hf, dt, fun a b => by simp only [velocity, dt, truthyD, Bool.false_eq_true, ite_false],
    fun a b c ha hb hc => stepD_zero dt b1 b2 b3 ha hb hc, fun hok => ?_⟩
  obtain ⟨f1, f2⟩ := hf
  cases hst : stepV J (ctxOf (run J w0 ops) (recover (rate (J.num (run J w0 ops).mom)) (run J w0 ops).im) t t) l
      ((run J w0 ops).read .current) ((run J w0 ops).read .target) with
  | error e => rw [(f2 e hst).2.2] at hok; cases hok
  | ok r =>
    rw [(f1 r.1 r.2 hst).1]
    exact stepV_comp (P := Rest J ((run J w0 ops).read .precision)) (fun l c t n s h => leaf_rest dt b1 b2 b3 l c t n s h) _ _ _ _ _ hst

/-! ### Without bounds -/

/-- The sum of the velocity and the acceleration, which step 1.g multiplies with the time step. (sec-springstep steps 1.c to 1.g) -/
def speed (x : Ctx) (last cur tgt : Dbl) : Dbl :=
  (velocity x.dt last cur).add (((x.k.mul (tgt.sub cur)).sub (x.c.mul (velocity x.dt last cur))).mul x.im)

/-- lib.motion.spring.dt-zero (when the step is 0): with a time step of 0, the step *d* is 0 if the sum of the velocity and the acceleration is
    finite, and NaN otherwise. -/
theorem stepD_dt_zero {x : Ctx} (hdt : x.dt = .zero false) (l c t : Dbl) :
    ((speed x l c t).fin = true → ∃ s, stepD x l c t = .zero s) ∧
    ((speed x l c t).fin = false → stepD x l c t = .nan) := by
  have e : stepD x l c t = (speed x l c t).mul (.zero false) := by
    have : stepD x l c t = (speed x l c t).mul x.dt := rfl
    rw [this, hdt]
  rw [e]
  refine ⟨mul_zero_fin, fun h => ?_⟩
  cases hs : speed x l c t <;> rw [hs] at h <;> first | rfl | cases h

/-- As `Rest`, for a finite Number or Date object `cur` of any magnitude, if the sum of the velocity and the acceleration is finite. -/
def RestFin (J : Js) (x : Ctx) (last cur tgt next : Val) : Prop :=
  ∀ a, cur = .num a ∨ cur = .date a → IsDbl a → a.fin = true → (speed x (J.num last) a (J.num tgt)).fin = true →
    if (litD 0 0).lt (J.num x.p) && ((J.num tgt).sub a).abs.lt (J.num x.p) then next = tgt
    else (cur = .num a → ∃ b, next = .num b ∧ b.seq a = true ∧ (a ≠ .zero true → b = a)) ∧
      (cur = .date a → timeClip a = a → next = .date a)

theorem leaf_restFin {J : Js} {x : Ctx} (hdt : x.dt = .zero false)
    (l c t n : Val) (s : Bool) (h : leaf J x l c t = .ok (n, s)) : RestFin J x l c t n := by
  intro a hca ha hf hsp
  obtain ⟨z, hz⟩ := (stepD_dt_zero hdt _ _ _).1 hsp
  obtain ⟨z1, z2⟩ := add_zero_num ha hf z
  have hset : settles J x (J.num l) a (J.num t) = ((litD 0 0).lt (J.num x.p) && ((J.num t).sub a).abs.lt (J.num x.p)) := by
    simp only [settles, hz, Dbl.abs, lit_zero]
  rcases hca with rfl | rfl <;> simp only [leaf, hset] at h <;> split at h <;> injection h with h <;> injection h with h _ <;> subst h
  · simp only [*, ite_true]
  · rename_i hn _
    rw [ite_eq_right hn]
    exact ⟨fun _ => ⟨_, rfl, by rw [hz]; exact z1, fun h => by rw [hz]; exact z2 h⟩, fun h => by cases h⟩
  · simp only [*, ite_true]
  · rename_i hn _
    rw [ite_eq_right hn]
    refine ⟨fun h => (by cases h), fun _ hclip => ?_⟩
    have : a ≠ .zero true := by rintro rfl; cases hclip
    rw [hz, z2 this, hclip]

/-- lib.motion.spring.dt-zero, without bounds: after every program on a new spring, with any momenta and parameters, an animation frame at the time
    `t` of the previous frame (or of the `set` that started the animation) has a time step of 0, the velocity is computed with `1 / 60`, the step
    *d* is 0 exactly where the sum of the velocity and the acceleration is finite (`stepD_dt_zero`), and there `current` keeps its
    value, in every component, unless the distance to the target is below `precision` (`RestFin`). `spring_dt_zero` gives magnitudes for
    which that sum is finite. -/
theorem spring_dt_zero_finite {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) (ops : List Op)
    {t : Dbl} {l : Val} (hs : Since J w0 ops t l) (ht : t.fin = true) :
    let w := run J w0 ops
    let x := ctxOf w (recover (rate (J.num w.mom)) w.im) t t
    FrameIs J w t x l (w.read .target) ∧ x.dt = .zero false ∧
    (∀ a b, velocity x.dt a b = (b.sub a).div ((litD 1 0).div (litD 60 0))) ∧
    (∀ a b c, (speed x a b c).fin = true → ∃ s, stepD x a b c = .zero s) ∧
    ((step J w (.frame t)).2 = .none →
      Comp (RestFin J x) l (w.read .current) (w.read .target) ((step J w (.frame t)).1.read .current)) := by
  have hf := (spring_step (J := J) h0 ops).2 t l hs t
  have dt : (ctxOf (run J w0 ops) (recover (rate (J.num (run J w0 ops).mom)) (run J w0 ops).im) t t).dt = .zero false := zero_step ht
  refine ⟨hf, dt, fun a b => by simp only [velocity, dt, truthyD, Bool.false_eq_true, ite_false],
    fun a b c => (stepD_dt_zero dt a b c).1, fun hok => ?_⟩
  obtain ⟨f1, f2⟩ := hf
  cases hst : stepV J (ctxOf (run J w0 ops) (recover (rate (J.num (run J w0 ops).mom)) (run J w0 ops).im) t t) l
      ((run J w0 ops).read .current) ((run J w0 ops).read .target) with
  | error e => rw [(f2 e hst).2.2] at hok; cases hok
  | ok r =>
    rw [(f1 r.1 r.2 hst).1]
    exact stepV_comp (fun l c t n s h => leaf_restFin dt l c t n s h) _ _ _ _ _ hst

end Pkg21StdlibMotion07
end SvelteStdlib
