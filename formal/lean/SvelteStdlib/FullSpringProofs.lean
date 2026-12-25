/-
  Annex D (SvelteStdlib, area "full"): the convergence of an underdamped `Spring` with any
  stiffness, damping and fixed time step (sec-springframe, sec-springstep), and the inverse mass
  with momentum (lib.motion.spring.momentum).
-/
import SvelteStdlib.FullSpring

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteStdlib
namespace FullSpring

open Lean.Grind Motion

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

theorem ltle {x y : F} (h : x < y) : x ≤ y := by grind

theorem sq_nn (x : F) : 0 ≤ x * x := by
  have := OrderedRing.sq_nonneg (a := x); rwa [Semiring.pow_two] at this

/-- x² < q² with q > 0 gives -q < x < q. -/
theorem abs_lt_of_sq (x q : F) (hq : 0 < q) (h : x * x < q * q) : -q < x ∧ x < q := by
  constructor
  · apply Classical.byContradiction; intro hc
    have h1 : 0 ≤ (-x - q) * (q - x) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind
  · apply Classical.byContradiction; intro hc
    have h1 : 0 ≤ (x - q) * (x + q) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind

/-- b^n. -/
def gp (b : F) : Nat → F
  | 0 => 1
  | n + 1 => b * gp b n

theorem gp_nonneg (b : F) (hb : 0 ≤ b) (n : Nat) : 0 ≤ gp b n := by
  induction n with
  | zero => simp only [gp]; grind
  | succ n ih => simp only [gp]; exact OrderedRing.mul_nonneg hb ih

theorem gp_le_one (b : F) (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : Nat) : gp b n ≤ 1 := by
  induction n with
  | zero => simp only [gp]; grind
  | succ n ih =>
    simp only [gp]
    have := OrderedRing.mul_le_mul_of_nonneg_left ih hb
    grind

/-- Bernoulli's inequality: b^n (1 + n (1 - b)) ≤ 1 for 0 ≤ b ≤ 1. -/
theorem gp_bernoulli (b : F) (hb : 0 ≤ b) (hb1 : b ≤ 1) (n : Nat) :
    gp b n * (1 + ncast n * (1 - b)) ≤ 1 := by
  induction n with
  | zero => simp only [gp, ncast]; grind
  | succ n ih =>
    simp only [gp, ncast]
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left ih hb
    have h2 := gp_le_one b hb hb1 n
    have h3 : 0 ≤ (1 - b) * (1 - b) := sq_nn _
    have h4 : b * gp b n * (1 - b) ≤ b * (1 - b) :=
      OrderedRing.mul_le_mul_of_nonneg_right (by have := OrderedRing.mul_le_mul_of_nonneg_left h2 hb; grind) (by grind)
    grind

/-- E(n+1) = b E(n) along the recurrence. -/
theorem energy_gErr (a b e0 e1 : F) (n : Nat) :
    energy a b (gErr a b e0 e1 (n + 1)) (gErr a b e0 e1 n) = gp b n * energy a b e1 e0 := by
  induction n with
  | zero => simp only [gErr, gp]; grind
  | succ n ih =>
    have : gErr a b e0 e1 (n + 2) = a * gErr a b e0 e1 (n + 1) - b * gErr a b e0 e1 n := rfl
    rw [this, energy_step, ih]
    simp only [gp]; grind

theorem d_identity (c k dt X Y : F) :
    (1 - c) * (X - Y) - k * dt * X = ((2 - c - k * dt) * X - (1 - c) * Y) - X := by grind

theorem fabs_diff (z x q : F) (z1 : -(q / 2) < z) (z2 : z < q / 2) (x1 : -(q / 2) < x) (x2 : x < q / 2) :
    fabs (z - x) < q := fabs_lt _ _ (by grind) (by grind)

/-- When 4b > a², the form bounds both errors: Δ y² ≤ 4 E and Δ x² ≤ 4 b E with Δ = 4b - a². -/
theorem energy_bounds (a b x y : F) :
    (4 * b - a * a) * (y * y) ≤ 4 * energy a b x y ∧
      (4 * b - a * a) * (x * x) ≤ 4 * b * energy a b x y := by
  have h1 := sq_nn (2 * x - a * y)
  have h2 := sq_nn (2 * b * y - a * x)
  simp only [energy]
  constructor <;> grind

theorem frames_followG (k c p dt tgt x0 x1 : F) (hdt : dt ≠ 0) (n : Nat) :
    (∃ m, m < n ∧ settlesG ⟨1, k, c, p, dt⟩ tgt x0 x1 m) ∨
    ((framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1 - tgt = gErr (2 - c - k * dt) (1 - c) (x0 - tgt) (x1 - tgt) n ∧
     (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 - tgt = gErr (2 - c - k * dt) (1 - c) (x0 - tgt) (x1 - tgt) (n + 1)) := by
  induction n with
  | zero => right; simp [framesG, gErr]
  | succ n ih =>
    rcases ih with ⟨m, hm, hs⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨m, by omega, hs⟩
    · by_cases hs : settlesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n
      · exact Or.inl ⟨n, by omega, hs⟩
      · right
        have hf : (springStep ⟨1, k, c, p, dt⟩ (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1
            (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 tgt).2 = false := by
          simp only [settlesG] at hs; simpa using hs
        refine ⟨h2, ?_⟩
        show (springStep ⟨1, k, c, p, dt⟩ (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1
            (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 tgt).1 - tgt =
          (2 - c - k * dt) * gErr (2 - c - k * dt) (1 - c) (x0 - tgt) (x1 - tgt) (n + 1) -
            (1 - c) * gErr (2 - c - k * dt) (1 - c) (x0 - tgt) (x1 - tgt) n
        rw [← h1, ← h2]
        simp only [springStep] at hf ⊢
        split
        · simp_all
        · rw [springD_general k c p dt _ _ tgt hdt]; grind

/-- lib.motion.spring.settle, for parameters other than the defaults: a `Spring` with inverse mass
    1 (no momentum), frames at a fixed interval (time step dt ≠ 0, for example 0.96 for frames
    16 ms apart), damping c with 0 < c, and stiffness k such that the spring is underdamped
    ((2 - c - k dt)² < 4 (1 - c), the case of a characteristic equation with complex roots),
    moving towards a fixed target from any start, settles after finitely many frames for every
    precision p > 0, over every Archimedean ordered field. The quadratic form
    E = e(n+1)² - a e(n+1) e(n) + b e(n)² is multiplied by b = 1 - c in each frame. -/
theorem spring_converges_underdamped (k c p dt tgt x0 x1 : F) (hp : 0 < p) (hdt : dt ≠ 0) (hc : 0 < c)
    (hud : (2 - c - k * dt) * (2 - c - k * dt) < 4 * (1 - c))
    (harch : ∀ x : F, ∃ n : Nat, x < ncast n) :
    ∃ N, settlesG ⟨1, k, c, p, dt⟩ tgt x0 x1 N := by
  let a := 2 - c - k * dt
  let b := 1 - c
  have hD : 0 < 4 * b - a * a := by grind
  have haa := sq_nn a
  have hb0 : 0 < b := by grind
  have hb1 : b < 1 := by grind
  let e0 := x0 - tgt
  let e1 := x1 - tgt
  let E0 := energy a b e1 e0
  have hE0 : 0 ≤ E0 := by
    have := (energy_bounds a b e1 e0).1
    have := OrderedRing.mul_nonneg (ltle hD) (sq_nn e0)
    grind
  let ε := (4 * b - a * a) * ((p / 2) * (p / 2)) / 4
  have hε : 0 < ε := by
    have : 0 < (p / 2) * (p / 2) := OrderedRing.mul_pos (by grind) (by grind)
    have := OrderedRing.mul_pos hD this
    grind
  obtain ⟨n, hn⟩ := harch (E0 / (ε * (1 - b)))
  have hn0 : (0 : F) ≤ ncast n := ncast_nonneg n
  have hber := gp_bernoulli b (ltle hb0) (ltle hb1) n
  have hgp := gp_nonneg b (ltle hb0) n
  -- gp b n * E0 < ε
  have small : gp b n * E0 < ε := by
    apply Classical.byContradiction
    intro hc'
    have h1 : ε * (1 + ncast n * (1 - b)) ≤ gp b n * E0 * (1 + ncast n * (1 - b)) :=
      OrderedRing.mul_le_mul_of_nonneg_right (by grind) (by
        have := OrderedRing.mul_nonneg hn0 (show (0:F) ≤ 1 - b by grind); grind)
    have h2 : gp b n * (1 + ncast n * (1 - b)) * E0 ≤ 1 * E0 := OrderedRing.mul_le_mul_of_nonneg_right hber hE0
    have h3 : ε * (1 - b) * (E0 / (ε * (1 - b))) < ε * (1 - b) * ncast n :=
      OrderedRing.mul_lt_mul_of_pos_left hn (OrderedRing.mul_pos hε (by grind))
    have h4 : ε * (1 - b) * (E0 / (ε * (1 - b))) = E0 := by
      have : ε * (1 - b) ≠ 0 := by
        have := OrderedRing.mul_pos hε (show (0:F) < 1 - b by grind); grind
      grind
    grind
  have hEn := energy_gErr a b e0 e1 n
  have hb := energy_bounds a b (gErr a b e0 e1 (n + 1)) (gErr a b e0 e1 n)
  have hEnn : 0 ≤ energy a b (gErr a b e0 e1 (n + 1)) (gErr a b e0 e1 n) := by
    have := OrderedRing.mul_nonneg (ltle hD) (sq_nn (gErr a b e0 e1 n)); grind
  have hq : 0 < p / 2 := by grind
  have sy : gErr a b e0 e1 n * gErr a b e0 e1 n < (p / 2) * (p / 2) := by
    apply Classical.byContradiction; intro hc'
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (p/2)*(p/2) ≤ gErr a b e0 e1 n * gErr a b e0 e1 n by grind) (ltle hD)
    grind
  have sx : gErr a b e0 e1 (n + 1) * gErr a b e0 e1 (n + 1) < (p / 2) * (p / 2) := by
    apply Classical.byContradiction; intro hc'
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (p/2)*(p/2) ≤ gErr a b e0 e1 (n+1) * gErr a b e0 e1 (n+1) by grind) (ltle hD)
    have := OrderedRing.mul_le_mul_of_nonneg_right (ltle hb1) hEnn
    grind
  have sz : gErr a b e0 e1 (n + 2) * gErr a b e0 e1 (n + 2) < (p / 2) * (p / 2) := by
    have hE1 := energy_gErr a b e0 e1 (n + 1)
    have hb' := energy_bounds a b (gErr a b e0 e1 (n + 2)) (gErr a b e0 e1 (n + 1))
    have hgp1 : gp b (n + 1) * E0 = b * (gp b n * E0) := by simp only [gp]; grind
    have hEn1 : b * (gp b n * E0) ≤ gp b n * E0 :=
      by have := OrderedRing.mul_le_mul_of_nonneg_right (ltle hb1) (OrderedRing.mul_nonneg hgp hE0); grind
    have hEnn1 : 0 ≤ energy a b (gErr a b e0 e1 (n + 2)) (gErr a b e0 e1 (n + 1)) := by
      have := OrderedRing.mul_nonneg (ltle hD) (sq_nn (gErr a b e0 e1 (n + 1))); grind
    apply Classical.byContradiction; intro hc'
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (p/2)*(p/2) ≤ gErr a b e0 e1 (n+2) * gErr a b e0 e1 (n+2) by grind) (ltle hD)
    have := OrderedRing.mul_le_mul_of_nonneg_right (ltle hb1) hEnn1
    grind
  have ⟨z1, z2⟩ := abs_lt_of_sq _ _ hq sz
  have ⟨y1, y2⟩ := abs_lt_of_sq _ _ hq sy
  have ⟨x1', x2'⟩ := abs_lt_of_sq _ _ hq sx
  rcases frames_followG k c p dt tgt x0 x1 hdt n with ⟨m, _, hs⟩ | ⟨h1, h2⟩
  · exact ⟨m, hs⟩
  · refine ⟨n, ?_⟩
    have h1' : (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1 - tgt = gErr a b e0 e1 n := h1
    have h2' : (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 - tgt = gErr a b e0 e1 (n + 1) := h2
    clear h1 h2
    have ha' : a = 2 - c - k * dt := rfl
    have hb' : b = 1 - c := rfl
    have hd := springD_general k c p dt (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1 (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 tgt hdt
    have hrec : gErr a b e0 e1 (n + 2) = a * gErr a b e0 e1 (n + 1) - b * gErr a b e0 e1 n := rfl
    have hn2 : (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 (n+1)).2 - tgt = gErr a b e0 e1 (n + 2) ∨ True := Or.inr trivial
    clear hn2
    have c1 : fabs (springD ⟨1, k, c, p, dt⟩ (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1 (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 tgt) < p := by
      generalize (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).1 = L at hd h1' ⊢
      generalize (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2 = C at hd h2' ⊢
      have hCL : C - L = gErr a b e0 e1 (n + 1) - gErr a b e0 e1 n := by rw [← h1', ← h2']; grind
      rw [hd, hCL, ← h2', d_identity c k dt _ _]
      have : (2 - c - k * dt) * (C - tgt) - (1 - c) * gErr a b e0 e1 n = gErr a b e0 e1 (n + 2) := by
        rw [hrec, h2']
      rw [this, h2']
      exact fabs_diff _ _ p z1 z2 x1' x2'
    have c2 : fabs (tgt - (framesG ⟨1, k, c, p, dt⟩ tgt x0 x1 n).2) < p := fabs_lt _ _ (by grind) (by grind)
    simp only [settlesG, springStep, c1, c2, and_self, ite_true]

/-! ### Momentum -/

/-- The inverse mass after n frames from 0, with rate r (step 1 of SpringFrame). -/
def imAfter (r : F) : Nat → F
  | 0 => 0
  | n + 1 => min1 (imAfter r n + r)

/-- lib.motion.spring.momentum: from 0, an inverse mass that increases by r before each frame, up
    to 1, is min(n r, 1) after n frames. -/
theorem imAfter_eq (r : F) (hr : 0 ≤ r) (n : Nat) : imAfter r n = min1 (ncast n * r) := by
  induction n with
  | zero =>
    simp only [imAfter, ncast, min1]
    have : ¬ (1 : F) < 0 * r := by grind
    simp only [this, ite_false]; grind
  | succ n ih =>
    simp only [imAfter, ih, ncast, min1]
    split <;> split <;> (try split) <;> grind

/-- n frames at the given times (sec-springframe). -/
def frames (σ : St F) : List F → St F
  | [] => σ
  | t :: ts => frames (frame σ t) ts

theorem frame_im (σ : St F) (now : F) (h : σ.task = true) :
    (frame σ now).im = recover σ.im σ.mom ∧ (frame σ now).mom = σ.mom := by
  simp [frame, h]

theorem frame_idle (σ : St F) (now : F) (h : σ.task = false) : frame σ now = σ := by
  simp [frame, h]

theorem frames_idle (σ : St F) (ts : List F) (h : σ.task = false) : frames σ ts = σ := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [frames, frame_idle σ t h, ih]

/-- lib.motion.spring.momentum: after a `set` with a `preserveMomentum` option m > 0 (not
    instant), in any state of the spring, whether or not an animation is running, the inverse mass
    is 0 and a frame task is active, and after n frames (at any times) at the end of which the
    spring still moves, the inverse mass is min(n r, 1) with r = 1000 / (m * 60): the option has
    the same effect on a moving spring as on one at rest. -/
theorem momentum_recovers (σ : St F) (now v m : F) (hm : 0 < m) (ts : List F)
    (ht : (frames (set σ now v false (some m)) ts).task = true) :
    (set σ now v false (some m)).im = 0 ∧ (set σ now v false (some m)).task = true ∧
      (frames (set σ now v false (some m)) ts).im = min1 (ncast ts.length * (1000 / (m * 60))) := by
  have hm0 : m ≠ 0 := by grind
  have h0 : (set σ now v false (some m)).im = 0 ∧ (set σ now v false (some m)).mom = m ∧
      (set σ now v false (some m)).task = true := by
    simp only [set, Bool.false_eq_true, ite_false]
    split <;> simp_all
  refine ⟨h0.1, h0.2.2, ?_⟩
  have hr : 0 ≤ 1000 / (m * 60) := by
    have h1 : 0 < m * 60 := by grind
    have h2 := Field.IsOrdered.inv_pos_iff.mpr h1
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_nonneg (by grind) (ltle h2)
  rw [← imAfter_eq _ hr]
  suffices ∀ (τ : St F) (n : Nat) (us : List F), τ.mom = m → τ.im = imAfter (1000 / (m * 60)) n →
      (frames τ us).task = true → (frames τ us).im = imAfter (1000 / (m * 60)) (n + us.length) by
    have := this _ 0 ts h0.2.1 h0.1 ht
    simpa using this
  intro τ n us
  induction us generalizing τ n with
  | nil => intro _ h _; simpa [frames] using h
  | cons u us ih =>
    intro hmom him htask
    by_cases hτ : τ.task = true
    · obtain ⟨h1, h2⟩ := frame_im τ u hτ
      have := ih (frame τ u) (n + 1) (h2.trans hmom)
        (by rw [h1, him, hmom]; simp [recover, hm0, imAfter]) htask
      rw [List.length_cons, show n + (us.length + 1) = n + 1 + us.length by omega]
      exact this
    · rw [frames_idle τ _ (by simpa using hτ)] at htask
      exact absurd htask hτ

/-- lib.motion.spring.momentum-persist: an instant `set` keeps the momentum and the inverse mass,
    and a later `set` without `preserveMomentum` keeps both too: its frames recover the inverse mass
    by 1000 / (m * 60) from its current value. -/
theorem momentum_persists (σ : St F) (now v : F) (mo : Option F) (now' v' t : F) :
    (set σ now v true mo).im = σ.im ∧ (set σ now v true mo).mom = σ.mom ∧
      (set σ now' v' false none).im = σ.im ∧ (set σ now' v' false none).mom = σ.mom ∧
      (frame (set σ now' v' false none) t).im = recover σ.im σ.mom := by
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> simp only [set, frame, Bool.false_eq_true, ite_false] <;>
    split <;> simp_all

end FullSpring
end SvelteStdlib
