/-
  Annex D (SvelteStdlib): convergence of a `Spring` with the default parameters
  (lib.motion.spring.defaults) towards a fixed target (sec-springframe, sec-springstep).
-/
import SvelteStdlib.Motion

set_option linter.unusedSectionVars false

namespace SvelteStdlib
namespace Motion

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]
  [DecidableEq F] [DecidableLT F]

/-- The errors e(n) = value - target of the frames that do not settle, from e(0) and e(1):
    e(n+2) = 21/20 e(n+1) - 1/5 e(n) (`spring_dflt_step`). -/
def sErr (e0 e1 : F) : Nat → F
  | 0 => e0
  | 1 => e1
  | n + 2 => 21/20 * sErr e0 e1 (n + 1) - 1/5 * sErr e0 e1 n

/-- The natural number n in F. -/
def ncast : Nat → F
  | 0 => 0
  | n + 1 => ncast n + 1

theorem ncast_nonneg (n : Nat) : (0 : F) ≤ ncast n := by
  induction n with
  | zero => simp only [ncast]; grind
  | succ n ih => simp only [ncast]; grind

/-- (4/5)^n. -/
def qp : Nat → F
  | 0 => 1
  | n + 1 => 4/5 * qp n

theorem qp_succ (n : Nat) : (qp (n + 1) : F) = 4/5 * qp n := rfl

theorem qp_nonneg (n : Nat) : (0 : F) ≤ qp n := by
  induction n with
  | zero => simp only [qp]; grind
  | succ n ih => rw [qp_succ]; grind

theorem qp_le_one (n : Nat) : (qp n : F) ≤ 1 := by
  induction n with
  | zero => simp only [qp]; grind
  | succ n ih => rw [qp_succ]; grind

theorem qp_anti (n m : Nat) (h : n ≤ m) : (qp m : F) ≤ qp n := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; grind
  | succ m ih =>
    by_cases e : n = m + 1
    · subst e; grind
    · have := ih (by omega); have := qp_nonneg (F := F) m; rw [qp_succ]; grind

/-- Bernoulli's inequality for 5/4: (4/5)^n (1 + n/4) ≤ 1. -/
theorem qp_bernoulli (n : Nat) : (qp n : F) * (1 + (ncast n : F) / 4) ≤ 1 := by
  induction n with
  | zero => simp only [qp, ncast]; grind
  | succ n ih =>
    have h1 := qp_le_one (F := F) n
    rw [qp_succ]
    have hc : (ncast (n + 1) : F) = (ncast n : F) + 1 := rfl
    have := ncast_nonneg (F := F) n
    rw [hc]; grind

/-- e(n+1) - e(n)/4 = (4/5)^n (e(1) - e(0)/4): the factorization of the recurrence, whose
    characteristic roots are 4/5 and 1/4. -/
theorem sErr_factor (e0 e1 : F) (n : Nat) : sErr e0 e1 (n + 1) - sErr e0 e1 n / 4 = qp n * (e1 - e0 / 4) := by
  induction n with
  | zero => simp only [sErr, qp]; grind
  | succ n ih =>
    have : sErr e0 e1 (n + 2) = 21/20 * sErr e0 e1 (n + 1) - 1/5 * sErr e0 e1 n := rfl
    rw [this, qp_succ]; grind

/-- The errors decrease geometrically: |e(n)| ≤ (E + 2U) (4/5)^n, with E ≥ |e(0)| and
    U ≥ |e(1) - e(0)/4|. -/
theorem sErr_bound (e0 e1 E U : F) (hE : -E ≤ e0 ∧ e0 ≤ E) (hU : -U ≤ e1 - e0 / 4 ∧ e1 - e0 / 4 ≤ U) (n : Nat) :
    -((E + 2 * U) * qp n) ≤ sErr e0 e1 n ∧ sErr e0 e1 n ≤ (E + 2 * U) * qp n := by
  induction n with
  | zero => simp only [sErr, qp]; grind
  | succ n ih =>
    have hf := sErr_factor e0 e1 n
    have q0 := qp_nonneg (F := F) n
    have a1 : 0 ≤ qp n * (U - (e1 - e0 / 4)) := OrderedRing.mul_nonneg q0 (by grind)
    have a2 : 0 ≤ qp n * ((e1 - e0 / 4) + U) := OrderedRing.mul_nonneg q0 (by grind)
    have a3 : 0 ≤ qp n * (E + U) := OrderedRing.mul_nonneg q0 (by grind)
    have a4 : 0 ≤ qp n * U := OrderedRing.mul_nonneg q0 (by grind)
    have a5 : 0 ≤ qp n * E := OrderedRing.mul_nonneg q0 (by grind)
    rw [qp_succ]; grind

theorem abs_bounds (x : F) : -fabs x ≤ x ∧ x ≤ fabs x ∧ 0 ≤ fabs x := by
  simp only [fabs]; split <;> grind

theorem fabs_lt (x p : F) (h1 : -p < x) (h2 : x < p) : fabs x < p := by
  simp only [fabs]; split <;> grind

/-- For every precision p > 0 the errors are eventually below p/2, provided F is Archimedean
    (as the rationals are). -/
theorem sErr_small (e0 e1 p : F) (hp : 0 < p) (harch : ∀ x : F, ∃ n : Nat, x < ncast n) :
    ∃ N, ∀ m, N ≤ m → -(p / 2) < sErr e0 e1 m ∧ sErr e0 e1 m < p / 2 := by
  have ⟨b1, b2, b3⟩ := abs_bounds e0
  have ⟨c1, c2, c3⟩ := abs_bounds (e1 - e0 / 4)
  let A := fabs e0 + 2 * fabs (e1 - e0 / 4)
  have hA : 0 ≤ A := by grind
  obtain ⟨n, hn⟩ := harch (8 * A / p)
  have h3 : p * (8 * A / p) < p * ncast n := OrderedRing.mul_lt_mul_of_pos_left hn hp
  have h3' : p * (8 * A / p) = 8 * A := by grind
  have hb := qp_bernoulli (F := F) n
  have h1 : 0 ≤ A * (1 - qp n * (1 + (ncast n : F) / 4)) := OrderedRing.mul_nonneg hA (by grind)
  have hn0 : (0 : F) ≤ ncast n := ncast_nonneg n
  have small : A * qp n < p / 2 := by
    apply Classical.byContradiction
    intro hc
    have h2 : 0 ≤ (A * qp n - p / 2) * (1 + (ncast n : F) / 4) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind
  refine ⟨n, fun m hm => ?_⟩
  have hb := sErr_bound e0 e1 (fabs e0) (fabs (e1 - e0 / 4)) ⟨b1, b2⟩ ⟨c1, c2⟩ m
  have ha := qp_anti (F := F) n m hm
  have h4 : 0 ≤ A * (qp n - qp m) := OrderedRing.mul_nonneg hA (by grind)
  constructor <;> grind

/-- The frames of a `Spring` with the default parameters moving towards `tgt`: the pair
    ([[LastValue]], current) before frame n (SpringFrame steps 4, 5 and 7), from the pair (x0, x1)
    of the first frame, ignoring that the animation stops when it settles. -/
def frames (p tgt x0 x1 : F) : Nat → F × F
  | 0 => (x0, x1)
  | n + 1 => ((frames p tgt x0 x1 n).2, (springStep (dflt p) (frames p tgt x0 x1 n).1 (frames p tgt x0 x1 n).2 tgt).1)

/-- Frame n settles. -/
def settles (p tgt x0 x1 : F) (n : Nat) : Prop :=
  (springStep (dflt p) (frames p tgt x0 x1 n).1 (frames p tgt x0 x1 n).2 tgt).2 = true

theorem frames_follow (p tgt x0 x1 : F) (n : Nat) :
    (∃ m, m < n ∧ settles p tgt x0 x1 m) ∨
    ((frames p tgt x0 x1 n).1 - tgt = sErr (x0 - tgt) (x1 - tgt) n ∧
     (frames p tgt x0 x1 n).2 - tgt = sErr (x0 - tgt) (x1 - tgt) (n + 1)) := by
  induction n with
  | zero => right; simp [frames, sErr]
  | succ n ih =>
    rcases ih with ⟨m, hm, hs⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨m, by omega, hs⟩
    · by_cases hs : settles p tgt x0 x1 n
      · exact Or.inl ⟨n, by omega, hs⟩
      · right
        have hf : (springStep (dflt p) (frames p tgt x0 x1 n).1 (frames p tgt x0 x1 n).2 tgt).2 = false := by
          simp only [settles] at hs; simpa using hs
        have := spring_dflt_step p _ _ tgt hf
        refine ⟨h2, ?_⟩
        show (springStep (dflt p) (frames p tgt x0 x1 n).1 (frames p tgt x0 x1 n).2 tgt).1 - tgt =
          21/20 * sErr (x0 - tgt) (x1 - tgt) (n + 1) - 1/5 * sErr (x0 - tgt) (x1 - tgt) n
        rw [this, h1, h2]

/-- lib.motion.spring.settle, with lib.motion.spring.defaults: a `Spring` with the default
    stiffness and damping, frames 1/60 second apart and no momentum, moving towards a fixed
    target from any start, settles after finitely many frames for every precision p > 0 (over
    an Archimedean ordered field; then `current` becomes the target itself, `spring_settle`). -/
theorem spring_converges (p tgt x0 x1 : F) (hp : 0 < p) (harch : ∀ x : F, ∃ n : Nat, x < ncast n) :
    ∃ N, settles p tgt x0 x1 N := by
  obtain ⟨N, hN⟩ := sErr_small (x0 - tgt) (x1 - tgt) p hp harch
  rcases frames_follow p tgt x0 x1 N with ⟨m, _, hs⟩ | ⟨h1, h2⟩
  · exact ⟨m, hs⟩
  · refine ⟨N, ?_⟩
    have e0 := hN N (Nat.le_refl _)
    have e1 := hN (N + 1) (by omega)
    have hd : springD (dflt p) (frames p tgt x0 x1 N).1 (frames p tgt x0 x1 N).2 tgt =
        1/5 * ((frames p tgt x0 x1 N).2 - (frames p tgt x0 x1 N).1) - 3/20 * ((frames p tgt x0 x1 N).2 - tgt) := by
      simp only [springD, dflt]; grind
    have c1 : fabs (springD (dflt p) (frames p tgt x0 x1 N).1 (frames p tgt x0 x1 N).2 tgt) < p :=
      fabs_lt _ _ (by rw [hd]; grind) (by rw [hd]; grind)
    have c2 : fabs (tgt - (frames p tgt x0 x1 N).2) < p := fabs_lt _ _ (by grind) (by grind)
    have hpp : (dflt p).p = p := rfl
    simp only [settles, springStep, hpp, c1, c2, and_self, ite_true]
