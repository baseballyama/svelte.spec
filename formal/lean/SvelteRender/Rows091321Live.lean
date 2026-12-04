/-
  Annex D.6 (SvelteRender), area rows-09-13-21: liveness of outros under any sequence of animation
  frames that passes every bound, in particular frames of a fixed length (sec-transition-run-requirements,
  sec-runtransition step 6, sec-startrun, sec-finishrun, sec-pausetransitions, sec-outros,
  transition.outro.wait, transition.outro.each-group).

  The frames are those of `Rows091321Frame.lean` (`frameF`: the due runs are processed at the clock
  time of the frame). `freach_live` there gives two frames at times chosen after the state. Here
  the frames are given in advance, as a sequence `Ts` of clock times, and the frames in between are
  arbitrary: from every reachable state of `FReach`, if the sequence passes every bound again and
  again (`Passes`), there is an index after which every run has finished or been aborted, no
  removal is pending and no unit of the tree is being removed. A sequence of frames `δ`
  milliseconds apart passes every bound when the numbers are Archimedean (`passes_fixed`).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-live.
-/
import SvelteRender.Rows091321Frame

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Rows091321

open Lean.Grind
open Liveness
open Live

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-- The state after the animation frames at the clock times `Ts 0`, ..., `Ts (k - 1)`
    (sec-transition-run-requirements: `raf.tick` of the conformance harness, one call per frame). -/
def frames (C : UCtx F) (S : UState F) (Ts : Nat → F) : Nat → UState F
  | 0 => S
  | k + 1 => frameF C (frames C S Ts k) (Ts k)

/-- A sequence of frame times passes every bound again and again: after any index, some frame
    is at or after any given time. -/
def Passes (Ts : Nat → F) : Prop := ∀ (B : F) (N : Nat), ∃ k, N ≤ k ∧ B ≤ Ts k

/-- The frames keep reachability (`FReach.frame`). -/
theorem reach_frames {S : UState F} (h : FReach C S) (Ts : Nat → F) : ∀ k, FReach C (frames C S Ts k)
  | 0 => h
  | k + 1 => FReach.frame (Ts k) (reach_frames h Ts k)

/-- The frames only evolve the runs (sec-transition-run-record). -/
theorem evo_frames (S : UState F) (Ts : Nat → F) (j : Nat) : ∀ k, j ≤ k →
    REvo (frames C S Ts j) (frames C S Ts k)
  | 0, h => by rw [Nat.le_zero.mp h]; exact REvo.refl _
  | k + 1, h => by
    rcases Nat.lt_or_ge j (k + 1) with hl | hl
    · exact (evo_frames S Ts j k (by omega)).trans (frameF_nothing_due C _ (Ts k)).2
    · rw [Nat.le_antisymm h hl]; exact REvo.refl _

/-- No run that is not aborted waits (sec-runtransition step 6). -/
def NoWait (S : UState F) : Prop :=
  ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.aborted = false → ∀ a, x.phase = .wait a → False

theorem NoWait.evo {S S' : UState F} (h : NoWait S) (e : REvo S S') : NoWait S' := by
  intro r y hy hab a hp
  obtain ⟨x, hx, ex⟩ := e.back hy
  exact h r x hx (ex.ab hab) a (ex.wa a hp)

theorem Settled.evo {S S' : UState F} (h : Settled S) (e : REvo S S') : Settled S' := by
  intro r y hy
  obtain ⟨x, hx, ex⟩ := e.back hy
  cases hab : y.aborted
  · right
    have hxa := ex.ab hab
    rcases h r x hx with e1 | e1
    · rw [hxa] at e1; cases e1
    · cases hp : y.phase with
      | fin => rfl
      | wait a => rw [ex.wa a hp] at e1; cases e1
      | play tm =>
        rcases ex.pl tm hp with e2 | ⟨a, e2⟩ <;> (rw [e2] at e1; cases e1)
  · left; rfl

/-- **Frames that pass every bound finish every run** (sec-runtransition step 6, sec-startrun,
    sec-finishrun): from any state, for any sequence of frame times that passes every bound, there
    is an index after which every run has finished or been aborted. The frames before that index
    are arbitrary (earlier or later than the current time). -/
theorem frames_settle (S : UState F) (Ts : Nat → F) (hTs : Passes Ts) :
    ∃ K, ∀ k, K ≤ k → Settled (frames C S Ts k) := by
  obtain ⟨B1, hB1⟩ := exists_ub (waitDues S)
  obtain ⟨k1, -, hk1⟩ := hTs B1 0
  -- the frame `k1` starts every run that waits
  have hw : NoWait (frames C S Ts (k1 + 1)) := by
    have e := evo_frames (C := C) S Ts 0 k1 (Nat.zero_le _)
    show NoWait (frameF C (frames C S Ts k1) (Ts k1))
    apply frameF_starts_all C _ (Ts k1)
    intro a ha
    unfold waitDues at ha
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp ha
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨x, hx, ex⟩ := e.back hr
    cases hab : y.aborted
    · simp only [hab, Bool.false_eq_true, ite_false] at hy'
      cases hp : y.phase with
      | wait a' =>
        rw [hp] at hy'; cases hy'
        exact Std.le_trans (hB1 _ (mem_waitDues hx (ex.ab hab) (ex.wa _ hp))) hk1
      | play tm => rw [hp] at hy'; cases hy'
      | fin => rw [hp] at hy'; cases hy'
    · simp [hab] at hy'
  obtain ⟨B2, hB2⟩ := exists_ub (playEnds (frames C S Ts (k1 + 1)))
  obtain ⟨k2, hk2n, hk2⟩ := hTs B2 (k1 + 1)
  -- the frame `k2` finishes every run that plays
  have hs : Settled (frames C S Ts (k2 + 1)) := by
    have e := evo_frames (C := C) S Ts (k1 + 1) k2 hk2n
    show Settled (frameF C (frames C S Ts k2) (Ts k2))
    apply frameF_finishes_all C _ (Ts k2) (hw.evo e)
    intro t ht
    unfold playEnds at ht
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp ht
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨x, hx, ex⟩ := e.back hr
    cases hab : y.aborted
    · simp only [hab, Bool.false_eq_true, ite_false] at hy'
      cases hp : y.phase with
      | play tm =>
        rw [hp] at hy'; cases hy'
        rcases ex.pl tm hp with e2 | ⟨a, e2⟩
        · exact Std.le_trans (hB2 _ (mem_playEnds hx (ex.ab hab) e2)) hk2
        · exact (hw r x hx (ex.ab hab) a e2).elim
      | wait a => rw [hp] at hy'; cases hy'
      | fin => rw [hp] at hy'; cases hy'
    · simp [hab] at hy'
  exact ⟨k2 + 1, fun k hk => hs.evo (evo_frames S Ts (k2 + 1) k hk)⟩

/-- **A reachable state whose runs have all finished or been aborted has no pending removal and
    no unit being removed** (sec-pausetransitions, sec-outros, transition.outro.each-group). -/
theorem settled_done {S2 : UState F} (hR : Reach C S2) (hruns : Settled S2) :
    (∀ q, pendb S2 q = false) ∧ (∀ blk ∈ blocksL S2.tree, ∀ u ∈ blk, u.st = .on) := by
  have hpend : ∀ q, pendb S2 q = false := by
    intro q
    cases hq : pendb S2 q
    · rfl
    · exfalso
      cases hf : S2.failed
      · have e1 := reach_counts hR hf q hq
        have e2 := reach_pending_pos hR q hq
        rw [cnt_zero_of_settled hruns q] at e1
        omega
      · have := reach_failed hR hf q
        rw [pendb_live S2 q hq] at this; cases this
  refine ⟨hpend, fun blk hb u hu => ?_⟩
  cases e : u.st with
  | on => rfl
  | leaving p =>
    exfalso
    have hl := (reach_tree_live hR).2 blk hb u hu p e
    have hd : unitDone S2 u = true := by
      have hp := hpend p
      simp only [liveb] at hl
      unfold pendb at hp
      simp only [unitDone, e]
      cases hx : S2.pends[p]? with
      | none => rw [hx] at hl; cases hl
      | some x =>
        rw [hx] at hl hp
        simp only at hl hp ⊢
        simp [hl] at hp
        simp [hl, hp]
    obtain ⟨g, -, w, -, -, p', -, hp'⟩ := reach_item_waits_leaving hR blk hb u hu hd
    rw [hpend p'] at hp'; cases hp'

/-- **Liveness of outros under a sequence of frames** (transition.outro.wait, sec-pausetransitions,
    sec-outros, transition.outro.each-group): from every reachable state, for every sequence of
    frame times that passes every bound, there is an index after which every run has finished or
    been aborted, no removal is pending, and no unit of the tree is being removed. -/
theorem reach_live_frames {S : UState F} (h : FReach C S) (Ts : Nat → F) (hTs : Passes Ts) :
    ∃ K, ∀ k, K ≤ k →
      Settled (frames C S Ts k) ∧ (∀ q, pendb (frames C S Ts k) q = false) ∧
      (∀ blk ∈ blocksL (frames C S Ts k).tree, ∀ u ∈ blk, u.st = .on) := by
  obtain ⟨K, hK⟩ := frames_settle (C := C) S Ts hTs
  refine ⟨K, fun k hk => ?_⟩
  have hruns := hK k hk
  exact ⟨hruns, alli_settled_done (freach_all (reach_frames h Ts k)) hruns⟩

/-! ## Frames of a fixed length -/

/-- The frame times `now + δ`, `now + 2δ`, ...: one animation frame every `δ` milliseconds. -/
def fixedTimes (now δ : F) (k : Nat) : F := now + Motion.natF (k + 1) * δ

theorem natF_mono : ∀ (a b : Nat), a ≤ b → (Motion.natF a : F) ≤ Motion.natF b
  | a, 0, h => by rw [Nat.le_zero.mp h]; exact Std.le_refl _
  | a, b + 1, h => by
    rcases Nat.lt_or_ge a (b + 1) with hl | hl
    · have := natF_mono a b (by omega)
      simp only [Motion.natF]; grind
    · rw [Nat.le_antisymm h hl]; exact Std.le_refl _

/-- **Frames of a fixed length pass every bound** when the numbers are Archimedean (every number
    is at most some natural number, as for the rationals of the executable). -/
theorem passes_fixed (now δ : F) (hδ : 0 < δ) (harch : ∀ x : F, ∃ n : Nat, x ≤ Motion.natF n) :
    Passes (fixedTimes now δ) := by
  intro B N
  obtain ⟨n, hn⟩ := harch ((B - now) * δ⁻¹)
  refine ⟨n + N, by omega, ?_⟩
  have hm : (Motion.natF n : F) ≤ Motion.natF (n + N + 1) := natF_mono n (n + N + 1) (by omega)
  have h1 : (B - now) * δ⁻¹ ≤ Motion.natF (n + N + 1) := Std.le_trans hn hm
  have h2 : (B - now) * δ⁻¹ * δ ≤ Motion.natF (n + N + 1) * δ :=
    OrderedRing.mul_le_mul_of_nonneg_right h1 (by grind)
  have h3 : (B - now) * δ⁻¹ * δ = B - now := by
    have : δ ≠ 0 := by grind
    rw [Semiring.mul_assoc, Field.inv_mul_cancel this, Semiring.mul_one]
  unfold fixedTimes
  grind

/-- **Liveness of outros with frames of a fixed length** (transition.outro.wait,
    sec-pausetransitions, sec-outros): from every reachable state, with one animation frame every
    `δ` > 0 milliseconds from the current time on, and Archimedean numbers, after finitely many
    frames every run has finished or been aborted, no removal is pending and no unit of the tree
    is being removed, and this stays so at every later frame. -/
theorem reach_live_fixed {S : UState F} (h : FReach C S) (δ : F) (hδ : 0 < δ)
    (harch : ∀ x : F, ∃ n : Nat, x ≤ Motion.natF n) :
    ∃ K, ∀ k, K ≤ k →
      Settled (frames C S (fixedTimes S.now δ) k) ∧
      (∀ q, pendb (frames C S (fixedTimes S.now δ) k) q = false) ∧
      (∀ blk ∈ blocksL (frames C S (fixedTimes S.now δ) k).tree, ∀ u ∈ blk, u.st = .on) :=
  reach_live_frames h _ (passes_fixed S.now δ hδ harch)

end Rows091321
end MotionU
end SvelteRender
