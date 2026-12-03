/-
  Annex D.6 (SvelteRender), area motion-live: liveness of outros and outro groups on the reachable
  states of the machine of removable units (sec-pausetransitions, sec-outros,
  transition.outro.wait, transition.outro.each-group, transition.outro.each-group-resume).

  * `reach_pending_pos`: a pending removal has a positive counter.
  * `reach_shown_no_group`, `reach_group_leaving`, `reach_item_waits_leaving`: a shown unit (in
    particular an item selected again while it was being removed) belongs to no outro group, so the
    finished items of a group wait only for items of the group that are being removed.
  * `reach_pending_runs`, `reach_group_running`: a pending removal has an outro running, so every
    outro group in the tree has an item whose outro runs; `flush_group_removed`: after a flush, a
    group none of whose items has an outro running has no item left in the tree
    (transition.outro.each-group-resume, second sentence).
  * `reach_live`: from every reachable state, two animation frames at late enough times finish or
    abort every run, complete or cancel every removal, and leave no unit being removed in the tree.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-live.
-/
import SvelteRender.MotionLiveTree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Liveness

open Lean.Grind
open Live

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-- **A pending removal has a positive counter** (sec-pausetransitions steps 2 to 4): on every
    reachable state, a removal that is neither cancelled nor completed has `remaining` ≥ 1, since
    PauseTransitions calls `done` at once when TransitionsOf is empty and the closure calls it when
    it decrements the counter to 0. -/
theorem reach_pending_pos {S : UState F} (h : Reach C S) (q : Nat) (hq : pendb S q = true) : 1 ≤ rem S q := by
  have hp := (reach_linv h).1
  unfold pendb at hq; unfold rem
  cases hx : S.pends[q]? with
  | none => rw [hx] at hq; cases hq
  | some x =>
    rw [hx] at hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    have := hp x (List.mem_of_getElem? hx)
    simp only
    rcases Nat.eq_zero_or_pos x.remaining with e | e
    · rw [this e] at hq; cases hq.2
    · exact e

mutual
theorem gL_blocks : ∀ (ns : List INode), gL ns → ∀ blk ∈ blocksL ns, ∀ u ∈ blk, u.st = .on → u.grp = none
  | [], _ => by simp [blocksL]
  | .el _ _ kids :: rest, h => by
    simp only [gL] at h
    simp only [blocksL, List.mem_append]
    rintro blk (hb | hb)
    · exact gL_blocks kids h.1 blk hb
    · exact gL_blocks rest h.2 blk hb
  | .slot _ us :: rest, h => by
    simp only [gL] at h
    simp only [blocksL, List.mem_cons, List.mem_append]
    rintro blk (hb | hb | hb)
    · intro u hu
      rw [hb] at hu
      have := (gU_iff us).mp h.1 u hu
      obtain ⟨k, st, g, kids⟩ := u
      exact this.1
    · exact gU_blocks us h.1 blk hb
    · exact gL_blocks rest h.2 blk hb
theorem gU_blocks : ∀ (us : List IUnit), gU us → ∀ blk ∈ blocksU us, ∀ u ∈ blk, u.st = .on → u.grp = none
  | [], _ => by simp [blocksU]
  | .mk _ _ _ kids :: rest, h => by
    simp only [gU] at h
    simp only [blocksU, List.mem_append]
    rintro blk (hb | hb)
    · exact gL_blocks kids h.2.1 blk hb
    · exact gU_blocks rest h.2.2 blk hb
end

/-- **A shown unit belongs to no outro group** (transition.outro.each-group-resume,
    sec-createeachblock step 3.d.v.2): on every reachable state, a unit of a block of the tree
    that is shown, in particular an item of an each block that was selected again while it was
    being removed, is in no outro group. -/
theorem reach_shown_no_group {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, u.st = .on → u.grp = none :=
  gL_blocks S.tree (reach_linv h).2

/-- **The items of an outro group are being removed** (transition.outro.each-group,
    transition.outro.each-group-resume): on every reachable state, a unit of the tree that is in an
    outro group is being removed by a PauseTransitions. -/
theorem reach_group_leaving {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ g, u.grp = some g → ∃ p, u.st = .leaving p := by
  intro blk hb u hu g hg
  cases e : u.st with
  | leaving p => exact ⟨p, rfl⟩
  | on => rw [reach_shown_no_group h blk hb u hu e] at hg; cases hg

/-- **A finished item waits only for unfinished items of its group that are being removed**
    (transition.outro.each-group, transition.outro.each-group-resume): on every reachable state, an
    item of the tree whose removal has finished is in an outro group with an item in the same block
    that is being removed by a pending PauseTransitions; an item selected again is never waited
    for. -/
theorem reach_item_waits_leaving {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, unitDone S u = true →
      ∃ g, u.grp = some g ∧ ∃ w ∈ blk, w.grp = some g ∧ ∃ p, w.st = .leaving p ∧ pendb S p = true := by
  intro blk hb u hu hd
  obtain ⟨g, hg, w, hw, hwg, hwd⟩ := reach_item_waits h blk hb u hu hd
  obtain ⟨p, hp⟩ := reach_group_leaving h blk hb w hw g hwg
  have hl := (reach_tree_live h).2 blk hb w hw p hp
  refine ⟨g, hg, w, hw, hwg, p, hp, ?_⟩
  simp only [unitDone, hp] at hwd
  simp only [liveb] at hl
  unfold pendb
  cases hx : S.pends[p]? with
  | none => rw [hx] at hl; cases hl
  | some x =>
    rw [hx] at hl hwd
    simp only at hl hwd
    simp [hl] at hwd
    simp [hl, hwd]

/-- No outro is outstanding when every run has finished or been aborted. -/
theorem cnt_zero_of_settled {S : UState F}
    (h : ∀ (r : Nat) (y : URun F), S.runs[r]? = some y → y.aborted = true ∨ y.phase.isFin = true) (q : Nat) :
    cnt S q = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro y hy
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
  rcases h r y hr with e | e <;> simp [outb, e]

/-- **Liveness of outros** (transition.outro.wait, sec-pausetransitions, sec-outros,
    transition.outro.each-group): from every reachable state there is a time `B1` such that, after
    an animation frame at any time `T1 ≥ B1`, there is a time `B2` such that, after a further frame
    at any time `T2 ≥ B2`, every run has finished or been aborted, no removal is pending (each was
    completed, its `done` called, or cancelled), and no unit of the tree is being removed: every
    unit that was being removed, and every outro group, has left the tree. -/
theorem reach_live {S : UState F} (h : Reach C S) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      (∀ (r : Nat) (y : URun F), (frame C (frame C S T1) T2).runs[r]? = some y →
        y.aborted = true ∨ y.phase.isFin = true) ∧
      (∀ q, pendb (frame C (frame C S T1) T2) q = false) ∧
      (∀ blk ∈ blocksL (frame C (frame C S T1) T2).tree, ∀ u ∈ blk, u.st = .on) := by
  obtain ⟨B1, hB1, k1⟩ := two_frames_settle C S
  refine ⟨B1, hB1, fun T1 h1 => ?_⟩
  obtain ⟨B2, hB2, k2⟩ := k1 T1 h1
  refine ⟨B2, hB2, fun T2 h2 => ?_⟩
  have hR : Reach C (frame C (frame C S T1) T2) := Reach.frame T2 (Reach.frame T1 h)
  have hruns := k2 T2 h2
  generalize frame C (frame C S T1) T2 = S2 at hR hruns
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
  refine ⟨hruns, hpend, fun blk hb u hu => ?_⟩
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

/-- **A pending removal has an outro running** (sec-pausetransitions steps 2 to 4,
    transition.outro.wait): on every reachable state, a removal that is neither cancelled nor
    completed has an outstanding outro (a run of TransitionOut that reports to it, is active, is not
    aborted and has not finished, whether it waits for its delay or plays). -/
theorem reach_pending_runs {S : UState F} (h : Reach C S) {q : Nat} (hq : pendb S q = true) :
    ∃ (r : Nat) (y : URun F), S.runs[r]? = some y ∧ outb q y = true := by
  cases hf : S.failed with
  | true =>
    have := reach_failed h hf q
    rw [pendb_live S q hq] at this; cases this
  | false =>
    have e1 := reach_counts h hf q hq
    have e2 := reach_pending_pos h q hq
    have hc : 0 < cnt S q := by omega
    unfold cnt at hc
    obtain ⟨y, hy, ho⟩ := List.countP_pos_iff.mp hc
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
    exact ⟨r, y, hr, ho⟩

/-- **An outro group in the tree has an outro running** (transition.outro.each-group,
    transition.outro.each-group-resume): on every reachable state, every outro group that has an
    item in a block of the tree has an item in the same block that is being removed by a pending
    removal with an outstanding outro. An item selected again has left its group
    (`reach_shown_no_group`), so it is not that item. -/
theorem reach_group_running {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ g, u.grp = some g →
      ∃ w ∈ blk, w.grp = some g ∧ ∃ p, w.st = .leaving p ∧ pendb S p = true ∧
        ∃ (r : Nat) (y : URun F), S.runs[r]? = some y ∧ outb p y = true := by
  intro blk hb u hu g hg
  cases hd : unitDone S u with
  | true =>
    obtain ⟨g', hg', w, hw, hwg, p, hp, hpp⟩ := reach_item_waits_leaving h blk hb u hu hd
    rw [hg] at hg'; cases hg'
    exact ⟨w, hw, hwg, p, hp, hpp, reach_pending_runs h hpp⟩
  | false =>
    obtain ⟨p, hp⟩ := reach_group_leaving h blk hb u hu g hg
    have hl := (reach_tree_live h).2 blk hb u hu p hp
    have hpp : pendb S p = true := by
      simp only [liveb] at hl
      simp only [unitDone, hp] at hd
      unfold pendb
      cases hx : S.pends[p]? with
      | none => rw [hx] at hl; cases hl
      | some x =>
        rw [hx] at hl hd
        simp only at hl hd ⊢
        simp [hl] at hd
        simp [hl, hd]
    exact ⟨u, hu, hg, p, hp, hpp, reach_pending_runs h hpp⟩

/-- **The rest of a group leaves in the update that selects its last running item**
    (transition.outro.each-group-resume, second sentence; transition.outro.each-group): for every
    reachable state and every flush (an update, sec-flush), if after the flush no item of an outro
    group in a block of the tree has an outro running, then no item of that group is left in that
    block: the items of the group whose outros have finished were destroyed during that flush. In
    particular, when the flush selects again the items of the group whose outros were running
    (they leave the group, `reach_shown_no_group`) and no other item of the group has an outro
    running after the flush, the other items are removed by that same flush. The hypothesis is
    read in the state after the flush. -/
theorem flush_group_removed {S : UState F} (h : Reach C S) (writes : List (Nat × Val)) :
    ∀ blk ∈ blocksL (flush C S writes).tree, ∀ g,
      (∀ w ∈ blk, w.grp = some g → ∀ p, w.st = .leaving p →
        ∀ (r : Nat) (y : URun F), (flush C S writes).runs[r]? = some y → outb p y = false) →
      ∀ u ∈ blk, u.grp ≠ some g := by
  intro blk hb g hno u hu hg
  obtain ⟨w, hw, hwg, p, hp, -, r, y, hr, ho⟩ := reach_group_running (Reach.flush writes h) blk hb u hu g hg
  rw [hno w hw hwg p hp r y hr] at ho; cases ho

end Liveness
end MotionU
end SvelteRender
