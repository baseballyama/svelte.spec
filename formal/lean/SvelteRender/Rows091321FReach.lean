/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the theorems of sec-annex-d-render-motion-int
  and sec-annex-d-render-motion-live on the states that the machine of removable units reaches
  with frames that process the due runs at the time of the frame (`FReach`, `frameF`,
  `Rows091321Frame.lean`).

  The theorems of those sections are stated for `Reach`, whose `frame` processes each due run at
  its due time. `freach_all` proves the invariants they rest on for `FReach`; this file states
  the theorems themselves for `FReach`: the accounting of removals (sec-pausetransitions,
  transition.outro.wait), the closure of PauseTransitions at the last outro, the units of the
  tree (sec-outros, transition.outro.each-group), cancelled removals after a failure, a running
  outro for every pending removal, and the outro groups (`freach_group_leaving`,
  `freach_item_waits_leaving`, `freach_group_running`, `freach_flush_group_removed`,
  transition.outro.each-group-resume).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-doc.
-/
import SvelteRender.Rows091321Frame

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU
namespace Rows091321

open Lean.Grind
open Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]
variable {C : UCtx F}

/-- **Every pending removal counts its outstanding outros** (sec-pausetransitions,
    transition.outro.wait; `reach_counts` for `FReach`). -/
theorem freach_counts {S : UState F} (h : FReach C S) (hf : S.failed = false) (q : Nat) (hq : pendb S q = true) :
    rem S q = cnt S q := inv_counts (freach_all h).1 hf q hq

/-- **A completed removal has no outstanding outro** (sec-pausetransitions step 4.a;
    `reach_done_quiet` for `FReach`). -/
theorem freach_done_quiet {S : UState F} (h : FReach C S) (hf : S.failed = false) (q : Nat) (x : UPend)
    (hx : S.pends[q]? = some x) (hl : x.live = true) (hd : x.done = true) : cnt S q = 0 :=
  inv_done_quiet (freach_all h).1 hf q x hx hl hd

/-- **After a failure no removal is waiting** (transition.fn.error, sec-invokeerrorboundary;
    `reach_failed` for `FReach`). -/
theorem freach_failed {S : UState F} (h : FReach C S) (hf : S.failed = true) (q : Nat) : liveb S q = false :=
  (freach_all h).1.2 hf q

/-- **An outstanding outro is waited for** (transition.outro.wait; `reach_outro_pending` for
    `FReach`). -/
theorem freach_outro_pending {S : UState F} (h : FReach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) : pendb S p = true ∧ 1 ≤ rem S p :=
  inv_outro_pending (freach_all h).1 hx ho hl

/-- **Each outro calls the closure once, when it finishes** (sec-pausetransitions step 4.a,
    sec-finishrun, transition.outro.wait; `reach_finishRun_closure` for `FReach`). -/
theorem freach_finishRun_closure {S : UState F} (h : FReach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) :
    (pendb (finishRun C S r) p = false ↔ cnt S p = 1) ∧
    (pendb (finishRun C S r) p = true → rem (finishRun C S r) p = cnt (finishRun C S r) p) :=
  inv_finishRun_closure (freach_all h).1 hx ho hl

/-- **No removable unit stays in the swept tree** (sec-outros; `reach_swept` for `FReach`). -/
theorem freach_swept {S : UState F} (h : FReach C S) : Swept S S.tree := (freach_all h).2.2.2.1

/-- **A finished branch is not in the tree** (sec-updatebranchslot step 4.b, sec-outros;
    `reach_branch_gone` for `FReach`). -/
theorem freach_branch_gone {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, u.grp = none → unitDone S u = false := by
  intro blk hb u hu hg
  have := freach_swept h blk hb u hu
  unfold removable at this
  rw [hg] at this
  simpa using this

/-- **A finished item waits for its outro group** (transition.outro.each-group;
    `reach_item_waits` for `FReach`). -/
theorem freach_item_waits {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, unitDone S u = true →
      ∃ g, u.grp = some g ∧ ∃ w ∈ blk, w.grp = some g ∧ unitDone S w = false :=
  fun blk hb u hu hd => waiting_of (freach_swept h blk hb u hu) hd

/-- **A pending removal keeps its unit in the tree** (sec-outros, transition.outro.wait;
    `reach_pending_in_tree` for `FReach`). -/
theorem freach_pending_in_tree {S : UState F} (h : FReach C S) {q : Nat} (hq : pendb S q = true) :
    ∃ blk ∈ blocksL S.tree, ∃ u ∈ blk, u.st = .leaving q ∧ unitDone S u = false := by
  have I : RI S (remsL S.tree) := (freach_all h).2.2.1
  obtain ⟨blk, hb, u, hu, e⟩ := remsL_block S.tree q (I.pd q hq)
  exact ⟨blk, hb, u, hu, e, unitDone_of_pend e hq⟩

/-- **A unit stays in the tree while an outro of its removal is outstanding**
    (transition.outro.wait; `reach_outro_in_tree` for `FReach`). -/
theorem freach_outro_in_tree {S : UState F} (h : FReach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) :
    ∃ blk ∈ blocksL S.tree, ∃ u ∈ blk, u.st = .leaving p ∧ unitDone S u = false :=
  freach_pending_in_tree h (freach_outro_pending h hx ho hl).1

/-- **The tree holds no cancelled removal, and a removal belongs to one unit**
    (sec-resumetransitions, sec-pausetransitions; `reach_tree_live` for `FReach`). -/
theorem freach_tree_live {S : UState F} (h : FReach C S) :
    (remsL S.tree).Nodup ∧ ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ q, u.st = .leaving q → liveb S q = true := by
  have I : RI S (remsL S.tree) := (freach_all h).2.2.1
  refine ⟨I.nd, fun blk hb u hu q e => I.lv q (blocksL_own S.tree blk hb q ?_)⟩
  simp only [ownR, List.mem_flatMap]
  exact ⟨u, hu, by simp [e, stOwner]⟩

/-- **A pending removal has a positive counter** (sec-pausetransitions steps 2 to 4;
    `reach_pending_pos` for `FReach`). -/
theorem freach_pending_pos {S : UState F} (h : FReach C S) (q : Nat) (hq : pendb S q = true) : 1 ≤ rem S q := by
  have hp := (freach_all h).2.2.2.2.1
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

/-- **A shown unit belongs to no outro group** (transition.outro.each-group-resume;
    `reach_shown_no_group` for `FReach`). -/
theorem freach_shown_no_group {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, u.st = .on → u.grp = none :=
  gL_blocks S.tree (freach_all h).2.2.2.2.2

/-- **A pending removal has an outro running** (sec-pausetransitions steps 2 to 4,
    transition.outro.wait; `reach_pending_runs` for `FReach`). -/
theorem freach_pending_runs {S : UState F} (h : FReach C S) {q : Nat} (hq : pendb S q = true) :
    ∃ (r : Nat) (y : URun F), S.runs[r]? = some y ∧ outb q y = true := by
  cases hf : S.failed with
  | true =>
    have := freach_failed h hf q
    rw [pendb_live S q hq] at this; cases this
  | false =>
    have e1 := freach_counts h hf q hq
    have e2 := freach_pending_pos h q hq
    have hc : 0 < cnt S q := by omega
    unfold cnt at hc
    obtain ⟨y, hy, ho⟩ := List.countP_pos_iff.mp hc
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
    exact ⟨r, y, hr, ho⟩

/-- **The items of an outro group are being removed** (transition.outro.each-group,
    transition.outro.each-group-resume; `reach_group_leaving` for `FReach`). -/
theorem freach_group_leaving {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ g, u.grp = some g → ∃ p, u.st = .leaving p := by
  intro blk hb u hu g hg
  cases e : u.st with
  | leaving p => exact ⟨p, rfl⟩
  | on => rw [freach_shown_no_group h blk hb u hu e] at hg; cases hg

/-- **A finished item waits only for unfinished items of its group that are being removed**
    (transition.outro.each-group, transition.outro.each-group-resume; `reach_item_waits_leaving`
    for `FReach`). -/
theorem freach_item_waits_leaving {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, unitDone S u = true →
      ∃ g, u.grp = some g ∧ ∃ w ∈ blk, w.grp = some g ∧ ∃ p, w.st = .leaving p ∧ pendb S p = true := by
  intro blk hb u hu hd
  obtain ⟨g, hg, w, hw, hwg, hwd⟩ := freach_item_waits h blk hb u hu hd
  obtain ⟨p, hp⟩ := freach_group_leaving h blk hb w hw g hwg
  have hl := (freach_tree_live h).2 blk hb w hw p hp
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

/-- **An outro group in the tree has an outro running** (transition.outro.each-group,
    transition.outro.each-group-resume; `reach_group_running` for `FReach`). -/
theorem freach_group_running {S : UState F} (h : FReach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ g, u.grp = some g →
      ∃ w ∈ blk, w.grp = some g ∧ ∃ p, w.st = .leaving p ∧ pendb S p = true ∧
        ∃ (r : Nat) (y : URun F), S.runs[r]? = some y ∧ outb p y = true := by
  intro blk hb u hu g hg
  cases hd : unitDone S u with
  | true =>
    obtain ⟨g', hg', w, hw, hwg, p, hp, hpp⟩ := freach_item_waits_leaving h blk hb u hu hd
    rw [hg] at hg'; cases hg'
    exact ⟨w, hw, hwg, p, hp, hpp, freach_pending_runs h hpp⟩
  | false =>
    obtain ⟨p, hp⟩ := freach_group_leaving h blk hb u hu g hg
    have hl := (freach_tree_live h).2 blk hb u hu p hp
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
    exact ⟨u, hu, hg, p, hp, hpp, freach_pending_runs h hpp⟩

/-- **The rest of a group leaves in the update that selects its last running item**
    (transition.outro.each-group-resume, second sentence; `flush_group_removed` for `FReach`):
    for every state of `FReach` and every flush, a group none of whose items in a block has an
    outro running after the flush has no item left in that block. -/
theorem freach_flush_group_removed {S : UState F} (h : FReach C S) (writes : List (Nat × Val)) :
    ∀ blk ∈ blocksL (flush C S writes).tree, ∀ g,
      (∀ w ∈ blk, w.grp = some g → ∀ p, w.st = .leaving p →
        ∀ (r : Nat) (y : URun F), (flush C S writes).runs[r]? = some y → outb p y = false) →
      ∀ u ∈ blk, u.grp ≠ some g := by
  intro blk hb g hno u hu hg
  obtain ⟨w, hw, hwg, p, hp, -, r, y, hr, ho⟩ := freach_group_running (FReach.flush writes h) blk hb u hu g hg
  rw [hno w hw hwg p hp r y hr] at ho; cases ho

end Rows091321
end MotionU
end SvelteRender
