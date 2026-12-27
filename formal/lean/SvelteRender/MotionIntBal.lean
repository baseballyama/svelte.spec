/-
  Annex D.6 (SvelteRender), area render-motion-units: the accounting of PauseTransitions on the
  machine of `MotionUnits.lean` for **live** removals (sec-pausetransitions, sec-transitionout,
  transition.outro.wait), the base of the invariants of reachable states in `MotionIntReach.lean`.

  `MotionUnitsInv.lean` balances the counter of a *pending* removal (neither cancelled nor
  completed) against its outstanding outros. Here the same balance is kept for every removal that
  has not been cancelled (`liveb`), with the counter of a completed removal read as 0 (`remL`), so
  that the invariant `remL = cnt` of reachable states says both that a pending removal counts its
  outstanding outros and that a completed removal has none left (its `done` was called only when
  its last outro finished). The steps are those of `MotionUnitsInv.lean`, with the hypotheses that
  the closure is only called on a pending removal whose counter is positive.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-int.
-/
import SvelteRender.MotionUnitsInv

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU
namespace Live

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- A removal that has not been cancelled (sec-resumetransitions, sec-destroyeffect): it is
    pending or completed (sec-pausetransitions). -/
def liveb (S : UState F) (p : Nat) : Bool :=
  match S.pends[p]? with
  | some x => x.live
  | none => false

/-- The counter of a removal (sec-pausetransitions step 2), read as 0 once `done` has been called. -/
def remL (S : UState F) (p : Nat) : Nat :=
  match S.pends[p]? with
  | some x => if x.done then 0 else x.remaining
  | none => 0

theorem pendb_live (S : UState F) (p : Nat) (h : pendb S p = true) : liveb S p = true := by
  unfold pendb at h; unfold liveb
  cases hx : S.pends[p]? with
  | none => simp [hx] at h
  | some x => simp only [hx, Bool.and_eq_true] at h; exact h.1

/-- A live removal with a positive counter is pending, and its counter is `rem`. -/
theorem remL_pos (S : UState F) (p : Nat) (hv : liveb S p = true) (h1 : 1 ≤ remL S p) :
    pendb S p = true ∧ 1 ≤ rem S p := by
  unfold liveb at hv; unfold remL at h1; unfold pendb rem
  cases hx : S.pends[p]? with
  | none => simp [hx] at hv
  | some x =>
    simp only [hx] at hv h1 ⊢
    cases hd : x.done
    · simp only [hd, Bool.false_eq_true, ite_false] at h1; simp [hv, h1]
    · simp [hd] at h1

/-- (sec-finishrun, sec-pausetransitions step 4.a) The hypothesis under which FinishRun of `x` calls the closure: an active outro of a live
    removal reports to a pending removal whose counter is positive. -/
def HL (S : UState F) (x : URun F) : Prop :=
  ∀ p, x.pend = some p → x.active = true → liveb S p = true → pendb S p = true ∧ 1 ≤ rem S p

theorem HL.of_pends {S S' : UState F} {x : URun F} (h : HL S x) (e : S'.pends = S.pends) : HL S' x := by
  intro p h1 h2 h3
  have := h p h1 h2 (by simpa [liveb, e] using h3)
  simpa [pendb, rem, e] using this

theorem abortOpt_pends (S : UState F) (o : Option Nat) : (MotionU.abortOpt S o).pends = S.pends := by
  cases o <;> rfl

/-! ## Balance -/

/-- (sec-pausetransitions, transition.outro.wait) A step moves the counters and the outstanding outros of the pending removals in balance, up
    to `k`: a removal that is pending after the step was pending before it, and its counter minus
    its number of outstanding outros fell by `k`. -/
def BalK (S S' : UState F) (k : Nat → Int) : Prop :=
  ∀ q, liveb S' q = true → liveb S q = true ∧
    (remL S' q : Int) + cnt S q + k q = remL S q + cnt S' q

/-- (sec-pausetransitions) The balance of a step: for every pending removal, the counter minus the number of outstanding
    outros does not change. -/
def Bal (S S' : UState F) : Prop := BalK S S' (fun _ => 0)

theorem BalK.trans {S1 S2 S3 : UState F} {k1 k2 : Nat → Int} (h1 : BalK S1 S2 k1)
    (h2 : BalK S2 S3 k2) : BalK S1 S3 (fun q => k1 q + k2 q) := by
  intro q hq
  obtain ⟨hq2, e2⟩ := h2 q hq
  obtain ⟨hq1, e1⟩ := h1 q hq2
  refine ⟨hq1, ?_⟩
  dsimp only
  omega

theorem BalK.mono {S S' : UState F} {k k' : Nat → Int} (h : BalK S S' k) (e : ∀ q, k q = k' q) :
    BalK S S' k' := by
  intro q hq
  obtain ⟨a, b⟩ := h q hq
  exact ⟨a, by rw [← e q]; exact b⟩

theorem Bal.trans {S1 S2 S3 : UState F} (h1 : Bal S1 S2) (h2 : Bal S2 S3) : Bal S1 S3 :=
  (BalK.trans h1 h2).mono (fun _ => by simp)

theorem Bal.refl (S : UState F) : Bal S S := fun _ h => ⟨h, by dsimp only; omega⟩

/-- A step that keeps the runs and the removals is balanced. -/
theorem Bal.of_eq {S S' : UState F} (hr : S'.runs = S.runs) (hp : S'.pends = S.pends) : Bal S S' := by
  intro q h
  simp only [liveb, remL, MotionU.cnt, hr, hp] at h ⊢
  exact ⟨h, by omega⟩

/-- A change of run `r` that does not change whether it is outstanding for a pending removal is
    balanced. -/
theorem Bal.setRun (S : UState F) (r : Nat) (f : URun F → URun F)
    (h : ∀ x, S.runs[r]? = some x → ∀ q, liveb S q = true → outb q (f x) = outb q x) :
    Bal S (S.setRun r f) := by
  intro q hq
  have hq' : liveb S q = true := by simpa [liveb, UState.setRun] using hq
  refine ⟨hq', ?_⟩
  have er : remL (S.setRun r f) q = remL S q := by simp [remL, UState.setRun]
  rw [er]
  cases hx : S.runs[r]? with
  | none =>
    have e : cnt (S.setRun r f) q = cnt S q := countP_modify_none (outb q) f S.runs r hx
    rw [e]; dsimp only; omega
  | some x =>
    have := cnt_setRun S r f x hx q
    rw [h x hx q hq'] at this
    dsimp only
    omega

/-- A run that is not outstanding for any pending removal (sec-transition-run-record, sec-pausetransitions). -/
def Quiet (S : UState F) (r : Nat) : Prop :=
  ∀ x, S.runs[r]? = some x → ∀ q, liveb S q = true → outb q x = false

/-- A run that reports to no removal is quiet. -/
theorem Quiet.of_pend {S : UState F} {r : Nat} (h : ∀ x, S.runs[r]? = some x → x.pend = none) :
    Quiet S r := by
  intro x hx q _
  simp [outb, h x hx]

/-- AbortRun of a quiet run is balanced. -/
theorem Bal.abortRun (S : UState F) (r : Nat) (h : Quiet S r) : Bal S (abortRun S r) := by
  apply Bal.setRun
  intro x hx q hq
  rw [h x hx q hq]
  simp [outb]

theorem Bal.abortOpt (S : UState F) (o : Option Nat) (h : ∀ r, o = some r → Quiet S r) :
    Bal S (abortOpt S o) := by
  cases o with
  | none => exact Bal.refl S
  | some r => exact Bal.abortRun S r (h r rfl)


/-! ## The closure on live removals -/

theorem decr_live (S : UState F) (p : Nat) (hp : pendb S p = true) (h1 : 1 ≤ rem S p) :
    (∀ q, liveb (MotionU.decr S p) q = liveb S q) ∧ remL (MotionU.decr S p) p + 1 = remL S p ∧
    (∀ q, q ≠ p → remL (MotionU.decr S p) q = remL S q) := by
  unfold pendb at hp
  unfold rem at h1
  cases hx : S.pends[p]? with
  | none => simp [hx] at hp
  | some x =>
    simp only [hx, Bool.and_eq_true, Bool.not_eq_true'] at hp h1
    have hd : MotionU.decr S p = if x.remaining ≤ 1 then
        S.setPend p (fun x => { x with remaining := 0, done := true })
        else S.setPend p (fun x => { x with remaining := x.remaining - 1 }) := by
      unfold MotionU.decr; simp [hx, hp.1, hp.2]
    rw [hd]
    refine ⟨?_, ?_, ?_⟩
    · intro q
      by_cases e : p = q
      · subst e; split <;> simp [liveb, UState.setPend, hx]
      · split <;> simp [liveb, UState.setPend, e]
    · split
      · simp [remL, UState.setPend, hx, hp.2]; omega
      · simp [remL, UState.setPend, hx, hp.2]; omega
    · intro q hq
      split <;> simp [remL, UState.setPend, Ne.symm hq]

/-- The closure on a pending removal with a positive counter is balanced with one step. -/
theorem BalK.closure (S : UState F) (p : Nat) (hp : pendb S p = true) (h1 : 1 ≤ rem S p) :
    BalK S (MotionU.decr S p) (at1 p 1) := by
  obtain ⟨l1, l2, l3⟩ := decr_live S p hp h1
  have hc : ∀ q, cnt (MotionU.decr S p) q = cnt S q := by
    intro q; simp [MotionU.cnt, (decr_pend S p hp).2.2.2.1]
  intro q hq
  rw [l1] at hq
  refine ⟨hq, ?_⟩
  by_cases e : q = p
  · subst e; simp only [at1, ite_true, hc]; omega
  · simp only [at1, e, ite_false, hc, l3 q e]; omega

/-- The introRun of a manager is quiet. -/
theorem quiet_intro {S : UState F} (h : Good S) (m : Nat) (x : UMgr) (hm : S.mgrs[m]? = some x) :
    ∀ r, x.introRun = some r → Quiet S r :=
  fun r hr => Quiet.of_pend (fun y hy => h.iq m x r y hm hr hy)

/-! ## Monotone changes of runs -/

/-- A run `y` that is run `x` after a step: its element, manager, direction, counterpart and removal
    do not change (sec-transition-run-record), and it can become inactive (sec-deactivaterun),
    aborted (sec-abortrun) and finished (sec-finishrun) but never the converse. -/
structure Mon (y x : URun F) : Prop where
  el : y.el = x.el
  mgr : y.mgr = x.mgr
  intro : y.intro = x.intro
  cp : y.cp = x.cp
  pend : y.pend = x.pend
  act : y.active = true → x.active = true
  ab : x.aborted = true → y.aborted = true
  fin : x.phase.isFin = true → y.phase.isFin = true

theorem Mon.refl (x : URun F) : Mon x x := ⟨rfl, rfl, rfl, rfl, rfl, id, id, id⟩

theorem Mon.trans {x y z : URun F} (h1 : Mon y x) (h2 : Mon z y) : Mon z x :=
  ⟨h2.el.trans h1.el, h2.mgr.trans h1.mgr, h2.intro.trans h1.intro, h2.cp.trans h1.cp,
    h2.pend.trans h1.pend, fun h => h1.act (h2.act h), fun h => h2.ab (h1.ab h), fun h => h2.fin (h1.fin h)⟩

/-- A run that is outstanding after a monotone change was outstanding before it. -/
theorem outb_mon {x y : URun F} (h : Mon y x) (q : Nat) (hy : outb q y = true) : outb q x = true := by
  simp only [outb, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hy ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hy
  refine ⟨⟨⟨by rw [← h.pend]; exact h1, h.act h2⟩, ?_⟩, ?_⟩
  · cases e : x.aborted
    · rfl
    · rw [h.ab e] at h3; cases h3
  · cases e : x.phase.isFin
    · rfl
    · rw [h.fin e] at h4; cases h4

/-- The runs of `S'` extend those of `S` by monotone changes and new runs (sec-transition-run-record,
    sec-abortrun, sec-finishrun). -/
def RunsMono (S S' : UState F) : Prop :=
  S.runs.length ≤ S'.runs.length ∧ ∀ (i : Nat) (x : URun F), S.runs[i]? = some x → ∃ y, S'.runs[i]? = some y ∧ Mon y x

theorem RunsMono.refl (S : UState F) : RunsMono S S := ⟨Nat.le_refl _, fun _ x h => ⟨x, h, Mon.refl x⟩⟩

theorem RunsMono.trans {S1 S2 S3 : UState F} (h1 : RunsMono S1 S2) (h2 : RunsMono S2 S3) :
    RunsMono S1 S3 := by
  refine ⟨Nat.le_trans h1.1 h2.1, fun i x hx => ?_⟩
  obtain ⟨y, hy, m1⟩ := h1.2 i x hx
  obtain ⟨z, hz, m2⟩ := h2.2 i y hy
  exact ⟨z, hz, m1.trans m2⟩

theorem RunsMono.of_eq {S S' : UState F} (h : S'.runs = S.runs) : RunsMono S S' := by
  refine ⟨by rw [h]; exact Nat.le_refl _, fun i x hx => ⟨x, by rw [h]; exact hx, Mon.refl x⟩⟩

theorem RunsMono.setRun (S : UState F) (r : Nat) (f : URun F → URun F)
    (hm : ∀ x, S.runs[r]? = some x → Mon (f x) x) : RunsMono S (S.setRun r f) := by
  refine ⟨by simp [UState.setRun], fun i x hx => ?_⟩
  by_cases e : r = i
  · subst e; exact ⟨f x, by simp [UState.setRun, hx], hm x hx⟩
  · exact ⟨x, by simp [UState.setRun, e, hx], Mon.refl x⟩

theorem RunsMono.push (S : UState F) (nr : URun F) : RunsMono S ({ S with runs := S.runs ++ [nr] } : UState F) := by
  refine ⟨by simp, fun i x hx => ⟨x, ?_, Mon.refl x⟩⟩
  have : i < S.runs.length := by
    rcases Nat.lt_or_ge i S.runs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hx; cases hx
  simp only
  rw [List.getElem?_append_left this]; exact hx

/-- The [[OutroRun]] of every manager is unchanged (sec-transition-manager). -/
def OroSame (S S' : UState F) : Prop :=
  ∀ (m : Nat) (y' : UMgr), S'.mgrs[m]? = some y' → ∃ y, S.mgrs[m]? = some y ∧ y'.outroRun = y.outroRun

theorem OroSame.refl (S : UState F) : OroSame S S := fun _ y h => ⟨y, h, rfl⟩

theorem OroSame.trans {S1 S2 S3 : UState F} (h1 : OroSame S1 S2) (h2 : OroSame S2 S3) : OroSame S1 S3 := by
  intro m z hz
  obtain ⟨y, hy, e2⟩ := h2 m z hz
  obtain ⟨x, hx, e1⟩ := h1 m y hy
  exact ⟨x, hx, e2.trans e1⟩

theorem OroSame.of_eq {S S' : UState F} (h : S'.mgrs = S.mgrs) : OroSame S S' := by
  intro m y hy; rw [h] at hy; exact ⟨y, hy, rfl⟩

theorem OroSame.setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr) (ho : ∀ x, (f x).outroRun = x.outroRun) :
    OroSame S (S.setMgr m f) := by
  intro i y hy
  simp only [UState.setMgr, List.getElem?_modify] at hy
  cases hx : S.mgrs[i]? with
  | none => rw [hx] at hy; simp at hy
  | some x =>
    rw [hx] at hy
    refine ⟨x, rfl, ?_⟩
    split at hy
    · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy; subst hy; exact ho x
    · simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hy; subst hy; rfl

/-! ## Steps -/

variable (C : UCtx F)

theorem getConfig_pends (S : UState F) (m : Nat) : (getConfig C S m).1.pends = S.pends := by
  unfold MotionU.getConfig
  cases S.mgr? m with
  | none => rfl
  | some x =>
    simp only
    cases x.cfg with
    | some _ => rfl
    | none =>
      simp only
      split <;> rfl

/-- TransitionOut does nothing once the boundary has failed. -/
theorem fold_failed (p : Nat) : ∀ (ms : List Nat) (S : UState F), S.failed = true →
    ms.foldl (fun S m => MotionU.transitionOut C S m p) S = S
  | [], _, _ => rfl
  | m :: ms, S, h => by
    have e : MotionU.transitionOut C S m p = S := by unfold MotionU.transitionOut; simp [h]
    simp only [List.foldl_cons, e]; exact fold_failed p ms S h

/-- (sec-pausetransitions, sec-transition-run-record) A step of the machine from a state with the facts: it is balanced up to `k`, keeps the facts,
    the numbers of managers and removals, and the failure flag. -/
structure Step (S S' : UState F) (k : Nat → Int) : Prop where
  bal : BalK S S' k
  good : Good S'
  ml : S'.mgrs.length = S.mgrs.length
  pl : S'.pends.length = S.pends.length
  fl : S'.failed = S.failed
  rmono : RunsMono S S'
  oro : OroSame S S'
  anm : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims

theorem BalK.mono' {S S' : UState F} {k k' : Nat → Int} (h : BalK S S' k)
    (e : ∀ q, liveb S' q = true → liveb S q = true → k q = k' q) : BalK S S' k' := by
  intro q hq
  obtain ⟨a, b⟩ := h q hq
  exact ⟨a, by rw [← e q hq a]; exact b⟩

theorem Step.trans {S1 S2 S3 : UState F} {k1 k2 : Nat → Int} (h1 : Step S1 S2 k1)
    (h2 : Step S2 S3 k2) : Step S1 S3 (fun q => k1 q + k2 q) :=
  ⟨h1.bal.trans h2.bal, h2.good, by rw [h2.ml, h1.ml], by rw [h2.pl, h1.pl], by rw [h2.fl, h1.fl],
    h1.rmono.trans h2.rmono, h1.oro.trans h2.oro,
    fun e r h => h1.anm e r (h2.anm e r h)⟩

theorem Step.mono {S S' : UState F} {k k' : Nat → Int} (h : Step S S' k)
    (e : ∀ q, liveb S' q = true → liveb S q = true → k q = k' q) : Step S S' k' :=
  ⟨h.bal.mono' e, h.good, h.ml, h.pl, h.fl, h.rmono, h.oro, h.anm⟩

theorem Step.refl {S : UState F} (g : Good S) : Step S S (fun _ => 0) :=
  ⟨Bal.refl S, g, rfl, rfl, rfl, RunsMono.refl S, OroSame.refl S, fun _ _ h => h⟩

theorem Step.of_eq {S S' : UState F} (g : Good S) (hr : S'.runs = S.runs) (hp : S'.pends = S.pends)
    (hm : S'.mgrs = S.mgrs) (hf : S'.failed = S.failed) (ha : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims) :
    Step S S' (fun _ => 0) :=
  ⟨Bal.of_eq hr hp, g.of_eq hr hm (by rw [hp]), by rw [hm], by rw [hp], hf, RunsMono.of_eq hr, OroSame.of_eq hm, ha⟩

theorem Step.addLog {S : UState F} (g : Good S) (el : Nat) (e : ULog F) :
    Step S (S.addLog el e) (fun _ => 0) := Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)

theorem Step.ite {S S1 S2 : UState F} {k : Nat → Int} (c : Bool) (h1 : Step S S1 k) (h2 : Step S S2 k) :
    Step S (if c then S1 else S2) k := by
  cases c <;> assumption

theorem Step.itep {S S1 S2 : UState F} {k : Nat → Int} (c : Prop) [Decidable c] (h1 : Step S S1 k)
    (h2 : Step S S2 k) : Step S (if c then S1 else S2) k := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact h1
  · simp only [h, ↓reduceIte]; exact h2

theorem Step.setMgr {S : UState F} (g : Good S) (m : Nat) (f : UMgr → UMgr)
    (hi : ∀ x, (f x).introRun = x.introRun ∨ (f x).introRun = none) (ho : ∀ x, (f x).outroRun = x.outroRun) :
    Step S (S.setMgr m f) (fun _ => 0) :=
  ⟨Bal.of_eq rfl rfl, g.setMgr m f hi, by simp [UState.setMgr], rfl, rfl, RunsMono.of_eq rfl,
    OroSame.setMgr S m f ho, fun _ _ h => h⟩

theorem Step.abortOpt {S : UState F} (g : Good S) (o : Option Nat) (h : ∀ r, o = some r → Quiet S r) :
    Step S (abortOpt S o) (fun _ => 0) := by
  refine ⟨Bal.abortOpt S o h, g.abortOpt o, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases o <;> simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun]
  · cases o <;> simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun]
  · cases o <;> simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun]
  · cases o with
    | none => exact RunsMono.refl S
    | some r => exact RunsMono.setRun S r _ (fun x _ => ⟨rfl, rfl, rfl, rfl, rfl, id, fun _ => rfl, id⟩)
  · cases o with
    | none => exact OroSame.refl S
    | some r => exact OroSame.of_eq rfl
  · cases o <;> exact fun _ _ h => h

theorem Step.closure {S : UState F} (g : Good S) (p : Nat)
    (h : liveb S p = true → pendb S p = true ∧ 1 ≤ rem S p) : Step S (MotionU.decr S p) (at1 p 1) := by
  by_cases hp : pendb S p = true
  · obtain ⟨-, -, -, h4, h5, h6⟩ := decr_pend S p hp
    refine ⟨BalK.closure S p hp (h (pendb_live S p hp)).2, g.decr p, by rw [h5], h6, ?_,
      RunsMono.of_eq h4, OroSame.of_eq h5, ?_⟩
    · unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl
    · unfold MotionU.decr; split <;> (try split) <;> (try split) <;> exact fun _ _ h => h
  · rw [decr_idle S p (by simpa using hp)]
    refine ⟨(Bal.refl S).mono' (fun q hq _ => ?_), g, rfl, rfl, rfl, RunsMono.refl S, OroSame.refl S, fun _ _ h => h⟩
    by_cases e : q = p
    · subst e; exact absurd (h hq).1 hp
    · simp [at1, e]

/-- A change of a run that keeps whether it is outstanding. -/
theorem Step.setRun {S : UState F} (g : Good S) (r : Nat) (f : URun F → URun F) (hf : Keeps f)
    (h : ∀ x, S.runs[r]? = some x → ∀ q, liveb S q = true → outb q (f x) = outb q x)
    (hm : ∀ x, S.runs[r]? = some x → Mon (f x) x) :
    Step S (S.setRun r f) (fun _ => 0) :=
  ⟨Bal.setRun S r f h, g.setRun r f hf, rfl, rfl, rfl, RunsMono.setRun S r f hm, OroSame.of_eq rfl, fun _ _ h => h⟩

/-- Finishing a run (setting its phase): an outstanding outro is no longer outstanding. -/
theorem Step.fin {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x) :
    Step S (S.setRun r (fun x => { x with phase := .fin }))
      (fun q => -(if outb q x then 1 else 0)) := by
  refine ⟨?_, g.setRun r _ (fun _ => ⟨rfl, rfl, rfl⟩), rfl, rfl, rfl,
    RunsMono.setRun S r _ (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id, fun _ => rfl⟩), OroSame.of_eq rfl,
    fun _ _ h => h⟩
  intro q hq
  have hq' : liveb S q = true := by simpa [liveb, UState.setRun] using hq
  refine ⟨hq', ?_⟩
  have er : remL (S.setRun r (fun x => { x with phase := .fin })) q = remL S q := by
    simp [remL, UState.setRun]
  rw [er]
  have := cnt_setRun S r (fun x => { x with phase := .fin }) x hx q
  have hf : outb q ({ x with phase := .fin } : URun F) = false := by simp [outb, Phase.isFin]
  rw [hf] at this
  split at this <;> simp_all <;> omega

theorem setRun_self (S : UState F) (r : Nat) (f : URun F → URun F) (x : URun F)
    (hx : S.runs[r]? = some x) : (S.setRun r f).runs[r]? = some (f x) := by
  simp [UState.setRun, hx]

/-- FinishRun (sec-finishrun) of a run that is neither aborted nor finished is balanced: an
    outstanding outro is no longer outstanding and its removal's counter falls by one (the
    closure of PauseTransitions, TransitionOut step 4.b); an intro aborts [[IntroRun]], which
    reports to no removal; an animation aborts itself. -/
theorem Step.finishRun {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false) (hl : HL S x) :
    Step S (finishRun C S r) (fun _ => 0) := by
  have s1 := Step.fin g r x hx
  have s2 := Step.ite (C.cfg x.cfg).tick (s1.trans (Step.addLog s1.good x.el
      (.tick (if x.intro then 1 else 0)))) (s1.trans (Step.refl s1.good))
  have hout : ∀ q, outb q x = true → x.pend = some q ∧ x.active = true := by
    intro q h; simp [outb] at h; exact ⟨h.1.1.1, h.1.1.2⟩
  have hfx : ∀ q, outb q ({ x with phase := .fin } : URun F) = false := by
    intro q; simp [outb, Phase.isFin]
  unfold MotionU.finishRun
  simp only [UState.run?, hx]
  have hTr : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
      x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }).runs
      = (S.setRun r fun x => { x with phase := Phase.fin }).runs := by
    split <;> rfl
  have hTp : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
      x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }).pends
      = S.pends := by
    split <;> rfl
  generalize (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
    x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin })
    = T at s2 hTr hTp ⊢
  have qT : Quiet T r := by
    intro y hy q _
    rw [hTr, setRun_self S r _ x hx, Option.some.injEq] at hy
    subst hy; exact hfx q
  cases hact : x.active
  · simp only [Bool.not_false, ite_true]
    refine s2.mono (fun q _ _ => ?_)
    have : outb q x = false := by
      cases h : outb q x
      · rfl
      · rw [(hout q h).2] at hact; cases hact
    simp [this]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hm : x.mgr with
    | none =>
      have hp : x.pend = none := by
        cases hpx : x.pend
        · rfl
        · have := (g.rp r x hx (by simp [hpx])).2; rw [hm] at this; cases this
      have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
      simp only
      have s3 := s2.trans (Step.abortOpt s2.good (some r) (fun r' e => by cases e; exact qT))
      refine (s3.trans (Step.of_eq s3.good ?_ ?_ ?_ ?_ ?_)).mono ?_
      · rfl
      · rfl
      · rfl
      · rfl
      · intro e r' h; simp only [List.mem_filter] at h; exact h.1
      · intro q _ _; simp [hz]
    | some m =>
      simp only
      cases hi : x.intro
      · simp only [Bool.false_eq_true, ite_false]
        have s3 := s2.trans (Step.addLog s2.good x.el (.event "outroend"))
        cases hp : x.pend with
        | none =>
          have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
          exact s3.mono (fun q _ _ => by simp [hz])
        | some p =>
          have hl3 : liveb (T.addLog x.el (.event "outroend")) p = true →
              pendb (T.addLog x.el (.event "outroend")) p = true ∧ 1 ≤ rem (T.addLog x.el (.event "outroend")) p :=
            fun h => (HL.of_pends hl (by simp [UState.addLog, hTp])) p hp hact h
          refine (s3.trans (Step.closure s3.good p hl3)).mono (fun q _ _ => ?_)
          by_cases e : q = p
          · subst e
            have : outb q x = true := by simp [outb, hp, hact, ha, hn]
            simp [this, at1]
          · have : outb q x = false := by simp [outb, hp, Ne.symm e]
            simp [this, at1, e]
      · simp only [ite_true]
        have hp : x.pend = none := by
          cases hpx : x.pend
          · rfl
          · have := (g.rp r x hx (by simp [hpx])).1; rw [hi] at this; cases this
        have hz : ∀ q, outb q x = false := by intro q; simp [outb, hp]
        have s3 := s2.trans (Step.addLog s2.good x.el (.event "introend"))
        generalize T.addLog x.el (.event "introend") = T3 at s3 ⊢
        have s4 : Step S (match T3.mgr? m with
            | some y => MotionU.abortOpt T3 y.introRun
            | none => T3) (fun q => (fun q => -(if outb q x then 1 else 0) + 0) q + 0) := by
          cases hy : T3.mgr? m with
          | none => exact s3
          | some y =>
            exact (s3.trans (Step.abortOpt s3.good y.introRun
              (quiet_intro s3.good m y hy))).mono (fun q _ _ => by simp)
        exact (s4.trans (Step.setMgr s4.good m _ (fun _ => Or.inr rfl) (fun _ => by rfl))).mono
          (fun q _ _ => by simp [hz])
theorem Quiet.of_eq {S S' : UState F} {r : Nat} (h : Quiet S r) (hr : S'.runs = S.runs)
    (hp : S'.pends = S.pends) : Quiet S' r := by
  intro x hx q hq
  rw [hr] at hx
  exact h x hx q (by simpa [liveb, hp] using hq)

theorem abortOpt_runs_ne (S : UState F) (o : Option Nat) (r : Nat) (h : ∀ c, o = some c → c ≠ r) :
    (abortOpt S o).runs[r]? = S.runs[r]? := by
  cases o with
  | none => rfl
  | some c =>
    simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify]
    have := h c rfl
    cases S.runs[r]? <;> simp [this]

/-- StartRun (sec-startrun) of a run that waits, whose counterpart is another run that is quiet
    (an intro, or an outro that RunTransition deactivated), is balanced. -/
theorem Step.startRun {S : UState F} (g : Good S) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hn : x.phase.isFin = false)
    (hcp : ∀ c, x.cp = some c → c ≠ r ∧ Quiet S c) (hl : HL S x) :
    Step S (startRun C S r) (fun _ => 0) := by
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  -- the record of the start and the start event change neither runs nor removals
  have s2 : Step S (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }) (fun _ => 0) := by
    split
    · exact Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
    · exact Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
  have e2 : (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }).runs = S.runs ∧
      (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }).pends = S.pends := by
    split <;> exact ⟨rfl, rfl⟩
  generalize (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }) = S2 at s2 e2 ⊢
  have hq : ∀ c, x.cp = some c → Quiet S2 c := fun c hc => (hcp c hc).2.of_eq e2.1 e2.2
  have s3 := s2.trans (Step.abortOpt s2.good x.cp hq)
  have hx3 : (MotionU.abortOpt S2 x.cp).runs[r]? = some x := by
    rw [abortOpt_runs_ne S2 x.cp r (fun c hc => (hcp c hc).1), e2.1, hx]
  have hp3 : (MotionU.abortOpt S2 x.cp).pends = S.pends := by rw [abortOpt_pends, e2.2]
  generalize MotionU.abortOpt S2 x.cp = S3 at s3 hx3 hp3 ⊢
  refine Step.itep _ ?_ ?_
  · have s4 := s3.trans (Step.setRun s3.good r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun y _ q _ => by simp [outb])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, id, id, id⟩))
    have hx4 := setRun_self S3 r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro }) x hx3
    refine (s4.trans (Step.finishRun C s4.good r _ hx4 ha hn
      (HL.of_pends hl (by simp [UState.setRun, hp3])))).mono (fun q _ _ => ?_)
    simp
  · refine (s3.trans (Step.setRun s3.good r _ ?_ ?_ ?_)).mono ?_
    · intro y; exact ⟨rfl, rfl, rfl⟩
    rotate_left
    · intro y hy
      rw [hx3, Option.some.injEq] at hy
      subst hy
      exact ⟨rfl, rfl, rfl, rfl, rfl, id, id, fun h => by rw [hn] at h; cases h⟩
    · intro q _ _; simp
    intro y hy q _
    rw [hx3, Option.some.injEq] at hy
    subst hy
    simp only [outb, hn]
    simp [Phase.isFin]

/-- GetTransitionConfiguration (sec-gettransitionconfiguration) changes neither runs, removals nor
    [[IntroRun]]. -/
theorem Step.getConfig {S : UState F} (g : Good S) (m : Nat) :
    Step S (getConfig C S m).1 (fun _ => 0) ∧ (getConfig C S m).1.failed = S.failed ∧
    (getConfig C S m).1.runs = S.runs := by
  have := getConfig_pends C S m
  unfold MotionU.getConfig
  cases hm : S.mgr? m with
  | none => exact ⟨Step.refl g, rfl, rfl⟩
  | some x =>
    simp only
    cases x.cfg with
    | some cd => exact ⟨Step.refl g, rfl, rfl⟩
    | none =>
      simp only
      split
      · exact ⟨Step.addLog g _ _, rfl, rfl⟩
      · refine ⟨((Step.addLog g _ _).trans (Step.setMgr (Step.addLog g _ _).good m _ ?_ (fun _ => by rfl))).mono ?_, rfl, rfl⟩
        · intro _; exact Or.inl rfl
        · intro _ _ _; simp

theorem cnt_push (S : UState F) (nr : URun F) (q : Nat) :
    cnt ({ S with runs := S.runs ++ [nr] } : UState F) q = cnt S q + (if outb q nr then 1 else 0) := by
  simp [MotionU.cnt, List.countP_append]

/-- A new run: the outstanding outro of its removal, if any. -/
theorem Step.push {S : UState F} (g : Good S) (nr : URun F)
    (hp : ∀ q, nr.pend = some q → q < S.pends.length)
    (hr : nr.pend ≠ none → nr.intro = false ∧ nr.mgr.isSome) :
    Step S ({ S with runs := S.runs ++ [nr] } : UState F) (fun q => if outb q nr then 1 else 0) := by
  have get : ∀ (i : Nat) (y : URun F), (S.runs ++ [nr])[i]? = some y →
      S.runs[i]? = some y ∨ (i = S.runs.length ∧ y = nr) := by
    intro i y hy
    rcases Nat.lt_or_ge i S.runs.length with h | h
    · left; rw [List.getElem?_append_left h] at hy; exact hy
    · right
      rw [List.getElem?_append_right h] at hy
      cases e : i - S.runs.length with
      | zero => rw [e] at hy; simp at hy; exact ⟨by omega, hy.symm⟩
      | succ n => rw [e] at hy; simp at hy
  obtain ⟨a, b, c, d⟩ := g
  refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, rfl, rfl, rfl, RunsMono.push S nr, OroSame.of_eq rfl, fun _ _ h => h⟩
  · intro q hq
    have hq' : liveb S q = true := by simpa [liveb] using hq
    refine ⟨hq', ?_⟩
    rw [cnt_push]
    have : remL ({ S with runs := S.runs ++ [nr] } : UState F) q = remL S q := rfl
    rw [this]
    by_cases h : outb q nr = true
    · simp only [h, ite_true]; omega
    · simp only [h, ite_false, Bool.false_eq_true]; omega
  · intro m x r y hm hi hy
    have := b m x r hm hi
    simp only at hy
    rw [List.getElem?_append_left this] at hy
    exact a m x r y hm hi hy
  · intro m x r hm hi
    have := b m x r hm hi
    simp; omega
  · intro r y q hy hq
    rcases get r y hy with h | ⟨-, h⟩
    · exact c r y q h hq
    · subst h; exact hp q hq
  · intro r y hy hn
    rcases get r y hy with h | ⟨-, h⟩
    · exact d r y h hn
    · subst h; exact hr hn

/-- The end of RunTransition (sec-runtransition steps 5 and 6): a run that starts at once, or an
    intro without counterpart that waits with the initial state of the transition. -/
theorem Step.tail {S S3 : UState F} {k : Nat → Int} (s3 : Step S S3 k) (r : Nat) (nr : URun F)
    (hx : S3.runs[r]? = some nr) (ha : nr.aborted = false) (hn : nr.phase.isFin = false)
    (hcp : ∀ q, nr.cp = some q → q ≠ r ∧ Quiet S3 q) (hl : HL S3 nr) (b1 b2 : Bool) (cf : Motion.Config F) (el : Nat) :
    Step S (if b1 = true then (MotionU.startRun C S3 r, r) else if b2 = true then
      ((if cf.tick = true then S3.addLog el (.tick 0) else S3).setRun r
        (fun x => { x with styled := cf.css }), r) else (S3, r)).1 k := by
  cases b1
  · cases b2
    · exact s3
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      have s4 : Step S (if cf.tick = true then S3.addLog el (.tick 0) else S3) k :=
        Step.ite cf.tick ((s3.trans (Step.addLog s3.good _ _)).mono (fun _ _ _ => by simp))
          ((s3.trans (Step.refl s3.good)).mono (fun _ _ _ => by simp))
      have e4 : (if cf.tick = true then S3.addLog el (.tick 0) else S3).runs = S3.runs ∧
          (if cf.tick = true then S3.addLog el (.tick 0) else S3).pends = S3.pends := by
        split <;> exact ⟨rfl, rfl⟩
      generalize (if cf.tick = true then S3.addLog el (.tick 0) else S3) = S4 at s4 e4 ⊢
      refine (s4.trans (Step.setRun s4.good r _ ?_ ?_ ?_)).mono ?_
      · intro _; exact ⟨rfl, rfl, rfl⟩
      · intro y _ q _; simp [outb]
      · intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, id, id, id⟩
      · intro _ _ _; simp
  · simp only [ite_true]
    exact (s3.trans (Step.startRun C s3.good r nr hx ha hn hcp hl)).mono (fun _ _ _ => by simp)

/-- RunTransition (sec-runtransition) with a counterpart that is a quiet run created before: the new
    run is the only change of the outstanding runs. -/
theorem Step.runTransition {S : UState F} (g : Good S) (el : Nat) (m : Option Nat) (c : Nat)
    (deferred intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → q < S.runs.length ∧ Quiet S q)
    (hp : ∀ q, pend = some q → q < S.pends.length)
    (hr : pend ≠ none → intro = false ∧ m.isSome)
    (hl : ∀ q, pend = some q → liveb S q = true → pendb S q = true ∧ 1 ≤ rem S q) :
    Step S (runTransition C S el m c deferred intro cp pend).1
      (fun q => if outb q (⟨el, m, intro, c, cp, .wait (S.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)
        then 1 else 0) := by
  unfold MotionU.runTransition
  simp only
  have s1 : Step S (if deferred = true then S.addLog el (.deferred intro) else S) (fun _ => 0) :=
    Step.ite deferred (Step.addLog g _ _) (Step.refl g)
  have e1 : (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).pends = S.pends ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).now = S.now := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at s1 e1 ⊢
  obtain ⟨er, ep, -⟩ := e1
  have hnr : ∀ q, (⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F).pend
      = some q → q < S1.pends.length := by rw [ep]; exact hp
  have s2 := s1.trans (Step.push s1.good _ hnr hr)
  have hlen : ∀ nr : URun F, ({ S1 with runs := S1.runs ++ [nr] } : UState F).runs[S1.runs.length]? = some nr := by
    intro nr; simp
  cases cp with
  | none =>
    simp only [Option.isNone_none, Bool.and_true]
    refine (Step.tail C s2 _ _ (hlen _) rfl rfl (fun q h => by cases h)
      (HL.of_pends (S := S) (fun p hp _ hv => hl p hp hv) (by simp [ep])) _ _ _ _).mono
      (fun _ _ _ => by simp [outb, Phase.isFin])
  | some q =>
    simp only [Option.isNone_some, Bool.and_false]
    obtain ⟨h1, h2⟩ := hcp q rfl
    have hQ : Quiet ({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F) q := by
      intro y hy q' hq'
      simp only at hy
      rw [List.getElem?_append_left (by rw [er]; exact h1), er] at hy
      exact h2 y hy q' (by simpa [liveb, ep] using hq')
    have s3 := s2.trans (Step.setRun s2.good q (fun x => { x with active := false }) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun y hy q' hq' => by rw [hQ y hy q' hq']; simp [outb])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id, id⟩))
    have hx3 := hlen (⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)
    have hne : q ≠ S1.runs.length := by rw [er]; omega
    have hx3' : (({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F).setRun q (fun x => { x with active := false })).runs[S1.runs.length]?
        = some ⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ := by
      simp only [UState.setRun, List.getElem?_modify, hx3, hne, ite_false]
      simp
    refine (Step.tail C s3 _ _ hx3' rfl rfl ?_
      (HL.of_pends (S := S) (fun p hp _ hv => hl p hp hv) (by simp [UState.setRun, ep])) _ _ _ _).mono
      (fun _ _ _ => by simp [outb, Phase.isFin])
    intro q' hq'
    cases hq'
    refine ⟨hne, ?_⟩
    intro y hy q'' hq''
    obtain ⟨y0, hy0, e | ⟨-, e⟩⟩ := setRun_get _ q _ q y hy
    · subst e; exact hQ _ hy0 q'' (by simpa [liveb, UState.setRun] using hq'')
    · subst e; simp [outb]
theorem decr_runs (S : UState F) (p : Nat) : (MotionU.decr S p).runs = S.runs := by
  unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl

theorem abortOpt_len (S : UState F) (o : Option Nat) : (MotionU.abortOpt S o).runs.length = S.runs.length := by
  cases o <;> simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun]

/-- FinishRun creates no run. -/
theorem finishRun_len (S : UState F) (r : Nat) : (finishRun C S r).runs.length = S.runs.length := by
  unfold MotionU.finishRun
  cases S.run? r with
  | none => rfl
  | some x =>
    simp only
    have h0 : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
        x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }).runs.length
        = S.runs.length := by split <;> simp [UState.setRun, UState.addLog]
    generalize (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
        x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }) = T at h0 ⊢
    split
    · exact h0
    · split
      · simp [MotionU.abortRun, UState.setRun, h0]
      · split
        · simp only [UState.setMgr]
          split <;> simp [abortOpt_len, UState.addLog, h0]
        · split <;> simp [decr_runs, UState.addLog, h0]

/-- StartRun creates no run. -/
theorem startRun_len (S : UState F) (r : Nat) : (startRun C S r).runs.length = S.runs.length := by
  unfold MotionU.startRun
  cases S.run? r with
  | none => rfl
  | some x =>
    simp only
    have h0 : (if x.mgr.isSome = true then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro = true then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }).runs.length = S.runs.length := by
      split <;> rfl
    generalize (if x.mgr.isSome = true then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro = true then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = T at h0 ⊢
    repeat' split
    all_goals simp [finishRun_len, UState.setRun, abortOpt_len, h0]

/-- What RunTransition (sec-runtransition) creates: one run, at the end of the list, which is the
    new run up to monotone changes, and the counterpart is deactivated (sec-deactivaterun). -/
theorem runTransition_facts {S : UState F} (g : Good S) (el : Nat) (m : Option Nat) (c : Nat)
    (deferred intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ q, cp = some q → q < S.runs.length ∧ Quiet S q)
    (hp : ∀ q, pend = some q → q < S.pends.length)
    (hr : pend ≠ none → intro = false ∧ m.isSome)
    (hl : ∀ q, pend = some q → liveb S q = true → pendb S q = true ∧ 1 ≤ rem S q) :
    (runTransition C S el m c deferred intro cp pend).2 = S.runs.length ∧
    (runTransition C S el m c deferred intro cp pend).1.runs.length = S.runs.length + 1 ∧
    (∃ z, (runTransition C S el m c deferred intro cp pend).1.runs[S.runs.length]? = some z ∧
      Mon z ⟨el, m, intro, c, cp, .wait (S.now + (C.cfg c).delay), true, false, false, pend⟩) ∧
    (∀ q, cp = some q → ∃ w, (runTransition C S el m c deferred intro cp pend).1.runs[q]? = some w ∧
      w.active = false) := by
  unfold MotionU.runTransition
  simp only
  have s1 : Step S (if deferred = true then S.addLog el (.deferred intro) else S) (fun _ => 0) :=
    Step.ite deferred (Step.addLog g _ _) (Step.refl g)
  have e1 : (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).pends = S.pends ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).now = S.now := by
    split <;> exact ⟨rfl, rfl, rfl⟩
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at s1 e1 ⊢
  obtain ⟨er, ep, en⟩ := e1
  have hnr : ∀ q, (⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F).pend
      = some q → q < S1.pends.length := by rw [ep]; exact hp
  have g2 := (Step.push s1.good _ hnr hr).good
  have hlen : ∀ nr : URun F, ({ S1 with runs := S1.runs ++ [nr] } : UState F).runs[S1.runs.length]? = some nr := by
    intro nr; simp
  have hlen2 : ∀ nr : URun F, ({ S1 with runs := S1.runs ++ [nr] } : UState F).runs.length = S.runs.length + 1 := by
    intro nr; simp [er]
  have tail_len : ∀ (T : UState F) (b1 b2 : Bool) (cf : Motion.Config F) (r : Nat),
      (if b1 = true then (MotionU.startRun C T r, r) else if b2 = true then
        ((if cf.tick = true then T.addLog el (.tick 0) else T).setRun r
        (fun x => { x with styled := cf.css }), r) else (T, r)).1.runs.length = T.runs.length := by
    intro T b1 b2 cf r
    cases b1
    · cases b2
      · rfl
      · simp only [Bool.false_eq_true, ite_false, ite_true]; split <;> simp [UState.setRun, UState.addLog]
    · simp only [ite_true]; exact startRun_len C T r
  have tail_snd : ∀ (T : UState F) (b1 b2 : Bool) (cf : Motion.Config F) (r : Nat),
      (if b1 = true then (MotionU.startRun C T r, r) else if b2 = true then
        ((if cf.tick = true then T.addLog el (.tick 0) else T).setRun r
        (fun x => { x with styled := cf.css }), r) else (T, r)).2 = r := by
    intro T b1 b2 cf r
    cases b1 <;> cases b2 <;> rfl
  cases cp with
  | none =>
    simp only [Option.isNone_none, Bool.and_true]
    have t := Step.tail C (Step.refl g2) _ _ (hlen _) rfl rfl (fun q h => by cases h)
      (HL.of_pends (S := S) (fun p hp _ hv => hl p hp hv) (by simp [ep])) ((C.cfg c).immediate) intro (C.cfg c) el
    refine ⟨by rw [tail_snd, er], by rw [tail_len, hlen2], ?_, fun q h => by cases h⟩
    obtain ⟨z, hz, mz⟩ := t.rmono.2 _ _ (hlen _)
    exact ⟨z, by rw [← er]; exact hz, ⟨mz.el, mz.mgr, mz.intro, mz.cp, mz.pend, mz.act, mz.ab, mz.fin⟩⟩
  | some q =>
    simp only [Option.isNone_some, Bool.and_false]
    obtain ⟨h1, h2⟩ := hcp q rfl
    have hQ : Quiet ({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F) q := by
      intro y hy q' hq'
      simp only at hy
      rw [List.getElem?_append_left (by rw [er]; exact h1), er] at hy
      exact h2 y hy q' (by simpa [liveb, ep] using hq')
    have s3 := Step.setRun g2 q (fun x => { x with active := false }) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun y hy q' hq' => by rw [hQ y hy q' hq']; simp [outb])
      (fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, (fun h => by cases h), id, id⟩)
    have hx3 := hlen (⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ : URun F)
    have hne : q ≠ S1.runs.length := by rw [er]; omega
    have hx3' : (({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F).setRun q (fun x => { x with active := false })).runs[S1.runs.length]?
        = some ⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ := by
      simp only [UState.setRun, List.getElem?_modify, hx3, hne, ite_false]
      simp
    have hq3 : ∃ w, (({ S1 with runs := S1.runs ++ [(⟨el, m, intro, c, some q, .wait (S1.now + (C.cfg c).delay),
        true, false, false, pend⟩ : URun F)] } : UState F).setRun q (fun x => { x with active := false })).runs[q]? = some w ∧
        w.active = false := by
      have : q < S1.runs.length := by rw [er]; exact h1
      obtain ⟨w0, hw0⟩ : ∃ w0, S1.runs[q]? = some w0 := ⟨_, List.getElem?_eq_getElem this⟩
      refine ⟨{ w0 with active := false }, ?_, rfl⟩
      simp only [UState.setRun, List.getElem?_modify, ite_true, List.getElem?_append_left this, hw0]
      rfl
    have t := Step.tail C (Step.refl s3.good) _ _ hx3' rfl rfl (by
        intro q' hq'
        cases hq'
        refine ⟨hne, ?_⟩
        intro y hy q'' hq''
        obtain ⟨y0, hy0, e | ⟨-, e⟩⟩ := setRun_get _ q _ q y hy
        · subst e; exact hQ _ hy0 q'' (by simpa [liveb, UState.setRun] using hq'')
        · subst e; simp [outb])
      (HL.of_pends (S := S) (fun p hp _ hv => hl p hp hv) (by simp [UState.setRun, ep]))
      ((C.cfg c).immediate) false (C.cfg c) el
    refine ⟨by rw [tail_snd, er], by rw [tail_len]; simp [UState.setRun, er], ?_, ?_⟩
    · obtain ⟨z, hz, mz⟩ := t.rmono.2 _ _ hx3'
      exact ⟨z, by rw [← er]; exact hz, ⟨mz.el, mz.mgr, mz.intro, mz.cp, mz.pend, mz.act, mz.ab, mz.fin⟩⟩
    · intro q' e; cases e
      obtain ⟨w, hw, aw⟩ := hq3
      obtain ⟨z, hz, mz⟩ := t.rmono.2 _ _ hw
      refine ⟨z, hz, ?_⟩
      cases e : z.active
      · rfl
      · have := mz.act e; rw [aw] at this; cases this

/-- The effect of TransitionOut (sec-transitionout) reporting to the removal `p`: either the
    boundary fails (transition.fn.error), or the removal moves by one step: the closure is called
    at once (a manager without an `out` part, sec-transitionout step 2) or the manager has a new
    outstanding outro (step 4, which may finish at once). Once the boundary failed nothing
    happens. Runs change monotonically; the [[OutroRun]] of a manager changes only for the managers
    `M` and only to a run that reports to `p`; new runs have a deactivated counterpart created
    before them. -/
structure OStep (S S' : UState F) (p : Nat) (M : List Nat) (k n : Int) : Prop where
  bal : BalK S S' (at1 p k)
  good : Good S'
  ml : S'.mgrs.length = S.mgrs.length
  pl : S'.pends.length = S.pends.length
  ok : S'.failed = false → S.failed = false ∧ k = n
  stuck : S.failed = true → S' = S
  rmono : RunsMono S S'
  anm : ∀ (e r : Nat), (e, r) ∈ S'.anims → (e, r) ∈ S.anims
  oro : ∀ (m' : Nat) (y' : UMgr), S'.mgrs[m']? = some y' → ∃ y, S.mgrs[m']? = some y ∧
    (y'.outroRun = y.outroRun ∨ (m' ∈ M ∧ ∃ r z, y'.outroRun = some r ∧ S'.runs[r]? = some z ∧ z.pend = some p ∧ z.mgr = some m'))
  ncp : ∀ (i : Nat) (z : URun F) (c : Nat), S.runs.length ≤ i → S'.runs[i]? = some z → z.cp = some c →
    c < i ∧ ∃ w, S'.runs[c]? = some w ∧ w.active = false
  nmg : ∀ (i : Nat) (z : URun F), S.runs.length ≤ i → S'.runs[i]? = some z → z.pend = some p ∧ ∃ m ∈ M, z.mgr = some m

theorem OStep.of_step {S S' : UState F} {p : Nat} {M : List Nat} (hf : S.failed = false)
    (h : Step S S' (at1 p 1)) (hr : S'.runs.length = S.runs.length) : OStep S S' p M 1 1 :=
  ⟨h.bal, h.good, h.ml, h.pl, (fun _ => ⟨hf, rfl⟩), (fun e => by rw [hf] at e; cases e), h.rmono, h.anm,
    (fun m' y' hy => by obtain ⟨y, h1, h2⟩ := h.oro m' y' hy; exact ⟨y, h1, Or.inl h2⟩),
    (fun i z c hi hz _ => by rw [List.getElem?_eq_none (by omega)] at hz; cases hz),
    (fun i z hi hz => by rw [List.getElem?_eq_none (by omega)] at hz; cases hz)⟩

theorem OStep.refl {S : UState F} {p : Nat} {M : List Nat} (g : Good S) (n : Int) (hf : S.failed = true) :
    OStep S S p M 0 n :=
  ⟨(Bal.refl S).mono' (fun q _ _ => by simp [at1]), g, rfl, rfl, (fun e => by rw [hf] at e; cases e),
    (fun _ => rfl), RunsMono.refl S, fun _ _ h => h, fun _ y h => ⟨y, h, Or.inl rfl⟩,
    (fun i z c hi hz _ => by rw [List.getElem?_eq_none (by omega)] at hz; cases hz),
    (fun i z hi hz => by rw [List.getElem?_eq_none (by omega)] at hz; cases hz)⟩

theorem OStep.transitionOut {S : UState F} (g : Good S) (m p : Nat) (M : List Nat) (hmM : m ∈ M)
    (hm : (S.mgrs[m]?).isSome)
    (hp : p < S.pends.length) (hpp : liveb S p = true → pendb S p = true ∧ 1 ≤ rem S p) :
    ∃ k, OStep S (transitionOut C S m p) p M k 1 := by
  unfold MotionU.transitionOut
  by_cases hft : S.failed = true
  · refine ⟨0, ?_⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hft)]
    exact OStep.refl g 1 hft
  have hf : S.failed = false := by simpa using hft
  rw [ite_eq_right_of_eq_false _ _ (eq_false hft)]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hm
  simp only [UState.mgr?, hx]
  cases hout : x.dir.isOut
  · simp only [Bool.not_false, ite_true]
    refine ⟨1, OStep.of_step hf ?_ (by simp [UState.setMgr, decr_runs])⟩
    refine ((Step.closure g p hpp).trans (Step.setMgr (Step.closure g p hpp).good m _ ?_ (fun _ => by rfl))).mono ?_
    · intro _; exact Or.inl rfl
    · intro _ _ _; simp
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    -- the inert element and the record of a reused configuration
    have s2 : Step S (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)) (fun _ => 0) := by
      split
      · exact Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
      · exact Step.of_eq g rfl rfl rfl rfl (fun _ _ h => h)
    have e2p : (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)).pends = S.pends ∧
        (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)).runs = S.runs := by
      split <;> exact ⟨rfl, rfl⟩
    generalize (if (!x.dir.isIn && x.cfg.isSome) = true then
        ({ ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
          reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
        else ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F)) = S2 at s2 e2p ⊢
    obtain ⟨s3, -, er3⟩ := Step.getConfig C s2.good m
    have s3 := s2.trans s3
    have hl3 : (getConfig C S2 m).1.pends.length = S.pends.length := s3.pl
    have hp3 : (getConfig C S2 m).1.pends = S.pends := by rw [getConfig_pends, e2p.1]
    have hr3 : (getConfig C S2 m).1.runs = S.runs := by rw [er3, e2p.2]
    generalize getConfig C S2 m = R at s3 hl3 hp3 hr3 ⊢
    obtain ⟨S3, res⟩ := R
    simp only at s3 hl3 hp3 hr3 ⊢
    cases res with
    | none =>
      refine ⟨0, ⟨?_, s3.good.of_eq rfl rfl rfl, s3.ml, s3.pl, (fun e => by cases e),
        (fun e => by rw [hf] at e; cases e), s3.rmono.trans (RunsMono.of_eq rfl), s3.anm,
        (fun m' y' hy => by obtain ⟨y, h1, h2⟩ := s3.oro m' y' hy; exact ⟨y, h1, Or.inl h2⟩),
        (fun i z c hi hz _ => by
          simp only [hr3] at hz; rw [List.getElem?_eq_none (by omega)] at hz; cases hz),
        (fun i z hi hz => by
          simp only [hr3] at hz; rw [List.getElem?_eq_none (by omega)] at hz; cases hz)⟩⟩
      exact (s3.bal.trans (Bal.of_eq (S' := { S3 with failed := true }) rfl rfl)).mono'
        (fun q _ _ => by simp [at1])
    | some cd =>
      obtain ⟨c, d⟩ := cd
      simp only
      have hcp : ∀ q, (match S3.mgrs[m]? with
          | some y => y.introRun
          | none => none) = some q → q < S3.runs.length ∧ Quiet S3 q := by
        intro q hq
        cases hy : S3.mgrs[m]? with
        | none => rw [hy] at hq; cases hq
        | some y =>
          rw [hy] at hq
          exact ⟨s3.good.iv m y q hy hq, quiet_intro s3.good m y hy q hq⟩
      have hpl : ∀ q, (some p : Option Nat) = some q → q < S3.pends.length :=
        fun q e => by cases e; rw [hl3]; exact hp
      have hll : ∀ q, (some p : Option Nat) = some q → liveb S3 q = true → pendb S3 q = true ∧ 1 ≤ rem S3 q :=
        fun q e => by cases e; simpa [liveb, pendb, rem, hp3] using hpp
      have s4 := s3.trans (Step.runTransition C s3.good x.el (some m) c d false _ (some p) hcp hpl
        (fun _ => ⟨rfl, rfl⟩) hll)
      obtain ⟨f1, f2, ⟨z0, hz0, mz0⟩, f4⟩ := runTransition_facts C s3.good x.el (some m) c d false _ (some p)
        hcp hpl (fun _ => ⟨rfl, rfl⟩) hll
      generalize hRT : runTransition C S3 x.el (some m) c d false (match S3.mgrs[m]? with
          | some y => y.introRun
          | none => none) (some p) = RT at s4 f1 f2 hz0 f4 ⊢
      obtain ⟨S4, r4⟩ := RT
      simp only at s4 f1 f2 hz0 f4 ⊢
      subst f1
      refine ⟨1, ⟨?_, s4.good.setMgr m _ (fun _ => Or.inl rfl), by simp [UState.setMgr, s4.ml], s4.pl,
        (fun _ => ⟨hf, rfl⟩), (fun e => by rw [hf] at e; cases e), s4.rmono.trans (RunsMono.of_eq rfl), s4.anm,
        ?_, ?_, ?_⟩⟩
      · refine (s4.bal.trans (Bal.of_eq (S' := S4.setMgr m _) rfl rfl)).mono' ?_
        intro q _ _
        by_cases e : q = p
        · subst e; simp [outb, at1, Phase.isFin]
        · simp [outb, at1, e, Ne.symm e, Phase.isFin]
      · intro m' y' hy'
        simp only [UState.setMgr, List.getElem?_modify] at hy'
        cases hy4 : S4.mgrs[m']? with
        | none => rw [hy4] at hy'; simp at hy'
        | some y4 =>
          rw [hy4] at hy'
          obtain ⟨y, h1, h2⟩ := s4.oro m' y4 hy4
          refine ⟨y, h1, ?_⟩
          by_cases e : m = m'
          · subst e
            simp only [ite_true, Option.map_eq_map, Option.map_some, Option.some.injEq] at hy'
            subst hy'
            exact Or.inr ⟨hmM, _, z0, rfl, by simpa [UState.setMgr, hr3] using hz0, mz0.pend, mz0.mgr⟩
          · simp only [e, ite_false, Option.map_eq_map, Option.map_some, Option.some.injEq] at hy'
            subst hy'; exact Or.inl h2
      · intro i z c' hi hz hc
        simp only [UState.setMgr] at hz ⊢
        have hiL : i = S3.runs.length := by
          have : i < S4.runs.length := by
            rcases Nat.lt_or_ge i S4.runs.length with h | h
            · exact h
            · rw [List.getElem?_eq_none h] at hz; cases hz
          rw [f2, hr3] at this; rw [hr3]; omega
        subst hiL
        rw [hz0, Option.some.injEq] at hz
        subst hz
        rw [mz0.cp] at hc
        obtain ⟨h1, -⟩ := hcp c' hc
        exact ⟨h1, f4 c' hc⟩
      · intro i z hi hz
        simp only [UState.setMgr] at hz
        have hiL : i = S3.runs.length := by
          have := (List.getElem?_eq_some_iff.mp hz).1
          rw [f2, hr3] at this; rw [hr3]; omega
        subst hiL
        rw [hz0, Option.some.injEq] at hz
        subst hz
        exact ⟨mz0.pend, m, hmM, mz0.mgr⟩

theorem OStep.trans {S1 S2 S3 : UState F} {p : Nat} {M : List Nat} {k1 n1 k2 n2 : Int}
    (h1 : OStep S1 S2 p M k1 n1) (h2 : OStep S2 S3 p M k2 n2) : OStep S1 S3 p M (k1 + k2) (n1 + n2) := by
  refine ⟨(h1.bal.trans h2.bal).mono' (fun q _ _ => ?_), h2.good, by rw [h2.ml, h1.ml],
    by rw [h2.pl, h1.pl], ?_, ?_, h1.rmono.trans h2.rmono, fun e r h => h1.anm e r (h2.anm e r h), ?_, ?_, ?_⟩
  · simp only [at1]; split <;> omega
  · intro e
    obtain ⟨e2, k2e⟩ := h2.ok e
    obtain ⟨e1, k1e⟩ := h1.ok e2
    exact ⟨e1, by omega⟩
  · intro e
    have := h1.stuck e
    subst this
    exact h2.stuck e
  · intro m' y3 hy3
    obtain ⟨y2, hy2, o2⟩ := h2.oro m' y3 hy3
    obtain ⟨y1, hy1, o1⟩ := h1.oro m' y2 hy2
    refine ⟨y1, hy1, ?_⟩
    rcases o2 with o2 | o2
    · rcases o1 with o1 | ⟨hM, r, z, hr, hz, hzp, hzm⟩
      · exact Or.inl (o2.trans o1)
      · obtain ⟨z', hz', mz⟩ := h2.rmono.2 r z hz
        exact Or.inr ⟨hM, r, z', by rw [o2]; exact hr, hz', by rw [mz.pend]; exact hzp, by rw [mz.mgr]; exact hzm⟩
    · exact Or.inr o2
  · intro i z c hi hz hc
    rcases Nat.lt_or_ge i S2.runs.length with h | h
    · obtain ⟨z2, hz2⟩ : ∃ z2, S2.runs[i]? = some z2 := ⟨_, List.getElem?_eq_getElem h⟩
      obtain ⟨z3, hz3, mz⟩ := h2.rmono.2 i z2 hz2
      rw [hz] at hz3; cases hz3
      rw [mz.cp] at hc
      obtain ⟨hci, w, hw, aw⟩ := h1.ncp i z2 c hi hz2 hc
      obtain ⟨w3, hw3, mw⟩ := h2.rmono.2 c w hw
      refine ⟨hci, w3, hw3, ?_⟩
      cases e : w3.active
      · rfl
      · have := mw.act e; rw [aw] at this; cases this
    · exact h2.ncp i z c h hz hc
  · intro i z hi hz
    rcases Nat.lt_or_ge i S2.runs.length with h | h
    · obtain ⟨z2, hz2⟩ : ∃ z2, S2.runs[i]? = some z2 := ⟨_, List.getElem?_eq_getElem h⟩
      obtain ⟨z3, hz3, mz⟩ := h2.rmono.2 i z2 hz2
      rw [hz] at hz3; cases hz3
      rw [mz.pend, mz.mgr]; exact h1.nmg i z2 hi hz2
    · exact h2.nmg i z h hz

theorem OStep.fold (p : Nat) (M : List Nat) : ∀ (ms : List Nat) (S : UState F), Good S →
    (∀ m ∈ ms, (S.mgrs[m]?).isSome) → (∀ m ∈ ms, m ∈ M) → p < S.pends.length →
    (liveb S p = true → ms.length + cnt S p ≤ remL S p) →
    ∃ k, OStep S (ms.foldl (fun S m => MotionU.transitionOut C S m p) S) p M k ms.length
  | [], S, g, _, _, _, _ => ⟨0, (Bal.refl S).mono' (fun q _ _ => by simp [at1]), g, rfl, rfl,
      (fun e => ⟨e, rfl⟩), (fun _ => rfl), RunsMono.refl S, (fun _ _ h => h), (fun _ y h => ⟨y, h, Or.inl rfl⟩),
      (fun i z c hi hz _ => by simp at hz; rw [List.getElem?_eq_none (by omega)] at hz; cases hz),
      (fun i z hi hz => by simp at hz; rw [List.getElem?_eq_none (by omega)] at hz; cases hz)⟩
  | m :: ms, S, g, hm, hM, hp, hr => by
    have hpp : liveb S p = true → pendb S p = true ∧ 1 ≤ rem S p := by
      intro hv
      have h1 := hr hv
      simp only [List.length_cons] at h1
      exact remL_pos S p hv (by omega)
    obtain ⟨k1, h1⟩ := OStep.transitionOut C g m p M (hM m (by simp)) (hm m (by simp)) hp hpp
    by_cases hf1 : (MotionU.transitionOut C S m p).failed = true
    · refine ⟨k1, ?_⟩
      have e := fold_failed C p ms _ hf1
      simp only [List.foldl_cons, List.length_cons]
      rw [e]
      exact ⟨h1.bal, h1.good, h1.ml, h1.pl, (fun e' => by rw [hf1] at e'; cases e'), h1.stuck, h1.rmono,
        h1.anm, h1.oro, h1.ncp, h1.nmg⟩
    have hf1' : (MotionU.transitionOut C S m p).failed = false := by simpa using hf1
    obtain ⟨-, hk1⟩ := h1.ok hf1'
    obtain ⟨k2, h2⟩ := OStep.fold p M ms (MotionU.transitionOut C S m p) h1.good
      (fun m' hm' => by
        have := hm m' (by simp [hm'])
        have hl := h1.ml
        simp at this ⊢
        omega) (fun m' hm' => hM m' (by simp [hm'])) (by rw [h1.pl]; exact hp)
      (fun hv => by
        obtain ⟨hv0, e⟩ := h1.bal p hv
        have h0 := hr hv0
        simp only [at1, ite_true, hk1, List.length_cons] at e h0
        omega)
    refine ⟨k1 + k2, ?_⟩
    have := h1.trans h2
    simp only [List.foldl_cons, List.length_cons]
    push_cast
    rw [Int.add_comm (ms.length : Int) 1]
    exact this


end Live
end MotionU
end SvelteRender
