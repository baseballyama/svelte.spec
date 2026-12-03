/-
  Annex D.6 (SvelteRender), area motion-live: two invariants of the reachable states of the
  machine of removable units (`MotionUnits.lean`) that liveness needs.

  * `POk`: a removal whose counter is 0 has called `done` (sec-pausetransitions steps 2 to 4:
    PauseTransitions calls `done` at once when TransitionsOf is empty, transition.outro.immediate,
    and the closure calls `done` when it decrements the counter to 0). So a pending removal has a
    positive counter, and once no outro reports to it, its counter, which equals its outstanding
    outros (`reach_counts`), cannot be 0: it has completed.
  * `gL`: a unit of the tree that is shown belongs to no outro group
    (transition.outro.each-group-resume: ResumeTransitions takes a resumed item out of its group,
    and only PauseTransitions in step 3.f of the update of an each block puts an item in a group).
    So the items of an outro group are all being removed, and a group never waits for an item that
    was selected again.

  Both are proved by following every operation of the machine, as `RI` of `MotionIntTree.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-live.
-/
import SvelteRender.MotionLive

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Liveness

open Lean.Grind
open Live

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-! ## A counter of 0 means `done` (sec-pausetransitions) -/

/-- Every removal whose counter is 0 has called `done` (sec-pausetransitions steps 2 to 4). -/
def POk (l : List UPend) : Prop := ∀ x ∈ l, x.remaining = 0 → x.done = true

/-- A step keeps `POk` (sec-pausetransitions steps 2 to 4). -/
def PK (S S' : UState F) : Prop := POk S.pends → POk S'.pends

theorem PK.refl (S : UState F) : PK S S := id

theorem PK.trans {S1 S2 S3 : UState F} (h1 : PK S1 S2) (h2 : PK S2 S3) : PK S1 S3 := fun h => h2 (h1 h)

theorem PK.of_eq {S S' : UState F} (h : S'.pends = S.pends) : PK S S' := by
  intro hp; rw [h]; exact hp

theorem pok_modify (l : List UPend) (p : Nat) (f : UPend → UPend)
    (hf : ∀ x, l[p]? = some x → (x.remaining = 0 → x.done = true) → (f x).remaining = 0 → (f x).done = true)
    (h : POk l) : POk (l.modify p f) := by
  intro y hy
  obtain ⟨i, hy⟩ := List.mem_iff_getElem?.mp hy
  rw [List.getElem?_modify] at hy
  cases hx : l[i]? with
  | none => rw [hx] at hy; simp at hy
  | some x =>
    rw [hx] at hy
    have hm : x ∈ l := List.mem_of_getElem? hx
    by_cases e : p = i
    · subst e; simp at hy; subst hy; exact hf x hx (h x hm)
    · simp [e] at hy; subst hy; exact h x hm

theorem pk_setRun (S : UState F) (r : Nat) (f : URun F → URun F) : PK S (S.setRun r f) := PK.of_eq rfl
theorem pk_setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr) : PK S (S.setMgr m f) := PK.of_eq rfl
theorem pk_addLog (S : UState F) (el : Nat) (e : ULog F) : PK S (S.addLog el e) := PK.of_eq rfl

/-- The closure of PauseTransitions (sec-pausetransitions step 4.a) keeps `POk`. -/
theorem pk_decr (S : UState F) (p : Nat) : PK S (MotionU.decr S p) := by
  intro h
  unfold MotionU.decr
  split
  · rename_i x hx
    split
    · split
      · exact pok_modify _ _ _ (fun _ _ _ _ => rfl) h
      · rename_i hr
        refine pok_modify _ _ _ (fun y hy _ e => ?_) h
        rw [hx] at hy; cases hy
        simp only at e; omega
    · exact h
  · exact h

/-- Cancelling a removal (sec-resumetransitions step 2, sec-destroyeffect) keeps `POk`. -/
theorem pk_cancel (S : UState F) (p : Nat) : PK S (S.setPend p (fun x => { x with live := false })) :=
  fun h => pok_modify _ _ _ (fun _ _ hx => hx) h

theorem pk_abortOpt (S : UState F) (o : Option Nat) : PK S (MotionU.abortOpt S o) :=
  PK.of_eq (abortOpt_pends S o)

/-- FinishRun (sec-finishrun) keeps `POk`. -/
theorem pk_finishRun (S : UState F) (r : Nat) : PK S (finishRun C S r) := by
  unfold MotionU.finishRun
  cases S.run? r with
  | none => exact PK.refl S
  | some x =>
    simp only
    generalize hS2 : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
        x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }) = S2
    have e2 : S2.pends = S.pends := by rw [← hS2]; split <;> rfl
    have k : ∀ S3 : UState F, PK S2 S3 → PK S S3 := fun S3 h => (PK.of_eq e2).trans h
    apply k
    split
    · exact PK.refl _
    · split
      · exact PK.of_eq rfl
      · split
        · apply PK.of_eq
          simp only [UState.setMgr]
          split <;> simp [abortOpt_pends, UState.addLog]
        · split
          · exact (pk_addLog S2 x.el (.event "outroend")).trans (pk_decr _ _)
          · exact pk_addLog _ _ _

/-- StartRun (sec-startrun) keeps `POk`. -/
theorem pk_startRun (S : UState F) (r : Nat) : PK S (startRun C S r) := by
  unfold MotionU.startRun
  cases S.run? r with
  | none => exact PK.refl S
  | some x =>
    simp only
    generalize hT : (if x.mgr.isSome = true then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro = true then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = T
    have eT : T.pends = S.pends := by rw [← hT]; split <;> rfl
    have k : ∀ S3 : UState F, PK (MotionU.abortOpt T x.cp) S3 → PK S S3 :=
      fun S3 h => ((PK.of_eq eT).trans (pk_abortOpt T x.cp)).trans h
    apply k
    repeat' split
    all_goals first
      | exact (pk_setRun _ _ _).trans (pk_finishRun _ r)
      | exact pk_setRun _ _ _

theorem pk_getConfig (S : UState F) (m : Nat) : PK S (getConfig C S m).1 := PK.of_eq (getConfig_pends C S m)

/-- RunTransition (sec-runtransition) keeps `POk`. -/
theorem pk_runTransition (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool)
    (cp pend : Option Nat) : PK S (runTransition C S el m c d intro cp pend).1 := by
  unfold MotionU.runTransition
  simp only
  repeat' split
  all_goals first
    | (refine (PK.of_eq ?_).trans (pk_startRun (C := C) _ _); simp [UState.setRun, UState.addLog])
    | (apply PK.of_eq; simp [UState.setRun, UState.addLog])

theorem getConfig_eq' {S S2 : UState F} {m : Nat} {o : Option (Nat × Bool)} (h : getConfig C S m = (S2, o)) :
    S2.pends = S.pends := by
  have := getConfig_pends C S m; rw [h] at this; exact this

/-- TransitionIn (sec-transitionin) keeps `POk`. -/
theorem pk_transitionIn (S : UState F) (m : Nat) : PK S (transitionIn C S m) := by
  unfold MotionU.transitionIn
  split
  · exact PK.refl S
  · split
    · exact PK.refl S
    · rename_i x hx
      simp only
      split
      · split
        · split <;> (try split) <;> (apply PK.of_eq; simp [MotionU.abortRun, UState.setRun, UState.addLog])
        · exact PK.of_eq rfl
      · split
        · rename_i S2 hg
          apply PK.of_eq
          simp only [getConfig_eq' hg]
          split <;> simp [abortOpt_pends]
        · rename_i S2 c d hg
          refine PK.trans ?_ (PK.trans (pk_runTransition (C := C) S2 _ _ _ _ _ _ _) (PK.of_eq rfl))
          apply PK.of_eq
          simp only [getConfig_eq' hg]
          split <;> simp [abortOpt_pends]

/-- TransitionOut (sec-transitionout) keeps `POk`. -/
theorem pk_transitionOut (S : UState F) (m p : Nat) : PK S (transitionOut C S m p) := by
  unfold MotionU.transitionOut
  split
  · exact PK.refl S
  · split
    · exact PK.refl S
    · rename_i x hx
      simp only
      split
      · exact (pk_decr S p).trans (PK.of_eq rfl)
      · split
        · rename_i S2 hg
          apply PK.of_eq
          simp only [getConfig_eq' hg]
          split <;> simp
        · rename_i S2 c d hg
          refine PK.trans ?_ (PK.trans (pk_runTransition (C := C) S2 _ _ _ _ _ _ _) (PK.of_eq rfl))
          apply PK.of_eq
          simp only [getConfig_eq' hg]
          split <;> simp

theorem pk_foldl {β : Type} (f : UState F → β → UState F) (hf : ∀ S b, PK S (f S b)) :
    ∀ (l : List β) (S : UState F), PK S (l.foldl f S)
  | [], S => PK.refl S
  | b :: l, S => (hf S b).trans (pk_foldl f hf l _)

theorem pk_intros (S : UState F) (ms : List Nat) : PK S (intros C S ms) :=
  pk_foldl _ (fun S m => pk_transitionIn S m) ms S

/-- PauseTransitions (sec-pausetransitions) keeps `POk`: its counter is the length of
    TransitionsOf, and it calls `done` at once when TransitionsOf is empty. -/
theorem pk_pauseUnit (S : UState F) (grp : Option Nat) (u : IUnit) : PK S (pauseUnit C S grp u).1 := by
  obtain ⟨k, st, g, kids⟩ := u
  simp only [MotionU.pauseUnit]
  refine PK.trans ?_ (pk_foldl _ (fun S m => pk_transitionOut S m _) _ _)
  intro h y hy
  simp only [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | hy
  · exact h y hy
  · subst hy; intro e; simp only [List.isEmpty_iff]; exact List.length_eq_zero_iff.mp e

/-- ResumeTransitions (sec-resumetransitions) keeps `POk`. -/
theorem pk_resumeUnit (S : UState F) (u : IUnit) : PK S (resumeUnit C S u).1 := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => exact PK.refl S
  | leaving p =>
    simp only [MotionU.resumeUnit]
    exact (pk_cancel S p).trans (pk_foldl _ (fun S m => pk_transitionIn S m) _ _)

theorem pk_applyAnimation (S : UState F) (iid a f t : Nat) : PK S (applyAnimation C S iid a f t) := by
  unfold MotionU.applyAnimation
  simp only
  repeat' split
  all_goals first
    | (refine (PK.of_eq ?_).trans ((pk_runTransition (C := C) _ _ _ _ _ _ _ _).trans (PK.of_eq rfl));
       simp [MotionU.abortRun, UState.setRun, UState.addLog]; done)
    | (apply PK.of_eq; simp [MotionU.abortRun, UState.setRun, UState.addLog]; done)

/-! ## Destruction, the sweep and the clock (sec-destroyeffect, sec-outros) -/

theorem pk_destroyEl (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    PK S (destroyEl S v iid ms) := PK.of_eq (MotionU.destroyEl_pends S v iid ms)

mutual
theorem pk_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), PK S (destroyL S v ns)
  | [], S => by simp only [MotionU.destroyL]; exact PK.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.destroyL]
    exact ((pk_destroyEl S v iid ms).trans (pk_destroyL v kids _)).trans (pk_destroyL v rest _)
  | .slot _ us :: rest, S => by
    simp only [MotionU.destroyL]
    exact (pk_destroyU v us S).trans (pk_destroyL v rest _)
theorem pk_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), PK S (destroyU S v us)
  | [], S => by simp only [MotionU.destroyU]; exact PK.refl S
  | .mk k st g kids :: rest, S => by
    cases st with
    | leaving p =>
      simp only [MotionU.destroyU]
      exact (pk_cancel S p).trans ((pk_destroyL v kids _).trans (pk_destroyU v rest _))
    | on =>
      simp only [MotionU.destroyU]
      exact (pk_destroyL v kids _).trans (pk_destroyU v rest _)
end

mutual
theorem pk_sweepL : ∀ (ns : List INode) (S : UState F), PK S (sweepL S ns).1
  | [], S => by simp only [MotionU.sweepL]; exact PK.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.sweepL]
    exact (pk_sweepL kids S).trans (pk_sweepL rest _)
  | .slot sc us :: rest, S => by
    simp only [MotionU.sweepL]
    exact (pk_sweepU us us S).trans (pk_sweepL rest _)
theorem pk_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), PK S (sweepU S all us).1
  | [], S => by simp only [MotionU.sweepU]; exact PK.refl S
  | .mk k st g kids :: rest, S => by
    simp only [MotionU.sweepU]
    split
    · exact (pk_destroyL _ kids S).trans (pk_sweepU all rest _)
    · exact (pk_sweepL kids S).trans (pk_sweepU all rest _)
end

theorem pk_sweep (S : UState F) : PK S (sweep S) := by
  unfold MotionU.sweep
  exact (pk_sweepL S.tree S).trans (PK.of_eq rfl)

theorem pk_failCheck (S : UState F) : PK S (failCheck S) := by
  unfold MotionU.failCheck
  split
  · refine (pk_destroyL S.view S.tree S).trans ?_
    intro h y hy
    simp only [List.mem_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact h x hx
  · exact PK.refl S

theorem pk_now (S : UState F) (d : F) (l : List (Nat × F × Bool)) :
    PK S ({ S with now := d, dues := l } : UState F) := PK.of_eq rfl

theorem pk_settle (T : F) : ∀ (fuel : Nat) (S : UState F), PK S (settle C S T fuel)
  | 0, S => by simp only [settle]; exact PK.refl S
  | fuel + 1, S => by
    simp only [settle]
    split
    · exact PK.refl S
    · rename_i r d hn
      have IH : ∀ X : UState F, PK S X → PK S (settle C X T fuel) := fun X h => h.trans (pk_settle T fuel X)
      apply IH
      refine PK.trans ?_ (pk_sweep _)
      split
      · split
        · exact (pk_now S d _).trans (pk_startRun _ r)
        · exact (pk_now S d _).trans (pk_finishRun _ r)
      · exact pk_now S d _

theorem pk_frame (S : UState F) (T : F) : PK S (frame C S T) := by
  unfold MotionU.frame
  refine (pk_settle (C := C) T (fuelOf S) S).trans ?_
  exact PK.of_eq (frame_tail C T _ _).2.1

theorem pk_finish (S : UState F) : PK S (finish C S) := by
  unfold MotionU.finish
  exact ((pk_failCheck S).trans (pk_sweep _)).trans (pk_settle _ _ _)

theorem pk_instL (S : UState F) (inn : Option Bool) (path : List Nat) (ns : List UNode) :
    PK S (instL C S inn path ns).1 := PK.of_eq (inst_facts (C := C) ns inn path S).1.p

theorem pk_create (S : UState F) (inn : Option Bool) (path : List Nat) (ns : List UNode) :
    PK S (intros C (instL C S inn path ns).1 (instL C S inn path ns).2.2) :=
  (pk_instL S inn path ns).trans (pk_intros _ _)

end Liveness
end MotionU
end SvelteRender
