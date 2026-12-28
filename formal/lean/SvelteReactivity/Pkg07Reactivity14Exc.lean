/-
  Annex D.1, package 07-reactivity-14: which operations of the machine can raise an exception. Only the function of an effect
  (`throw`), the round limit and the creation of an effect without a parent do.

  Clause references: sec-setsignal, sec-markreactions, sec-destroyeffect, sec-processbatch, sec-updatereaction.
-/
import SvelteReactivity.Pkg07Reactivity13

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity14

open SvelteReactivity
open SvelteReactivity.XM (DS XGraph oset recordX)
open SvelteReactivity.Pkg07Reactivity13

variable {V X R : Type}

theorem foldl_exc {α : Type} (f : TS V X R → α → TS V X R) (h : ∀ st x, (f st x).exc = st.exc) : ∀ (l : List α) (st : TS V X R), (l.foldl f st).exc = st.exc
  | [], _ => rfl
  | x :: l, st => (foldl_exc f h l _).trans (h st x)

theorem upE_exc (e : Nat) (f : Ef V X → Ef V X) (st : TS V X R) : (upE e f st).exc = st.exc := (upE_fields e f st).2.2.2.2.2.1

theorem ensure_exc (st : TS V X R) : (ensure st).exc = st.exc := by unfold ensure; split <;> rfl

theorem upF_exc (f : Pf → Pf) (st : TS V X R) : (upF f st).exc = st.exc := by unfold upF; split <;> rfl

theorem scheduleE_exc (e : Nat) (s : St) (st : TS V X R) : (scheduleE e s st).exc = st.exc := by
  have := ensure_exc st
  unfold scheduleE; generalize ensure st = a at this ⊢; dsimp only; split
  · exact this
  · exact (upE_exc _ _ a).trans this

theorem markOne_exc (e : Nat) (s : St) (st : TS V X R) : (markOne e s st).exc = st.exc := by
  unfold markOne; split
  · rfl
  · split
    · rfl
    · split
      · exact upE_exc _ _ st
      · exact scheduleE_exc ..

theorem addW_exc (x : Sig) (st : TS V X R) : (addW x st).exc = st.exc := by
  unfold addW; split
  · split <;> rfl
  · rfl

theorem weaken_exc (f : Fr V X) (st : TS V X R) : (weaken f st).exc = st.exc := by
  unfold weaken; split
  · rfl
  · exact upE_exc _ _ st

theorem selfInv_exc (f : Fr V X) (st : TS V X R) : (selfInv f st).exc = st.exc := by
  unfold selfInv; split
  · split
    · exact scheduleE_exc ..
    · split
      · exact scheduleE_exc ..
      · rfl
  · rfl

theorem startRun_exc (e : Nat) (a0 : Option Nat) (st : TS V X R) : (startRun e a0 st).exc = st.exc := by
  unfold startRun; split <;> rfl

theorem schedM_exc (l : List Nat) (st : TS V X R) : (l.foldl (fun s x => if s.nc x then scheduleE x .maybe s else s) st).exc = st.exc :=
  foldl_exc _ (fun s x => by split; exact scheduleE_exc ..; rfl) l st

theorem resched_exc (c : Nat) (st : TS V X R) : (resched c st).exc = st.exc := by
  unfold resched; dsimp only
  refine (foldl_exc _ (fun s x => ?_) _ _).trans rfl
  split
  · split
    · exact scheduleE_exc ..
    · rfl
  · rfl

theorem attach_exc (par : Option Nat) (c : Nat) (st : TS V X R) : (attach par c st).exc = st.exc := by
  unfold attach; split
  · exact upE_exc ..
  · rfl

theorem attachS_exc (par : Option Nat) (c n0 : Nat) (st : TS V X R) : (attachS par c n0 st).exc = st.exc := by
  have h : (attach par c { st with fresh := st.fresh.tail }).exc = st.exc := attach_exc par c { st with fresh := st.fresh.tail }
  unfold attachS; dsimp only; split
  · exact (resched_exc ..).trans h
  · exact h

theorem detach_exc (c : Nat) (st : TS V X R) : (detach c st).exc = st.exc := upE_exc ..

theorem markDead_exc (e : Nat) (st : TS V X R) : (markDead e st).exc = st.exc := by
  unfold markDead; split
  · split
    · rfl
    · refine (show (emit _ (upE _ _ _)).exc = _ from upE_exc ..).trans ?_
      split
      · exact upE_exc ..
      · rfl
  · rfl

theorem pauseE_exc (e : Nat) (st : TS V X R) : (pauseE e st).exc = st.exc := by unfold pauseE; split <;> rfl

theorem resumeE_exc (e : Nat) (st : TS V X R) : (resumeE e st).exc = st.exc := by
  unfold resumeE; split
  · rfl
  · exact schedM_exc _ _

theorem climb_exc : ∀ (n a : Nat) (st : TS V X R), (climb n a st).exc = st.exc
  | 0, _, _ => rfl
  | n + 1, a, st => by
    unfold climb; split
    · exact upF_exc _ st
    · rename_i p _
      split
      · rfl
      · split
        · split
          · rfl
          · dsimp only
            refine (climb_exc n p _).trans ?_
            split
            · exact (upF_exc _ _).trans (upE_exc ..)
            · exact upE_exc ..
        · exact climb_exc n p st

theorem resolveL_exc : ∀ (l : List Nat) (st : TS V X R), (resolveL l st).exc = st.exc
  | [], _ => rfl
  | e :: es, st => by
    unfold resolveL; dsimp only; split
    · exact (resolveL_exc es _).trans (climb_exc _ _ { st with sched := es })
    · exact resolveL_exc es { st with sched := es }

theorem openB_exc (b : Nat) (st : TS V X R) : (openB b st).exc = st.exc :=
  foldl_exc (fun s (p : Nat × St) => { upE p.1 (Ef.raiseTo p.2) s with sched := s.sched ++ [p.1] }) (fun s p => upE_exc p.1 _ s) st.unproc st

theorem recollect_exc (st : TS V X R) : (recollect st).exc = st.exc := by
  unfold recollect; split
  · rfl
  · split <;> rfl

theorem commitB_exc (st : TS V X R) : (commitB st).exc = st.exc := by
  unfold commitB; split
  · rfl
  · dsimp only; split
    · rfl
    · exact (schedM_exc _ _).trans (ensure_exc _)

section
variable [Inhabited V] [DecidableEq V] (g : G V X R)

theorem wr_exc (i : Nat) (v : V) (st : TS V X R) : (wr g i v st).exc = st.exc := by
  unfold wr; split
  · rfl
  · exact ((addW_exc _ _).trans (foldl_exc (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_exc p.1 p.2 st) _ _)).trans (ensure_exc st)

theorem wrL_exc (ws : List (Nat × V)) (st : TS V X R) : (wrL g ws st).exc = st.exc :=
  foldl_exc (fun st (p : Nat × V) => wr g p.1 p.2 st) (fun st p => wr_exc g p.1 p.2 st) ws { st with ar := none }

theorem asg_exc (j : Nat) (v : V) (st : TS V X R) : (asg g j v st).exc = st.exc := by
  unfold asg; dsimp only; split
  · rfl
  · refine (addW_exc _ _).trans ((foldl_exc (fun st (p : Nat × St) => markOne p.1 p.2 st) (fun st p => markOne_exc p.1 p.2 st) _ _).trans ?_)
    exact ensure_exc { st with d := XM.upd g.x j st.d }

theorem rd_exc (b : Bool) (s : Sig) (st : TS V X R) : (rd g b s st).1.exc = st.exc := by
  unfold rd; dsimp only; split
  · unfold record; split <;> rfl
  · rfl

theorem isDirty_exc (e : Nat) (st : TS V X R) : (isDirty g e st).2.exc = st.exc := by
  unfold isDirty; split
  · rfl
  · split
    · rfl
    · rfl
    · dsimp only; split
      · rfl
      · exact upE_exc ..

theorem tear_exc (e : Nat) (st : TS V X R) : (tear g e st).exc = st.exc := by
  unfold tear; split
  · split
    · exact wrL_exc ..
    · rfl
  · rfl

theorem commit_exc (td : Option (List (Nat × V))) (st : TS V X R) : (commit g td st).exc = st.exc := by
  unfold commit; split
  · rfl
  · split
    · rfl
    · split
      · split
        · exact wrL_exc ..
        · rfl
      · exact (selfInv_exc _ _).trans ((weaken_exc _ _).trans (upE_exc ..))

/-- The destruction of effects raises no exception: teardown functions only write sources in the model. -/
theorem kill_exc : ∀ n : Nat, (∀ (e : Nat) (st : TS V X R), WF st → (go g n (.destroyE e) st).dry = false → (go g n (.destroyE e) st).exc = st.exc) ∧
    (∀ (cs : List Nat) (st : TS V X R), WF st → (go g n (.kill cs) st).dry = false → (go g n (.kill cs) st).exc = st.exc) := by
  intro n
  induction n with
  | zero => exact ⟨fun e st _ h => (by unfold go at h; cases h), fun cs st _ h => (by unfold go at h; cases h)⟩
  | succ n ih =>
    constructor
    · intro e st w h
      unfold go at h ⊢; split
      · rfl
      · rename_i r hr
        split
        · rfl
        · rename_i hd
          rw [hr] at h; dsimp only at h; rw [ite_eq_right hd] at h
          have w1 : WF (upE e (fun r => { r with kids := [] }) st) := (upE_step' e (fun r => { r with kids := [] }) st (fun r => .refl r) (fun _ => rfl)).wf w
          have gk := go_good g n (.kill r.kids) _ w1 trivial
          have h2 := live_of (finish_good g e gk.wf).dry h
          exact (markDead_exc _ _).trans ((tear_exc g e _).trans ((ih.2 r.kids _ w1 h2).trans (upE_exc ..)))
    · intro cs st w h
      cases cs with
      | nil => unfold go; rfl
      | cons c cs =>
        unfold go at h ⊢; split
        · rename_i hk
          rw [ite_eq_left hk] at h
          exact (ih.2 cs _ ((detach_step c st).wf w) h).trans (detach_exc c st)
        · rename_i hk
          rw [ite_eq_right hk] at h
          have gd := go_good g n (.destroyE c) st w trivial
          exact (ih.2 cs _ gd.wf h).trans (ih.1 c st w (live_of (go_good g n (.kill cs) _ gd.wf trivial).dry h))

end

end SvelteReactivity.Pkg07Reactivity14
