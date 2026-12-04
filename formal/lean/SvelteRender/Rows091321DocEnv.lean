/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the values of the variables of the machine of
  removable units (`MotionUnits.lean`) change only in a flush (sec-flush).

  Every operation of the machine other than `flush` (the transition algorithms of
  sec-intros-outros and sec-transition-run, instantiation, destruction, UpdateBranchSlot, the
  update of a keyed each block, the sweep, the frames and the resolution of `later` content)
  leaves `env`, and so every value `S.var v`, unchanged (`*_env`). The theorems of
  `Rows091321Doc.lean` read the values of the variables while a flush updates the blocks; these
  lemmas say that the values they read are those that the flush wrote.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-doc.
-/
import SvelteRender.Rows091321Frame

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Doc

open Lean.Grind
open Rows091321 Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable (C : UCtx F)

/-! ## Operations on runs and removals (sec-transition-run, sec-pausetransitions) -/

theorem abortOpt_env (S : UState F) (o : Option Nat) : (abortOpt S o).env = S.env := by
  cases o <;> rfl

theorem decr_env (S : UState F) (p : Nat) : (decr S p).env = S.env := by
  unfold MotionU.decr
  split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem finishRun_env (S : UState F) (r : Nat) : (finishRun C S r).env = S.env := by
  unfold MotionU.finishRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp [UState.setRun, UState.addLog, UState.setMgr, MotionU.abortRun, decr_env, abortOpt_env, apply_ite]

theorem startRun_env (S : UState F) (r : Nat) : (startRun C S r).env = S.env := by
  unfold MotionU.startRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> simp [finishRun_env, UState.setRun, UState.addLog, abortOpt_env, apply_ite]

theorem getConfig_env (S : UState F) (m : Nat) : (getConfig C S m).1.env = S.env := by
  unfold MotionU.getConfig
  split
  · rfl
  · split
    · rfl
    · simp only; split <;> rfl

theorem runTransition_env (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool)
    (cp pend : Option Nat) : (runTransition C S el m c deferred intro cp pend).1.env = S.env := by
  unfold MotionU.runTransition
  simp only
  split
  · rw [startRun_env]; split <;> (try split) <;> rfl
  · split
    · simp only [UState.setRun]; split <;> (try split) <;> (try split) <;> rfl
    · split <;> (try split) <;> rfl

theorem transitionIn_env (S : UState F) (m : Nat) : (transitionIn C S m).env = S.env := by
  unfold MotionU.transitionIn
  split
  · rfl
  · split
    · rfl
    · rename_i x _
      simp only
      split
      · split
        · split
          · split <;> rfl
          · rfl
        · rfl
      · generalize hS : (if (!x.dir.isOut) = true then
            abortOpt ({ S with inert := List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F) x.introRun
          else ({ S with inert := List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F)) = S1
        have h1 : S1.env = S.env := by
          rw [← hS]; split
          · rw [abortOpt_env]
          · rfl
        cases hg : getConfig C S1 m with
        | mk S2 o =>
          have h2 : S2.env = S1.env := by
            have := getConfig_env C S1 m; rw [hg] at this; exact this
          cases o with
          | none => simp only; rw [h2, h1]
          | some cd =>
            obtain ⟨c, d⟩ := cd
            simp only
            simp only [UState.setMgr]
            rw [runTransition_env, h2, h1]

theorem transitionOut_env (S : UState F) (m p : Nat) : (transitionOut C S m p).env = S.env := by
  unfold MotionU.transitionOut
  split
  · rfl
  · split
    · rfl
    · rename_i x _
      simp only
      split
      · simp only [UState.setMgr]; rw [decr_env]
      · generalize hS : (if (!x.dir.isIn && x.cfg.isSome) = true then
            ({ ({ S with inert := x.el :: List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F) with
              reuses := S.reuses ++ [(x.el, S.now)] } : UState F)
          else ({ S with inert := x.el :: List.filter (fun x_1 => x_1 != x.el) S.inert } : UState F)) = S1
        have h1 : S1.env = S.env := by
          rw [← hS]; split <;> rfl
        cases hg : getConfig C S1 m with
        | mk S2 o =>
          have h2 : S2.env = S1.env := by
            have := getConfig_env C S1 m; rw [hg] at this; exact this
          cases o with
          | none => simp only; rw [h2, h1]
          | some cd =>
            obtain ⟨c, d⟩ := cd
            simp only
            simp only [UState.setMgr]
            rw [runTransition_env, h2, h1]

theorem foldl_env {β : Type} (f : UState F → β → UState F) (hf : ∀ S b, (f S b).env = S.env) :
    ∀ (l : List β) (S : UState F), (l.foldl f S).env = S.env
  | [], _ => rfl
  | b :: l, S => by simp only [List.foldl_cons]; rw [foldl_env f hf l, hf]

theorem intros_env (S : UState F) (ms : List Nat) : (intros C S ms).env = S.env :=
  foldl_env (transitionIn C) (transitionIn_env C) ms S

/-! ## Instantiation and destruction (sec-instantiatefragment, sec-destroyeffect) -/

theorem newEl_env (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) :
    (newEl S id path td).1.env = S.env := rfl

theorem newMgrs_env (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    (newMgrs S iid dirs inn).1.env = S.env := rfl

theorem instL_env : ∀ (ns : List UNode) (S : UState F) (inn : Option Bool) (path : List Nat),
    (instL C S inn path ns).1.env = S.env
  | [], S, inn, path => by simp [instL]
  | .el id dirs an td kids :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest, instL_env kids]; rfl
  | .ifb id v kids :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest]
    split
    · exact instL_env kids _ _ _
    · rfl
  | .keyb id v kids :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest, instL_env kids]
  | .each id v body :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat),
        (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).1.env = P.1.env := by
      intro ks
      induction ks with
      | nil => intro P; rfl
      | cons k ks ih =>
        intro P
        simp only [List.foldl_cons]
        rw [ih]
        exact instL_env body _ _ _
    exact key _ _
  | .dyn id v dirs td kids :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest]
    split
    · rw [instL_env kids]; rfl
    · rfl
  | .later kids :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest]
  | .nested :: rest, S, inn, path => by
    simp only [instL]
    rw [instL_env rest]

theorem destroyEl_env (S : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    (destroyEl S view iid ms).env = S.env := by
  unfold MotionU.destroyEl
  simp only
  have h1 : (ms.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => abortOpt (abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S).env = S.env := by
    apply foldl_env
    intro S m
    simp only [UState.setMgr]
    split
    · rw [abortOpt_env, abortOpt_env]
    · rfl
  generalize ms.foldl _ S = S1 at h1
  split <;> split <;> simp_all [UState.addLog, MotionU.abortRun, UState.setRun]

mutual
theorem destroyL_env (view : List (Nat × Val)) : ∀ (is : List INode) (S : UState F),
    (destroyL S view is).env = S.env
  | [], S => by simp [destroyL]
  | .el iid ms kids :: rest, S => by
    simp only [destroyL]
    rw [destroyL_env view rest, destroyL_env view kids, destroyEl_env]
  | .slot _ us :: rest, S => by
    simp only [destroyL]
    rw [destroyL_env view rest, destroyU_env view us]
theorem destroyU_env (view : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F),
    (destroyU S view us).env = S.env
  | [], S => by simp [destroyU]
  | .mk k (.leaving p) g kids :: rest, S => by
    simp only [destroyU]
    rw [destroyU_env view rest, destroyL_env view kids]; rfl
  | .mk k .on g kids :: rest, S => by
    simp only [destroyU]
    rw [destroyU_env view rest, destroyL_env view kids]
end

/-! ## Removal, resumption and the updates of blocks (sec-pausetransitions,
    sec-resumetransitions, sec-updatebranchslot, sec-createeachblock) -/

theorem pauseUnit_env (S : UState F) (grp : Option Nat) (u : IUnit) : (pauseUnit C S grp u).1.env = S.env := by
  obtain ⟨k, st, g, kids⟩ := u
  simp only [pauseUnit]
  rw [foldl_env _ (fun S m => transitionOut_env C S m _)]

theorem resumeUnit_env (S : UState F) (u : IUnit) : (resumeUnit C S u).1.env = S.env := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => rfl
  | leaving p =>
    simp only [resumeUnit]
    rw [foldl_env _ (transitionIn_env C)]; rfl

theorem foldlP_env {β γ : Type} (f : UState F × γ → β → UState F × γ)
    (hf : ∀ acc b, (f acc b).1.env = acc.1.env) : ∀ (l : List β) (acc : UState F × γ),
    (l.foldl f acc).1.env = acc.1.env
  | [], _ => rfl
  | b :: l, acc => by simp only [List.foldl_cons]; rw [foldlP_env f hf l, hf]

theorem slotUpd_env (S : UState F) (want : Option Val)
    (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode)
    (hc : ∀ S k, (create S k).1.env = S.env) (hu : ∀ S ks, (upd S ks).1.env = S.env)
    (us : List IUnit) : (slotUpd C S want create upd us).1.env = S.env := by
  unfold MotionU.slotUpd
  simp only
  rw [foldlP_env]
  · split
    · rfl
    · split
      · rw [foldlP_env]
        intro acc u
        obtain ⟨S1, out⟩ := acc
        simp only
        split
        · split
          · rw [resumeUnit_env]
          · rfl
        · rfl
      · rw [hc]
  · intro acc u
    obtain ⟨S1, out⟩ := acc
    simp only
    split
    · split
      · rw [hu]
      · rfl
    · split
      · rw [pauseUnit_env]
      · rfl


theorem applyAnimation_env (S : UState F) (iid a fromTop toTop : Nat) :
    (applyAnimation C S iid a fromTop toTop).env = S.env := by
  unfold MotionU.applyAnimation
  simp only
  split <;> split <;> simp_all [UState.addLog, MotionU.abortRun, UState.setRun, runTransition_env]

theorem eachUpd_env (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode)
    (hc : ∀ S k, (create S k).1.env = S.env) (hu : ∀ S k ks, (upd S k ks).1.env = S.env)
    (us : List IUnit) : (eachUpd C S anim oldKs ks create upd us).1.env = S.env := by
  unfold MotionU.eachUpd
  simp only
  have hA : ∀ (acc : UState F × List IUnit) (k : Nat),
      (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).1.env = acc.1.env := by
    intro acc k; split
    · rfl
    · rw [hc]
  split
  all_goals first
    | (refine (foldl_env _ ?_ _ _).trans ?_
       · intro S k; simp only; split <;> (try split) <;> (try split) <;> (try split) <;> simp [applyAnimation_env])
    | skip
  all_goals
    refine (foldlP_env _ hA _ _).trans ?_
    simp only
    refine (foldlP_env _ ?_ _ _).trans ?_
    · intro acc u
      obtain ⟨S2, out, res⟩ := acc
      simp only
      split
      · split
        · rw [resumeUnit_env]; split <;> rfl
        · rw [hu]
      · split
        · rw [pauseUnit_env]
        · rfl
    · simp only
      try refine (foldl_env _ ?_ _ _).trans ?_
      all_goals (try intro S u)
      all_goals (try split)
      all_goals (try split)
      all_goals rfl


/-! ## Sweeping, the end of a step, frames and `later` content (sec-outros, sec-flush) -/

mutual
theorem sweepL_env : ∀ (is : List INode) (S : UState F), (sweepL S is).1.env = S.env
  | [], S => by simp [sweepL]
  | .el iid ms kids :: rest, S => by
    simp only [sweepL]
    rw [sweepL_env rest, sweepL_env kids]
  | .slot sc us :: rest, S => by
    simp only [sweepL]
    rw [sweepL_env rest, sweepU_env us us]
theorem sweepU_env (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), (sweepU S all us).1.env = S.env
  | [], S => by simp [sweepU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]
    split
    · rw [sweepU_env all rest, destroyL_env]
    · simp only
      rw [sweepU_env all rest, sweepL_env kids]
end

theorem sweep_env (S : UState F) : (sweep S).env = S.env := by
  unfold MotionU.sweep; simp only; exact sweepL_env _ _

theorem failCheck_env (S : UState F) : (failCheck S).env = S.env := by
  unfold MotionU.failCheck; split
  · simp only; rw [destroyL_env]
  · rfl

theorem settle_env (T : F) : ∀ (fuel : Nat) (S : UState F), (settle C S T fuel).env = S.env
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settle]
    split
    · rfl
    · rw [settle_env T fuel, sweep_env]
      split
      · split
        · rw [startRun_env]
        · rw [finishRun_env]
      · rfl

theorem finish_env (S : UState F) : (finish C S).env = S.env := by
  unfold MotionU.finish; simp only; rw [settle_env, sweep_env, failCheck_env]

theorem stepAt_env (S : UState F) (r : Nat) : (stepAt C S r).env = S.env := by
  unfold stepAt; split
  · split
    · rw [startRun_env]
    · rw [finishRun_env]
  · rfl

theorem settleF_env (T : F) : ∀ (fuel : Nat) (S : UState F), (settleF C S T fuel).env = S.env
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settleF]
    split
    · rfl
    · rw [settleF_env T fuel, sweep_env, stepAt_env]

theorem tickRuns_env (T : F) (S : UState F) : (tickRuns C T S).env = S.env := by
  unfold tickRuns
  apply foldl_env
  intro S r; split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem frameF_env (S : UState F) (T : F) : (frameF C S T).env = S.env := by
  unfold frameF; rw [tickRuns_env]; exact settleF_env C T _ _

theorem frame_env (S : UState F) (T : F) : (frame C S T).env = S.env := by
  unfold MotionU.frame; simp only
  rw [foldl_env]
  · exact settle_env C T _ _
  · intro S r; split
    · split
      · split <;> rfl
      · rfl
    · rfl

/-! ## The failed flag (transition.fn.error)

Only an error thrown by a transition function sets `failed` (`transitionIn`, `transitionOut`);
destruction, the sweep, the processing of due runs and the frames leave it unchanged (`*_fl`). -/

theorem foldl_fl {β : Type} (f : UState F → β → UState F) (hf : ∀ S b, (f S b).failed = S.failed) :
    ∀ (l : List β) (S : UState F), (l.foldl f S).failed = S.failed
  | [], _ => rfl
  | b :: l, S => by simp only [List.foldl_cons]; rw [foldl_fl f hf l, hf]

theorem destroyEl_fl (S : UState F) (view : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    (destroyEl S view iid ms).failed = S.failed := by
  unfold MotionU.destroyEl
  simp only
  have h1 : (ms.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => abortOpt (abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S).failed = S.failed := by
    apply foldl_fl
    intro S m
    simp only [UState.setMgr]
    split
    · rw [abortOpt_failed, abortOpt_failed]
    · rfl
  generalize ms.foldl _ S = S1 at h1
  split <;> split <;> simp_all [UState.addLog, MotionU.abortRun, UState.setRun]

mutual
theorem destroyL_fl (view : List (Nat × Val)) : ∀ (is : List INode) (S : UState F),
    (destroyL S view is).failed = S.failed
  | [], S => by simp [destroyL]
  | .el iid ms kids :: rest, S => by
    simp only [destroyL]
    rw [destroyL_fl view rest, destroyL_fl view kids, destroyEl_fl]
  | .slot _ us :: rest, S => by
    simp only [destroyL]
    rw [destroyL_fl view rest, destroyU_fl view us]
theorem destroyU_fl (view : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F),
    (destroyU S view us).failed = S.failed
  | [], S => by simp [destroyU]
  | .mk k (.leaving p) g kids :: rest, S => by
    simp only [destroyU]
    rw [destroyU_fl view rest, destroyL_fl view kids]; rfl
  | .mk k .on g kids :: rest, S => by
    simp only [destroyU]
    rw [destroyU_fl view rest, destroyL_fl view kids]
end

mutual
theorem sweepL_fl : ∀ (is : List INode) (S : UState F), (sweepL S is).1.failed = S.failed
  | [], S => by simp [sweepL]
  | .el iid ms kids :: rest, S => by
    simp only [sweepL]
    rw [sweepL_fl rest, sweepL_fl kids]
  | .slot sc us :: rest, S => by
    simp only [sweepL]
    rw [sweepL_fl rest, sweepU_fl us us]
theorem sweepU_fl (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), (sweepU S all us).1.failed = S.failed
  | [], S => by simp [sweepU]
  | .mk k st g kids :: rest, S => by
    simp only [sweepU]
    split
    · rw [sweepU_fl all rest, destroyL_fl]
    · simp only
      rw [sweepU_fl all rest, sweepL_fl kids]
end

theorem sweep_fl (S : UState F) : (sweep S).failed = S.failed := by
  unfold MotionU.sweep; simp only; exact sweepL_fl _ _

theorem failCheck_fl (S : UState F) : (failCheck S).failed = S.failed := by
  unfold MotionU.failCheck; split
  · simp only; rw [destroyL_fl]
  · rfl

theorem settle_fl (T : F) : ∀ (fuel : Nat) (S : UState F), (settle C S T fuel).failed = S.failed
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settle]
    split
    · rfl
    · rw [settle_fl T fuel, sweep_fl]
      split
      · split
        · rw [startRun_failed]
        · rw [finishRun_failed]
      · rfl

theorem finish_fl (S : UState F) : (finish C S).failed = S.failed := by
  unfold MotionU.finish; simp only; rw [settle_fl, sweep_fl, failCheck_fl]

theorem stepAt_fl (S : UState F) (r : Nat) : (stepAt C S r).failed = S.failed := by
  unfold stepAt; split
  · split
    · rw [startRun_failed]
    · rw [finishRun_failed]
  · rfl

theorem settleF_fl (T : F) : ∀ (fuel : Nat) (S : UState F), (settleF C S T fuel).failed = S.failed
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settleF]
    split
    · rfl
    · rw [settleF_fl T fuel, sweep_fl, stepAt_fl]

theorem tickRuns_fl (T : F) (S : UState F) : (tickRuns C T S).failed = S.failed := by
  unfold tickRuns
  apply foldl_fl
  intro S r; split
  · split
    · split <;> rfl
    · rfl
  · rfl

theorem frameF_fl (S : UState F) (T : F) : (frameF C S T).failed = S.failed := by
  unfold frameF; rw [tickRuns_fl]; exact settleF_fl C T _ _


end Doc
end MotionU
end SvelteRender
