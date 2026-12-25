/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: flushes and animation frames keep the invariant.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions05Ops

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions05

open Lean.Grind
open SvelteRender.Motion (Config Timing startTiming keyframeProgress)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend UFn truthy Phase)
open SvelteRender.MotionU.Rows091321 (tgt progR)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

/-- RunTransition for the manager `m`, after steps that only aborted runs, and the new run of the manager. -/
theorem runMgr_ok {S S1 : St F} {m : Nat} {x : UMgr} (hx : S.u.mgrs[m]? = some x) (hq : Q none S.u S1.u)
    (hl : S1.log = S.log) (hs : S1.step = S.step) (ht : S1.tasks = S.tasks) (c : Nat) (d b : Bool) (pend : Option Nat)
    {r : Nat} (hr : r = S1.u.runs.length) {cp : Option Nat} {f : UMgr → UMgr}
    (hcf : cp = (if b then x.outroRun else x.introRun) ∧
      f = fun y => if b then { y with introRun := some r } else { y with outroRun := some r }) :
    Ok C S { runTransition C S1 x.el (some m) c d b cp pend with
      u := (runTransition C S1 x.el (some m) c d b cp pend).u.setMgr m f } := by
  obtain ⟨hcf1, hcf2⟩ := hcf
  subst hcf1; subst hcf2; subst hr
  intro h
  obtain ⟨h1, e1⟩ := Ok.u (C := C) hq hl hs ht h
  have hcp : ∀ q, (if b then x.outroRun else x.introRun) = some q → ∃ w, S1.u.runs[q]? = some w ∧ w.el = x.el ∧
      w.mgr = some m ∧ (some m).isSome = true ∧ w.intro = !b := by
    intro q hq'
    have : ∃ w, S.u.runs[q]? = some w ∧ w.el = x.el ∧ w.mgr = some m ∧ w.intro = !b := by
      cases b
      · exact h.mi m x q hx hq'
      · exact h.mo m x q hx hq'
    obtain ⟨w, hw, a1, a2, a3⟩ := this
    obtain ⟨w', hw', hi, -⟩ := hq.fwd hw
    exact ⟨w', hw', by rw [hi.1, a1], by rw [hi.2.1, a2], rfl, by rw [hi.2.2.1, a3]⟩
  obtain ⟨h2, e2, hw⟩ := runTransition_ok h1 x.el (some m) c d b _ pend hcp
  generalize runTransition C S1 x.el (some m) c d b (if b then x.outroRun else x.introRun) pend = S2 at h2 e2 hw ⊢
  have e3 := e1.trans e2
  refine ⟨h2.setMgr m _ b x.el hw (fun y hy => ?_), e3.trans (Ext.of_mgr ?_)⟩
  · obtain ⟨y', hy', e⟩ := e3.mg m x hx
    rw [hy] at hy'; cases hy'; exact e
  · intro y; cases b <;> rfl

theorem transitionIn_ok (S : St F) (m : Nat) : Ok C S (transitionIn C S m) := by
  unfold transitionIn
  split
  · exact .refl _
  · simp only [UState.mgr?]
    cases hx : S.u.mgrs[m]? with
    | none => exact .refl _
    | some x =>
      dsimp only
      split
      · split
        · rename_i r _
          have h1 : Ok C S { S with u := MotionU.abortRun { S.u with inert := S.u.inert.filter (· != x.el) } r } :=
            .u ((Q.of_eq (u := S.u) (u' := { S.u with inert := S.u.inert.filter (· != x.el) }) rfl rfl rfl).trans (q_abortRun _ r)) rfl rfl rfl
          exact h1.trans (resetRun_ok _ r (abortRun_get _ r))
        · exact .u (.of_eq rfl rfl rfl) rfl rfl rfl
      · have hq : Q none S.u (if (!x.dir.isOut) = true then
            MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }) := by
          split
          · exact (Q.of_eq (u := S.u) (u' := { S.u with inert := S.u.inert.filter (· != x.el) }) rfl rfl rfl).trans (q_abortOpt _ _)
          · exact .of_eq rfl rfl rfl
        generalize (if (!x.dir.isOut) = true then
            MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }) = u1 at hq
        have hg := hq.trans (q_getConfig C u1 m)
        split
        · exact .u (hg.trans (.of_eq rfl rfl rfl)) rfl rfl rfl
        · rename_i cd _
          exact runMgr_ok (S1 := { S with u := (MotionU.getConfig C.u u1 m).1 }) hx hg rfl rfl rfl cd.1 cd.2 true none
            (congrArg List.length (MotionU.Rows091321.getConfig_runs u1 m).symm) ⟨rfl, rfl⟩

theorem transitionOut_ok (p : Nat) (S : St F) (m : Nat) : Ok C S (transitionOut C p S m) := by
  unfold transitionOut
  split
  · exact .refl _
  · simp only [UState.mgr?]
    cases hx : S.u.mgrs[m]? with
    | none => exact .refl _
    | some x =>
      dsimp only
      split
      · exact .u ((q_decr _ p).trans (q_setMgr _ m _ (fun _ => ⟨rfl, .inr rfl, rfl⟩))) rfl rfl rfl
      · have hq : Q none S.u { S.u with inert := x.el :: S.u.inert.filter (· != x.el) } := .of_eq rfl rfl rfl
        have hz : S.u.runs.length = ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F).runs.length := rfl
        rw [hz]
        generalize ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u1 at hq
        have hg := hq.trans (q_getConfig C u1 m)
        split
        · exact .u (hg.trans (.of_eq rfl rfl rfl)) rfl rfl rfl
        · rename_i cd _
          exact runMgr_ok (S1 := { S with u := (MotionU.getConfig C.u u1 m).1 }) hx hg rfl rfl rfl cd.1 cd.2 false (some p)
            (congrArg List.length (MotionU.Rows091321.getConfig_runs u1 m).symm) ⟨rfl, rfl⟩

theorem applyAnimation_ok (S : St F) (iid a f t : Nat) : Ok C S (applyAnimation C S iid a f t) := by
  unfold applyAnimation
  have h1 : Ok C S { S with u := stopAnim S.u iid } := .u (q_stopAnim _ _) rfl rfl rfl
  dsimp only
  split
  · exact h1
  · refine h1.trans (Ok.trans (S2 := runTransition C { S with u := stopAnim S.u iid } iid none a false true none none)
      (fun h => ?_) (.u (.of_eq rfl rfl rfl) rfl rfl rfl))
    obtain ⟨h2, e2, -⟩ := runTransition_ok h iid none a false true none none (fun q e => by cases e)
    exact ⟨h2, e2⟩

/-! ## Units and blocks -/

theorem foldl_ok {β : Type} (f : St F → β → St F) (hf : ∀ S b, Ok C S (f S b)) :
    ∀ (l : List β) (S : St F), Ok C S (l.foldl f S)
  | [], S => .refl S
  | b :: l, S => (hf S b).trans (foldl_ok f hf l _)

theorem create_ok (S : St F) (inn : Option Bool) (path : List Nat) (kids : List UNode) :
    Ok C S (create C S inn path kids).1 := .u (q_instL C _ _ _ _) rfl rfl rfl

theorem pauseUnit_ok (grp : Option Nat) (S : St F) (u : IUnit) : Ok C S (pauseUnit C grp S u).1 := by
  cases u with
  | mk k st g kids =>
    simp only [pauseUnit]
    exact (Ok.u (S := S) (S' := { S with u := { S.u with pends := S.u.pends ++ [⟨(MotionU.tOfL S.u true kids).length, true,
      (MotionU.tOfL S.u true kids).isEmpty, S.u.view⟩] } }) (.of_eq rfl rfl rfl) rfl rfl rfl).trans
      (foldl_ok _ (transitionOut_ok _) _ _)

theorem resumeUnit_ok (S : St F) (u : IUnit) : Ok C S (resumeUnit C S u).1 := by
  cases u with
  | mk k st g kids =>
    cases st with
    | on => exact .refl _
    | leaving p =>
      simp only [resumeUnit]
      exact (Ok.u (S := S) (S' := { S with u := S.u.setPend p (fun x => { x with live := false }) }) (.of_eq rfl rfl rfl) rfl rfl rfl).trans
        (foldl_ok _ transitionIn_ok _ _)

theorem mapU_ok (f : St F → IUnit → St F × IUnit) (hf : ∀ S u, Ok C S (f S u).1) :
    ∀ (us : List IUnit) (S : St F), Ok C S (mapU f S us).1
  | [], S => .refl S
  | u :: us, S => by simp only [mapU]; exact (hf S u).trans (mapU_ok f hf us _)

theorem addU_ok (cr : St F → Val → St F × List INode) (hc : ∀ S k, Ok C S (cr S k).1) :
    ∀ (ks : List Val) (us : List IUnit) (S : St F), Ok C S (addU cr S us ks).1
  | [], us, S => .refl S
  | k :: ks, us, S => by
    simp only [addU]
    split
    · exact addU_ok cr hc ks us S
    · exact (hc S k).trans (addU_ok cr hc ks _ _)

theorem blockUpd_ok (S : St F) (want : List Val) (grp : Option Nat) (cr : St F → Val → St F × List INode)
    (upd : St F → Val → List INode → St F × List INode) (us : List IUnit) (hc : ∀ S k, Ok C S (cr S k).1)
    (hu : ∀ S k ks, Ok C S (upd S k ks).1) : Ok C S (blockUpd C S want grp cr upd us).1 := by
  unfold blockUpd
  refine .trans (.trans (.trans (mapU_ok _ (fun S u => ?_) us S) (mapU_ok _ (fun S u => ?_) _ _))
    (mapU_ok _ (fun S u => ?_) _ _)) (addU_ok cr hc _ _ _)
  · split
    · exact resumeUnit_ok S u
    · exact .refl S
  · split
    · exact .refl S
    · split
      · exact pauseUnit_ok grp S u
      · exact .refl S
  · split
    · exact hu S u.key u.kids
    · exact .refl S

theorem animateItems_ok (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) :
    Ok C S (animateItems C S a old ks us) := by
  unfold animateItems
  refine foldl_ok _ (fun S k => ?_) _ _
  split
  · split
    · split
      · exact applyAnimation_ok _ _ _ _ _
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem updL_ok : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : St F), Ok C S (updL C S path ns is).1
  | [], path, is, S => by simp only [updL]; exact .refl S
  | .el _ _ _ _ kidsT :: restT, path, .el iid ms kids :: rest, S => by
    simp only [updL]
    exact (updL_ok kidsT path kids S).trans (updL_ok restT path rest _)
  | .ifb _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    exact (blockUpd_ok S _ _ _ _ us (fun S _ => create_ok S _ _ _) (fun S _ ks => updL_ok kidsT _ ks S)).trans
      (updL_ok restT path rest _)
  | .keyb _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    exact (blockUpd_ok S _ _ _ _ us (fun S _ => create_ok S _ _ _) (fun S _ ks => updL_ok kidsT _ ks S)).trans
      (updL_ok restT path rest _)
  | .each _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    refine .trans ?_ (updL_ok restT path rest _)
    have h1 : Ok C S { S with u := { S.u with ngroups := S.u.ngroups + 1 } } := .u (.of_eq rfl rfl rfl) rfl rfl rfl
    have h2 := h1.trans (blockUpd_ok _ ((S.u.var v).map (fun k => [k])) (some S.u.ngroups) _ _ us
      (fun S k => create_ok S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL_ok kidsT (path ++ [k.headD 0]) ks S))
    split
    · exact h2.trans (animateItems_ok _ _ _ _ _)
    · exact h2
  | .dyn _ _ _ _ _ :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .later _ :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .nested :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .el _ _ _ _ _ :: restT, path, .slot _ _ :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .ifb _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .keyb _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | .each _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_ok restT path rest S
  | _ :: _, path, [], S => by simp only [updL]; exact .refl S

theorem runEffs_ok (S : St F) : Ok C S (runEffs C S) := by
  unfold runEffs
  exact (Ok.u (S := S) (S' := { S with effs := [] }) (.refl _ _) rfl rfl rfl).trans (foldl_ok _ transitionIn_ok _ _)

/-! ## The fake clock -/

theorem stepAt_u (S : St F) (r : Nat) : (stepAt C S r).u = MotionU.Rows091321.stepAt C.u S.u r := by
  unfold stepAt MotionU.Rows091321.stepAt
  cases hx : S.u.run? r with
  | none => rfl
  | some x =>
    cases hp : x.phase <;> simp only [startRun, finishRun, hx, hp]

/-- The runs, managers and elements during `settle` are those of `Rows091321.settleF`. -/
theorem settle_u (T : F) : ∀ (fuel : Nat) (S : St F),
    (settle C S T fuel).u = MotionU.Rows091321.settleF C.u S.u T fuel
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settle, MotionU.Rows091321.settleF]
    cases hn : MotionU.nextDue S.u T with
    | none => rfl
    | some q => simp only; rw [settle_u T fuel, stepAt_u]

/-- After `settle` no run is due at or before `T` (sec-runtransition step 6.a.iii, sec-startrun step 10). -/
theorem settle_done (T : F) (S : St F) : MotionU.nextDue (settle C S T (MotionU.fuelOf S.u)).u T = none := by
  rw [settle_u]
  exact (MotionU.Rows091321.settleF_done C.u T _ S.u (MotionU.Rows091321.mu_lt_fuelOf S.u)).1

/-- **Processing the due runs keeps the invariant** (sec-runtransition step 6.a.iii, sec-startrun step 10). -/
theorem settle_ok (T : F) : ∀ (fuel : Nat) (S : St F), S.u.now = T → I C S [] none →
    I C (settle C S T fuel) [] none ∧ Ext S (settle C S T fuel)
  | 0, S, _, h => ⟨h, .refl S⟩
  | fuel + 1, S, hT, h => by
    simp only [settle]
    split
    · exact ⟨h, .refl S⟩
    · rename_i r d hn
      obtain ⟨hdT, ⟨x, hx, hab, hdue⟩, -⟩ := MotionU.Rows091321.nextDue_min S.u T hn
      obtain ⟨h1, e1⟩ := h.quiet (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } })
        (.of_eq hT.symm rfl rfl) rfl rfl
      generalize hS1 : ({ S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } : St F) = S1 at h1 e1
      have hx1 : S1.u.runs[r]? = some x := by rw [← hS1]; exact hx
      have hn1 : S1.u.now = T := by rw [← hS1]
      have h2 : I C (stepAt C S1 r) [] none ∧ Ext S1 (stepAt C S1 r) := by
        unfold stepAt
        simp only [UState.run?, hx1]
        rcases hdue with hp | ⟨tm, hp, he⟩
        · rw [hp]
          dsimp only
          refine startRun_ok h1 hx1 hp (by rw [hn1]; exact hdT) hab (fun hi => ?_) (by simp) (by simp) (by simp) (.inl rfl)
            (fun c hc w hw => ?_)
          rotate_right
          · obtain ⟨-, w0, hw0, -, -, -, -, f⟩ := h1.cp r x c hx1 hc
            rw [hw] at hw0; cases hw0
            rcases f with f | ⟨-, -, f | ⟨-, f | f⟩⟩
            · exact f
            · rw [hab] at f; cases f
            · cases f
            · cases f
          rcases h1.im r x d (by simp) hx1 hi hp with ⟨t, ht, -⟩ | ⟨ha, -⟩
          · cases ht
          · rw [hab] at ha; cases ha
        · rw [hp]
          dsimp only
          exact finishRun_ok h1 hx1 hp (by rw [hn1, he]; exact hdT) hab
      obtain ⟨h2, e2⟩ := h2
      obtain ⟨h3, e3⟩ := h2.quiet (S' := { stepAt C S1 r with u := MotionU.sweep (stepAt C S1 r).u }) (q_sweep _) rfl rfl
      obtain ⟨h4, e4⟩ := settle_ok T fuel _ (by rw [e3.now, e2.now, hn1]) h3
      exact ⟨h4, ((e1.trans e2).trans e3).trans e4⟩

theorem stepAt_tasks (S : St F) (r : Nat) : (stepAt C S r).tasks = S.tasks := by
  unfold stepAt startRun finishRun
  repeat' split
  all_goals rfl

theorem settle_tasks (T : F) : ∀ (fuel : Nat) (S : St F), (settle C S T fuel).tasks = S.tasks
  | 0, S => rfl
  | fuel + 1, S => by
    simp only [settle]
    split
    · rfl
    · rw [settle_tasks T fuel]; exact stepAt_tasks _ _

theorem settle_now {S : St F} (h : I C S [] none) (ht : S.tasks = []) :
    I C (settle C S S.u.now (MotionU.fuelOf S.u)) [] none ∧ Ext S (settle C S S.u.now (MotionU.fuelOf S.u)) ∧
      MotionU.nextDue (settle C S S.u.now (MotionU.fuelOf S.u)).u S.u.now = none ∧
      (settle C S S.u.now (MotionU.fuelOf S.u)).tasks = [] := by
  obtain ⟨h4, e4⟩ := settle_ok S.u.now (MotionU.fuelOf S.u) S rfl h
  exact ⟨h4, e4, settle_done _ S, by rw [settle_tasks, ht]⟩

/-- **The end of a flush keeps the invariant**, and leaves no task and no run that is due. -/
theorem finish_ok {S : St F} (h : I C S S.tasks none) : I C (finish C S) [] none ∧ Ext S (finish C S) ∧
    MotionU.nextDue (finish C S).u S.u.now = none ∧ (finish C S).tasks = [] := by
  unfold finish
  dsimp only
  have h1 : Ok C S { runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } :=
    (runEffs_ok S).trans (.u ((q_failCheck _).trans (q_sweep _)) rfl rfl rfl)
  generalize ({ runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } : St F) = S1 at h1
  obtain ⟨h1, e1⟩ := h1 h
  obtain ⟨h2, e2⟩ := drain_ok h1
  obtain ⟨h3, e3⟩ := h2.quiet (S' := { drain C S1 with u := MotionU.sweep (drain C S1).u }) (q_sweep _) rfl rfl
  have e := (e1.trans e2).trans e3
  obtain ⟨h4, e4, hd, ht⟩ := settle_now h3 (drain_tasks S1)
  exact ⟨h4, e.trans e4, by rw [← e.now]; exact hd, ht⟩

end SvelteRender.Pkg13Transitions05
