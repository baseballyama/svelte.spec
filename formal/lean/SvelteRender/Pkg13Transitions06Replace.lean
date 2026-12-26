/-
  Annex D.6 (SvelteRender), work package 13-transitions-06: a run is deactivated only by a run that replaces it
  (sec-runtransition step 3, sec-deactivaterun). It follows that an intro that has finished gives styles only while an
  outro that replaces it waits (transition.run.fill), and that the styles of a run end when the run that replaces it
  starts (transition.run.intro-initial-state).

  The proof follows `sig`, the counterpart and [[OnFinish]] flag of each run: every function of the machine keeps it,
  except RunTransition, which adds a run, and DeactivateRun, whose run is the counterpart of a run in the list.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions06Reqs

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender.Pkg13Transitions06

open Lean.Grind
open SvelteRender.Motion (Config Timing)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend Phase)
open SvelteRender.Pkg13Transitions05

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : Ctx F}

/-! ## The counterparts and flags of the runs -/

/-- The counterpart of each run, and whether the run has not been deactivated. -/
def sig (u : UState F) : List (Option Nat × Bool) := u.runs.map (fun x => (x.cp, x.active))

/-- Every deactivated run is the counterpart of a run. -/
def Rep (l : List (Option Nat × Bool)) : Prop := ∀ (i : Nat) (c : Option Nat), l[i]? = some (c, false) → ∃ p ∈ l, p.1 = some i

theorem sig_runs {u u' : UState F} (h : u'.runs = u.runs) : sig u' = sig u := by unfold sig; rw [h]

theorem map_modify_same {α β : Type} {g : α → β} {f : α → α} (hf : ∀ x, g (f x) = g x) (l : List α) (r : Nat) :
    (l.modify r f).map g = l.map g := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_modify]
  split
  · cases l[i]? <;> simp [hf]
  · cases l[i]? <;> simp

theorem sig_setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, (f x).cp = x.cp ∧ (f x).active = x.active) :
    sig (u.setRun r f) = sig u :=
  map_modify_same (g := fun x : URun F => (x.cp, x.active)) (fun x => by rw [(hf x).1, (hf x).2]) u.runs r

theorem sig_setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) : sig (u.setMgr m f) = sig u := sig_runs rfl

theorem sig_abort (u : UState F) (r : Nat) : sig (MotionU.abortRun u r) = sig u := sig_setRun u r _ (fun _ => ⟨rfl, rfl⟩)

theorem sig_abortOpt (u : UState F) (o : Option Nat) : sig (MotionU.abortOpt u o) = sig u := by
  cases o with
  | none => rfl
  | some r => exact sig_abort u r

theorem sig_stopAnim (u : UState F) (iid : Nat) : sig (stopAnim u iid) = sig u := by
  unfold stopAnim; split
  · exact sig_abort u _
  · rfl

theorem sig_decr (u : UState F) (p : Nat) : sig (MotionU.decr u p) = sig u := sig_runs (MotionU.Live.decr_runs u p)

theorem sig_config (u : UState F) (m : Nat) : sig (MotionU.getConfig C.u u m).1 = sig u :=
  sig_runs (MotionU.Rows091321.getConfig_runs u m)

theorem sig_finish (u : UState F) (r : Nat) : sig (MotionU.finishRun C.u u r) = sig u := by
  unfold MotionU.finishRun
  cases hx : u.run? r with
  | none => rfl
  | some x =>
    dsimp only
    have h1 : sig (u.setRun r (fun x => { x with phase := .fin })) = sig u := sig_setRun u r _ (fun _ => ⟨rfl, rfl⟩)
    generalize (u.setRun r (fun x => { x with phase := .fin })) = u1 at h1
    have h2 : sig (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = sig u := by
      split <;> exact h1
    generalize (if (C.u.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2
    rw [← h2]
    split
    · rfl
    · split
      · exact sig_abort u2 r
      · split
        · rw [sig_setMgr]
          split
          · rw [sig_abortOpt]; rfl
          · rfl
        · split
          · rw [sig_decr]; rfl
          · rfl

theorem sig_start (u : UState F) (r : Nat) : sig (MotionU.startRun C.u u r) = sig u := by
  unfold MotionU.startRun
  cases hx : u.run? r with
  | none => rfl
  | some x =>
    dsimp only
    have h1 : sig (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) = sig u := by
      split <;> rfl
    generalize (if x.mgr.isSome then ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).addLog x.el
        (.event (if x.intro then "introstart" else "outrostart")) else { u with starts := u.starts ++ [(x.el, u.now)] }) = u1 at h1
    generalize SvelteRender.Motion.startTiming (C.u.cfg x.cfg) _ _ _ = tm
    split
    · rw [sig_finish, sig_setRun, sig_abortOpt, h1]; exact fun _ => ⟨rfl, rfl⟩
    · rw [sig_setRun, sig_abortOpt, h1]; exact fun _ => ⟨rfl, rfl⟩

theorem sig_stopFold : ∀ (l : List Nat) (u : UState F), sig (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) u) = sig u
  | [], u => rfl
  | m :: l, u => by
    simp only [List.foldl_cons]
    rw [sig_stopFold l, sig_setMgr]
    split
    · rw [sig_abortOpt, sig_abortOpt]
    · rfl

theorem sig_destroyEl (u : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    sig (MotionU.destroyEl u v iid ms) = sig u := by
  rw [MotionU.Live.destroyEl_eq]
  refine Eq.trans ?_ (sig_stopFold ms u)
  generalize ms.foldl _ u = X
  refine Eq.trans (b := sig (MotionU.Live.dAnim X iid)) ?_ ?_
  · refine Eq.trans (b := sig (MotionU.Live.dTd (MotionU.Live.dAnim X iid) v iid)) (sig_runs rfl) ?_
    unfold MotionU.Live.dTd; split <;> rfl
  · unfold MotionU.Live.dAnim; split
    · exact sig_abort _ _
    · rfl

mutual
theorem sig_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (u : UState F), sig (MotionU.destroyL u v ns) = sig u
  | [], u => by simp only [MotionU.destroyL]
  | .el iid ms kids :: rest, u => by
    simp only [MotionU.destroyL]; rw [sig_destroyL v rest, sig_destroyL v kids, sig_destroyEl]
  | .slot _ us :: rest, u => by
    simp only [MotionU.destroyL]; rw [sig_destroyL v rest, sig_destroyU v us]
theorem sig_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (u : UState F), sig (MotionU.destroyU u v us) = sig u
  | [], u => by simp only [MotionU.destroyU]
  | .mk k st g kids :: rest, u => by
    cases st with
    | leaving p => simp only [MotionU.destroyU]; rw [sig_destroyU v rest, sig_destroyL v kids]; exact sig_runs rfl
    | on => simp only [MotionU.destroyU]; rw [sig_destroyU v rest, sig_destroyL v kids]
end

mutual
theorem sig_sweepL : ∀ (ns : List INode) (u : UState F), sig (MotionU.sweepL u ns).1 = sig u
  | [], u => by simp only [MotionU.sweepL]
  | .el iid ms kids :: rest, u => by
    simp only [MotionU.sweepL]; rw [sig_sweepL rest, sig_sweepL kids]
  | .slot sc us :: rest, u => by
    simp only [MotionU.sweepL]; rw [sig_sweepL rest, sig_sweepU us us]
theorem sig_sweepU (all : List IUnit) : ∀ (us : List IUnit) (u : UState F), sig (MotionU.sweepU u all us).1 = sig u
  | [], u => by simp only [MotionU.sweepU]
  | .mk k st g kids :: rest, u => by
    simp only [MotionU.sweepU]
    split
    · rw [sig_sweepU all rest, sig_destroyL]
    · dsimp only; rw [sig_sweepU all rest, sig_sweepL kids]
end

theorem sig_sweep (u : UState F) : sig (MotionU.sweep u) = sig u := by
  unfold MotionU.sweep; exact (sig_runs rfl).trans (sig_sweepL u.tree u)

theorem sig_failCheck (u : UState F) : sig (MotionU.failCheck u) = sig u := by
  unfold MotionU.failCheck; split
  · exact (sig_runs rfl).trans (sig_destroyL u.view u.tree u)
  · rfl

/-! ## RunTransition -/

theorem Rep.deact {u : UState F} (h : Rep (sig u)) (cp : Option Nat) (hc : ∀ q, cp = some q → ∃ p ∈ sig u, p.1 = some q) :
    Rep (sig (deactCp u cp)) := by
  cases cp with
  | none => exact h
  | some q =>
    have hs : sig (deactCp u (some q)) = (sig u).modify q (fun p => (p.1, false)) := by
      apply List.ext_getElem?
      intro i
      simp only [sig, deactCp, UState.setRun, List.getElem?_map, List.getElem?_modify]
      split <;> cases u.runs[i]? <;> simp
    have mem : ∀ p ∈ sig u, ∃ p' ∈ (sig u).modify q (fun p => (p.1, false)), p'.1 = p.1 := by
      intro p hp
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
      by_cases e : q = j
      · exact ⟨(p.1, false), List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_modify, hj]; simp [e]⟩, rfl⟩
      · exact ⟨p, List.mem_iff_getElem?.mpr ⟨j, by rw [List.getElem?_modify, hj]; simp [e]⟩, rfl⟩
    rw [hs]
    intro i c hi
    have : ∃ p ∈ sig u, p.1 = some i := by
      by_cases e : q = i
      · rw [← e]; exact hc q rfl
      · rw [List.getElem?_modify] at hi
        refine h i c ?_
        cases hx : (sig u)[i]? with
        | none => rw [hx] at hi; simp at hi
        | some y => rw [hx] at hi; simpa [e] using hi
    obtain ⟨p, hp, h1⟩ := this
    obtain ⟨p', h2, h3⟩ := mem p hp
    exact ⟨p', h2, h3.trans h1⟩

theorem Rep.push {l : List (Option Nat × Bool)} (h : Rep l) (cp : Option Nat) : Rep (l ++ [(cp, true)]) := by
  intro i c hi
  rcases Nat.lt_or_ge i l.length with hl | hl
  · rw [List.getElem?_append_left hl] at hi
    obtain ⟨p, hp, h1⟩ := h i c hi
    exact ⟨p, List.mem_append_left _ hp, h1⟩
  · rw [List.getElem?_append_right hl] at hi
    have := List.mem_of_getElem? hi
    simp at this

/-- The step keeps the property. -/
def Kp (S S' : St F) : Prop := Rep (sig S.u) → Rep (sig S'.u)

theorem Kp.refl (S : St F) : Kp S S := id
theorem Kp.trans {S1 S2 S3 : St F} (h1 : Kp S1 S2) (h2 : Kp S2 S3) : Kp S1 S3 := fun h => h2 (h1 h)
theorem Kp.u {S S' : St F} (h : sig S'.u = sig S.u) : Kp S S' := fun h' => by rw [h]; exact h'

theorem startRun_kp (S : St F) (r : Nat) : Kp S (startRun C S r) := by
  unfold startRun; split
  · exact .refl S
  · exact .u (sig_start S.u r)

theorem finishRun_kp (S : St F) (r : Nat) : Kp S (finishRun C S r) := by
  unfold finishRun; split
  · exact .refl S
  · exact .u (sig_finish S.u r)

theorem launch_kp (S : St F) (r : Nat) : Kp S (launch C S r) := by
  unfold launch; split
  · exact .refl S
  · split
    · exact startRun_kp S r
    · exact .refl S

theorem pushRun_kp (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) :
    Kp S (pushRun C S el m c d intro cp pend) := by
  intro h
  unfold pushRun
  dsimp only
  generalize hu : ({ S.u with runs := S.u.runs ++ [⟨el, m, intro, c, cp, .wait (S.u.now + (C.cfg c).delay), true, false, false, pend⟩] } : UState F) = u
  have e : sig u = sig S.u ++ [(cp, true)] := by rw [← hu]; simp [sig]
  have h1 : Rep (sig u) := by rw [e]; exact h.push cp
  split
  · exact h1
  · exact h1.deact cp (fun q hq => ⟨(cp, true), by rw [e]; simp, hq⟩)

theorem runTransition_kp (S : St F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) :
    Kp S (runTransition C S el m c d intro cp pend) := by
  unfold runTransition
  dsimp only
  split
  · exact pushRun_kp S el m c d intro cp pend
  · exact (pushRun_kp S el m c d intro cp pend).trans (launch_kp _ _)

theorem doTask_kp (S : St F) (t : Task) : Kp S (doTask C S t) := by
  unfold doTask
  split
  · exact .refl S
  · rename_i x hx
    split
    · exact .refl S
    · split
      · refine Kp.trans (S2 := { S with u := deactCp S.u x.cp }) (fun h => h.deact x.cp (fun q hq => ?_)) (launch_kp _ _)
        exact ⟨(x.cp, x.active), List.mem_map.mpr ⟨x, List.mem_of_getElem? hx, rfl⟩, hq⟩
      · split
        · exact .u (sig_setRun S.u _ _ (fun _ => ⟨rfl, rfl⟩))
        · exact .refl S

theorem foldl_kp {β : Type} (f : St F → β → St F) (hf : ∀ S b, Kp S (f S b)) : ∀ (l : List β) (S : St F), Kp S (l.foldl f S)
  | [], S => .refl S
  | b :: l, S => (hf S b).trans (foldl_kp f hf l _)

theorem drain_kp (S : St F) : Kp S (drain C S) := by
  have h1 : ∀ S : St F, Kp S (drain1 C S) := fun S =>
    (Kp.u (S := S) (S' := { S with tasks := [] }) rfl).trans (foldl_kp _ doTask_kp _ _)
  exact (h1 S).trans (h1 _)

/-! ## TransitionIn, TransitionOut and ApplyAnimation -/

theorem resetRun_kp (S : St F) (r : Nat) : Kp S (resetRun C S r) := by
  unfold resetRun; split
  · split
    · exact .u rfl
    · exact .refl S
  · exact .refl S

theorem transitionIn_kp (S : St F) (m : Nat) : Kp S (transitionIn C S m) := by
  unfold transitionIn
  split
  · exact .refl S
  · cases S.u.mgr? m with
    | none => exact .refl S
    | some x =>
      dsimp only
      split
      · split
        · rename_i r _
          exact (Kp.u (S := S) (S' := { S with u := MotionU.abortRun { S.u with inert := S.u.inert.filter (· != x.el) } r }) (sig_abort _ r)).trans
            (resetRun_kp _ r)
        · exact .u rfl
      · have hs : sig (if (!x.dir.isOut) = true then
            MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }) = sig S.u := by
          split
          · exact sig_abortOpt _ _
          · rfl
        generalize (if (!x.dir.isOut) = true then
            MotionU.abortOpt { S.u with inert := S.u.inert.filter (· != x.el) } x.introRun
            else { S.u with inert := S.u.inert.filter (· != x.el) }) = u1 at hs
        have hg := (sig_config (C := C) u1 m).trans hs
        split
        · exact .u hg
        · exact ((Kp.u (S := S) (S' := { S with u := (MotionU.getConfig C.u u1 m).1 }) hg).trans (runTransition_kp _ _ _ _ _ _ _ _)).trans
            (.u (sig_setMgr _ _ _))

theorem transitionOut_kp (p : Nat) (S : St F) (m : Nat) : Kp S (transitionOut C p S m) := by
  unfold transitionOut
  split
  · exact .refl S
  · cases S.u.mgr? m with
    | none => exact .refl S
    | some x =>
      dsimp only
      split
      · exact .u ((sig_setMgr _ _ _).trans (sig_decr _ p))
      · have hs : sig ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = sig S.u := rfl
        generalize ({ S.u with inert := x.el :: S.u.inert.filter (· != x.el) } : UState F) = u1 at hs
        have hg := (sig_config (C := C) u1 m).trans hs
        split
        · exact .u hg
        · exact ((Kp.u (S := S) (S' := { S with u := (MotionU.getConfig C.u u1 m).1 }) hg).trans (runTransition_kp _ _ _ _ _ _ _ _)).trans
            (.u (sig_setMgr _ _ _))

theorem applyAnimation_kp (S : St F) (iid a f t : Nat) : Kp S (applyAnimation C S iid a f t) := by
  unfold applyAnimation
  have h1 : Kp S { S with u := stopAnim S.u iid } := .u (sig_stopAnim _ _)
  dsimp only
  split
  · exact h1
  · exact (h1.trans (runTransition_kp _ _ _ _ _ _ _ _)).trans (.u rfl)

/-! ## Units, blocks, flushes and frames -/

theorem create_kp (S : St F) (inn : Option Bool) (path : List Nat) (kids : List UNode) : Kp S (create C S inn path kids).1 :=
  .u (sig_runs (MotionU.Live.inst_facts (C := C.u) kids inn path S.u).1.r)

theorem pauseUnit_kp (grp : Option Nat) (S : St F) (u : IUnit) : Kp S (pauseUnit C grp S u).1 := by
  cases u with
  | mk k st g kids =>
    simp only [pauseUnit]
    exact (Kp.u (S := S) (S' := { S with u := { S.u with pends := S.u.pends ++ [⟨(MotionU.tOfL S.u true kids).length, true,
      (MotionU.tOfL S.u true kids).isEmpty, S.u.view⟩] } }) rfl).trans (foldl_kp _ (transitionOut_kp _) _ _)

theorem resumeUnit_kp (S : St F) (u : IUnit) : Kp S (resumeUnit C S u).1 := by
  cases u with
  | mk k st g kids =>
    cases st with
    | on => exact .refl _
    | leaving p =>
      simp only [resumeUnit]
      exact (Kp.u (S := S) (S' := { S with u := S.u.setPend p (fun x => { x with live := false }) }) rfl).trans
        (foldl_kp _ transitionIn_kp _ _)

theorem mapU_kp (f : St F → IUnit → St F × IUnit) (hf : ∀ S u, Kp S (f S u).1) :
    ∀ (us : List IUnit) (S : St F), Kp S (mapU f S us).1
  | [], S => .refl S
  | u :: us, S => by simp only [mapU]; exact (hf S u).trans (mapU_kp f hf us _)

theorem addU_kp (cr : St F → Val → St F × List INode) (hc : ∀ S k, Kp S (cr S k).1) :
    ∀ (ks : List Val) (us : List IUnit) (S : St F), Kp S (addU cr S us ks).1
  | [], us, S => .refl S
  | k :: ks, us, S => by
    simp only [addU]
    split
    · exact addU_kp cr hc ks us S
    · exact (hc S k).trans (addU_kp cr hc ks _ _)

theorem blockUpd_kp (S : St F) (want : List Val) (grp : Option Nat) (cr : St F → Val → St F × List INode)
    (upd : St F → Val → List INode → St F × List INode) (us : List IUnit) (hc : ∀ S k, Kp S (cr S k).1)
    (hu : ∀ S k ks, Kp S (upd S k ks).1) : Kp S (blockUpd C S want grp cr upd us).1 := by
  unfold blockUpd
  refine .trans (.trans (.trans (mapU_kp _ (fun S u => ?_) us S) (mapU_kp _ (fun S u => ?_) _ _))
    (mapU_kp _ (fun S u => ?_) _ _)) (addU_kp cr hc _ _ _)
  · split
    · exact resumeUnit_kp S u
    · exact .refl S
  · split
    · exact .refl S
    · split
      · exact pauseUnit_kp grp S u
      · exact .refl S
  · split
    · exact hu S u.key u.kids
    · exact .refl S

theorem animateItems_kp (S : St F) (a : Nat) (old ks : List Nat) (us : List IUnit) : Kp S (animateItems C S a old ks us) := by
  unfold animateItems
  refine foldl_kp _ (fun S k => ?_) _ _
  split
  · split
    · split
      · exact applyAnimation_kp _ _ _ _ _
      · exact .refl _
    · exact .refl _
  · exact .refl _

theorem updL_kp : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : St F), Kp S (updL C S path ns is).1
  | [], path, is, S => by simp only [updL]; exact .refl S
  | .el _ _ _ _ kidsT :: restT, path, .el iid ms kids :: rest, S => by
    simp only [updL]
    exact (updL_kp kidsT path kids S).trans (updL_kp restT path rest _)
  | .ifb _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    exact (blockUpd_kp S _ _ _ _ us (fun S _ => create_kp S _ _ _) (fun S _ ks => updL_kp kidsT _ ks S)).trans
      (updL_kp restT path rest _)
  | .keyb _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    exact (blockUpd_kp S _ _ _ _ us (fun S _ => create_kp S _ _ _) (fun S _ ks => updL_kp kidsT _ ks S)).trans
      (updL_kp restT path rest _)
  | .each _ v kidsT :: restT, path, .slot sc us :: rest, S => by
    simp only [updL]
    refine .trans ?_ (updL_kp restT path rest _)
    have h1 : Kp S { S with u := { S.u with ngroups := S.u.ngroups + 1 } } := .u rfl
    have h2 := h1.trans (blockUpd_kp (C := C) _ ((S.u.var v).map (fun k => [k])) (some S.u.ngroups) _ _ us
      (fun S k => create_kp (C := C) S (some true) (path ++ [k.headD 0]) kidsT)
      (fun S k ks => updL_kp kidsT (path ++ [k.headD 0]) ks S))
    split
    · exact h2.trans (animateItems_kp _ _ _ _ _)
    · exact h2
  | .dyn _ _ _ _ _ :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .later _ :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .nested :: restT, path, i :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .el _ _ _ _ _ :: restT, path, .slot _ _ :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .ifb _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .keyb _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | .each _ _ _ :: restT, path, .el _ _ _ :: rest, S => by
    simp only [updL]; exact updL_kp restT path rest S
  | _ :: _, path, [], S => by simp only [updL]; exact .refl S

theorem settle_kp (T : F) : ∀ (fuel : Nat) (S : St F), Kp S (settle C S T fuel)
  | 0, S => .refl S
  | fuel + 1, S => by
    simp only [settle]
    split
    · exact .refl S
    · rename_i r d _
      have h1 : Kp S (stepAt C { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } } r) := by
        refine (Kp.u (S := S) (S' := { S with u := { S.u with now := T, dues := S.u.dues ++ [(r, T, MotionU.Rows091321.cpPlays S.u r)] } }) rfl).trans ?_
        unfold stepAt
        split
        · split
          · exact startRun_kp _ _
          · exact finishRun_kp _ _
        · exact .refl _
      exact (h1.trans (.u (S' := { stepAt C _ r with u := MotionU.sweep _ }) (sig_sweep _))).trans (settle_kp T fuel _)

theorem finish_kp (S : St F) : Kp S (finish C S) := by
  unfold finish
  dsimp only
  have h0 : Kp S (runEffs C S) := by
    unfold runEffs
    exact (Kp.u (S := S) (S' := { S with effs := [] }) rfl).trans (foldl_kp _ transitionIn_kp _ _)
  have h1 : Kp S { runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } :=
    h0.trans (.u ((sig_sweep _).trans (sig_failCheck _)))
  generalize ({ runEffs C S with u := MotionU.sweep (MotionU.failCheck (runEffs C S).u) } : St F) = S1 at h1
  exact ((h1.trans (drain_kp S1)).trans (.u (S' := { drain C S1 with u := MotionU.sweep (drain C S1).u }) (sig_sweep _))).trans (settle_kp _ _ _)

/-- **Only a run that replaces a run deactivates it** (sec-runtransition step 3): in every reachable state a run whose
    [[OnFinish]] has been replaced is the counterpart of a run. -/
theorem reach_rep {S : St F} (h : Reach C S) : Rep (sig S.u) := by
  induction h with
  | mount env0 intro =>
    unfold mount
    have h0 : Rep (sig (init env0 intro : St F).u) := fun i c h => by simp [sig, init] at h
    exact finish_kp _ (((create_kp (C := C) (init env0 intro) none [] C.prog).trans (.u rfl)) h0)
  | @flush S h writes ih =>
    unfold flush
    dsimp only
    split
    · exact ih
    · refine finish_kp _ ?_
      refine Kp.u (S := (updL C _ [] C.prog S.u.tree).1) rfl ?_
      exact updL_kp _ _ _ _ ih
  | @frame S h T hT ih =>
    unfold frame
    dsimp only
    refine Kp.trans ((Kp.u (S := S) (S' := { S with step := S.step + 1, u := { S.u with now := T } }) rfl).trans (settle_kp (C := C) T _ _))
      (foldl_kp _ (fun S r => ?_) _ _) ih
    rw [tickRun_eq]; exact .u rfl

/-! ## The end of the styles of a run -/

variable (H : Host F)

/-- **The effect of a run ends when the run that replaces it starts** (transition.run.intro-initial-state for an intro that replaces
    an outro, transition.run.fill for an outro that replaces an intro): once a run has started, also with duration 0, its
    counterpart gives no property a value. -/
theorem replaced_gone {S : St F} (h : Reach C S) {r c : Nat} {x : URun F} (hx : S.u.run? r = some x) (hcp : x.cp = some c)
    (hp : ∀ a, x.phase ≠ .wait a) (p : String) : runValue H S c p = none := by
  cases reach_life h hx with
  | before hl' hi hp' hr ha => exact absurd hp' (hp _)
  | after hl' hi hb hK hf hf0 hE hr ha =>
    obtain ⟨w, hw, hab, -⟩ := hb.t1.2 c hcp
    exact runValue_aborted H hw hab p

/-- **An intro that has finished gives styles only during the delay of an outro that replaces it** (transition.run.fill): in every
    other case the intro has removed them. -/
theorem intro_fin {S : St F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.u.run? r = some x) (hi : x.intro = true)
    (hp : x.phase = .fin) {p : String} (hv : runValue H S r p ≠ none) :
    ∃ q w a, S.u.run? q = some w ∧ w.cp = some r ∧ w.intro = false ∧ w.phase = .wait a := by
  have hact : x.active = false := by
    cases ha : x.active with
    | false => rfl
    | true =>
      exfalso; apply hv
      obtain ⟨t0, k0, d, ini, body, rs, h1, h2, h3, h4, h5⟩ := (reach_ok h).1.sh r x hx
      rw [hp] at h3
      have key : ∃ T k, (⟨r, T, k, .finish (endEv x)⟩ : Ent F) ∈ body := by
        cases h3 with
        | @zero tm k a hb hd hz _ => exact ⟨tm.start, k, by simp [ents, finActs, hz ha]⟩
        | @fin tm k fr T k' a hb hd hf hT hz => exact ⟨T, k', by simp [ents, finActs, hz ha]⟩
      obtain ⟨T, k, hm⟩ := key
      have hm2 : (⟨r, T, k, .finish (endEv x)⟩ : Ent F) ∈ S.sub r := by
        show _ ∈ subL S.log r
        rw [h1]; simp [hm]
      exact intro_gone H h hx hi ⟨_, (mem_sub.mp hm2).1, rfl, _, rfl⟩ p
  obtain ⟨e, he, h1⟩ := reach_rep h r x.cp (by
    have hx : S.u.runs[r]? = some x := hx
    simp [sig, hx, hact])
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hw
  have hq : S.u.run? q = some w := hq
  obtain ⟨-, x', hx', -, -, -, h2, -⟩ := (reach_ok h).1.cp q w r hq h1
  have hx : S.u.runs[r]? = some x := hx
  rw [hx] at hx'; cases hx'
  refine ⟨q, w, ?_⟩
  cases hwp : w.phase with
  | wait a => exact ⟨a, hq, h1, by rw [hi] at h2; cases hh : w.intro <;> rw [hh] at h2 <;> (first | rfl | exact absurd h2 (by decide)), rfl⟩
  | play tm => exact absurd (replaced_gone H h hq h1 (by rw [hwp]; simp) p) hv
  | fin => exact absurd (replaced_gone H h hq h1 (by rw [hwp]; simp) p) hv

/-! ## The styles of an element with one run in effect -/

/-- A run gives a value only when it has called `css`. -/
theorem runValue_css {S : St F} {r : Nat} {x : URun F} (hx : S.u.run? r = some x) {p v : String} (hv : runValue H S r p = some v) :
    ∃ e ∈ S.log, isCss e = true ∧ e.run = r := by
  have key : ∀ k : CssKind → Bool, (S.sub r).filterMap (cssOf H k x.cfg) ≠ [] → ∃ e ∈ S.log, isCss e = true ∧ e.run = r := by
    intro k hk
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hk
    have ha : a ∈ (S.sub r).filterMap (cssOf H k x.cfg) := by rw [hl]; simp
    obtain ⟨e, he, h1⟩ := List.mem_filterMap.mp ha
    refine ⟨e, (mem_sub.mp he).1, ?_, (mem_sub.mp he).2⟩
    unfold cssOf at h1; unfold isCss
    split at h1
    · rfl
    · cases h1
  unfold runValue at hv
  rw [hx] at hv; dsimp only at hv
  split at hv
  · cases hv
  · split at hv
    · refine key CssKind.isInit (fun h => ?_); rw [h] at hv; cases hv
    · refine key (fun k => !CssKind.isInit k) (fun h => ?_)
      rw [show started H S r x.cfg = [] from h, keyframeValue_none H (by simp)] at hv; cases hv
    · refine key (fun k => !CssKind.isInit k) (fun h => ?_); rw [show started H S r x.cfg = [] from h] at hv; cases hv

theorem foldl_one {α β : Type} {f : α → Option β} {v : β} : ∀ {l : List α} {acc : Option β}, (∀ a ∈ l, f a = none ∨ f a = some v) →
    (∃ a ∈ l, f a = some v) → l.foldl (fun acc a => (f a).or acc) acc = some v
  | [], _, _, h => by obtain ⟨a, h, -⟩ := h; cases h
  | a :: l, acc, h, he => by
    rw [List.foldl_cons]
    have h' : ∀ b ∈ l, f b = none ∨ f b = some v := fun b hb => h b (List.mem_cons_of_mem _ hb)
    by_cases hl : ∃ b ∈ l, f b = some v
    · exact foldl_one h' hl
    · obtain ⟨b, hb, hv⟩ := he
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [foldl_none (fun c hc => (h' c hc).resolve_right (fun hh => hl ⟨c, hc, hh⟩)), hv]; rfl
      · exact absurd ⟨b, hb, hv⟩ hl

/-- **The element has the styles of its run**: when no other run of the element gives the property `p` a value, the element has the value of run `r`, and
    without one the value that it has without transitions. So `run_css`, `run_fill` and `intro_waits` give the styles of the
    target itself. -/
theorem elValue_only {S : St F} {own : Option String} {el r : Nat} {x : URun F} {p : String} (hx : S.u.run? r = some x) (hel : x.el = el)
    (hn : ∀ r' x', S.u.run? r' = some x' → x'.el = el → r' ≠ r → runValue H S r' p = none) :
    elValue H S own el p = (runValue H S r p).or own := by
  cases hv : runValue H S r p with
  | none =>
    refine elValue_own H (fun r' x' h1 h2 => ?_)
    by_cases e : r' = r
    · rw [e]; exact hv
    · exact hn r' x' h1 h2 e
  | some v =>
    obtain ⟨e, he, h1, h2⟩ := runValue_css H hx hv
    unfold elValue
    refine foldl_one (f := fun e : Ent F => runValue H S e.run p) (fun e' he' => ?_) ⟨e, List.mem_filter.mpr ⟨he, by simp [h1, h2, hx, hel]⟩, by rw [h2]; exact hv⟩
    have h3 := (List.mem_filter.mp he').2
    simp only [Bool.and_eq_true] at h3
    by_cases e1 : e'.run = r
    · right; rw [e1]; exact hv
    · left
      cases hh : S.u.run? e'.run with
      | none => rw [hh] at h3; simp at h3
      | some x' => rw [hh] at h3; exact hn _ x' hh (by simpa using h3.2) e1

end SvelteRender.Pkg13Transitions06
