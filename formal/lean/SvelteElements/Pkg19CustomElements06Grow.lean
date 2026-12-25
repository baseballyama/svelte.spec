/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": what every operation of the
  transition machine (`SvelteRender/MotionUnits.lean`) keeps: the runs that exist, with their
  element, manager and direction, the managers with their element and directive, and the element
  instances are only added to (`Grow`). So an intro that was requested during a flush is a run of the
  state after it (`Pkg19CustomElements06Motion.lean`, ce.lifecycle.no-intro).
-/
import SvelteRender.MotionUnits

set_option linter.unusedSectionVars false

namespace SvelteElements.Pkg19CustomElements06

open Lean.Grind
open SvelteRender SvelteRender.MotionU

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- What identifies a transition run (sec-transition-run-record): its element, its manager and its
    direction (`true`: an intro). -/
def sig (x : URun F) : Nat × Option Nat × Bool := (x.el, x.mgr, x.intro)

/-- The runs requested so far. -/
def sigs (S : UState F) : List (Nat × Option Nat × Bool) := S.runs.map sig

/-- The transition managers created so far, with their element and directive. -/
def tags (S : UState F) : List (Nat × UDir) := S.mgrs.map fun x => (x.el, x.dir)

/-- `S'` has the runs, managers and element instances of `S`, and possibly more after them. -/
structure Grow (S S' : UState F) : Prop where
  runs : sigs S <+: sigs S'
  mgrs : tags S <+: tags S'
  info : S.info <+: S'.info
  fl : S.failed = true → S'.failed = true
  env : S'.env = S.env
  ie : S.ie = true → S'.ie = true

theorem Grow.refl (S : UState F) : Grow S S := ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, id, rfl, id⟩

theorem Grow.trans {A B D : UState F} (h1 : Grow A B) (h2 : Grow B D) : Grow A D :=
  ⟨h1.runs.trans h2.runs, h1.mgrs.trans h2.mgrs, h1.info.trans h2.info, h2.fl ∘ h1.fl, h2.env.trans h1.env, h2.ie ∘ h1.ie⟩

theorem Grow.of_eq {S S' : UState F} (h1 : S'.runs = S.runs) (h2 : S'.mgrs = S.mgrs)
    (h3 : S'.info = S.info)
    (h4 : S.failed = true → S'.failed = true := by first | exact id | (intro _; rfl))
    (h5 : S'.env = S.env := by first | rfl | assumption)
    (h6 : S.ie = true → S'.ie = true := by first | exact id | (intro _; rfl)) : Grow S S' :=
  ⟨by unfold sigs; rw [h1]; exact List.prefix_refl _, by unfold tags; rw [h2]; exact List.prefix_refl _,
    by rw [h3]; exact List.prefix_refl _, h4, h5, h6⟩

theorem map_modify_keep {A B : Type} (g : A → B) (f : A → A) (h : ∀ x, g (f x) = g x) :
    ∀ (l : List A) (i : Nat), (l.modify i f).map g = l.map g
  | [], i => by cases i <;> rfl
  | a :: l, 0 => by simp [h]
  | a :: l, i + 1 => by simp [map_modify_keep g f h l i]

theorem Grow.setRun (S : UState F) (r : Nat) (f : URun F → URun F) (h : ∀ x, sig (f x) = sig x) :
    Grow S (S.setRun r f) :=
  ⟨by unfold sigs UState.setRun; rw [map_modify_keep sig f h]; exact List.prefix_refl _,
    List.prefix_refl _, List.prefix_refl _, id, rfl, id⟩

theorem Grow.setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr)
    (h : ∀ x, ((f x).el, (f x).dir) = (x.el, x.dir)) : Grow S (S.setMgr m f) :=
  ⟨List.prefix_refl _, by
    unfold tags UState.setMgr
    rw [map_modify_keep (fun x : UMgr => (x.el, x.dir)) f h]; exact List.prefix_refl _,
    List.prefix_refl _, id, rfl, id⟩

theorem Grow.fold {A : Type} (f : UState F → A → UState F) (h : ∀ S a, Grow S (f S a)) :
    ∀ (l : List A) (S : UState F), Grow S (l.foldl f S)
  | [], S => Grow.refl S
  | a :: l, S => (h S a).trans (Grow.fold f h l _)

theorem Grow.foldP {A B : Type} (f : UState F × B → A → UState F × B) (h : ∀ p a, Grow p.1 (f p a).1) :
    ∀ (l : List A) (p : UState F × B), Grow p.1 (l.foldl f p).1
  | [], _ => Grow.refl _
  | a :: l, p => (h p a).trans (Grow.foldP f h l _)

theorem Grow.ite {S A B : UState F} {p : Prop} [Decidable p] (h1 : p → Grow S A) (h2 : ¬p → Grow S B) :
    Grow S (if p then A else B) := by
  split
  · exact h1 ‹_›
  · exact h2 ‹_›

theorem Grow.log (S : UState F) (el : Nat) (e : ULog F) : Grow S (S.addLog el e) := .of_eq rfl rfl rfl

theorem Grow.abortRun (S : UState F) (r : Nat) : Grow S (abortRun S r) := .setRun _ _ _ (by intro _; rfl)

theorem Grow.abortOpt (S : UState F) : ∀ o, Grow S (abortOpt S o)
  | none => .refl S
  | some r => .abortRun S r

theorem Grow.decr (S : UState F) (p : Nat) : Grow S (decr S p) := by
  unfold MotionU.decr
  split
  · split
    · split <;> exact .of_eq rfl rfl rfl
    · exact .refl S
  · exact .refl S

variable (C : UCtx F)

theorem Grow.finishRun (S : UState F) (r : Nat) : Grow S (finishRun C S r) := by
  unfold MotionU.finishRun
  split
  · exact .refl S
  · rename_i x _
    dsimp only
    have h1 : Grow S (S.setRun r fun x => { x with phase := .fin }) := .setRun _ _ _ (by intro _; rfl)
    have h2 : Grow S (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) := by
      split
      · exact h1.trans (.log _ _ _)
      · exact h1
    generalize (if (C.cfg x.cfg).tick then
        (S.setRun r fun x => { x with phase := .fin }).addLog x.el (.tick (if x.intro then 1 else 0))
        else S.setRun r fun x => { x with phase := .fin }) = S2 at h2 ⊢
    split
    · exact h2
    · split
      · exact h2.trans ((Grow.abortRun S2 r).trans (.of_eq rfl rfl rfl))
      · split
        · refine (h2.trans (Grow.log S2 x.el (.event "introend"))).trans ?_
          refine Grow.trans ?_ (.setMgr _ _ _ (by intro _; rfl))
          split
          · exact .abortOpt _ _
          · exact .refl _
        · refine (h2.trans (Grow.log S2 x.el (.event "outroend"))).trans ?_
          split
          · exact .decr _ _
          · exact .refl _

theorem Grow.startRun (S : UState F) (r : Nat) : Grow S (startRun C S r) := by
  unfold MotionU.startRun
  split
  · exact .refl S
  · rename_i x _
    dsimp only
    have h1 : Grow S { S with starts := S.starts ++ [(x.el, S.now)] } := .of_eq rfl rfl rfl
    have h2 : Grow S (if x.mgr.isSome then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog
        x.el (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) := by
      split
      · exact h1.trans (.log _ _ _)
      · exact h1
    generalize (if x.mgr.isSome then ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog
        x.el (.event (if x.intro then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = S2 at h2 ⊢
    have h3 := h2.trans (Grow.abortOpt S2 x.cp)
    refine h3.trans (Grow.ite (fun _ => ?_) fun _ => ?_)
    · exact Grow.trans (.setRun _ r _ (by intro _; rfl)) (.finishRun C _ r)
    · exact .setRun _ _ _ (by intro _; rfl)

theorem Grow.getConfig (S : UState F) (m : Nat) : Grow S (getConfig C S m).1 := by
  unfold MotionU.getConfig
  split
  · exact .refl S
  · split
    · exact .refl S
    · dsimp only
      split
      · exact .log _ _ _
      · exact (Grow.log _ _ _).trans (.setMgr _ _ _ (by intro _; rfl))

/-- RunTransition (sec-runtransition) adds one run, with the element, the manager and the direction
    it was called with. -/
theorem runTransition_sig (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool)
    (cp p : Option Nat) :
    Grow S (runTransition C S el m c d i cp p).1 ∧
      sigs S ++ [(el, m, i)] <+: sigs (runTransition C S el m c d i cp p).1 := by
  unfold MotionU.runTransition
  dsimp only
  have h0 : Grow S (if d then S.addLog el (.deferred i) else S) := by
    split
    · exact .log _ _ _
    · exact .refl S
  have h0' : sigs (if d then S.addLog el (.deferred i) else S) = sigs S := by split <;> rfl
  generalize (if d then S.addLog el (.deferred i) else S) = S1 at h0 h0' ⊢
  generalize hn : (URun.mk el m i c cp (Phase.wait (S1.now + (C.cfg c).delay)) true false false p) = nr
  have hs : sig nr = (el, m, i) := by subst hn; rfl
  let S2 : UState F := { S1 with runs := S1.runs ++ [nr] }
  have e2 : sigs S2 = sigs S ++ [(el, m, i)] := by
    show (S1.runs ++ [nr]).map sig = _
    rw [List.map_append, ← h0']; simp [sigs, hs]
  have g2 : Grow S S2 :=
    ⟨by rw [e2]; exact List.prefix_append _ _, h0.mgrs, h0.info, h0.fl, h0.env, h0.ie⟩
  have key : ∀ S3 : UState F, Grow S2 S3 →
      Grow S S3 ∧ sigs S ++ [(el, m, i)] <+: sigs S3 := fun S3 g => ⟨g2.trans g, by rw [← e2]; exact g.runs⟩
  have h3 : ∀ S3 : UState F, Grow S2 S3 → ∀ (P Q : Bool),
      let R : UState F × Nat := if P = true then (MotionU.startRun C S3 S1.runs.length, S1.runs.length)
        else if Q = true then
          ((if (C.cfg c).tick then S3.addLog el (.tick 0) else S3).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (S3, S1.runs.length)
      Grow S R.1 ∧ sigs S ++ [(el, m, i)] <+: sigs R.1 := by
    intro S3 g P Q
    dsimp only
    split
    · exact key _ (g.trans (.startRun C _ _))
    · split
      · refine key _ (g.trans (Grow.trans ?_ (.setRun _ _ _ (by intro _; rfl))))
        exact Grow.ite (fun _ => .log _ _ _) fun _ => .refl _
      · exact key _ g
  cases cp with
  | none => exact h3 S2 (.refl _) (C.cfg c).immediate (i && true)
  | some q =>
    exact h3 (S2.setRun q fun x => { x with active := false }) (.setRun S2 q _ (by intro _; rfl))
      (C.cfg c).immediate (i && false)

theorem Grow.runTransition (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d i : Bool)
    (cp p : Option Nat) : Grow S (runTransition C S el m c d i cp p).1 :=
  (runTransition_sig C S el m c d i cp p).1

theorem Grow.transitionIn (S : UState F) (m : Nat) : Grow S (transitionIn C S m) := by
  unfold MotionU.transitionIn
  split
  · exact .refl S
  · split
    · exact .refl S
    · rename_i x _
      dsimp only
      have h1 : Grow S { S with inert := S.inert.filter (· != x.el) } := .of_eq rfl rfl rfl
      generalize ({ S with inert := S.inert.filter (· != x.el) } : UState F) = S1 at h1 ⊢
      refine h1.trans ?_
      split
      · split
        · rename_i r _
          refine (Grow.abortRun S1 r).trans ?_
          split
          · split
            · exact .log _ _ _
            · exact .refl _
          · exact .refl _
        · exact .refl _
      · have h2 : Grow S1 (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) := by
          split
          · exact .abortOpt _ _
          · exact .refl _
        generalize (if (!x.dir.isOut) = true then MotionU.abortOpt S1 x.introRun else S1) = S2 at h2 ⊢
        have h3 := h2.trans (Grow.getConfig C S2 m)
        split
        · rename_i e; rw [e] at h3; exact h3.trans (.of_eq rfl rfl rfl)
        · rename_i e; rw [e] at h3
          exact (h3.trans (.runTransition C _ _ _ _ _ _ _ _)).trans (.setMgr _ _ _ (by intro _; rfl))

theorem Grow.transitionOut (S : UState F) (m p : Nat) : Grow S (transitionOut C S m p) := by
  unfold MotionU.transitionOut
  split
  · exact .refl S
  · split
    · exact .refl S
    · rename_i x _
      dsimp only
      split
      · exact (Grow.decr S p).trans (.setMgr _ _ _ (by intro _; rfl))
      · have h1 : Grow S (if (!x.dir.isIn && x.cfg.isSome) = true then
            { ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
              reuses := S.reuses ++ [(x.el, S.now)] }
            else { S with inert := x.el :: S.inert.filter (· != x.el) }) := by
          split <;> exact .of_eq rfl rfl rfl
        generalize (if (!x.dir.isIn && x.cfg.isSome) = true then
            { ({ S with inert := x.el :: S.inert.filter (· != x.el) } : UState F) with
              reuses := S.reuses ++ [(x.el, S.now)] }
            else { S with inert := x.el :: S.inert.filter (· != x.el) }) = S2 at h1 ⊢
        have h3 := h1.trans (Grow.getConfig C S2 m)
        split
        · rename_i e; rw [e] at h3; exact h3.trans (.of_eq rfl rfl rfl)
        · rename_i e; rw [e] at h3
          exact (h3.trans (.runTransition C _ _ _ _ _ _ _ _)).trans (.setMgr _ _ _ (by intro _; rfl))

theorem Grow.intros (S : UState F) (ms : List Nat) : Grow S (intros C S ms) :=
  Grow.fold _ (fun S m => .transitionIn C S m) ms S

theorem Grow.destroyEl (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    Grow S (destroyEl S v iid ms) := by
  unfold MotionU.destroyEl
  dsimp only
  have h1 : Grow S (ms.foldl (fun S m =>
      (match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S).setMgr m (fun x => { x with alive := false })) S) := by
    refine Grow.fold _ (fun S m => ?_) ms S
    refine Grow.trans ?_ (.setMgr _ _ _ (by intro _; rfl))
    split
    · exact (Grow.abortOpt _ _).trans (.abortOpt _ _)
    · exact .refl _
  refine h1.trans ?_
  generalize (ms.foldl _ S) = S1
  have h2 : Grow S1 (match S1.anims.lookup iid with
      | some r => { MotionU.abortRun S1 r with anims := S1.anims.filter (·.1 != iid) }
      | none => S1) := by
    split
    · exact (Grow.abortRun S1 _).trans (.of_eq rfl rfl rfl)
    · exact .refl _
  have rest : ∀ S3 : UState F, Grow S3 (
      let S := match (infoOf S3 iid).2.2 with
        | some w => S3.addLog iid (.teardown (seen S3 v w))
        | none => S3
      { S with els := S.els.filter (· != iid), inert := S.inert.filter (· != iid),
               fixed := S.fixed.filter (· != iid) }) := by
    intro S3
    dsimp only
    split
    · exact .of_eq rfl rfl rfl
    · exact .of_eq rfl rfl rfl
  exact h2.trans (rest _)

mutual
theorem Grow.destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), Grow S (destroyL S v ns)
  | [], S => by unfold MotionU.destroyL; exact .refl S
  | .el iid ms kids :: rest, S => by
    unfold MotionU.destroyL
    exact ((Grow.destroyEl S v iid ms).trans (Grow.destroyL v kids _)).trans (Grow.destroyL v rest _)
  | .slot _ us :: rest, S => by
    unfold MotionU.destroyL
    exact (Grow.destroyU v us S).trans (Grow.destroyL v rest _)
theorem Grow.destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), Grow S (destroyU S v us)
  | [], S => by unfold MotionU.destroyU; exact .refl S
  | .mk _ st _ kids :: rest, S => by
    unfold MotionU.destroyU
    dsimp only
    refine Grow.trans ?_ ((Grow.destroyL v kids _).trans (Grow.destroyU v rest _))
    split
    · exact .of_eq rfl rfl rfl
    · exact .refl _
end

theorem Grow.pauseUnit (S : UState F) (g : Option Nat) : ∀ u, Grow S (pauseUnit C S g u).1
  | .mk _ _ _ kids => by
    let S1 : UState F := { S with pends := S.pends ++
      [⟨(tOfL S true kids).length, true, (tOfL S true kids).isEmpty, S.view⟩] }
    have h1 : Grow S S1 := .of_eq rfl rfl rfl
    exact h1.trans (Grow.fold (fun S2 m => MotionU.transitionOut C S2 m S.pends.length)
      (fun S2 m => .transitionOut C S2 m _) (tOfL S true kids) S1)

theorem Grow.resumeUnit (S : UState F) : ∀ u, Grow S (resumeUnit C S u).1
  | .mk _ (.leaving p) _ kids => by
    let S1 : UState F := S.setPend p (fun x => { x with live := false })
    have h1 : Grow S S1 := .of_eq rfl rfl rfl
    exact h1.trans (Grow.fold (MotionU.transitionIn C) (fun S2 m => .transitionIn C S2 m)
      (tOfL S1 true kids) S1)
  | .mk _ .on _ _ => .refl S

theorem Grow.slotUpd (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    (hu : ∀ S k, Grow S (upd S k).1) (us : List IUnit) : Grow S (slotUpd C S want create upd us).1 := by
  unfold MotionU.slotUpd
  dsimp only
  refine Grow.trans (B := (match want with
    | none => (S, us)
    | some k =>
      if us.any (fun u => u.key == k) then
        us.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
          let (S, out) := acc
          if u.key == k then
            match u.st with
            | .leaving _ =>
              let (S, u) := MotionU.resumeUnit C S u
              (S, out ++ [u])
            | .on => (S, out ++ [u])
          else (S, out ++ [u])) (S, [])
      else
        let (S, a) := create S k
        (S, us ++ [IUnit.mk k .on none a])).1) ?_ ?_
  · split
    · exact .refl S
    · split
      · refine Grow.foldP _ (fun p u => ?_) us (S, [])
        dsimp only
        split
        · split
          · exact .resumeUnit C _ _
          · exact .refl _
        · exact .refl _
      · exact hc S _
  · refine Grow.foldP _ (fun p u => ?_) _ (_, [])
    split
    · split
      · exact hu _ _
      · exact .refl _
    · split
      · exact .pauseUnit C _ _ _
      · exact .refl _

theorem Grow.applyAnimation (S : UState F) (iid a f t : Nat) : Grow S (applyAnimation C S iid a f t) := by
  unfold MotionU.applyAnimation
  dsimp only
  have h : Grow S (match S.anims.lookup iid with
      | some r => { MotionU.abortRun S r with anims := S.anims.filter (·.1 != iid) }
      | none => S) := by
    split
    · exact (Grow.abortRun S _).trans (.of_eq rfl rfl rfl)
    · exact .refl _
  have rest : ∀ S2 : UState F, Grow S2 (if (f == t) = true then S2 else
      let R := MotionU.runTransition C (S2.addLog iid (.anim f t)) iid none a false true none none
      { R.1 with anims := R.1.anims.filter (·.1 != iid) ++ [(iid, R.2)] }) := by
    intro S2
    refine Grow.ite (fun _ => .refl _) fun _ => ?_
    exact ((Grow.log S2 iid (.anim f t)).trans
      (Grow.runTransition C (S2.addLog iid (.anim f t)) iid none a false true none none)).trans
        (.of_eq rfl rfl rfl)
  exact h.trans (rest _)

theorem Grow.eachUpd (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (hc : ∀ S k, Grow S (create S k).1)
    (hu : ∀ S k ns, Grow S (upd S k ns).1) (us : List IUnit) :
    Grow S (eachUpd C S anim oldKs ks create upd us).1 := by
  -- the five parts, last first
  have h5 : ∀ (oldOn : List Nat) (out : List IUnit) (resumed : List Val) (S : UState F),
      Grow S (match (generalizing := false) anim with
        | some a => ks.foldl (fun S k => match out.find? (fun u => u.key == [k]) with
          | some u => match itemEl u.kids with
            | some iid =>
              if oldOn.contains k && !resumed.contains [k] then
                MotionU.applyAnimation C S iid a (rowTop oldOn k) (rowTop ks k)
              else S
            | none => S
          | none => S) S
        | none => S) := by
    intro oldOn out resumed S
    split
    · refine Grow.fold _ (fun S k => ?_) _ _
      split
      · split
        · exact Grow.ite (fun _ => .applyAnimation C _ _ _ _ _) fun _ => .refl _
        · exact .refl _
      · exact .refl _
    · exact .refl _
  have h4 : ∀ p : UState F × List IUnit, Grow p.1 (ks.foldl (fun (acc : UState F × List IUnit) k =>
      if acc.2.any (fun u => u.key == [k]) then (acc.1, acc.2)
      else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] .on none (create acc.1 k).2])) p).1 := by
    intro p
    refine Grow.foldP _ (fun p k => ?_) ks p
    split
    · exact .refl _
    · exact hc _ _
  have h3 : ∀ (g : Nat) (p : UState F × List IUnit × List Val), Grow p.1 (us.foldl
      (fun (acc : UState F × List IUnit × List Val) (u : IUnit) =>
        let (S, out, res) := acc
        if selected ks u then
          match u.st with
          | .leaving _ =>
            let S := match itemEl u.kids with
              | some iid => { S with fixed := S.fixed.filter (· != iid) }
              | none => S
            let (S, u') := MotionU.resumeUnit C S u
            (S, out ++ [u'], res ++ [u.key])
          | .on =>
            let (S, a) := upd S (u.key.headD 0) u.kids
            (S, out ++ [u.withKids a], res)
        else
          match u.st with
          | .on =>
            let (S, u') := MotionU.pauseUnit C S (some g) u
            (S, out ++ [u'], res)
          | .leaving _ => (S, out ++ [u], res)) p).1 := by
    intro g p
    refine Grow.foldP _ (fun p u => ?_) us p
    dsimp only
    split
    · split
      · have a1 : Grow p.1 (match itemEl u.kids with
            | some iid => { p.1 with fixed := p.1.fixed.filter (· != iid) }
            | none => p.1) := by
          split
          · exact .of_eq rfl rfl rfl
          · exact .refl _
        exact a1.trans (.resumeUnit C _ u)
      · exact hu _ _ _
    · split
      · exact .pauseUnit C _ _ _
      · exact .refl _
  have h2 : ∀ (removed : List IUnit) (S : UState F), Grow S (match (generalizing := false) anim with
      | some _ => removed.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S
      | none => S) := by
    intro removed S
    split
    · refine Grow.fold _ (fun S u => ?_) _ _
      split
      · exact Grow.ite (fun _ => .of_eq rfl rfl rfl) fun _ => .of_eq rfl rfl rfl
      · exact .refl _
    · exact .refl _
  have h1 : ∀ b : Bool, Grow S (if b then S else { S with ngroups := S.ngroups + 1 }) :=
    fun b => Grow.ite (fun _ => .refl _) fun _ => .of_eq rfl rfl rfl
  unfold MotionU.eachUpd
  dsimp only
  refine Grow.trans ?_ (h5 _ _ _ _)
  refine Grow.trans ?_ (h4 (_, _))
  refine Grow.trans ?_ (h3 S.ngroups (_, [], []))
  refine Grow.trans ?_ (h2 _ _)
  exact h1 _

end SvelteElements.Pkg19CustomElements06
