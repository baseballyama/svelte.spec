/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: what the functions of `MotionUnits.lean` for runs
  change (sec-startrun, sec-finishrun, sec-abortrun, sec-pausetransitions).

  `PS u u' q` says that a step keeps the managers, except that it empties [[Config]] of the manager `q`, and that it
  moves runs only forward: an active run was active, a run that is not aborted was not aborted, a run that has
  not finished had not finished.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteRender.Pkg13Transitions03

set_option linter.unusedSectionVars false

namespace SvelteRender.Pkg13Transitions03

open Lean.Grind
open SvelteRender.Motion (Config)
open SvelteRender.MotionU (Val UDir UNode USt INode IUnit UState UCtx URun UMgr UPend)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- What a step keeps of a manager (sec-transition-manager): `ended` when the step ends its intro. -/
def MKeep (ended : Prop) (y y' : UMgr) : Prop :=
  y'.el = y.el ∧ y'.dir = y.dir ∧ y'.alive = y.alive ∧ (ended → y'.cfg = none ∧ y'.introRun = none) ∧
    (¬ ended → y'.cfg = y.cfg ∧ y'.introRun = y.introRun) ∧ y'.outroRun = y.outroRun

/-- What a step keeps of a run (sec-transition-run-record). -/
def RKeep (x x' : URun F) : Prop :=
  x'.mgr = x.mgr ∧ x'.intro = x.intro ∧ x'.cfg = x.cfg ∧ x'.cp = x.cp ∧ (x'.active = true → x.active = true) ∧
    (x'.aborted = false → x.aborted = false) ∧ (x'.phase.isFin = false → x.phase.isFin = false)

theorem MKeep.rfl' (y : UMgr) : MKeep False y y := ⟨rfl, rfl, rfl, False.elim, fun _ => ⟨rfl, rfl⟩, rfl⟩
theorem RKeep.rfl' (x : URun F) : RKeep x x := ⟨rfl, rfl, rfl, rfl, id, id, id⟩
theorem RKeep.trans {x y z : URun F} (h1 : RKeep x y) (h2 : RKeep y z) : RKeep x z := by
  unfold RKeep at *; grind

/-- A step of the runs (see the head of the file). -/
structure PS (u u' : UState F) (q : Option Nat) : Prop where
  env : u'.env = u.env
  els : u'.els = u.els
  failed : u'.failed = u.failed
  info : u'.info = u.info
  tree : u'.tree = u.tree
  mlen : u'.mgrs.length = u.mgrs.length
  mg : ∀ (m : Nat) (y' : UMgr), u'.mgrs[m]? = some y' → ∃ y : UMgr, u.mgrs[m]? = some y ∧ MKeep (q = some m) y y'
  rlen : u'.runs.length = u.runs.length
  rg : ∀ (r : Nat) (x' : URun F), u'.runs[r]? = some x' → ∃ x : URun F, u.runs[r]? = some x ∧ RKeep x x'

theorem MKeep.none {y y' : UMgr} {m : Nat} (h : MKeep False y y') : MKeep ((none : Option Nat) = some m) y y' := by
  unfold MKeep at *; simp at *; exact h

theorem PS.of_eq {u u' : UState F} (h1 : u'.env = u.env) (h2 : u'.els = u.els) (h3 : u'.failed = u.failed)
    (h4 : u'.info = u.info) (h5 : u'.tree = u.tree) (h6 : u'.mgrs = u.mgrs) (h7 : u'.runs = u.runs) :
    PS u u' none :=
  ⟨h1, h2, h3, h4, h5, by rw [h6], fun m y' h => ⟨y', by rw [← h6]; exact h, (MKeep.rfl' y').none⟩, by rw [h7],
    fun r x' h => ⟨x', by rw [← h7]; exact h, RKeep.rfl' x'⟩⟩

theorem PS.refl (u : UState F) : PS u u none := .of_eq rfl rfl rfl rfl rfl rfl rfl

theorem PS.trans {u1 u2 u3 : UState F} {q : Option Nat} (h1 : PS u1 u2 none) (h2 : PS u2 u3 q) : PS u1 u3 q := by
  refine ⟨h2.env.trans h1.env, h2.els.trans h1.els, h2.failed.trans h1.failed, h2.info.trans h1.info,
    h2.tree.trans h1.tree, h2.mlen.trans h1.mlen, fun m y3 h => ?_, h2.rlen.trans h1.rlen, fun r x3 h => ?_⟩
  · obtain ⟨y2, e2, k2⟩ := h2.mg m y3 h
    obtain ⟨y1, e1, k1⟩ := h1.mg m y2 e2
    refine ⟨y1, e1, ?_⟩
    unfold MKeep at *; simp at k1; grind
  · obtain ⟨x2, e2, k2⟩ := h2.rg r x3 h
    obtain ⟨x1, e1, k1⟩ := h1.rg r x2 e2
    exact ⟨x1, e1, k1.trans k2⟩

/-- The end of an intro followed by a step that ends none. -/
theorem PS.trans' {u1 u2 u3 : UState F} {q : Option Nat} (h1 : PS u1 u2 q) (h2 : PS u2 u3 none) : PS u1 u3 q := by
  refine ⟨h2.env.trans h1.env, h2.els.trans h1.els, h2.failed.trans h1.failed, h2.info.trans h1.info,
    h2.tree.trans h1.tree, h2.mlen.trans h1.mlen, fun m y3 h => ?_, h2.rlen.trans h1.rlen, fun r x3 h => ?_⟩
  · obtain ⟨y2, e2, k2⟩ := h2.mg m y3 h
    obtain ⟨y1, e1, k1⟩ := h1.mg m y2 e2
    refine ⟨y1, e1, ?_⟩
    unfold MKeep at *; simp at k2; grind
  · obtain ⟨x2, e2, k2⟩ := h2.rg r x3 h
    obtain ⟨x1, e1, k1⟩ := h1.rg r x2 e2
    exact ⟨x1, e1, k1.trans k2⟩

theorem ps_setRun (u : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, u.runs[r]? = some x → RKeep x (f x)) :
    PS u (u.setRun r f) none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun m y' h => ⟨y', h, (MKeep.rfl' y').none⟩, by simp [UState.setRun],
    fun i x' h => ?_⟩
  simp only [UState.setRun, List.getElem?_modify] at h
  cases hx : u.runs[i]? with
  | none => rw [hx] at h; cases h
  | some x =>
    rw [hx] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    refine ⟨x, rfl, ?_⟩
    split at h
    · rename_i e; subst e; rw [← h]; exact hf x hx
    · rw [← h]; exact RKeep.rfl' x

theorem ps_setMgr (u : UState F) (m : Nat) (f : UMgr → UMgr) (hf : ∀ y, MKeep False y (f y)) :
    PS u (u.setMgr m f) none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [UState.setMgr], fun i y' h => ?_, rfl,
    fun i x' h => ⟨x', h, RKeep.rfl' x'⟩⟩
  simp only [UState.setMgr, List.getElem?_modify] at h
  cases hx : u.mgrs[i]? with
  | none => rw [hx] at h; cases h
  | some y =>
    rw [hx] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    refine ⟨y, rfl, ?_⟩
    split at h
    · rw [← h]; exact (hf y).none
    · rw [← h]; exact (MKeep.rfl' y).none

/-- The end of an intro (sec-transitionin step 6.b). -/
theorem ps_endMgr (u : UState F) (m : Nat) :
    PS u (u.setMgr m (fun y => { y with introRun := none, cfg := none })) (some m) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [UState.setMgr], fun i y' h => ?_, rfl,
    fun i x' h => ⟨x', h, RKeep.rfl' x'⟩⟩
  simp only [UState.setMgr, List.getElem?_modify] at h
  cases hx : u.mgrs[i]? with
  | none => rw [hx] at h; cases h
  | some y =>
    rw [hx] at h
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at h
    refine ⟨y, rfl, ?_⟩
    split at h
    · rename_i e; rw [← h]; exact ⟨rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hn => absurd (by rw [e]) hn, rfl⟩
    · rename_i e; rw [← h]
      exact ⟨rfl, rfl, rfl, fun hh => absurd (Option.some.inj hh) e, fun _ => ⟨rfl, rfl⟩, rfl⟩

theorem ps_addLog (u : UState F) (e : Nat) (l : MotionU.ULog F) : PS u (u.addLog e l) none :=
  .of_eq rfl rfl rfl rfl rfl rfl rfl

theorem ps_abortRun (u : UState F) (r : Nat) : PS u (MotionU.abortRun u r) none :=
  ps_setRun u r _ (fun _ _ => ⟨rfl, rfl, rfl, rfl, id, (fun h => nomatch h), id⟩)

theorem ps_abortOpt (u : UState F) (o : Option Nat) : PS u (MotionU.abortOpt u o) none := by
  cases o with
  | none => exact .refl u
  | some r => exact ps_abortRun u r

theorem ps_decr (u : UState F) (p : Nat) : PS u (MotionU.decr u p) none := by
  unfold MotionU.decr
  repeat' split
  all_goals first | exact .refl u | exact .of_eq rfl rfl rfl rfl rfl rfl rfl

theorem setRun_self (u : UState F) (r : Nat) (f : URun F → URun F) {x : URun F} (h : u.runs[r]? = some x) :
    (u.setRun r f).runs[r]? = some (f x) := by
  simp [UState.setRun, h]

/-- The runs other than `r` keep their phase. -/
def Oth (r : Nat) (u u' : UState F) : Prop :=
  ∀ (i : Nat) (x' : URun F), i ≠ r → u'.runs[i]? = some x' → ∃ x : URun F, u.runs[i]? = some x ∧ x'.phase = x.phase

theorem Oth.of_eq {r : Nat} {u u' : UState F} (h : u'.runs = u.runs) : Oth r u u' :=
  fun _ x' _ hx => ⟨x', by rw [← h]; exact hx, rfl⟩
theorem Oth.trans {r : Nat} {u1 u2 u3 : UState F} (h1 : Oth r u1 u2) (h2 : Oth r u2 u3) : Oth r u1 u3 := by
  intro i x3 hi hx
  obtain ⟨x2, e2, p2⟩ := h2 i x3 hi hx
  obtain ⟨x1, e1, p1⟩ := h1 i x2 hi e2
  exact ⟨x1, e1, p2.trans p1⟩
theorem Oth.setRun {r : Nat} (u : UState F) (q : Nat) (f : URun F → URun F) (h : q ≠ r → ∀ x, (f x).phase = x.phase) :
    Oth r u (u.setRun q f) := by
  intro i x' hi hx
  simp only [UState.setRun, List.getElem?_modify] at hx
  cases hy : u.runs[i]? with
  | none => rw [hy] at hx; cases hx
  | some x =>
    rw [hy] at hx
    simp only [Option.map_eq_map, Option.map_some, Option.some.injEq] at hx
    refine ⟨x, rfl, ?_⟩
    split at hx
    · rename_i e; subst e; rw [← hx]; exact h hi x
    · rw [← hx]
theorem Oth.abortOpt {r : Nat} (u : UState F) (o : Option Nat) : Oth r u (MotionU.abortOpt u o) := by
  cases o with
  | none => exact .of_eq rfl
  | some q => exact .setRun u q _ (fun _ _ => rfl)
theorem Oth.decr {r : Nat} (u : UState F) (p : Nat) : Oth r u (MotionU.decr u p) := by
  unfold MotionU.decr
  repeat' split
  all_goals exact .of_eq rfl

/-- The manager whose intro ends when run `x` finishes. -/
def endOf (x : URun F) : Option Nat := if x.intro && x.active then x.mgr else none

variable (C : UCtx F)

/-- FinishRun (sec-finishrun) ends the intro of an active intro run, and the run has finished. -/
theorem ps_finishRun (u : UState F) (r : Nat) {x : URun F} (hx : u.runs[r]? = some x) :
    PS u (MotionU.finishRun C u r) (endOf x) ∧
      ∀ x', (MotionU.finishRun C u r).runs[r]? = some x' → x'.phase.isFin = true := by
  have h1 : PS u (u.setRun r (fun x => { x with phase := .fin })) none :=
    ps_setRun u r _ (fun _ _ => ⟨rfl, rfl, rfl, rfl, id, id, (fun h => nomatch h)⟩)
  have f1 : ∀ x', (u.setRun r (fun x => { x with phase := .fin })).runs[r]? = some x' → x'.phase.isFin = true := by
    intro x' h; rw [setRun_self u r _ hx] at h; cases h; rfl
  have fin : ∀ {u1 u2 : UState F} {q}, PS u1 u2 q → (∀ x', u1.runs[r]? = some x' → x'.phase.isFin = true) →
      ∀ x', u2.runs[r]? = some x' → x'.phase.isFin = true := by
    intro u1 u2 q h hf x' hx'
    obtain ⟨x1, e1, k⟩ := h.rg r x' hx'
    cases hh : x'.phase.isFin with
    | true => rfl
    | false => have := k.2.2.2.2.2.2 hh; rw [hf x1 e1] at this; cases this
  unfold MotionU.finishRun
  simp only [UState.run?, hx]
  generalize hu1 : (u.setRun r (fun x => { x with phase := .fin })) = u1 at h1 f1
  have h2 : PS u (if (C.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) none := by
    split
    · exact h1.trans (ps_addLog _ _ _)
    · exact h1
  have f2 : ∀ x', (if (C.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1).runs[r]? = some x' →
      x'.phase.isFin = true := by
    split
    · exact f1
    · exact f1
  generalize (if (C.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2 f2
  unfold endOf
  cases ha : x.active
  · simp only [Bool.not_false, ↓reduceIte, Bool.and_false]
    exact ⟨h2, f2⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    cases hm : x.mgr with
    | none =>
      simp only [ite_self]
      have h3 : PS u2 { MotionU.abortRun u2 r with anims := u2.anims.filter (·.1 != x.el) } none :=
        (ps_abortRun u2 r).trans (.of_eq rfl rfl rfl rfl rfl rfl rfl)
      exact ⟨h2.trans h3, fin (u2 := { MotionU.abortRun u2 r with anims := u2.anims.filter (·.1 != x.el) }) h3 f2⟩
    | some m =>
      cases hi : x.intro
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i p _
          have h3 := (ps_addLog u2 x.el (.event "outroend")).trans (ps_decr _ p)
          exact ⟨h2.trans h3, fin h3 f2⟩
        · have h3 := ps_addLog u2 x.el (.event "outroend")
          exact ⟨h2.trans h3, fin h3 f2⟩
      · simp only [↓reduceIte]
        have h3 : PS u2 (match (u2.addLog x.el (.event "introend")).mgr? m with
            | some y => MotionU.abortOpt (u2.addLog x.el (.event "introend")) y.introRun
            | none => u2.addLog x.el (.event "introend")) none := by
          split
          · exact (ps_addLog _ _ _).trans (ps_abortOpt _ _)
          · exact ps_addLog _ _ _
        have h4 := h3.trans (ps_endMgr _ m)
        exact ⟨h2.trans h4, fin h4 f2⟩

theorem oth_finishRun (u : UState F) (r : Nat) : Oth r u (MotionU.finishRun C u r) := by
  unfold MotionU.finishRun
  split
  · exact .of_eq rfl
  · rename_i x _
    have h1 : Oth r u (u.setRun r (fun x => { x with phase := .fin })) := .setRun u r _ (fun h => absurd rfl h)
    generalize (u.setRun r (fun x => { x with phase := .fin })) = u1 at h1
    dsimp only
    have h2 : Oth r u (if (C.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) := by
      split
      · exact h1.trans (.of_eq rfl)
      · exact h1
    generalize (if (C.cfg x.cfg).tick then u1.addLog x.el (.tick (if x.intro then 1 else 0)) else u1) = u2 at h2
    split
    · exact h2
    · split
      · exact h2.trans ((Oth.setRun u2 r _ (fun h => absurd rfl h)).trans (.of_eq rfl))
      · split
        · refine h2.trans (Oth.trans (u2 := u2.addLog x.el (.event "introend")) (.of_eq rfl) (Oth.trans ?_ (.of_eq rfl)))
          split
          · exact .abortOpt _ _
          · exact .of_eq rfl
        · refine h2.trans (Oth.trans (u2 := u2.addLog x.el (.event "outroend")) (.of_eq rfl) ?_)
          split
          · exact .decr _ _
          · exact .of_eq rfl

theorem oth_startRun (u : UState F) (r : Nat) : Oth r u (MotionU.startRun C u r) := by
  unfold MotionU.startRun
  split
  · exact .of_eq rfl
  · rename_i x _
    dsimp only
    have key : ∀ (tm : Motion.Timing F) (u3 : UState F), Oth r u u3 → Oth r u
        (if tm.dur = 0 then
          MotionU.finishRun C (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) r
        else u3.setRun r (fun y => { y with phase := .play tm, styled := (C.cfg x.cfg).css })) := by
      intro tm u3 h
      split
      · exact h.trans ((Oth.setRun _ r _ (fun h => absurd rfl h)).trans (oth_finishRun C _ r))
      · exact h.trans (Oth.setRun _ r _ (fun h => absurd rfl h))
    refine key _ _ (Oth.trans ?_ (.abortOpt _ _))
    split
    · exact .of_eq rfl
    · exact .of_eq rfl

/-- StartRun (sec-startrun): a run of duration 0 finishes at once; another one plays. -/
theorem ps_startRun (u : UState F) (r : Nat) {x : URun F} (hx : u.runs[r]? = some x) (hc : x.cp ≠ some r)
    (hf : x.phase.isFin = false) :
    ∃ x', (MotionU.startRun C u r).runs[r]? = some x' ∧
      PS u (MotionU.startRun C u r) (if x'.phase.isFin then endOf x else none) := by
  unfold MotionU.startRun
  simp only [UState.run?, hx]
  have h1 : PS u { u with starts := u.starts ++ [(x.el, u.now)] } none := .of_eq rfl rfl rfl rfl rfl rfl rfl
  have r1 : ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F).runs[r]? = some x := hx
  generalize ({ u with starts := u.starts ++ [(x.el, u.now)] } : UState F) = u1 at h1 r1
  have h2 : PS u (if x.mgr.isSome then u1.addLog x.el (.event (if x.intro then "introstart" else "outrostart")) else u1) none := by
    split
    · exact h1.trans (ps_addLog _ _ _)
    · exact h1
  have r2 : (if x.mgr.isSome then u1.addLog x.el (.event (if x.intro then "introstart" else "outrostart")) else u1).runs[r]? = some x := by
    split
    · exact r1
    · exact r1
  generalize (if x.mgr.isSome then u1.addLog x.el (.event (if x.intro then "introstart" else "outrostart")) else u1) = u2 at h2 r2
  have h3 := h2.trans (ps_abortOpt u2 x.cp)
  have r3 : (MotionU.abortOpt u2 x.cp).runs[r]? = some x := by
    cases hcp : x.cp with
    | none => exact r2
    | some c =>
      have : c ≠ r := fun e => hc (by rw [hcp, e])
      simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun, this, r2]
  generalize MotionU.abortOpt u2 x.cp = u3 at h3 r3
  have key : ∀ (tm : Motion.Timing F),
      ∃ x', (if tm.dur = 0 then
          MotionU.finishRun C (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) r
        else u3.setRun r (fun y => { y with phase := .play tm, styled := (C.cfg x.cfg).css })).runs[r]? = some x' ∧
        PS u (if tm.dur = 0 then
          MotionU.finishRun C (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) r
        else u3.setRun r (fun y => { y with phase := .play tm, styled := (C.cfg x.cfg).css }))
          (if x'.phase.isFin then endOf x else none) := by
    intro tm
    split
    · have h4' := h3.trans (ps_setRun u3 r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })
        (fun _ _ => ⟨rfl, rfl, rfl, rfl, id, id, id⟩))
      have r4 := setRun_self u3 r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro }) r3
      obtain ⟨p5, f5⟩ := ps_finishRun C _ r r4
      have hlt : r < (MotionU.finishRun C (u3.setRun r (fun y => { y with styled := (C.cfg x.cfg).css && !y.intro })) r).runs.length := by
        rw [p5.rlen]; exact (List.getElem?_eq_some_iff.mp r4).1
      refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
      rw [f5 _ (List.getElem?_eq_getElem hlt), ite_eq_left rfl]
      exact h4'.trans p5
    · refine ⟨_, setRun_self u3 r _ r3, ?_⟩
      exact h3.trans (ps_setRun u3 r _ (fun y hy => by
        rw [r3] at hy; cases hy; exact ⟨rfl, rfl, rfl, rfl, id, id, fun _ => hf⟩))
  exact key _

end SvelteRender.Pkg13Transitions03
