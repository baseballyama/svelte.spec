/-
  Annex D.6 (SvelteRender), area motion-int: the removals of the tree of the machine of removable
  units (`MotionUnits.lean`) on its reachable states, and what they say about the document
  (sec-outros, sec-pausetransitions, transition.outro.wait, transition.outro.each-group).

  `remsL` lists the removals of the units of a tree that are being removed. On every reachable
  state (`Reach` of `MotionIntReach.lean`) these removals are distinct, live, and include every
  pending removal (`RI`): a unit whose removal has not called `done` is still in the tree, and the
  tree holds no unit whose removal was cancelled. Together with the distinctness, the sweep that
  ends every step leaves no unit that the sweep would destroy (`Swept`): a finished branch of
  `#if`, `#key` or `<svelte:element>` is never in the tree of a reachable state, and a finished item
  of an each block is in it only while an item of its outro group in the same block has not
  finished.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-int.
-/
import SvelteRender.MotionIntReach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Live

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] {C : UCtx F}

/-! ## Changes of removals by the closure of PauseTransitions (sec-pausetransitions step 4.a) -/

/-- (sec-pausetransitions step 4.a) A change of the removals by the closure of PauseTransitions only: the same removals, each
    as live as before, and pending only if it was pending. -/
def Dec (a b : List UPend) : Prop :=
  b.length = a.length ∧ ∀ (q : Nat) (x' : UPend), b[q]? = some x' → ∃ x : UPend, a[q]? = some x ∧ x'.live = x.live ∧
    ((x'.live && !x'.done) = true → (x.live && !x.done) = true)

theorem Dec.refl (a : List UPend) : Dec a a := ⟨rfl, fun _ x' h => ⟨x', h, rfl, id⟩⟩

theorem Dec.of_eq {a b : List UPend} (h : b = a) : Dec a b := h ▸ Dec.refl a

theorem Dec.trans {a b c : List UPend} (h1 : Dec a b) (h2 : Dec b c) : Dec a c := by
  refine ⟨by rw [h2.1, h1.1], fun q z hz => ?_⟩
  obtain ⟨y, hy, e1, i1⟩ := h2.2 q z hz
  obtain ⟨x, hx, e2, i2⟩ := h1.2 q y hy
  exact ⟨x, hx, e1.trans e2, fun h => i2 (i1 h)⟩

theorem Dec.cl (S : UState F) (p : Nat) : Dec S.pends (MotionU.decr S p).pends := by
  unfold MotionU.decr
  split
  · rename_i x hx
    split
    · rename_i hc
      split
      · refine ⟨by simp [UState.setPend], fun q z hz => ?_⟩
        simp only [UState.setPend, List.getElem?_modify] at hz
        cases hq : S.pends[q]? with
        | none => simp [hq] at hz
        | some y =>
          rw [hq] at hz
          by_cases e : p = q
          · subst e; simp at hz; subst hz; refine ⟨y, rfl, rfl, by simp⟩
          · simp [e] at hz; subst hz; exact ⟨_, rfl, rfl, id⟩
      · refine ⟨by simp [UState.setPend], fun q z hz => ?_⟩
        simp only [UState.setPend, List.getElem?_modify] at hz
        cases hq : S.pends[q]? with
        | none => simp [hq] at hz
        | some y =>
          rw [hq] at hz
          by_cases e : p = q
          · subst e; simp at hz; subst hz; exact ⟨y, rfl, rfl, by simp⟩
          · simp [e] at hz; subst hz; exact ⟨_, rfl, rfl, id⟩
    · exact Dec.refl _
  · exact Dec.refl _

theorem Dec.cl' {a : List UPend} {S : UState F} (h : S.pends = a) (p : Nat) : Dec a (MotionU.decr S p).pends :=
  h ▸ Dec.cl S p

theorem dec_finishRun (S : UState F) (r : Nat) : Dec S.pends (finishRun C S r).pends := by
  unfold MotionU.finishRun
  cases h : S.run? r with
  | none => exact Dec.refl _
  | some x =>
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      first
      | (refine Dec.cl' ?_ _; rfl)
      | (apply Dec.of_eq; rfl)
      | (apply Dec.of_eq; simp [UState.setRun, UState.addLog, UState.setMgr, abortOpt_pends]; done)

theorem dec_abortOpt (S : UState F) (o : Option Nat) : Dec S.pends (abortOpt S o).pends :=
  Dec.of_eq (abortOpt_pends S o)

theorem dec_startRun (S : UState F) (r : Nat) : Dec S.pends (startRun C S r).pends := by
  unfold MotionU.startRun
  cases h : S.run? r with
  | none => exact Dec.refl _
  | some x =>
    simp only
    repeat' split
    all_goals first
      | (apply Dec.of_eq; rfl)
      | (apply Dec.of_eq; simp [abortOpt_pends, UState.setRun, UState.addLog]; done)
      | (refine (Dec.of_eq ?_).trans (dec_finishRun _ _); simp [abortOpt_pends, UState.setRun, UState.addLog]; done)

theorem dec_runTransition (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (d intro : Bool) (cp pend : Option Nat) :
    Dec S.pends (runTransition C S el m c d intro cp pend).1.pends := by
  unfold MotionU.runTransition
  simp only
  repeat' split
  all_goals first
    | (apply Dec.of_eq; rfl)
    | (apply Dec.of_eq; simp [UState.setRun, UState.addLog]; done)
    | (refine (Dec.of_eq ?_).trans (dec_startRun _ _); simp [UState.setRun, UState.addLog]; done)

theorem dec_getConfig (S : UState F) (m : Nat) : Dec S.pends (getConfig C S m).1.pends :=
  Dec.of_eq (getConfig_pends C S m)

theorem getConfig_eq {S S2 : UState F} {m : Nat} {o : Option (Nat × Bool)} (h : getConfig C S m = (S2, o)) :
    S2.pends = S.pends := by
  have := getConfig_pends C S m; rw [h] at this; exact this

theorem dec_transitionIn (S : UState F) (m : Nat) : Dec S.pends (transitionIn C S m).pends := by
  unfold MotionU.transitionIn
  split
  · exact Dec.refl _
  · split
    · exact Dec.refl _
    · rename_i x hx
      simp only
      split
      · split
        · split <;> (try split) <;> (apply Dec.of_eq; simp [MotionU.abortRun, UState.setRun, UState.addLog])
        · apply Dec.of_eq; rfl
      · split
        · rename_i S2 hg
          apply Dec.of_eq
          simp only [getConfig_eq hg]
          split <;> simp [abortOpt_pends]
        · rename_i S2 c d hg
          refine Dec.trans ?_ (dec_runTransition (C := C) S2 _ _ _ _ _ _ _)
          apply Dec.of_eq
          simp only [getConfig_eq hg]
          split <;> simp [abortOpt_pends]

theorem dec_transitionOut (S : UState F) (m p : Nat) : Dec S.pends (transitionOut C S m p).pends := by
  unfold MotionU.transitionOut
  split
  · exact Dec.refl _
  · split
    · exact Dec.refl _
    · rename_i x hx
      simp only
      split
      · exact Dec.cl S p
      · split
        · rename_i S2 hg
          apply Dec.of_eq
          simp only [getConfig_eq hg]
          split <;> simp
        · rename_i S2 c d hg
          refine Dec.trans ?_ (dec_runTransition (C := C) S2 _ _ _ _ _ _ _)
          apply Dec.of_eq
          simp only [getConfig_eq hg]
          split <;> simp

theorem dec_intros : ∀ (ms : List Nat) (S : UState F), Dec S.pends (intros C S ms).pends
  | [], _ => Dec.refl _
  | m :: ms, S => (dec_transitionIn S m).trans (dec_intros ms _)

theorem dec_applyAnimation (S : UState F) (iid a f t : Nat) : Dec S.pends (applyAnimation C S iid a f t).pends := by
  unfold MotionU.applyAnimation
  simp only
  split <;> split
  all_goals first
    | (apply Dec.of_eq; rfl)
    | (show Dec S.pends (runTransition C _ iid none a false true none none).1.pends
       exact (Dec.of_eq rfl).trans (dec_runTransition (C := C) _ _ _ _ _ _ _ _))

theorem Dec.live_eq {S S' : UState F} (h : Dec S.pends S'.pends) (q : Nat) : liveb S' q = liveb S q := by
  unfold liveb
  cases e : S'.pends[q]? with
  | none =>
    have : S.pends[q]? = none := by
      rw [List.getElem?_eq_none_iff] at e ⊢; rw [← h.1]; exact e
    rw [this]
  | some x' =>
    obtain ⟨x, hx, e1, -⟩ := h.2 q x' e
    rw [hx]; exact e1

theorem Dec.pend_of {S S' : UState F} (h : Dec S.pends S'.pends) (q : Nat) (hq : pendb S' q = true) : pendb S q = true := by
  unfold MotionU.pendb at hq ⊢
  cases e : S'.pends[q]? with
  | none => rw [e] at hq; cases hq
  | some x' =>
    rw [e] at hq
    obtain ⟨x, hx, -, i⟩ := h.2 q x' e
    rw [hx]; exact i hq

/-- The closure of PauseTransitions over the managers of a removal (sec-pausetransitions step 4). -/
theorem dec_fold_out (p : Nat) : ∀ (ms : List Nat) (S : UState F),
    Dec S.pends (ms.foldl (fun S m => transitionOut C S m p) S).pends
  | [], _ => Dec.refl _
  | m :: ms, S => (dec_transitionOut S m p).trans (dec_fold_out p ms _)

theorem destroyEl_pends (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    (destroyEl S v iid ms).pends = S.pends := by
  rw [destroyEl_eq]
  have hf : ∀ (l : List Nat) (S : UState F), (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S).pends = S.pends := by
    intro l
    induction l with
    | nil => intro S; rfl
    | cons m l ih =>
      intro S
      simp only [List.foldl_cons]
      rw [ih]
      cases h : S.mgr? m <;> simp [UState.setMgr, abortOpt_pends]
  have e1 : ∀ (S : UState F), (dRec S iid).pends = S.pends := fun _ => rfl
  have e2 : ∀ (S : UState F), (dTd S v iid).pends = S.pends := fun S => by unfold dTd; split <;> rfl
  have e3 : ∀ (S : UState F), (dAnim S iid).pends = S.pends := fun S => by unfold dAnim; split <;> rfl
  rw [e1, e2, e3]; exact hf ms S

/-! ## The removals of the tree (sec-outros, sec-pausetransitions) -/

mutual
/-- (sec-outros, sec-pausetransitions) The removals of the units of content that are being
    removed, in document order. -/
def remsL : List INode → List Nat
  | [] => []
  | .el _ _ kids :: rest => remsL kids ++ remsL rest
  | .slot _ us :: rest => remsU us ++ remsL rest
/-- (sec-outros) The removals of units and of the units in their content. -/
def remsU : List IUnit → List Nat
  | [] => []
  | .mk _ st _ kids :: rest => (stOwner st).toList ++ remsL kids ++ remsU rest
end

theorem remsU_append (a b : List IUnit) : remsU (a ++ b) = remsU a ++ remsU b := by
  induction a with
  | nil => simp [remsU]
  | cons u a ih =>
    obtain ⟨k, st, g, kids⟩ := u
    simp [remsU, ih]

theorem remsU_one (k : Val) (st : USt) (g : Option Nat) (kids : List INode) :
    remsU [IUnit.mk k st g kids] = (stOwner st).toList ++ remsL kids := by simp [remsU]

theorem remsL_cons (i : INode) (rest : List INode) : remsL (i :: rest) = remsL [i] ++ remsL rest := by
  cases i <;> simp [remsL]

/-- Instantiated content has no unit being removed (sec-instantiatefragment). -/
theorem rems_instL : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    remsL (instL C S inn path ns).2.1 = []
  | [], inn, path, S => by simp [instL, remsL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL kids, rems_instL rest]; rfl
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]
    split
    · simp [remsU, stOwner, rems_instL kids]
    · simp [remsU]
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]
    simp [remsU, stOwner, rems_instL kids]
  | .each id v body :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat), remsU P.2.1 = [] →
        remsU (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).2.1 = [] := by
      intro ks
      induction ks with
      | nil => intro P h; exact h
      | cons k ks ih =>
        intro P h
        apply ih
        simp [remsU_append, h, remsU, stOwner, rems_instL body]
    rw [List.append_nil]; exact key _ (S, [], []) (by simp [remsU])
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]
    split
    · simp [remsU, stOwner, remsL, rems_instL kids]
    · simp [remsU]
  | .later kids :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]; simp [remsU]
  | .nested :: rest, inn, path, S => by
    simp only [instL, remsL]
    rw [rems_instL rest]; simp [remsU]

/-- (sec-pausetransitions, sec-outros) The removals `T` of the tree: each once, each live
    (neither cancelled by ResumeTransitions nor by the destruction of an enclosing unit), and
    every pending removal among them. -/
structure RI (S : UState F) (T : List Nat) : Prop where
  nd : T.Nodup
  lv : ∀ q ∈ T, liveb S q = true
  pd : ∀ q, pendb S q = true → q ∈ T

theorem RI.perm {S : UState F} {T T' : List Nat} (h : T.Perm T') (I : RI S T) : RI S T' :=
  ⟨h.nodup_iff.mp I.nd, fun q hq => I.lv q (h.mem_iff.mpr hq), fun q hq => h.mem_iff.mp (I.pd q hq)⟩

theorem RI.of_dec {S S' : UState F} {T : List Nat} (I : RI S T) (h : Dec S.pends S'.pends) : RI S' T :=
  ⟨I.nd, fun q hq => by rw [h.live_eq]; exact I.lv q hq, fun q hq => I.pd q (h.pend_of q hq)⟩

theorem RI.of_pends {S S' : UState F} {T : List Nat} (I : RI S T) (h : S'.pends = S.pends) : RI S' T :=
  I.of_dec (Dec.of_eq h)

/-- A removal that is not pending can leave the list (sec-outros: its `done` was called). -/
theorem RI.drop {S : UState F} {E X : List Nat} (I : RI S (E ++ X)) (hx : ∀ q ∈ X, pendb S q = false) : RI S E := by
  refine ⟨(List.nodup_append.mp I.nd).1, fun q hq => I.lv q (List.mem_append_left _ hq), fun q hq => ?_⟩
  rcases List.mem_append.mp (I.pd q hq) with h | h
  · exact h
  · rw [hx q h] at hq; cases hq

/-- Cancelling a removal of the list (sec-resumetransitions step 2, sec-destroyeffect). -/
theorem RI.cancel {S : UState F} {E : List Nat} {p : Nat} (I : RI S (p :: E)) :
    RI (S.setPend p (fun x => { x with live := false })) E := by
  have nd := I.nd
  simp only [List.nodup_cons] at nd
  refine ⟨nd.2, fun q hq => ?_, fun q hq => ?_⟩
  · have hne : p ≠ q := fun e => nd.1 (e ▸ hq)
    have := I.lv q (List.mem_cons_of_mem _ hq)
    simpa [liveb, UState.setPend, List.getElem?_modify, hne] using this
  · by_cases e : p = q
    · subst e
      simp [MotionU.pendb, UState.setPend] at hq
      cases h : S.pends[p]? <;> simp [h] at hq
    · have : pendb S q = true := by
        simpa [MotionU.pendb, UState.setPend, List.getElem?_modify, e] using hq
      rcases List.mem_cons.mp (I.pd q this) with h | h
      · exact absurd h.symm e
      · exact h

/-- A new removal of PauseTransitions (sec-pausetransitions step 2) joins the list. -/
theorem RI.push {S : UState F} {T : List Nat} (I : RI S T) (x : UPend) (hx : x.live = true) :
    RI ({ S with pends := S.pends ++ [x] } : UState F) (S.pends.length :: T) := by
  have hlt : ∀ q ∈ T, q < S.pends.length := by
    intro q hq
    have := I.lv q hq
    unfold liveb at this
    cases e : S.pends[q]? with
    | none => rw [e] at this; cases this
    | some _ => exact (List.getElem?_eq_some_iff.mp e).1
  refine ⟨List.nodup_cons.mpr ⟨fun h => Nat.lt_irrefl _ (hlt _ h), I.nd⟩, fun q hq => ?_, fun q hq => ?_⟩
  · rcases List.mem_cons.mp hq with e | e
    · subst e; simp [liveb, hx]
    · have := I.lv q e
      have hq' := hlt q e
      simp only [liveb, List.getElem?_append_left hq'] at this ⊢; exact this
  · by_cases e : q < S.pends.length
    · have : pendb S q = true := by simpa [MotionU.pendb, List.getElem?_append_left e] using hq
      exact List.mem_cons_of_mem _ (I.pd q this)
    · by_cases e2 : q = S.pends.length
      · subst e2; exact List.mem_cons_self
      · have : (S.pends ++ [x])[q]? = none := List.getElem?_eq_none (by simp; omega)
        simp [MotionU.pendb, this] at hq

theorem permN {l1 l2 : List Nat} (h : ∀ a, l1.count a = l2.count a) : l1.Perm l2 :=
  List.perm_iff_count.mpr h

/-! ## Operations on the removals of the tree -/

mutual
/-- Destroying content (sec-destroyeffect) cancels the removals of its units and of nothing else
    (transition.outro.local). -/
theorem ri_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F) (E : List Nat),
    RI S (E ++ remsL ns) → RI (destroyL S v ns) E
  | [], S, E, I => by simpa [destroyL, remsL] using I
  | .el iid ms kids :: rest, S, E, I => by
    simp only [destroyL]
    simp only [remsL] at I
    have I1 : RI (destroyEl S v iid ms) (E ++ remsL rest ++ remsL kids) :=
      (I.of_pends (destroyEl_pends S v iid ms)).perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))
    exact ri_destroyL v rest _ E (ri_destroyL v kids _ (E ++ remsL rest) I1)
  | .slot sc us :: rest, S, E, I => by
    simp only [destroyL]
    simp only [remsL] at I
    exact ri_destroyL v rest _ E (ri_destroyU v us S (E ++ remsL rest)
      (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))))
/-- Destroying units (sec-destroyeffect) cancels their removals (transition.outro.local). -/
theorem ri_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F) (E : List Nat),
    RI S (E ++ remsU us) → RI (destroyU S v us) E
  | [], S, E, I => by simpa [destroyU, remsU] using I
  | .mk k st g kids :: rest, S, E, I => by
    simp only [remsU] at I
    cases st with
    | on =>
      simp only [destroyU]
      simp only [stOwner, Option.toList, List.nil_append] at I
      exact ri_destroyU v rest _ E (ri_destroyL v kids S (E ++ remsU rest)
        (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))))
    | leaving p =>
      simp only [destroyU]
      simp only [stOwner, Option.toList] at I
      have I0 := RI.cancel (S := S) (p := p) (E := E ++ remsU rest ++ remsL kids)
        (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
      exact ri_destroyU v rest _ E (ri_destroyL v kids _ (E ++ remsU rest) I0)
end

/-- PauseTransitions (sec-pausetransitions) adds the new removal with the unit that it removes. -/
theorem ri_pauseUnit (C : UCtx F) {S : UState F} {E : List Nat} (grp : Option Nat) (k : Val) (st : USt)
    (g0 : Option Nat) (kids : List INode) (I : RI S (E ++ remsL kids)) :
    RI (pauseUnit C S grp (.mk k st g0 kids)).1 (E ++ remsU [(pauseUnit C S grp (.mk k st g0 kids)).2]) := by
  rw [pauseUnit_fst, pauseUnit_snd, remsU_one]
  have I1 := I.push ⟨(tOfL S true kids).length, true, (tOfL S true kids).isEmpty, S.view⟩ rfl
  refine (I1.of_dec (dec_fold_out (C := C) _ _ _)).perm (permN (fun a => ?_))
  simp [stOwner, List.count_append, List.count_cons]; try omega

theorem resumeUnit_snd (C : UCtx F) (S : UState F) (k : Val) (p : Nat) (g0 : Option Nat) (kids : List INode) :
    (resumeUnit C S (.mk k (.leaving p) g0 kids)).2 = .mk k .on none kids := rfl

/-- ResumeTransitions (sec-resumetransitions) cancels the removal of the unit, which is shown again. -/
theorem ri_resumeUnit (C : UCtx F) {S : UState F} {E : List Nat} (k : Val) (p : Nat) (g0 : Option Nat)
    (kids : List INode) (I : RI S (E ++ remsU [IUnit.mk k (.leaving p) g0 kids])) :
    RI (resumeUnit C S (.mk k (.leaving p) g0 kids)).1 (E ++ remsU [(resumeUnit C S (.mk k (.leaving p) g0 kids)).2]) := by
  rw [resumeUnit_snd, remsU_one]
  simp only [remsU_one, stOwner, Option.toList] at I
  have I0 := RI.cancel (S := S) (p := p) (E := E ++ remsL kids)
    (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  simp only [resumeUnit, stOwner, Option.toList, List.nil_append]
  exact I0.of_dec (dec_intros (C := C) _ _)

/-- A finished unit (its `done` was called) is not pending (sec-outros). -/
theorem done_not_pending {S : UState F} {k : Val} {st : USt} {g : Option Nat} {kids : List INode}
    (h : unitDone S (.mk k st g kids) = true) : ∀ q ∈ (stOwner st).toList, pendb S q = false := by
  intro q hq
  cases st with
  | on => simp [stOwner] at hq
  | leaving p =>
    simp only [stOwner, Option.toList, List.mem_singleton] at hq
    subst hq
    simp only [unitDone, IUnit.st] at h
    simp only [MotionU.pendb]
    cases hx : S.pends[q]? with
    | none => rfl
    | some x => simp [hx] at h; simp [h.2]

mutual
/-- The sweep (sec-outros) removes finished units, whose removals are not pending, and destroys
    their content. -/
theorem ri_sweepL : ∀ (ns : List INode) (S : UState F) (E : List Nat),
    RI S (E ++ remsL ns) → RI (sweepL S ns).1 (E ++ remsL (sweepL S ns).2)
  | [], S, E, I => by simpa [sweepL, remsL] using I
  | .el iid ms kids :: rest, S, E, I => by
    simp only [sweepL]
    simp only [remsL] at I ⊢
    have h1 := ri_sweepL kids S (E ++ remsL rest) (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
    have h2 := ri_sweepL rest _ (E ++ remsL (sweepL S kids).2)
      (h1.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
    exact h2.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))
  | .slot sc us :: rest, S, E, I => by
    simp only [sweepL]
    simp only [remsL] at I ⊢
    have h1 := ri_sweepU us us S (E ++ remsL rest) (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
    have h2 := ri_sweepL rest _ (E ++ remsU (sweepU S us us).2)
      (h1.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
    exact h2.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))
theorem ri_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F) (E : List Nat),
    RI S (E ++ remsU us) → RI (sweepU S all us).1 (E ++ remsU (sweepU S all us).2)
  | [], S, E, I => by simpa [sweepU, remsU] using I
  | .mk k st g kids :: rest, S, E, I => by
    simp only [remsU] at I
    simp only [sweepU]
    split
    · rename_i hr
      have hd : unitDone S (.mk k st g kids) = true := by
        simp only [removable, Bool.and_eq_true] at hr; exact hr.1
      have I0 : RI S (E ++ remsU rest ++ remsL kids) :=
        RI.drop (X := (stOwner st).toList) (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
          (done_not_pending hd)
      exact ri_sweepU all rest _ E (ri_destroyL _ kids S (E ++ remsU rest) I0)
    · have h1 := ri_sweepL kids S (E ++ (stOwner st).toList ++ remsU rest)
        (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
      have h2 := ri_sweepU all rest _ (E ++ (stOwner st).toList ++ remsL (sweepL S kids).2)
        (h1.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
      simp only [remsU]
      exact h2.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega))
end

/-! ## Updates of blocks (sec-updatebranchslot, sec-createeachblock, sec-createsvelteelement) -/

/-- Instantiation and its intros (sec-instantiatefragment, sec-maybescheduleintro) add no removal. -/
theorem ri_create {S : UState F} {E : List Nat} (I : RI S E) (inn : Option Bool) (path : List Nat)
    (ns : List UNode) :
    RI (intros C (instL C S inn path ns).1 (instL C S inn path ns).2.2) (E ++ remsL (instL C S inn path ns).2.1) := by
  rw [rems_instL, List.append_nil]
  exact (I.of_pends (inst_facts (C := C) ns inn path S).1.p).of_dec (dec_intros (C := C) _ _)

theorem ri_fold_units {α : Type} (st : α → UState F) (ou : α → List IUnit) (step : α → IUnit → α)
    (Q R : IUnit → Prop)
    (hs : ∀ acc u E, Q u → (∀ v ∈ ou acc, R v) → RI (st acc) (E ++ remsU (ou acc) ++ remsU [u]) →
      RI (st (step acc u)) (E ++ remsU (ou (step acc u))) ∧ ∀ v ∈ ou (step acc u), R v) :
    ∀ (us : List IUnit) (acc : α) (E : List Nat), (∀ u ∈ us, Q u) → (∀ v ∈ ou acc, R v) →
      RI (st acc) (E ++ remsU (ou acc) ++ remsU us) →
      RI (st (us.foldl step acc)) (E ++ remsU (ou (us.foldl step acc))) ∧ ∀ v ∈ ou (us.foldl step acc), R v
  | [], acc, E, _, hr, I => ⟨by simpa [remsU] using I, hr⟩
  | u :: us, acc, E, hq, hr, I => by
    simp only [List.foldl_cons]
    obtain ⟨h1, r1⟩ := hs acc u (E ++ remsU us) (hq u (by simp)) hr (I.perm (by
      rw [show u :: us = [u] ++ us from rfl, remsU_append]
      exact permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
    exact ri_fold_units st ou step Q R hs us _ E (fun v hv => hq v (by simp [hv])) r1
      (h1.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))


theorem ri_slotUpd (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S E k, RI S E → RI (create S k).1 (E ++ remsL (create S k).2) ∧ P (create S k).2)
    (hu : ∀ S E ks, P ks → RI S (E ++ remsL ks) → RI (upd S ks).1 (E ++ remsL (upd S ks).2) ∧ P (upd S ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, P u.kids) (S : UState F) (E : List Nat)
    (I : RI S (E ++ remsU us)) :
    RI (slotUpd C S want create upd us).1 (E ++ remsU (slotUpd C S want create upd us).2) ∧
    ∀ u ∈ (slotUpd C S want create upd us).2, P u.kids := by
  unfold MotionU.slotUpd
  simp only
  have h23 : RI (match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])).1
      (E ++ remsU (match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])).2) ∧ ∀ u ∈ ((match want with
        | none => (S, us)
        | some k =>
          if (us.any fun u => u.key == k) = true then
            List.foldl
              (fun (acc : UState F × List IUnit) (u : IUnit) =>
                if (u.key == k) = true then
                  match u.st with
                  | USt.leaving _ => ((resumeUnit C acc.fst u).fst, acc.snd ++ [(resumeUnit C acc.fst u).snd])
                  | USt.on => (acc.fst, acc.snd ++ [u])
                else (acc.fst, acc.snd ++ [u]))
              (S, []) us
          else ((create S k).fst, us ++ [IUnit.mk k USt.on none (create S k).snd])) : UState F × List IUnit).2, P u.kids := by
    split
    · exact ⟨I, hP⟩
    · rename_i k
      split
      · refine ri_fold_units Prod.fst Prod.snd _ (fun u => P u.kids) (fun u => P u.kids) ?_ us (S, []) E hP
          (by simp) (by simpa [remsU] using I)
        intro acc u E' hq hr I'
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only [IUnit.st, IUnit.key, IUnit.kids] at I' hq hr ⊢
        by_cases hk : (k' == k) = true
        · simp only [hk, ↓reduceIte]
          cases st with
          | leaving p =>
            simp only
            have h1 := ri_resumeUnit C (E := E' ++ remsU out) k' p g kids I'
            rw [remsU_append]
            exact ⟨by simpa [List.append_assoc] using h1, mem_snoc_of hr hq⟩
          | on =>
            simp only
            rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
        · simp only [hk, Bool.false_eq_true, ↓reduceIte]
          rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
      · obtain ⟨h1, h2⟩ := hc S (E ++ remsU us) k I
        refine ⟨?_, mem_snoc_of hP h2⟩
        simp only [remsU_append, remsU_one, stOwner, Option.toList, List.nil_append]
        simpa [List.append_assoc] using h1
  have hs : ∀ (acc : UState F × List IUnit) (u : IUnit) (E' : List Nat), P u.kids →
      (∀ v ∈ acc.2, P v.kids) → RI acc.1 (E' ++ remsU acc.2 ++ remsU [u]) →
      RI (if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])).1
        (E' ++ remsU (if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])).2) ∧ ∀ v ∈ ((if (some u.key == want) = true then
            match u.st with
            | USt.on => ((upd acc.fst u.kids).fst, acc.snd ++ [u.withKids (upd acc.fst u.kids).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.fst none u).fst, acc.snd ++ [(pauseUnit C acc.fst none u).snd])
            | USt.leaving _ => (acc.fst, acc.snd ++ [u])) : UState F × List IUnit).2, P v.kids := by
    intro acc u E' hq hr I'
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at I' hq hr ⊢
    by_cases hk : (some k == want) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [remsU_one] at I'
        simp only [stOwner, Option.toList, List.nil_append] at I'
        obtain ⟨h, hp⟩ := hu S1 (E' ++ remsU out) kids hq I'
        rw [remsU_append, remsU_one]
        exact ⟨by simpa [stOwner, Option.toList, List.append_assoc] using h, mem_snoc_of hr hp⟩
      | leaving p =>
        simp only
        rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [remsU_one] at I'
        simp only [stOwner, Option.toList, List.nil_append] at I'
        have h1 := ri_pauseUnit C (E := E' ++ remsU out) none k .on g kids I'
        rw [remsU_append]
        exact ⟨by simpa [List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | leaving p =>
        simp only
        rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
  obtain ⟨h0, p0⟩ := h23
  exact ri_fold_units Prod.fst Prod.snd _ (fun u => P u.kids) (fun u => P u.kids) hs _ (_, []) E p0 (by simp)
    (by simp only [remsU.eq_1, List.append_nil]; exact h0)


theorem ri_foldl {β : Type} {T : List Nat} (f : UState F → β → UState F)
    (hf : ∀ S b, RI S T → RI (f S b) T) : ∀ (l : List β) (S : UState F), RI S T → RI (l.foldl f S) T
  | [], _, I => I
  | b :: l, S, I => ri_foldl f hf l _ (hf S b I)

theorem ri_fold_keys {E : List Nat} (R : IUnit → Prop)
    (step : UState F × List IUnit → Nat → UState F × List IUnit)
    (hs : ∀ acc k, (∀ v ∈ acc.2, R v) → RI acc.1 (E ++ remsU acc.2) →
      RI (step acc k).1 (E ++ remsU (step acc k).2) ∧ ∀ v ∈ (step acc k).2, R v) :
    ∀ (l : List Nat) (acc : UState F × List IUnit), (∀ v ∈ acc.2, R v) → RI acc.1 (E ++ remsU acc.2) →
      RI (l.foldl step acc).1 (E ++ remsU (l.foldl step acc).2) ∧ ∀ v ∈ (l.foldl step acc).2, R v
  | [], _, hr, I => ⟨I, hr⟩
  | k :: l, acc, hr, I => by
    obtain ⟨I1, r1⟩ := hs acc k hr I
    exact ri_fold_keys R step hs l _ r1 I1

theorem ri_eachUpd (anim : Option Nat) (oldKs ks : List Nat) (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (P : List INode → Prop)
    (hc : ∀ S E k, RI S E → RI (create S k).1 (E ++ remsL (create S k).2) ∧ P (create S k).2)
    (hu : ∀ S E k ks, P ks → RI S (E ++ remsL ks) → RI (upd S k ks).1 (E ++ remsL (upd S k ks).2) ∧ P (upd S k ks).2)
    (us : List IUnit) (hP : ∀ u ∈ us, P u.kids) (S : UState F) (E : List Nat)
    (I : RI S (E ++ remsU us)) :
    RI (eachUpd C S anim oldKs ks create upd us).1 (E ++ remsU (eachUpd C S anim oldKs ks create upd us).2) ∧
    ∀ u ∈ (eachUpd C S anim oldKs ks create upd us).2, P u.kids := by
  -- the step of the items (sec-createeachblock step 3.d.v and 3.f)
  have hstep : ∀ (g : Nat) (acc : UState F × List IUnit × List Val) (u : IUnit) (E' : List Nat),
      P u.kids → (∀ v ∈ acc.2.1, P v.kids) → RI acc.1 (E' ++ remsU acc.2.1 ++ remsU [u]) →
      RI (if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).1
        (E' ++ remsU (if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).2.1) ∧
      ∀ v ∈ ((if selected ks u = true then
            match u.st with
            | USt.leaving _ =>
              ((resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).1,
                acc.2.1 ++ [(resumeUnit C (match itemEl u.kids with
                  | some iid => { acc.1 with fixed := acc.1.fixed.filter (· != iid) }
                  | none => acc.1) u).2], acc.2.2 ++ [u.key])
            | USt.on =>
              ((upd acc.1 (u.key.headD 0) u.kids).1, acc.2.1 ++ [u.withKids (upd acc.1 (u.key.headD 0) u.kids).2],
                acc.2.2)
          else
            match u.st with
            | USt.on => ((pauseUnit C acc.1 (some g) u).1, acc.2.1 ++ [(pauseUnit C acc.1 (some g) u).2], acc.2.2)
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)) : UState F × List IUnit × List Val).2.1, P v.kids := by
    intro g acc u E' hq hr I'
    obtain ⟨S1, out, res⟩ := acc
    obtain ⟨k, st, g0, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.withKids, IUnit.key] at I' hq hr ⊢
    by_cases hk : selected ks (IUnit.mk k st g0 kids) = true
    · simp only [hk, ↓reduceIte]
      cases st with
      | leaving p =>
        simp only
        have I0 : RI (match itemEl kids with
            | some iid => { S1 with fixed := S1.fixed.filter (· != iid) }
            | none => S1) (E' ++ remsU out ++ remsU [IUnit.mk k (.leaving p) g0 kids]) := by
          split
          · exact I'.of_pends rfl
          · exact I'
        have h1 := ri_resumeUnit C (E := E' ++ remsU out) k p g0 kids I0
        rw [remsU_append]
        exact ⟨by simpa [List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | on =>
        simp only
        rw [remsU_one] at I'
        simp only [stOwner, Option.toList, List.nil_append] at I'
        obtain ⟨h, hp⟩ := hu S1 (E' ++ remsU out) (k.headD 0) kids hq I'
        rw [remsU_append, remsU_one]
        exact ⟨by simpa [stOwner, Option.toList, List.append_assoc] using h, mem_snoc_of hr hp⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
      cases st with
      | on =>
        simp only
        rw [remsU_one] at I'
        simp only [stOwner, Option.toList, List.nil_append] at I'
        have h1 := ri_pauseUnit C (E := E' ++ remsU out) (some g) k .on g0 kids I'
        rw [remsU_append]
        exact ⟨by simpa [List.append_assoc] using h1, mem_snoc_of hr hq⟩
      | leaving p =>
        simp only
        rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I', mem_snoc_of hr hq⟩
  -- the creation of the new items (step 3.d.vi)
  have hcr : ∀ (E : List Nat) (acc : UState F × List IUnit) (k : Nat), (∀ v ∈ acc.2, P v.kids) →
      RI acc.1 (E ++ remsU acc.2) →
      RI (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).1
      (E ++ remsU (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).2) ∧
      ∀ v ∈ ((if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])) : UState F × List IUnit).2, P v.kids := by
    intro E acc k hr I'
    split
    · exact ⟨I', hr⟩
    · obtain ⟨h1, h2⟩ := hc acc.1 (E ++ remsU acc.2) k I'
      refine ⟨?_, mem_snoc_of hr h2⟩
      simp only [remsU_append, remsU_one, stOwner, Option.toList, List.nil_append]
      simpa [List.append_assoc] using h1
  -- the fixing of the removed items and the group (animate.fix, transition.outro.each-group)
  have hfix : ∀ (S1 : UState F), RI S1 (E ++ remsU us) → ∀ (rm : List IUnit),
      RI (rm.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S1) (E ++ remsU us) := by
    intro S1 I1 rm
    refine ri_foldl _ (fun S u I => ?_) rm S1 I1
    split
    · split
      · exact I.of_pends rfl
      · exact I.of_pends rfl
    · exact I
  have hg : RI (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
      else { S with ngroups := S.ngroups + 1 }) (E ++ remsU us) := by
    split
    · exact I
    · exact I.of_pends rfl
  unfold MotionU.eachUpd
  cases anim with
  | none =>
    simp only
    obtain ⟨h, hr⟩ := ri_fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => P u.kids) (fun u => P u.kids)
      (hstep S.ngroups) us ((if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
        else { S with ngroups := S.ngroups + 1 }), [], []) E hP (by simp)
      (by simp only [remsU.eq_1, List.append_nil]; exact hg)
    exact ri_fold_keys (E := E) (fun u => P u.kids) _ (hcr E) ks (_, _) hr h
  | some a =>
    simp only
    have hanim : ∀ (T : List Nat) (o : Option IUnit) (cnd : Bool) (f t : Nat) (S1 : UState F),
        RI S1 T → RI (match o with
          | some u => match itemEl u.kids with
            | some iid => if cnd = true then applyAnimation C S1 iid a f t else S1
            | none => S1
          | none => S1) T := by
      intro T o cnd f t S1 I1
      rcases o with _ | u
      · exact I1
      · simp only
        rcases itemEl u.kids with _ | iid
        · exact I1
        · simp only
          cases cnd
          · exact I1
          · exact I1.of_dec (dec_applyAnimation (C := C) _ _ _ _ _)
    obtain ⟨h, hr⟩ := ri_fold_units (fun (a : UState F × List IUnit × List Val) => a.1) (fun a => a.2.1) _
      (fun u => P u.kids) (fun u => P u.kids)
      (hstep S.ngroups) us ((List.filter (fun u => u.st == USt.on && !selected ks u) us).foldl
        (fun S u => match itemEl u.kids with
          | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
            else { S with fixed := S.fixed ++ [iid] }
          | none => S)
        (if (List.filter (fun u => u.st == USt.on && !selected ks u) us).isEmpty = true then S
          else { S with ngroups := S.ngroups + 1 }), [], []) E hP (by simp)
      (by simp only [remsU.eq_1, List.append_nil]; exact hfix _ hg _)
    obtain ⟨h2, r2⟩ := ri_fold_keys (E := E) (fun u => P u.kids) _ (hcr E) ks (_, _) hr h
    exact ⟨ri_foldl _ (fun S k I => hanim _ _ _ _ _ _ I) ks _ h2, r2⟩


theorem ri_el_case {S : UState F} {E : List Nat} {iid : Nat} {ms : List Nat} {kids rest : List INode}
    {kT rT : List UNode}
    (f g : UState F → List INode → UState F × List INode) (I : RI S (E ++ remsL (.el iid ms kids :: rest)))
    (h1 : ∀ E', RI S (E' ++ remsL kids) → RI (f S kids).1 (E' ++ remsL (f S kids).2) ∧ ConfL kT (f S kids).2)
    (h2 : ∀ E' S', RI S' (E' ++ remsL rest) → RI (g S' rest).1 (E' ++ remsL (g S' rest).2) ∧ ConfL rT (g S' rest).2) :
    RI (g (f S kids).1 rest).1 (E ++ remsL (.el iid ms (f S kids).2 :: (g (f S kids).1 rest).2)) ∧
      (ConfL kT (f S kids).2 ∧ ConfL rT (g (f S kids).1 rest).2) := by
  simp only [remsL] at I ⊢
  obtain ⟨a, ca⟩ := h1 (E ++ remsL rest)
    (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  obtain ⟨b, cb⟩ := h2 (E ++ remsL (f S kids).2) _
    (a.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  exact ⟨b.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)), ca, cb⟩

theorem ri_slot_case {S : UState F} {E : List Nat} {sc : Bool} {us : List IUnit} {rest : List INode}
    {rT : List UNode} (Q : List IUnit → Prop)
    (R : UState F × List IUnit) (g : UState F → List INode → UState F × List INode)
    (I : RI S (E ++ remsL (.slot sc us :: rest)))
    (h1 : ∀ E', RI S (E' ++ remsU us) → RI R.1 (E' ++ remsU R.2) ∧ Q R.2)
    (h2 : ∀ E' S', RI S' (E' ++ remsL rest) → RI (g S' rest).1 (E' ++ remsL (g S' rest).2) ∧ ConfL rT (g S' rest).2) :
    RI (g R.1 rest).1 (E ++ remsL (.slot sc R.2 :: (g R.1 rest).2)) ∧ (Q R.2 ∧ ConfL rT (g R.1 rest).2) := by
  simp only [remsL] at I ⊢
  obtain ⟨a, ca⟩ := h1 (E ++ remsL rest) (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  obtain ⟨b, cb⟩ := h2 (E ++ remsU R.2) _
    (a.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  exact ⟨b.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)), ca, cb⟩

theorem ri_keep_case {S : UState F} {E : List Nat} {i : INode} {rest : List INode}
    {R : UState F × List INode} {rT : List UNode} (I : RI S (E ++ remsL (i :: rest)))
    (ih : ∀ E', RI S (E' ++ remsL rest) → RI R.1 (E' ++ remsL R.2) ∧ ConfL rT R.2) :
    RI R.1 (E ++ remsL (i :: R.2)) ∧ ConfL rT R.2 := by
  rw [remsL_cons] at I ⊢
  obtain ⟨h, c⟩ := ih (E ++ remsL [i]) (by simpa [List.append_assoc] using I)
  exact ⟨by simpa [List.append_assoc] using h, c⟩

/-- The destruction of the shown units of a `<svelte:element>` whose tag changes
    (transition.svelte-element.replace) removes their removals from the tree. -/
theorem ri_destroyOn : ∀ (us : List IUnit) (S : UState F) (E : List Nat),
    RI S (E ++ remsU us) →
    RI (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S)
      (E ++ remsU (us.filter (fun u => u.st != USt.on)))
  | [], S, E, I => by simpa using I
  | .mk k st g kids :: us, S, E, I => by
    simp only [List.foldl_cons, List.filter_cons, IUnit.st.eq_1, IUnit.kids.eq_1]
    cases st with
    | on =>
      simp only [remsU, stOwner, Option.toList, List.nil_append] at I
      have h := ri_destroyL S.view kids S (E ++ remsU us)
        (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
      have e1 : (USt.on == USt.on) = true := rfl
      have e2 : (USt.on != USt.on) = false := rfl
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
      exact ri_destroyOn us _ E h
    | leaving p =>
      have h := ri_destroyOn us S (E ++ remsU [IUnit.mk k (.leaving p) g kids])
        (by rw [show IUnit.mk k (.leaving p) g kids :: us = [IUnit.mk k (.leaving p) g kids] ++ us from rfl,
          remsU_append] at I; simpa [List.append_assoc] using I)
      have e1 : (USt.leaving p == USt.on) = false := rfl
      have e2 : (USt.leaving p != USt.on) = true := rfl
      simp only [e1, e2, ↓reduceIte, Bool.false_eq_true]
      rw [show IUnit.mk k (.leaving p) g kids :: us.filter (fun u => u.st != USt.on) =
        [IUnit.mk k (.leaving p) g kids] ++ us.filter (fun u => u.st != USt.on) from rfl, remsU_append]
      simpa [List.append_assoc] using h

theorem ri_createDyn (C : UCtx F) {S : UState F} {E : List Nat} (I : RI S E) (id : Nat)
    (path : List Nat) (td : Option Nat) (dirs : List UDir) (kidsT : List UNode) :
    RI (intros C (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1 (some true)
        path kidsT).1 ((newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).2.2 ++
        (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1 (some true)
          path kidsT).2.2))
      (E ++ remsL [INode.el (newEl S id path td).2 (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs
        (some true)).2.1 (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1
          (some true) path kidsT).2.1]) := by
  have e : remsL [INode.el (newEl S id path td).2 (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs
        (some true)).2.1 (instL C (newMgrs (newEl S id path td).1 (newEl S id path td).2 dirs (some true)).1
          (some true) path kidsT).2.1] = [] := by
    simp [remsL, rems_instL]
  rw [e, List.append_nil]
  refine I.of_dec (Dec.trans (Dec.of_eq ?_) (dec_intros (C := C) _ _))
  rw [(inst_facts (C := C) kidsT (some true) path _).1.p]
  rfl

theorem ri_updDyn (C : UCtx F) (p : List Nat) (kidsT : List UNode)
    (ih : ∀ S E ks, ConfL kidsT ks → RI S (E ++ remsL ks) →
      RI (updL C S p kidsT ks).1 (E ++ remsL (updL C S p kidsT ks).2) ∧ ConfL kidsT (updL C S p kidsT ks).2)
    (S : UState F) (E : List Nat) (ks : List INode) (hk : DynP kidsT ks) (I : RI S (E ++ remsL ks)) :
    RI (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).1
      (E ++ remsL (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).2) ∧
    DynP kidsT (match firstEl ks with
        | some (iid, ms, kids) => ((updL C S p kidsT kids).1, [INode.el iid ms (updL C S p kidsT kids).2])
        | none => (S, ks)).2 := by
  obtain ⟨iid, ms, kids, rfl, hc⟩ := hk
  simp only [firstEl]
  simp only [remsL] at I ⊢
  obtain ⟨h, c⟩ := ih S E kids hc
    (I.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)))
  exact ⟨h.perm (permN (fun a => by simp [List.count_append, List.count_cons]; try omega)), ⟨_, _, _, rfl, c⟩⟩

/-- The update of content keeps the invariant and the shape of the content (sec-updatebranchslot,
    sec-createeachblock, sec-createsvelteelement, sec-createifblock, sec-createkeyblock). -/
theorem ri_updL : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : UState F) (E : List Nat),
    ConfL ns is → RI S (E ++ remsL is) →
    RI (updL C S path ns is).1 (E ++ remsL (updL C S path ns is).2) ∧ ConfL ns (updL C S path ns is).2
  | [], path, is, S, E, hc, I => by rw [updL.eq_1]; exact ⟨I, hc⟩
  | n :: ns, path, [], S, E, hc, I => by cases n <;> simp [ConfL] at hc
  | .el id dirs an td kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by
    rw [updL.eq_2]
    simp only [ConfL] at hc ⊢
    exact ri_el_case (fun S is => updL C S path kidsT is) (fun S is => updL C S path restT is) I
      (fun E' h => ri_updL kidsT path kids S E' hc.1 h) (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
  | .ifb id v kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_3]
    simp only [ConfL] at hc ⊢
    refine ri_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact ri_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S E k h => ⟨ri_create (C := C) h (some true) path kidsT, conf_instL (C := C) _ _ _ _⟩)
      (fun S E ks hk h => ri_updL kidsT path ks S E hk h) us hc.1 S E' I'
  | .keyb id v kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_4]
    simp only [ConfL] at hc ⊢
    refine ri_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact ri_slotUpd (C := C) _ _ _ (ConfL kidsT)
      (fun S E k h => ⟨ri_create (C := C) h (some true) _ kidsT, conf_instL (C := C) _ _ _ _⟩)
      (fun S E ks hk h => ri_updL kidsT _ ks S E hk h) us hc.1 S E' I'
  | .dyn id v dirs td kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_5]
    simp only [ConfL] at hc ⊢
    refine ri_slot_case (fun us => ∀ u ∈ us, DynP kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
    intro E' I'
    let cr := fun (S : UState F) (k : Val) =>
      (intros C (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
          (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).1
        ((newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.2 ++
          (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
            (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).2.2),
       [INode.el (newEl S id (path ++ [k.headD 0]) td).2 (newMgrs (newEl S id (path ++ [k.headD 0]) td).1
          (newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.1
          (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
            (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).2.1])
    have hc' : ∀ (S : UState F) (E : List Nat) (k : Val), RI S E →
        RI (cr S k).1 (E ++ remsL (cr S k).2) ∧ DynP kidsT (cr S k).2 :=
      fun S E k h => ⟨ri_createDyn C h id (path ++ [k.headD 0]) td dirs kidsT,
        ⟨_, _, _, rfl, conf_instL (C := C) _ _ _ _⟩⟩
    have hu := ri_updDyn C (path ++ [List.headD (S.var v) 0]) kidsT
      (fun S E ks hk h => ri_updL kidsT _ ks S E hk h)
    have hP : ∀ u ∈ us, DynP kidsT u.kids := hc.1
    refine ite_and (fun (R : UState F × List IUnit) => RI R.1 (E' ++ remsU R.2) ∧ ∀ u ∈ R.2, DynP kidsT u.kids) ?_ ?_
    · have h1 := ri_destroyOn us S E' I'
      obtain ⟨h3, c3⟩ := ri_slotUpd (C := C) _ cr _ (DynP kidsT) hc' hu _
        (fun u hu => hP u (List.mem_filter.mp hu).1) _ E' (h1.of_pends (S' := { (us.foldl (fun S u =>
        if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S) with ie := false }) rfl)
      exact ⟨h3.of_pends rfl, c3⟩
    · exact ri_slotUpd (C := C) _ cr _ (DynP kidsT) hc' hu us hP S E' I'
  | .each id v body :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_def]
    simp only [ConfL] at hc ⊢
    refine ri_slot_case (fun us => ∀ u ∈ us, ConfL body u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
    intro E' I'
    exact ri_eachUpd (C := C) _ _ _ _ _ (ConfL body)
      (fun S E k h => ⟨ri_create (C := C) h (some true) _ body, conf_instL (C := C) _ _ _ _⟩)
      (fun S E k ks hk h => ri_updL body _ ks S E hk h) us hc.1 S E' I'
  | .later kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by
    rw [updL.eq_8]
    simp only [ConfL] at hc ⊢
    refine ri_slot_case (fun us => ∀ u ∈ us, ConfL kidsT u.kids) _ (fun S' rest => updL C S' path restT rest) I ?_
      (fun E' S' h => ri_updL restT path rest S' E' hc.2 h)
    intro E' I'
    refine ri_fold_units Prod.fst Prod.snd _ (fun u => ConfL kidsT u.kids) (fun u => ConfL kidsT u.kids) ?_ us (S, []) E'
      hc.1 (by simp) (by simpa [remsU] using I')
    intro acc u E'' hq hr I''
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    simp only [IUnit.st.eq_1, IUnit.kids.eq_1, IUnit.withKids] at I'' hq hr ⊢
    cases st with
    | on =>
      simp only
      rw [remsU_one] at I''
      simp only [stOwner, Option.toList, List.nil_append] at I''
      obtain ⟨h, c⟩ := ri_updL kidsT path kids S1 (E'' ++ remsU out) hq I''
      rw [remsU_append, remsU_one]
      exact ⟨by simpa [stOwner, Option.toList, List.append_assoc] using h, mem_snoc_of hr c⟩
    | leaving p =>
      simp only
      rw [remsU_append]; exact ⟨by simpa [List.append_assoc] using I'', mem_snoc_of hr hq⟩
  | .el id dirs an td kidsT :: restT, path, .slot sc us :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .ifb id v kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .keyb id v kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .dyn id v dirs td kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .each id v body :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .later kidsT :: restT, path, .el iid ms kids :: rest, S, E, hc, I => by simp [ConfL] at hc
  | .nested :: restT, path, i :: rest, S, E, hc, I => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    cases i with
    | el iid ms kids => simp [ConfL] at hc
    | slot sc us =>
      simp only [ConfL] at hc ⊢
      obtain ⟨h1, h2⟩ := ri_keep_case (rT := restT) I (fun E' h => ri_updL restT path rest S E' hc.2 h)
      exact ⟨h1, hc.1, h2⟩


theorem ri_keep_plain {S : UState F} {E : List Nat} {i : INode} {rest : List INode}
    {R : UState F × List INode} (I : RI S (E ++ remsL (i :: rest)))
    (ih : ∀ E', RI S (E' ++ remsL rest) → RI R.1 (E' ++ remsL R.2)) : RI R.1 (E ++ remsL (i :: R.2)) := by
  rw [remsL_cons] at I ⊢
  have := ih (E ++ remsL [i]) (by simpa [List.append_assoc] using I)
  simpa [List.append_assoc] using this

theorem ri_el_plain {S : UState F} {E : List Nat} {iid : Nat} {ms : List Nat} {kids rest : List INode}
    (f g : UState F → List INode → UState F × List INode) (I : RI S (E ++ remsL (.el iid ms kids :: rest)))
    (h1 : ∀ E', RI S (E' ++ remsL kids) → RI (f S kids).1 (E' ++ remsL (f S kids).2))
    (h2 : ∀ E', RI (f S kids).1 (E' ++ remsL rest) →
      RI (g (f S kids).1 rest).1 (E' ++ remsL (g (f S kids).1 rest).2)) :
    RI (g (f S kids).1 rest).1 (E ++ remsL (.el iid ms (f S kids).2 :: (g (f S kids).1 rest).2)) := by
  simp only [remsL] at I ⊢
  have a := h1 (E ++ remsL rest) (I.perm (permN (fun a => by simp [List.count_append]; try omega)))
  have b := h2 (E ++ remsL (f S kids).2) (a.perm (permN (fun a => by simp [List.count_append]; try omega)))
  exact b.perm (permN (fun a => by simp [List.count_append]; try omega))

theorem ri_resolveL : ∀ (ns : List UNode) (is : List INode) (S : UState F) (E : List Nat),
    RI S (E ++ remsL is) → RI (resolveL C S ns is).1 (E ++ remsL (resolveL C S ns is).2)
  | [], is, S, E, I => by rw [resolveL.eq_1]; exact I
  | _ :: _, [], S, E, I => by rw [resolveL.eq_5]; exact I
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S, E, I => by
    rw [resolveL.eq_2]
    exact ri_el_plain (fun S is => resolveL C S kidsT is) (fun S is => resolveL C S restT is) I
      (fun E' h => ri_resolveL kidsT kids S E' h)
      (fun E' h => ri_resolveL restT rest _ E' h)
  | .later kidsT :: restT, .slot sc [] :: rest, S, E, I => by
    rw [resolveL.eq_3]
    simp only
    have I0 : RI ({ S with ie := S.mountIntro } : UState F) (E ++ remsL rest) :=
      (I.perm (by simp [remsL, remsU])).of_pends rfl
    have I1 : RI ({ (instL C { S with ie := S.mountIntro } none [] kidsT).1 with ie := S.ie } : UState F)
        (E ++ remsL rest) := by
      refine I0.of_pends ?_
      show (instL C { S with ie := S.mountIntro } none [] kidsT).1.pends = _
      rw [(inst_facts (C := C) kidsT none [] _).1.p]
    have I2 := I1.of_dec (dec_intros (C := C) (instL C { S with ie := S.mountIntro } none [] kidsT).2.2 _)
    have I3 := ri_resolveL restT rest _ (E ++ remsL (instL C { S with ie := S.mountIntro } none [] kidsT).2.1)
      (I2.perm (by rw [rems_instL]; simp))
    simp only [intros] at I3 ⊢
    refine I3.perm (permN (fun a => ?_))
    simp [remsL, remsU, stOwner, rems_instL, List.count_append]
  | .later kidsT :: restT, .slot sc (u :: us) :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .later kidsT :: restT, .el iid ms kids :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .ifb id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .each id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .keyb id v kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .dyn id v dirs td kidsT :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)
  | .nested :: restT, i :: rest, S, E, I => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact ri_keep_plain I (fun E' h => ri_resolveL restT rest S E' h)


/-! ## The steps of the client -/

/-- (sec-pausetransitions, sec-outros) The removals of the tree of a state are as `RI` says. -/
def TRI (S : UState F) : Prop := RI S (remsL S.tree)

theorem tri_sweep {S : UState F} (I : TRI S) : TRI (sweep S) := by
  have I : RI S (remsL S.tree) := I
  have h := ri_sweepL S.tree S [] (by simpa using I)
  simp only [List.nil_append] at h
  show RI _ (remsL (sweepL S S.tree).2)
  exact h.of_pends rfl

theorem tri_settle (T : F) : ∀ (fuel : Nat) (S : UState F), TRI S → TRI (settle C S T fuel)
  | 0, S, I => by simp only [settle]; exact I
  | fuel + 1, S, I => by
    simp only [settle]
    split
    · exact I
    · rename_i r d hn
      apply tri_settle T fuel
      apply tri_sweep
      generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
      have I1 : TRI S1 := by rw [← hS1]; exact (I : RI S (remsL S.tree)).of_pends rfl
      have I1' : RI S1 (remsL S1.tree) := I1
      split
      · split
        · show RI _ (remsL _)
          rw [startRun_tree]; exact I1'.of_dec (dec_startRun (C := C) S1 r)
        · show RI _ (remsL _)
          rw [finishRun_tree]; exact I1'.of_dec (dec_finishRun (C := C) S1 r)
      · exact I1

/-- A failed boundary (transition.fn.error) cancels every removal and empties the tree. -/
theorem tri_failCheck {S : UState F} (I : TRI S) : TRI (failCheck S) := by
  unfold MotionU.failCheck
  split
  · show RI _ (remsL [])
    refine ⟨by simp [remsL], fun q hq => by simp [remsL] at hq, fun q hq => ?_⟩
    simp only [MotionU.pendb, List.getElem?_map] at hq
    cases h : (destroyL S S.view S.tree).pends[q]? <;> simp [h] at hq
  · exact I

theorem tri_finish {S : UState F} (I : TRI S) : TRI (finish C S) := by
  unfold MotionU.finish
  exact tri_settle _ _ _ (tri_sweep (tri_failCheck I))

theorem tri_frame {S : UState F} (I : TRI S) (T : F) : TRI (frame C S T) := by
  unfold MotionU.frame
  have h1 := tri_settle T (fuelOf S) S I (C := C)
  generalize settle C S T (fuelOf S) = S1 at h1
  have key : ∀ S2 : UState F, S2.pends = S1.pends → S2.tree = S1.tree → TRI S2 := by
    intro S2 a b
    show RI S2 (remsL S2.tree)
    rw [b]; exact (h1 : RI S1 (remsL S1.tree)).of_pends a
  obtain ⟨-, e2, -, -, -, e6⟩ := frame_tail C T (List.range ({ S1 with now := T } : UState F).runs.length)
    ({ S1 with now := T } : UState F)
  exact key _ e2 e6

theorem tri_flush {S : UState F} (I : TRI S) (hs : Shape C S) (writes : List (Nat × Val)) : TRI (flush C S writes) := by
  unfold MotionU.flush
  simp only
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply tri_finish
    have hc : ConfL C.prog S.tree := hs hf
    have key : ∀ (S' : UState F), S'.tree = S.tree → RI S' (remsL S'.tree) →
        TRI ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F) := by
      intro S' et I'
      have h := (ri_updL (C := C) C.prog [] S'.tree S' [] (by rw [et]; exact hc) (by simpa using I')).1
      simp only [List.nil_append] at h
      exact h.of_pends rfl
    exact key _ rfl ((I : RI S (remsL S.tree)).of_pends rfl)
  · simp only [↓reduceIte]
    exact (I : RI S (remsL S.tree)).of_pends rfl

theorem tri_resolve {S : UState F} (I : TRI S) : TRI (resolve C S) := by
  unfold MotionU.resolve
  split
  · exact I
  · apply tri_finish
    have I : RI S (remsL S.tree) := I
    have := ri_resolveL (C := C) C.prog S.tree S [] (by simpa using I)
    simp only [List.nil_append] at this
    exact this.of_pends rfl

theorem tri_mount (C : UCtx F) (env0 : List (Nat × Val)) (intro : Bool) : TRI (mount C env0 intro) := by
  unfold MotionU.mount
  apply tri_finish
  show RI _ (remsL _)
  rw [intros_tree]
  simp only
  rw [rems_instL]
  refine RI.of_dec ⟨List.nodup_nil, fun q hq => by simp at hq, fun q hq => ?_⟩ (dec_intros (C := C) _ _)
  simp only [MotionU.pendb] at hq
  rw [(inst_facts (C := C) C.prog none [] _).1.p] at hq
  simp at hq

/-- **On every reachable state the removals of the tree are distinct and live, and every pending
    removal is one of them** (sec-pausetransitions, sec-outros, transition.outro.wait). -/
theorem reach_tri {S : UState F} (h : Reach C S) : TRI S := by
  induction h with
  | mount env0 intro => exact tri_mount C env0 intro
  | flush writes h ih => exact tri_flush ih (reach_shape h) writes
  | frame T _ ih => exact tri_frame ih T
  | resolve _ ih => exact tri_resolve ih

/-! ## The sweep leaves no unit that it destroys (sec-outros, transition.outro.each-group) -/

mutual
/-- (sec-updatebranchslot, sec-createeachblock, sec-outros) The blocks of content, each as the list of its units, at any depth. -/
def blocksL : List INode → List (List IUnit)
  | [] => []
  | .el _ _ kids :: rest => blocksL kids ++ blocksL rest
  | .slot _ us :: rest => us :: (blocksU us ++ blocksL rest)
/-- (sec-updatebranchslot, sec-createeachblock) The blocks in the content of units. -/
def blocksU : List IUnit → List (List IUnit)
  | [] => []
  | .mk _ _ _ kids :: rest => blocksL kids ++ blocksU rest
end

/-- (sec-outros, sec-updatebranchslot step 4.b, transition.outro.each-group) No unit of the
    content is one that the sweep destroys: no finished branch, and no finished item whose outro
    group in its block has finished. -/
def Swept (S : UState F) (ns : List INode) : Prop := ∀ us ∈ blocksL ns, ∀ u ∈ us, removable S us u = false

/-- (sec-outros) The blocks in units have no unit that the sweep destroys. -/
def SweptU (S : UState F) (us : List IUnit) : Prop := ∀ blk ∈ blocksU us, ∀ u ∈ blk, removable S blk u = false

/-- (sec-outros) The removals of the units of a block themselves. -/
def ownR (us : List IUnit) : List Nat := us.flatMap (fun u => (stOwner u.st).toList)

/-- (sec-pausetransitions) Two states have the same records for the removals `qs`. -/
def Agree (S S' : UState F) (qs : List Nat) : Prop := ∀ q ∈ qs, S'.pends[q]? = S.pends[q]?

theorem unitDone_agree {S S' : UState F} {u : IUnit} (h : ∀ q ∈ (stOwner u.st).toList, S'.pends[q]? = S.pends[q]?) :
    unitDone S' u = unitDone S u := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => rfl
  | leaving p =>
    have := h p (by simp [stOwner, IUnit.st])
    simp only [unitDone, IUnit.st, this]

theorem own_sub {u : IUnit} {us : List IUnit} (hu : u ∈ us) : ∀ q ∈ (stOwner u.st).toList, q ∈ ownR us := by
  intro q hq
  simp only [ownR, List.mem_flatMap]
  exact ⟨u, hu, hq⟩

theorem removable_agree {S S' : UState F} {all : List IUnit} (h : Agree S S' (ownR all)) {u : IUnit}
    (hu : u ∈ all) : removable S' all u = removable S all u := by
  have e : ∀ v ∈ all, unitDone S' v = unitDone S v := fun v hv =>
    unitDone_agree (fun q hq => h q (own_sub hv q hq))
  unfold removable
  rw [e u hu]
  congr 1
  cases u.grp with
  | none => rfl
  | some g =>
    simp only
    have hv : ∀ v ∈ all, (v.grp != some g || unitDone S' v) = (v.grp != some g || unitDone S v) :=
      fun v hv => by rw [e v hv]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun H v hm => (hv v hm) ▸ H v hm, fun H v hm => (hv v hm).symm ▸ H v hm⟩

theorem ownR_sub_rems : ∀ (us : List IUnit), ∀ q ∈ ownR us, q ∈ remsU us
  | [], q, h => by simp [ownR] at h
  | .mk k st g kids :: rest, q, h => by
    simp only [ownR, List.flatMap_cons, List.mem_append, IUnit.st] at h
    simp only [remsU, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (ownR_sub_rems rest q h)

mutual
/-- The units of the blocks of content are units of the content, whose removals are among those of
    the content. -/
theorem blocksL_own : ∀ (ns : List INode), ∀ blk ∈ blocksL ns, ∀ q ∈ ownR blk, q ∈ remsL ns
  | [], blk, h => by simp [blocksL] at h
  | .el _ _ kids :: rest, blk, h => by
    simp only [blocksL, List.mem_append] at h
    intro q hq
    simp only [remsL, List.mem_append]
    rcases h with h | h
    · exact Or.inl (blocksL_own kids blk h q hq)
    · exact Or.inr (blocksL_own rest blk h q hq)
  | .slot _ us :: rest, blk, h => by
    simp only [blocksL, List.mem_cons, List.mem_append] at h
    intro q hq
    simp only [remsL, List.mem_append]
    rcases h with h | h | h
    · subst h; exact Or.inl (ownR_sub_rems _ q hq)
    · exact Or.inl (blocksU_own us blk h q hq)
    · exact Or.inr (blocksL_own rest blk h q hq)
theorem blocksU_own : ∀ (us : List IUnit), ∀ blk ∈ blocksU us, ∀ q ∈ ownR blk, q ∈ remsU us
  | [], blk, h => by simp [blocksU] at h
  | .mk _ st _ kids :: rest, blk, h => by
    simp only [blocksU, List.mem_append] at h
    intro q hq
    simp only [remsU, List.mem_append]
    rcases h with h | h
    · exact Or.inl (Or.inr (blocksL_own kids blk h q hq))
    · exact Or.inr (blocksU_own rest blk h q hq)
end

theorem Swept.agree {S S' : UState F} {ns : List INode} (h : Swept S ns) (a : Agree S S' (remsL ns)) : Swept S' ns := by
  intro blk hb u hu
  rw [removable_agree (fun q hq => a q (blocksL_own ns blk hb q hq)) hu]
  exact h blk hb u hu

theorem SweptU.agree {S S' : UState F} {us : List IUnit} (h : SweptU S us) (a : Agree S S' (remsU us)) : SweptU S' us := by
  intro blk hb u hu
  rw [removable_agree (fun q hq => a q (blocksU_own us blk hb q hq)) hu]
  exact h blk hb u hu

mutual
/-- Destroying content changes only the records of its own removals (sec-destroyeffect). -/
theorem destroyL_frame (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F) (q : Nat), q ∉ remsL ns →
    (destroyL S v ns).pends[q]? = S.pends[q]?
  | [], S, q, _ => by simp [destroyL]
  | .el iid ms kids :: rest, S, q, h => by
    simp only [remsL, List.mem_append, _root_.not_or] at h
    simp only [destroyL]
    rw [destroyL_frame v rest _ q h.2, destroyL_frame v kids _ q h.1, destroyEl_pends]
  | .slot sc us :: rest, S, q, h => by
    simp only [remsL, List.mem_append, _root_.not_or] at h
    simp only [destroyL]
    rw [destroyL_frame v rest _ q h.2, destroyU_frame v us _ q h.1]
theorem destroyU_frame (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F) (q : Nat), q ∉ remsU us →
    (destroyU S v us).pends[q]? = S.pends[q]?
  | [], S, q, _ => by simp [destroyU]
  | .mk k st g kids :: rest, S, q, h => by
    simp only [remsU, List.mem_append, _root_.not_or] at h
    cases st with
    | on =>
      simp only [destroyU]
      rw [destroyU_frame v rest _ q h.2, destroyL_frame v kids _ q h.1.2]
    | leaving p =>
      simp only [destroyU]
      rw [destroyU_frame v rest _ q h.2, destroyL_frame v kids _ q h.1.2]
      have hne : p ≠ q := fun e => h.1.1 (by simp [stOwner, e])
      simp [UState.setPend, List.getElem?_modify, hne]
end

mutual
/-- The sweep changes only the records of the removals of the content it destroys (sec-outros). -/
theorem sweepL_frame : ∀ (ns : List INode) (S : UState F) (q : Nat), q ∉ remsL ns →
    (sweepL S ns).1.pends[q]? = S.pends[q]?
  | [], S, q, _ => by simp [sweepL]
  | .el iid ms kids :: rest, S, q, h => by
    simp only [remsL, List.mem_append, _root_.not_or] at h
    simp only [sweepL]
    rw [sweepL_frame rest _ q h.2, sweepL_frame kids _ q h.1]
  | .slot sc us :: rest, S, q, h => by
    simp only [remsL, List.mem_append, _root_.not_or] at h
    simp only [sweepL]
    rw [sweepL_frame rest _ q h.2, sweepU_frame us us _ q h.1]
theorem sweepU_frame (all : List IUnit) : ∀ (us : List IUnit) (S : UState F) (q : Nat), q ∉ remsU us →
    (sweepU S all us).1.pends[q]? = S.pends[q]?
  | [], S, q, _ => by simp [sweepU]
  | .mk k st g kids :: rest, S, q, h => by
    simp only [remsU, List.mem_append, _root_.not_or] at h
    simp only [sweepU]
    split
    · rw [sweepU_frame all rest _ q h.2, destroyL_frame _ kids _ q h.1.2]
    · simp only
      rw [sweepU_frame all rest _ q h.2, sweepL_frame kids _ q h.1.2]
end

mutual
/-- The sweep adds no removal (sec-outros). -/
theorem sweepL_rems : ∀ (ns : List INode) (S : UState F), ∀ q ∈ remsL (sweepL S ns).2, q ∈ remsL ns
  | [], S, q, h => by simp [sweepL, remsL] at h
  | .el iid ms kids :: rest, S, q, h => by
    simp only [sweepL, remsL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (sweepL_rems kids S q h)
    · exact Or.inr (sweepL_rems rest _ q h)
  | .slot sc us :: rest, S, q, h => by
    simp only [sweepL, remsL, List.mem_append] at h ⊢
    rcases h with h | h
    · exact Or.inl (sweepU_rems us us S q h)
    · exact Or.inr (sweepL_rems rest _ q h)
theorem sweepU_rems (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), ∀ q ∈ remsU (sweepU S all us).2,
    q ∈ remsU us
  | [], S, q, h => by simp [sweepU, remsU] at h
  | .mk k st g kids :: rest, S, q, h => by
    simp only [sweepU] at h
    simp only [remsU, List.mem_append]
    split at h
    · exact Or.inr (sweepU_rems all rest _ q h)
    · simp only [remsU, List.mem_append] at h
      rcases h with (h | h) | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (sweepL_rems kids S q h))
      · exact Or.inr (sweepU_rems all rest _ q h)
end

theorem kids_sub : ∀ (us : List IUnit) (v : IUnit), v ∈ us → ∀ q ∈ remsL v.kids, q ∈ remsU us
  | [], v, hv, _, _ => by simp at hv
  | .mk k st g kids :: rest, v, hv, q, hq => by
    simp only [remsU, List.mem_append]
    rcases List.mem_cons.mp hv with e | e
    · subst e; exact Or.inl (Or.inr hq)
    · exact Or.inr (kids_sub rest v e q hq)

/-- The removals in the content of a unit are not removals of the units of its block. -/
theorem kids_disjoint : ∀ (us : List IUnit), (remsU us).Nodup → ∀ v ∈ us, ∀ q ∈ remsL v.kids, q ∉ ownR us
  | [], _, v, hv, _, _ => by simp at hv
  | .mk k st g kids :: rest, nd, v, hv, q, hq => by
    simp only [remsU, List.nodup_append, List.mem_append] at nd
    simp only [ownR, List.flatMap_cons, List.mem_append, IUnit.st, _root_.not_or]
    rcases List.mem_cons.mp hv with e | e
    · subst e
      simp only [IUnit.kids] at hq
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exact nd.1.2.2 q h q hq rfl
      · exact nd.2.2 q (Or.inr hq) q (ownR_sub_rems rest q h) rfl
    · have hk : q ∈ remsU rest := kids_sub rest v e q hq
      refine ⟨fun h => nd.2.2 q (Or.inl h) q hk rfl, ?_⟩
      exact kids_disjoint rest nd.2.1 v e q hq

theorem removable_of_not_done {S : UState F} {all : List IUnit} {u : IUnit} (h : unitDone S u = false) :
    removable S all u = false := by
  simp [removable, h]

theorem removable_of_waiting {S : UState F} {all : List IUnit} {u w : IUnit} {g : Nat} (hw : w ∈ all)
    (hg : u.grp = some g) (hwg : w.grp = some g) (hd : unitDone S w = false) : removable S all u = false := by
  unfold removable
  rw [hg]
  simp only [Bool.and_eq_false_iff]
  right
  rw [List.all_eq_false]
  exact ⟨w, hw, by simp [hwg, hd]⟩

/-- A unit that the sweep keeps although it is finished waits for an item of its outro group that
    has not finished (transition.outro.each-group). -/
theorem waiting_of {S : UState F} {all : List IUnit} {v : IUnit} (hr : removable S all v = false)
    (hd : unitDone S v = true) : ∃ g, v.grp = some g ∧ ∃ w ∈ all, w.grp = some g ∧ unitDone S w = false := by
  unfold removable at hr
  rw [hd] at hr
  cases hg : v.grp with
  | none => rw [hg] at hr; simp at hr
  | some g =>
    rw [hg] at hr
    simp only [Bool.true_and, List.all_eq_false] at hr
    obtain ⟨w, hw, hn⟩ := hr
    refine ⟨g, rfl, w, hw, ?_, ?_⟩
    · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, _root_.not_or] at hn
      exact hn.1
    · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Decidable.not_not, _root_.not_or, Bool.not_eq_true] at hn
      exact hn.2

mutual
/-- **The sweep leaves no unit that it destroys** (sec-outros, transition.outro.each-group), when
    the removals of the content are distinct. -/
theorem swept_sweepL : ∀ (ns : List INode) (S : UState F), (remsL ns).Nodup → Swept (sweepL S ns).1 (sweepL S ns).2
  | [], S, _ => by intro blk hb; simp [sweepL, blocksL] at hb
  | .el iid ms kids :: rest, S, nd => by
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    intro blk hb
    simp only [blocksL, List.mem_append] at hb
    rcases hb with hb | hb
    · have h1 := swept_sweepL kids S nd.1
      have a : Agree (sweepL S kids).1 (sweepL (sweepL S kids).1 rest).1 (remsL (sweepL S kids).2) := by
        intro q hq
        apply sweepL_frame rest
        intro hr
        exact nd.2.2 q (sweepL_rems kids S q hq) q hr rfl
      exact (h1.agree a) blk hb
    · exact swept_sweepL rest _ nd.2.1 blk hb
  | .slot sc us :: rest, S, nd => by
    simp only [remsL, List.nodup_append] at nd
    simp only [sweepL]
    obtain ⟨a1, h2, h3, h4⟩ := sweepU_spec us S us S nd.1 (fun v hv => hv) (kids_disjoint us nd.1) (fun _ _ => rfl)
    have fr : Agree (sweepU S us us).1 (sweepL (sweepU S us us).1 rest).1 (remsU (sweepU S us us).2) := by
      intro q hq
      apply sweepL_frame rest
      intro hr
      exact nd.2.2 q (sweepU_rems us us S q hq) q hr rfl
    intro blk hb
    simp only [blocksL, List.mem_cons, List.mem_append] at hb
    rcases hb with hb | hb | hb
    · subst hb
      intro u' hu'
      rw [removable_agree (fun q hq => fr q (ownR_sub_rems _ q hq)) hu']
      have ed : ∀ w' w : IUnit, w ∈ us → w'.st = w.st → unitDone (sweepU S us us).1 w' = unitDone S w := by
        intro w' w hw e
        rw [unitDone_agree (S := S) (u := w') (fun q hq => by rw [e] at hq; exact a1 q (own_sub hw q hq))]
        obtain ⟨k1, s1, g1, c1⟩ := w'
        obtain ⟨k2, s2, g2, c2⟩ := w
        simp only [IUnit.st] at e
        subst e
        simp [unitDone, IUnit.st]
      obtain ⟨v, hv, est, egrp, hrem⟩ := h2 u' hu'
      cases hd : unitDone S v
      · exact removable_of_not_done (by rw [ed u' v hv est]; exact hd)
      · obtain ⟨g, hg, w, hw, hwg, hwd⟩ := waiting_of hrem hd
        obtain ⟨w', hw', e1, e2⟩ := h3 w hw (removable_of_not_done hwd)
        exact removable_of_waiting hw' (by rw [egrp]; exact hg) (by rw [e2]; exact hwg)
          (by rw [ed w' w hw e1]; exact hwd)
    · exact (h4.agree fr) blk hb
    · exact swept_sweepL rest _ nd.2.1 blk hb
/-- The sweep of a block (sec-outros): the records of the removals of the units of the block do not
    change; it keeps exactly the units that are not to be destroyed at its start, with their state
    and group; the blocks in their content are swept. -/
theorem sweepU_spec (all : List IUnit) (S0 : UState F) : ∀ (us : List IUnit) (S : UState F),
    (remsU us).Nodup → (∀ v ∈ us, v ∈ all) → (∀ v ∈ us, ∀ q ∈ remsL v.kids, q ∉ ownR all) →
    Agree S0 S (ownR all) →
    Agree S0 (sweepU S all us).1 (ownR all) ∧
    (∀ u' ∈ (sweepU S all us).2, ∃ v ∈ us, u'.st = v.st ∧ u'.grp = v.grp ∧ removable S0 all v = false) ∧
    (∀ v ∈ us, removable S0 all v = false → ∃ u' ∈ (sweepU S all us).2, u'.st = v.st ∧ u'.grp = v.grp) ∧
    SweptU (sweepU S all us).1 (sweepU S all us).2
  | [], S, _, _, _, a => ⟨by simpa [sweepU] using a, by simp [sweepU], by simp, by intro blk hb; simp [sweepU, blocksU] at hb⟩
  | .mk k st g kids :: rest, S, nd, hin, hdis, a => by
    have nd' := nd
    simp only [remsU, List.nodup_append, List.mem_append] at nd'
    have hin' : ∀ v ∈ rest, v ∈ all := fun v hv => hin v (List.mem_cons_of_mem _ hv)
    have hdis' : ∀ v ∈ rest, ∀ q ∈ remsL v.kids, q ∉ ownR all :=
      fun v hv => hdis v (List.mem_cons_of_mem _ hv)
    have hdk : ∀ q ∈ remsL kids, q ∉ ownR all := hdis _ List.mem_cons_self
    have hr0 : removable S all (.mk k st g kids) = removable S0 all (.mk k st g kids) :=
      removable_agree a (hin _ List.mem_cons_self)
    simp only [sweepU]
    split
    · rename_i hrm
      have a1 : Agree S0 (destroyL S (viewOf S (.mk k st g kids)) kids) (ownR all) := fun q hq => by
        rw [destroyL_frame _ kids S q (fun h => hdk q h hq)]; exact a q hq
      obtain ⟨b1, b2, b3, b4⟩ := sweepU_spec all S0 rest _ nd'.2.1 hin' hdis' a1
      refine ⟨b1, fun u' hu' => ?_, fun v hv hvr => ?_, b4⟩
      · obtain ⟨v, hv, e1, e2, e3⟩ := b2 u' hu'
        exact ⟨v, List.mem_cons_of_mem _ hv, e1, e2, e3⟩
      · rcases List.mem_cons.mp hv with e | e
        · subst e; rw [← hr0, hrm] at hvr; cases hvr
        · exact b3 v e hvr
    · rename_i hrm
      simp only
      have a1 : Agree S0 (sweepL S kids).1 (ownR all) := fun q hq => by
        rw [sweepL_frame kids S q (fun h => hdk q h hq)]; exact a q hq
      obtain ⟨b1, b2, b3, b4⟩ := sweepU_spec all S0 rest _ nd'.2.1 hin' hdis' a1
      have sw := swept_sweepL kids S nd'.1.2.1
      refine ⟨b1, fun u' hu' => ?_, fun v hv hvr => ?_, ?_⟩
      · rcases List.mem_cons.mp hu' with e | e
        · subst e
          exact ⟨_, List.mem_cons_self, rfl, rfl, by rw [← hr0]; simpa using hrm⟩
        · obtain ⟨v, hv, e1, e2, e3⟩ := b2 u' e
          exact ⟨v, List.mem_cons_of_mem _ hv, e1, e2, e3⟩
      · rcases List.mem_cons.mp hv with e | e
        · subst e; exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨u', hu', e1, e2⟩ := b3 v e hvr
          exact ⟨u', List.mem_cons_of_mem _ hu', e1, e2⟩
      · intro blk hb
        simp only [blocksU, List.mem_append] at hb
        rcases hb with hb | hb
        · have fr : Agree (sweepL S kids).1 (sweepU (sweepL S kids).1 all rest).1 (remsL (sweepL S kids).2) := by
            intro q hq
            apply sweepU_frame all rest
            intro hr
            exact nd'.2.2 q (Or.inr (sweepL_rems kids S q hq)) q hr rfl
          exact (sw.agree fr) blk hb
        · exact b4 blk hb
end

theorem Swept.of_pends {S S' : UState F} {ns : List INode} (h : Swept S ns) (e : S'.pends = S.pends) : Swept S' ns :=
  h.agree (fun q _ => by rw [e])

/-- After the sweep of a state whose removals are distinct, no unit of its tree is to be destroyed
    (sec-outros). -/
theorem swept_sweep {S : UState F} (nd : (remsL S.tree).Nodup) : Swept (sweep S) (sweep S).tree := by
  have h := swept_sweepL S.tree S nd
  exact h.of_pends rfl

/-- The tree of a state is swept: no unit in it is to be destroyed (sec-outros,
    transition.outro.each-group). -/
def TSw (S : UState F) : Prop := Swept S S.tree

theorem tsw_sweep {S : UState F} (I : TRI S) : TRI (sweep S) ∧ TSw (sweep S) :=
  ⟨tri_sweep I, swept_sweep (I : RI S (remsL S.tree)).nd⟩

theorem tsw_settle (T : F) : ∀ (fuel : Nat) (S : UState F), TRI S → TSw S →
    TRI (settle C S T fuel) ∧ TSw (settle C S T fuel)
  | 0, S, I, w => by simp only [settle]; exact ⟨I, w⟩
  | fuel + 1, S, I, w => by
    simp only [settle]
    split
    · exact ⟨I, w⟩
    · rename_i r d hn
      suffices h : ∀ X : UState F, TRI X → TRI (settle C (sweep X) T fuel) ∧ TSw (settle C (sweep X) T fuel) by
        apply h
        generalize hS1 : ({ S with now := d, dues := S.dues ++ [(r, d, _)] } : UState F) = S1
        have I1 : TRI S1 := by rw [← hS1]; exact (I : RI S (remsL S.tree)).of_pends rfl
        have I1' : RI S1 (remsL S1.tree) := I1
        split
        · split
          · show RI _ (remsL _)
            rw [startRun_tree]; exact I1'.of_dec (dec_startRun (C := C) S1 r)
          · show RI _ (remsL _)
            rw [finishRun_tree]; exact I1'.of_dec (dec_finishRun (C := C) S1 r)
        · exact I1
      intro X IX
      obtain ⟨a, b⟩ := tsw_sweep IX
      exact tsw_settle T fuel _ a b

theorem tsw_finish {S : UState F} (I : TRI S) : TRI (finish C S) ∧ TSw (finish C S) := by
  unfold MotionU.finish
  obtain ⟨a, b⟩ := tsw_sweep (tri_failCheck I)
  exact tsw_settle _ _ _ a b

theorem tsw_frame {S : UState F} (I : TRI S) (w : TSw S) (T : F) : TSw (frame C S T) := by
  unfold MotionU.frame
  have h1 := (tsw_settle T (fuelOf S) S I w (C := C)).2
  generalize settle C S T (fuelOf S) = S1 at h1
  have key : ∀ S2 : UState F, S2.pends = S1.pends → S2.tree = S1.tree → TSw S2 := by
    intro S2 a b
    show Swept S2 S2.tree
    rw [b]; exact (h1 : Swept S1 S1.tree).of_pends a
  obtain ⟨-, e2, -, -, -, e6⟩ := frame_tail C T (List.range ({ S1 with now := T } : UState F).runs.length)
    ({ S1 with now := T } : UState F)
  exact key _ e2 e6

theorem tsw_flush {S : UState F} (I : TRI S) (w : TSw S) (hs : Shape C S) (writes : List (Nat × Val)) :
    TSw (flush C S writes) := by
  unfold MotionU.flush
  simp only
  cases hf : S.failed
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply And.right
    apply tsw_finish
    have hc : ConfL C.prog S.tree := hs hf
    have key : ∀ (S' : UState F), S'.tree = S.tree → RI S' (remsL S'.tree) →
        TRI ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F) := by
      intro S' et I'
      have h := (ri_updL (C := C) C.prog [] S'.tree S' [] (by rw [et]; exact hc) (by simpa using I')).1
      simp only [List.nil_append] at h
      exact h.of_pends rfl
    exact key _ rfl ((I : RI S (remsL S.tree)).of_pends rfl)
  · simp only [↓reduceIte]
    exact (w : Swept S S.tree).of_pends rfl

theorem tsw_resolve {S : UState F} (I : TRI S) (w : TSw S) : TSw (resolve C S) := by
  unfold MotionU.resolve
  split
  · exact w
  · apply And.right
    apply tsw_finish
    have I : RI S (remsL S.tree) := I
    have := ri_resolveL (C := C) C.prog S.tree S [] (by simpa using I)
    simp only [List.nil_append] at this
    exact this.of_pends rfl

theorem tsw_mount (C : UCtx F) (env0 : List (Nat × Val)) (intro : Bool) : TSw (mount C env0 intro) := by
  unfold MotionU.mount
  apply And.right
  apply tsw_finish
  show RI _ (remsL _)
  rw [intros_tree]
  simp only
  rw [rems_instL]
  refine RI.of_dec ⟨List.nodup_nil, fun q hq => by simp at hq, fun q hq => ?_⟩ (dec_intros (C := C) _ _)
  simp only [MotionU.pendb] at hq
  rw [(inst_facts (C := C) C.prog none [] _).1.p] at hq
  simp at hq

/-- **On every reachable state no unit of the tree is to be destroyed**: every finished unit has
    been destroyed with its DOM nodes (sec-outros: `done` destroys the unit), except an item of an
    each block whose outro group has an item that has not finished (transition.outro.each-group). -/
theorem reach_swept {S : UState F} (h : Reach C S) : Swept S S.tree := by
  induction h with
  | mount env0 intro => exact tsw_mount C env0 intro
  | flush writes h ih => exact tsw_flush (reach_tri h) ih (reach_shape h) writes
  | frame T h ih => exact tsw_frame (reach_tri h) ih T
  | resolve h ih => exact tsw_resolve (reach_tri h) ih

mutual
/-- A removal of content is the removal of a unit of one of its blocks. -/
theorem remsL_block : ∀ (ns : List INode), ∀ q ∈ remsL ns, ∃ blk ∈ blocksL ns, ∃ u ∈ blk, u.st = .leaving q
  | [], q, h => by simp [remsL] at h
  | .el _ _ kids :: rest, q, h => by
    simp only [remsL, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨blk, hb, u, hu, e⟩ := remsL_block kids q h
      exact ⟨blk, by simp [blocksL, hb], u, hu, e⟩
    · obtain ⟨blk, hb, u, hu, e⟩ := remsL_block rest q h
      exact ⟨blk, by simp [blocksL, hb], u, hu, e⟩
  | .slot _ us :: rest, q, h => by
    simp only [remsL, List.mem_append] at h
    rcases h with h | h
    · rcases remsU_block us q h with ⟨u, hu, e⟩ | ⟨blk, hb, u, hu, e⟩
      · exact ⟨us, by simp [blocksL], u, hu, e⟩
      · exact ⟨blk, by simp [blocksL, hb], u, hu, e⟩
    · obtain ⟨blk, hb, u, hu, e⟩ := remsL_block rest q h
      exact ⟨blk, by simp [blocksL, hb], u, hu, e⟩
theorem remsU_block : ∀ (us : List IUnit), ∀ q ∈ remsU us,
    (∃ u ∈ us, u.st = .leaving q) ∨ ∃ blk ∈ blocksU us, ∃ u ∈ blk, u.st = .leaving q
  | [], q, h => by simp [remsU] at h
  | .mk k st g kids :: rest, q, h => by
    simp only [remsU, List.mem_append] at h
    rcases h with (h | h) | h
    · left
      refine ⟨_, List.mem_cons_self, ?_⟩
      cases st with
      | on => simp [stOwner] at h
      | leaving p => simp only [stOwner, Option.toList_some, List.mem_singleton] at h; subst h; rfl
    · right
      obtain ⟨blk, hb, u, hu, e⟩ := remsL_block kids q h
      exact ⟨blk, by simp [blocksU, hb], u, hu, e⟩
    · rcases remsU_block rest q h with ⟨u, hu, e⟩ | ⟨blk, hb, u, hu, e⟩
      · exact Or.inl ⟨u, List.mem_cons_of_mem _ hu, e⟩
      · exact Or.inr ⟨blk, by simp [blocksU, hb], u, hu, e⟩
end

theorem unitDone_of_pend {S : UState F} {u : IUnit} {q : Nat} (e : u.st = .leaving q) (hq : pendb S q = true) :
    unitDone S u = false := by
  unfold unitDone; rw [e]
  simp only [MotionU.pendb] at hq
  cases hx : S.pends[q]? with
  | none => simp only [hx]
  | some x =>
    rw [hx] at hq
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
    simp [hx, hq.2]

/-! ## The units of the tree of a reachable state (sec-outros, sec-updatebranchslot step 4.b,
    transition.outro.wait, transition.outro.each-group) -/

/-- **A finished branch is not in the tree** (sec-updatebranchslot step 4.b, sec-outros): on a
    reachable state, every unit of a block of the tree that is not in an outro group (a branch of
    a branch slot, or an item of an each block without a group) has not finished its removal, so
    it leaves the tree at the step in which its last outro finishes. -/
theorem reach_branch_gone {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, u.grp = none → unitDone S u = false := by
  intro blk hb u hu hg
  have := reach_swept h blk hb u hu
  unfold removable at this
  rw [hg] at this
  simpa using this

/-- **A finished item waits for its outro group** (transition.outro.each-group): on a reachable
    state, an item of a block of the tree whose removal has finished is in an outro group that has
    an item in the same block whose removal has not finished. So the items of an outro group leave
    the tree together, at the step in which the last of them finishes. -/
theorem reach_item_waits {S : UState F} (h : Reach C S) :
    ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, unitDone S u = true →
      ∃ g, u.grp = some g ∧ ∃ w ∈ blk, w.grp = some g ∧ unitDone S w = false :=
  fun blk hb u hu hd => waiting_of (reach_swept h blk hb u hu) hd

/-- **A pending removal keeps its unit in the tree** (sec-outros, transition.outro.wait): on a
    reachable state, the unit of every removal that is neither cancelled nor completed is in a
    block of the tree, in the state of being removed by it. -/
theorem reach_pending_in_tree {S : UState F} (h : Reach C S) {q : Nat} (hq : pendb S q = true) :
    ∃ blk ∈ blocksL S.tree, ∃ u ∈ blk, u.st = .leaving q ∧ unitDone S u = false := by
  have I : RI S (remsL S.tree) := reach_tri h
  obtain ⟨blk, hb, u, hu, e⟩ := remsL_block S.tree q (I.pd q hq)
  exact ⟨blk, hb, u, hu, e, unitDone_of_pend e hq⟩

/-- **A unit stays in the tree while an outro of its removal is outstanding**
    (transition.outro.wait, sec-pausetransitions step 4.a): on a reachable state, if an outro that
    reports to a removal that is not cancelled is active, not aborted and not finished, the unit of
    that removal is in a block of the tree. -/
theorem reach_outro_in_tree {S : UState F} (h : Reach C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    {p : Nat} (ho : outb p x = true) (hl : liveb S p = true) :
    ∃ blk ∈ blocksL S.tree, ∃ u ∈ blk, u.st = .leaving p ∧ unitDone S u = false :=
  reach_pending_in_tree h (reach_outro_pending h hx ho hl).1

/-- **The tree holds no cancelled removal, and a removal belongs to one unit**
    (sec-resumetransitions, sec-pausetransitions): on a reachable state the removals of the units
    of the tree are distinct and not cancelled. -/
theorem reach_tree_live {S : UState F} (h : Reach C S) :
    (remsL S.tree).Nodup ∧ ∀ blk ∈ blocksL S.tree, ∀ u ∈ blk, ∀ q, u.st = .leaving q → liveb S q = true := by
  have I : RI S (remsL S.tree) := reach_tri h
  refine ⟨I.nd, fun blk hb u hu q e => I.lv q (blocksL_own S.tree blk hb q ?_)⟩
  simp only [ownR, List.mem_flatMap]
  exact ⟨u, hu, by simp [e, stOwner]⟩

end Live
end MotionU
end SvelteRender
