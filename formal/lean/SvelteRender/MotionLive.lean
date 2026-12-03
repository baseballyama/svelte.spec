/-
  Annex D.6 (SvelteRender), area motion-live: liveness of the runs of the machine of removable
  units (`MotionUnits.lean`) on the fake clock (sec-transition-run, sec-runtransition step 6,
  sec-startrun, sec-finishrun).

  A run that is not aborted waits for its delay (it is due when the delay ends), plays (it is due
  when its animation finishes) or has finished. `settle` processes the due runs one at a time; each
  step moves the run it processes forward (waiting to playing or finished, playing to finished),
  never creates a run and never moves a run back, so a weight (2 for a waiting run, 1 for a playing
  one, 0 otherwise) strictly decreases, and the fuel of `frame` (`fuelOf`, twice the number of runs
  plus two) suffices: after `frame S T` no run that is not aborted is due at or before `T`
  (`frame_nothing_due`). Two frames are enough to finish every run: the first, at a time not
  earlier than the end of every delay, starts every waiting run; the second, at a time not earlier
  than the end of every animation that then plays, finishes them (`two_frames_settle`). The
  consequences for removals and the tree of reachable states are in `MotionLiveReach.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-live.
-/
import SvelteRender.MotionIntTree

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Liveness

open Lean.Grind
open SvelteRender.Motion (Timing)

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## How a run evolves (sec-transition-run-record) -/

/-- The weight of a run (sec-runtransition step 6, sec-startrun, sec-finishrun): 2 while it waits
    for its delay, 1 while it plays, 0 once it has finished or been aborted (sec-abortrun). -/
def wt (x : URun F) : Nat :=
  if x.aborted then 0 else
  match x.phase with
  | .wait _ => 2
  | .play _ => 1
  | .fin => 0

/-- `Evo y x`: run `x` became run `y` (sec-transition-run-record): a run is never un-aborted
    (sec-abortrun), a waiting run keeps its due time until StartRun (sec-runtransition step 6), and
    a playing run keeps its timing until FinishRun (sec-startrun step 10, sec-finishrun). -/
structure Evo (y x : URun F) : Prop where
  ab : y.aborted = false → x.aborted = false
  wa : ∀ a, y.phase = .wait a → x.phase = .wait a
  pl : ∀ tm, y.phase = .play tm → x.phase = .play tm ∨ ∃ a, x.phase = .wait a

theorem Evo.refl (x : URun F) : Evo x x := ⟨id, fun _ h => h, fun _ h => Or.inl h⟩

theorem Evo.trans {x y z : URun F} (h1 : Evo y x) (h2 : Evo z y) : Evo z x := by
  refine ⟨fun h => h1.ab (h2.ab h), fun a h => h1.wa a (h2.wa a h), fun tm h => ?_⟩
  rcases h2.pl tm h with e | ⟨a, e⟩
  · exact h1.pl tm e
  · exact Or.inr ⟨a, h1.wa a e⟩

theorem Evo.wt_le {x y : URun F} (h : Evo y x) : wt y ≤ wt x := by
  unfold wt
  cases hy : y.aborted
  · have hx := h.ab hy
    simp only [hx, Bool.false_eq_true, ite_false]
    cases hp : y.phase with
    | wait a => rw [h.wa a hp]; simp
    | play tm =>
      rcases h.pl tm hp with e | ⟨a, e⟩ <;> rw [e] <;> simp
    | fin => simp
  · simp

/-- AbortRun (sec-abortrun) is an evolution of the run. -/
theorem Evo.abort (x : URun F) : Evo { x with aborted := true, styled := false } x :=
  ⟨(fun h => by simp at h), fun _ h => h, fun _ h => Or.inl h⟩

/-- FinishRun (sec-finishrun) is an evolution of the run. -/
theorem Evo.fin (x : URun F) : Evo { x with phase := .fin } x :=
  ⟨fun h => h, (fun _ h => by cases h), (fun _ h => by cases h)⟩

/-- A change of the styles of a run (sec-startrun step 5, transition.run.css) is an evolution. -/
theorem Evo.styled (x : URun F) (b : Bool) : Evo { x with styled := b } x :=
  ⟨fun h => h, fun _ h => h, fun _ h => Or.inl h⟩

/-- StartRun of a waiting run (sec-startrun) is an evolution. -/
theorem Evo.start (x : URun F) (a : F) (hx : x.phase = .wait a) (tm : Timing F) (b : Bool) :
    Evo { x with phase := .play tm, styled := b } x :=
  ⟨fun h => h, (fun _ h => by cases h), (fun _ _ => Or.inr ⟨a, hx⟩)⟩

/-- The runs of `S'` are those of `S`, each evolved (no run is created or removed; sec-transition-run-record,
    sec-abortrun, sec-startrun, sec-finishrun). -/
def REvo (S S' : UState F) : Prop :=
  S'.runs.length = S.runs.length ∧
    ∀ (i : Nat) (x y : URun F), S.runs[i]? = some x → S'.runs[i]? = some y → Evo y x

theorem REvo.refl (S : UState F) : REvo S S :=
  ⟨rfl, fun _ x y hx hy => by rw [hx] at hy; cases hy; exact Evo.refl x⟩

theorem REvo.of_eq {S S' : UState F} (h : S'.runs = S.runs) : REvo S S' :=
  ⟨by rw [h], fun _ x y hx hy => by rw [h, hx] at hy; cases hy; exact Evo.refl x⟩

theorem REvo.trans {S1 S2 S3 : UState F} (h1 : REvo S1 S2) (h2 : REvo S2 S3) : REvo S1 S3 := by
  refine ⟨h2.1.trans h1.1, fun i x z hx hz => ?_⟩
  have hi : i < S2.runs.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; rw [h1.1]; exact this
  obtain ⟨y, hy⟩ : ∃ y, S2.runs[i]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
  exact (h1.2 i x y hx hy).trans (h2.2 i y z hy hz)

/-- The run `i` of `S'` exists when it exists in `S`. -/
theorem REvo.get {S S' : UState F} (h : REvo S S') {i : Nat} {x : URun F} (hx : S.runs[i]? = some x) :
    ∃ y, S'.runs[i]? = some y ∧ Evo y x := by
  have hi : i < S'.runs.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; rw [h.1]; exact this
  exact ⟨_, List.getElem?_eq_getElem hi, h.2 i x _ hx (List.getElem?_eq_getElem hi)⟩

/-- The run `i` of `S` exists when it exists in `S'`. -/
theorem REvo.back {S S' : UState F} (h : REvo S S') {i : Nat} {y : URun F} (hy : S'.runs[i]? = some y) :
    ∃ x, S.runs[i]? = some x ∧ Evo y x := by
  have hi : i < S.runs.length := by
    have := (List.getElem?_eq_some_iff.mp hy).1; rw [← h.1]; exact this
  exact ⟨_, List.getElem?_eq_getElem hi, h.2 i _ y (List.getElem?_eq_getElem hi) hy⟩

/-- A bound on the weight of run `i` is kept by evolution. -/
theorem REvo.wt_bound {S S' : UState F} (h : REvo S S') {i k : Nat}
    (hb : ∀ x, S.runs[i]? = some x → wt x ≤ k) : ∀ y, S'.runs[i]? = some y → wt y ≤ k := by
  intro y hy
  obtain ⟨x, hx, e⟩ := h.back hy
  exact Nat.le_trans e.wt_le (hb x hx)

theorem REvo.setRun (S : UState F) (r : Nat) (f : URun F → URun F)
    (hf : ∀ x, S.runs[r]? = some x → Evo (f x) x) : REvo S (S.setRun r f) := by
  refine ⟨by simp [UState.setRun], fun i x y hx hy => ?_⟩
  simp only [UState.setRun, List.getElem?_modify, hx, Option.map_some] at hy
  split at hy
  · rename_i e; subst e; cases hy; exact hf x hx
  · cases hy; exact Evo.refl x

theorem REvo.abortRun (S : UState F) (r : Nat) : REvo S (MotionU.abortRun S r) :=
  REvo.setRun S r _ (fun x _ => Evo.abort x)

theorem REvo.abortOpt (S : UState F) (o : Option Nat) : REvo S (MotionU.abortOpt S o) := by
  cases o with
  | none => exact REvo.refl S
  | some r => exact REvo.abortRun S r

theorem abortRun_wt (S : UState F) (r : Nat) :
    ∀ y, (MotionU.abortRun S r).runs[r]? = some y → wt y ≤ 0 := by
  intro y hy
  simp only [MotionU.abortRun, UState.setRun, List.getElem?_modify, ite_true] at hy
  cases hx : S.runs[r]? with
  | none => rw [hx] at hy; cases hy
  | some x => rw [hx] at hy; cases hy; simp [wt]

/-! ## The weight of a state -/

/-- The weight of a state: the sum of the weights of its runs (sec-runtransition step 6,
    sec-startrun, sec-finishrun, sec-abortrun). -/
def mu (S : UState F) : Nat := (S.runs.map wt).sum

theorem sum_le_of_pointwise : ∀ (l l' : List (URun F)), l'.length = l.length →
    (∀ (i : Nat) (x y : URun F), l[i]? = some x → l'[i]? = some y → wt y ≤ wt x) → (l'.map wt).sum ≤ (l.map wt).sum
  | [], [], _, _ => Nat.le_refl _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: l', h, hp => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := hp 0 x y rfl rfl
    have h2 := sum_le_of_pointwise l l' (by simpa using h) (fun i a b ha hb => hp (i + 1) a b ha hb)
    omega

theorem sum_lt_of_pointwise : ∀ (l l' : List (URun F)), l'.length = l.length →
    (∀ (i : Nat) (x y : URun F), l[i]? = some x → l'[i]? = some y → wt y ≤ wt x) →
    ∀ (r : Nat) (x y : URun F), l[r]? = some x → l'[r]? = some y → wt y < wt x →
      (l'.map wt).sum < (l.map wt).sum
  | [], _, _, _, r, x, _, hx, _, _ => by simp at hx
  | _ :: _, [], h, _, _, _, _, _, _, _ => by simp at h
  | a :: l, b :: l', h, hp, r, x, y, hx, hy, hlt => by
    simp only [List.map_cons, List.sum_cons]
    have hl : l'.length = l.length := by simpa using h
    have hp' : ∀ (i : Nat) (x y : URun F), l[i]? = some x → l'[i]? = some y → wt y ≤ wt x :=
      fun i a b ha hb => hp (i + 1) a b ha hb
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
      subst hx; subst hy
      have := sum_le_of_pointwise l l' hl hp'
      omega
    | succ r =>
      have h0 := hp 0 a b rfl rfl
      have := sum_lt_of_pointwise l l' hl hp' r x y hx hy hlt
      omega

theorem REvo.mu_le {S S' : UState F} (h : REvo S S') : mu S' ≤ mu S :=
  sum_le_of_pointwise S.runs S'.runs h.1 (fun i x y hx hy => (h.2 i x y hx hy).wt_le)

theorem REvo.mu_lt {S S' : UState F} (h : REvo S S') {r : Nat} {x y : URun F} (hx : S.runs[r]? = some x)
    (hy : S'.runs[r]? = some y) (hlt : wt y < wt x) : mu S' < mu S :=
  sum_lt_of_pointwise S.runs S'.runs h.1 (fun i x y hx hy => (h.2 i x y hx hy).wt_le) r x y hx hy hlt

theorem wt_le_two (x : URun F) : wt x ≤ 2 := by
  unfold wt; split
  · omega
  · split <;> omega

theorem mu_le_len (S : UState F) : mu S ≤ 2 * S.runs.length := by
  unfold mu
  induction S.runs with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := wt_le_two x
    omega

/-! ## The operations of the clock evolve the runs (sec-startrun, sec-finishrun, sec-outros) -/

variable (C : UCtx F)

theorem REvo.addLog (S : UState F) (el : Nat) (e : ULog F) : REvo S (S.addLog el e) := REvo.of_eq rfl

theorem REvo.decr (S : UState F) (p : Nat) : REvo S (MotionU.decr S p) := REvo.of_eq (Live.decr_runs S p)

theorem REvo.setMgr (S : UState F) (m : Nat) (f : UMgr → UMgr) : REvo S (S.setMgr m f) := REvo.of_eq rfl

/-- FinishRun (sec-finishrun) evolves the runs, and the run it finishes has weight 0. -/
theorem finishRun_evo (S : UState F) (r : Nat) :
    REvo S (finishRun C S r) ∧ ∀ y, (finishRun C S r).runs[r]? = some y → (∃ x, S.runs[r]? = some x) → wt y ≤ 0 := by
  unfold MotionU.finishRun
  cases hx : S.run? r with
  | none =>
    refine ⟨REvo.refl S, fun y _ ⟨x, hx'⟩ => ?_⟩
    simp only [UState.run?] at hx; rw [hx] at hx'; cases hx'
  | some x =>
    simp only
    have hx' : S.runs[r]? = some x := hx
    -- the run is set to finished
    have e1 : REvo S (S.setRun r (fun x => { x with phase := .fin })) := REvo.setRun S r _ (fun x _ => Evo.fin x)
    have w1 : ∀ y, (S.setRun r (fun x => { x with phase := .fin })).runs[r]? = some y → wt y ≤ 0 := by
      intro y hy
      have : y = { x with phase := .fin } := by simp [UState.setRun, hx'] at hy; exact hy.symm
      subst this; simp [wt]
    generalize hS1 : S.setRun r (fun x => { x with phase := .fin }) = S1 at e1 w1
    have e2 : REvo S1 (if (C.cfg x.cfg).tick = true then S1.addLog x.el (ULog.tick (if x.intro = true then 1 else 0)) else S1) := by
      split
      · exact REvo.addLog S1 _ _
      · exact REvo.refl S1
    generalize (if (C.cfg x.cfg).tick = true then S1.addLog x.el (ULog.tick (if x.intro = true then 1 else 0)) else S1) = S2 at e2
    have e12 := e1.trans e2
    have w2 := e2.wt_bound w1
    -- the rest only aborts runs and changes managers, removals, the log and animations
    have fin : ∀ S3 : UState F, REvo S2 S3 →
        REvo S S3 ∧ ∀ y, S3.runs[r]? = some y → (∃ x, S.runs[r]? = some x) → wt y ≤ 0 :=
      fun S3 h => ⟨e12.trans h, fun y hy _ => (h.wt_bound w2) y hy⟩
    apply fin
    split
    · exact REvo.refl S2
    · split
      · exact (REvo.abortRun S2 r).trans (REvo.of_eq rfl)
      · split
        · refine REvo.trans ?_ (REvo.setMgr _ _ _)
          refine (REvo.addLog S2 x.el (.event "introend")).trans ?_
          split
          · exact REvo.abortOpt _ _
          · exact REvo.refl _
        · refine (REvo.addLog S2 x.el (.event "outroend")).trans ?_
          split
          · exact REvo.decr _ _
          · exact REvo.refl _

/-- AbortRun (sec-abortrun) does not change the phase of a run. -/
theorem abortOpt_phase (S : UState F) (o : Option Nat) (i : Nat) (y : URun F)
    (hy : (MotionU.abortOpt S o).runs[i]? = some y) : ∃ z, S.runs[i]? = some z ∧ y.phase = z.phase := by
  cases o with
  | none => exact ⟨y, hy, rfl⟩
  | some c =>
    simp only [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify] at hy
    cases hz : S.runs[i]? with
    | none => rw [hz] at hy; simp at hy
    | some z =>
      rw [hz] at hy
      refine ⟨z, rfl, ?_⟩
      split at hy <;> simp at hy <;> rw [← hy]

/-- StartRun of a waiting run (sec-startrun) evolves the runs, and the run it starts plays or has
    finished (weight at most 1). -/
theorem startRun_evo (S : UState F) (r : Nat) (x : URun F) (hx : S.runs[r]? = some x) (a : F)
    (hw : x.phase = .wait a) :
    REvo S (startRun C S r) ∧ ∀ y, (startRun C S r).runs[r]? = some y → wt y ≤ 1 := by
  unfold MotionU.startRun
  have hx' : S.run? r = some x := hx
  rw [hx']
  simp only
  generalize hT : (if x.mgr.isSome = true then
      ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
        (.event (if x.intro = true then "introstart" else "outrostart"))
      else { S with starts := S.starts ++ [(x.el, S.now)] }) = T
  have eT : T.runs = S.runs := by rw [← hT]; split <;> rfl
  have e0 : REvo S T := REvo.of_eq eT
  have e1 : REvo T (MotionU.abortOpt T x.cp) := REvo.abortOpt T x.cp
  -- the run `r` after AbortRun of the counterpart is still waiting
  have hr1 : ∀ y, (MotionU.abortOpt T x.cp).runs[r]? = some y → y.phase = .wait a := by
    intro y hy
    obtain ⟨z, hz, e⟩ := abortOpt_phase T x.cp r y hy
    rw [eT, hx] at hz; cases hz; rw [e, hw]
  generalize MotionU.abortOpt T x.cp = T1 at e1 hr1
  have es : REvo T1 (T1.setRun r fun x => { x with styled := (C.cfg x.cfg).css && !x.intro }) :=
    REvo.setRun T1 r _ (fun y _ => Evo.styled y _)
  have play : ∀ (tm : Timing F) (b : Bool), REvo T1 (T1.setRun r fun z => { z with phase := .play tm, styled := b }) ∧
      ∀ y, (T1.setRun r fun z => { z with phase := .play tm, styled := b }).runs[r]? = some y → wt y ≤ 1 := by
    intro tm b
    refine ⟨REvo.setRun T1 r _ (fun y hy => Evo.start y a (hr1 y hy) _ _), fun y hy => ?_⟩
    cases hz : T1.runs[r]? with
    | none => simp [UState.setRun, hz] at hy
    | some z =>
      have : y = { z with phase := .play tm, styled := b } := by simp [UState.setRun, hz] at hy; exact hy.symm
      subst this; unfold wt; split <;> simp
  have fin0 : ∀ b : URun F → Bool, REvo T1 (finishRun C (T1.setRun r fun z => { z with styled := b z }) r) ∧
      ∀ y, (finishRun C (T1.setRun r fun z => { z with styled := b z }) r).runs[r]? = some y → wt y ≤ 1 := by
    intro b
    have es : REvo T1 (T1.setRun r fun z => { z with styled := b z }) := REvo.setRun T1 r _ (fun y _ => Evo.styled y _)
    refine ⟨es.trans (finishRun_evo C _ r).1, fun y hy => ?_⟩
    obtain ⟨z, hz, -⟩ := (finishRun_evo C _ r).1.back hy
    exact Nat.le_trans ((finishRun_evo C _ r).2 y hy ⟨z, hz⟩) (by omega)
  have key : ∀ S3 : UState F, (REvo T1 S3 ∧ ∀ y, S3.runs[r]? = some y → wt y ≤ 1) →
      REvo S S3 ∧ ∀ y, S3.runs[r]? = some y → wt y ≤ 1 :=
    fun S3 h => ⟨e0.trans (e1.trans h.1), h.2⟩
  apply key
  repeat' split
  all_goals first | exact fin0 _ | exact play _ _

/-! ## Destruction and the sweep (sec-destroyeffect, sec-stoptransitions, sec-outros) -/

theorem evo_stopFold : ∀ (l : List Nat) (S : UState F), REvo S (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S)
  | [], S => REvo.refl S
  | m :: l, S => by
    simp only [List.foldl_cons]
    refine REvo.trans ?_ (evo_stopFold l _)
    refine REvo.trans ?_ (REvo.setMgr _ _ _)
    split
    · exact (REvo.abortOpt _ _).trans (REvo.abortOpt _ _)
    · exact REvo.refl _

/-- The destruction of an element (sec-destroyeffect with StopTransitions, sec-stoptransitions)
    only aborts runs. -/
theorem evo_destroyEl (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    REvo S (destroyEl S v iid ms) := by
  rw [Live.destroyEl_eq]
  refine (evo_stopFold ms S).trans ?_
  generalize ms.foldl _ S = X
  refine REvo.trans (S2 := Live.dAnim X iid) ?_ (REvo.of_eq ?_)
  · unfold Live.dAnim; split
    · exact (REvo.abortRun _ _).trans (REvo.of_eq rfl)
    · exact REvo.refl _
  · unfold Live.dRec Live.dTd; split <;> rfl

mutual
theorem evo_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), REvo S (destroyL S v ns)
  | [], S => by simp only [MotionU.destroyL]; exact REvo.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.destroyL]
    exact ((evo_destroyEl S v iid ms).trans (evo_destroyL v kids _)).trans (evo_destroyL v rest _)
  | .slot _ us :: rest, S => by
    simp only [MotionU.destroyL]
    exact (evo_destroyU v us S).trans (evo_destroyL v rest _)
theorem evo_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), REvo S (destroyU S v us)
  | [], S => by simp only [MotionU.destroyU]; exact REvo.refl S
  | .mk k st g kids :: rest, S => by
    cases st with
    | leaving p =>
      simp only [MotionU.destroyU]
      exact (REvo.of_eq (S' := S.setPend p (fun x => { x with live := false })) rfl).trans
        ((evo_destroyL v kids _).trans (evo_destroyU v rest _))
    | on =>
      simp only [MotionU.destroyU]
      exact (evo_destroyL v kids _).trans (evo_destroyU v rest _)
end

mutual
theorem evo_sweepL : ∀ (ns : List INode) (S : UState F), REvo S (sweepL S ns).1
  | [], S => by simp only [MotionU.sweepL]; exact REvo.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.sweepL]
    exact (evo_sweepL kids S).trans (evo_sweepL rest _)
  | .slot sc us :: rest, S => by
    simp only [MotionU.sweepL]
    exact (evo_sweepU us us S).trans (evo_sweepL rest _)
theorem evo_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), REvo S (sweepU S all us).1
  | [], S => by simp only [MotionU.sweepU]; exact REvo.refl S
  | .mk k st g kids :: rest, S => by
    simp only [MotionU.sweepU]
    split
    · exact (evo_destroyL _ kids S).trans (evo_sweepU all rest _)
    · exact (evo_sweepL kids S).trans (evo_sweepU all rest _)
end

theorem REvo.sweep (S : UState F) : REvo S (sweep S) := by
  unfold MotionU.sweep
  exact (evo_sweepL S.tree S).trans (REvo.of_eq rfl)

/-! ## `settle` terminates within its fuel (sec-runtransition step 6, sec-startrun step 10) -/

/-- What `nextDue` returns when nothing is due: every run that is not aborted waits for a delay
    that ends after `T`, plays an animation that ends after `T`, or has finished. -/
theorem nextDue_none (S : UState F) (T : F) (h : nextDue S T = none) :
    ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.aborted = false →
      (∀ a, x.phase = .wait a → T < a) ∧ (∀ tm, x.phase = .play tm → T < tm.endsAt) := by
  unfold MotionU.nextDue at h
  have key : ∀ (l : List Nat) (acc : Option (Nat × F)), l.foldl (fun acc r =>
        match S.run? r with
        | some x =>
          if x.aborted then acc else
          let due : Option F := match x.phase with
            | .wait a => some a
            | .play tm => some tm.endsAt
            | .fin => none
          match due with
          | some d =>
            if T < d then acc else
            match acc with
            | some (_, d') => if d < d' then some (r, d) else acc
            | none => some (r, d)
          | none => acc
        | none => acc) acc = none →
      acc = none ∧ ∀ r ∈ l, ∀ x, S.runs[r]? = some x → x.aborted = false →
        (∀ a, x.phase = .wait a → T < a) ∧ (∀ tm, x.phase = .play tm → T < tm.endsAt) := by
    intro l
    induction l with
    | nil => intro acc h; exact ⟨h, fun _ h => by cases h⟩
    | cons i l ih =>
      intro acc h
      simp only [List.foldl_cons] at h
      obtain ⟨h1, h2⟩ := ih _ h
      simp only [UState.run?] at h1
      cases hx : S.runs[i]? with
      | none =>
        rw [hx] at h1
        refine ⟨h1, fun r hr x hr' hab => ?_⟩
        rcases List.mem_cons.mp hr with e | e
        · subst e; rw [hx] at hr'; cases hr'
        · exact h2 r e x hr' hab
      | some x =>
        rw [hx] at h1
        simp only at h1
        cases hab : x.aborted
        · simp only [hab, Bool.false_eq_true, ite_false] at h1
          have hacc : acc = none := by
            cases acc with
            | none => rfl
            | some p =>
              exfalso
              cases hp : x.phase with
              | fin => simp only [hp] at h1; cases h1
              | wait a =>
                simp only [hp] at h1
                split at h1
                · cases h1
                · obtain ⟨r0, d0⟩ := p; simp only at h1; split at h1 <;> cases h1
              | play tm =>
                simp only [hp] at h1
                split at h1
                · cases h1
                · obtain ⟨r0, d0⟩ := p; simp only at h1; split at h1 <;> cases h1
          subst hacc
          have hnow : (∀ a, x.phase = .wait a → T < a) ∧ (∀ tm, x.phase = .play tm → T < tm.endsAt) := by
            cases hp : x.phase with
            | fin => exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
            | wait a =>
              simp only [hp] at h1
              split at h1
              · rename_i hT; exact ⟨(fun a' e => by cases e; exact hT), (fun _ h => by cases h)⟩
              · cases h1
            | play tm =>
              simp only [hp] at h1
              split at h1
              · rename_i hT; exact ⟨(fun _ h => by cases h), (fun tm' e => by cases e; exact hT)⟩
              · cases h1
          refine ⟨rfl, fun r hr y hr' hab' => ?_⟩
          rcases List.mem_cons.mp hr with e | e
          · subst e; rw [hx] at hr'; cases hr'; exact hnow
          · exact h2 r e y hr' hab'
        · simp only [hab, ite_true] at h1
          refine ⟨h1, fun r hr y hr' hab' => ?_⟩
          rcases List.mem_cons.mp hr with e | e
          · subst e; rw [hx] at hr'; cases hr'; rw [hab] at hab'; cases hab'
          · exact h2 r e y hr' hab'
  intro r x hx hab
  have hr : r ∈ List.range S.runs.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hx).1
  exact (key _ none h).2 r hr x hx hab

theorem nextDue_runs {S S' : UState F} (h : S'.runs = S.runs) (T : F) : nextDue S' T = nextDue S T := by
  unfold MotionU.nextDue UState.run?; rw [h]

/-- One step of `settle` evolves the runs and decreases the weight of the state. -/
theorem settle_step (S : UState F) (T : F) (r : Nat) (d : F) (hn : nextDue S T = some (r, d)) (b : Bool) :
    let S1 : UState F := { S with now := d, dues := S.dues ++ [(r, d, b)] }
    let S2 := match S1.run? r with
      | some x => match x.phase with
        | .wait _ => startRun C S1 r
        | _ => finishRun C S1 r
      | none => S1
    REvo S (sweep S2) ∧ mu (sweep S2) < mu S := by
  intro S1 S2
  obtain ⟨x, hx, hab, hfin⟩ := Live.nextDue_spec S T hn
  have e1 : REvo S S1 := REvo.of_eq rfl
  have hx1 : S1.run? r = some x := hx
  have step : REvo S1 S2 ∧ ∀ y, S2.runs[r]? = some y → wt y < wt x := by
    show REvo S1 (match S1.run? r with
      | some x => match x.phase with
        | .wait _ => startRun C S1 r
        | _ => finishRun C S1 r
      | none => S1) ∧ ∀ y, (match S1.run? r with
      | some x => match x.phase with
        | .wait _ => startRun C S1 r
        | _ => finishRun C S1 r
      | none => S1).runs[r]? = some y → wt y < wt x
    rw [hx1]
    simp only
    cases hp : x.phase with
    | wait a =>
      simp only
      obtain ⟨h1, h2⟩ := startRun_evo C S1 r x hx a hp
      refine ⟨h1, fun y hy => ?_⟩
      have := h2 y hy
      have : wt x = 2 := by simp [wt, hab, hp]
      omega
    | play tm =>
      simp only
      obtain ⟨h1, h2⟩ := finishRun_evo C S1 r
      refine ⟨h1, fun y hy => ?_⟩
      have := h2 y hy ⟨x, hx⟩
      have : wt x = 1 := by simp [wt, hab, hp]
      omega
    | fin => simp [Phase.isFin, hp] at hfin
  have e3 := REvo.sweep S2
  have e := (e1.trans step.1).trans e3
  obtain ⟨y, hy, -⟩ := e.get hx
  obtain ⟨z, hz, ez⟩ := e3.back hy
  exact ⟨e, e.mu_lt hx hy (Nat.lt_of_le_of_lt ez.wt_le (step.2 z hz))⟩

/-- **`settle` processes every due run within its fuel** (sec-runtransition step 6, sec-startrun
    step 10, sec-finishrun): with more fuel than the weight of the state, nothing is due at or
    before `T` afterwards, and the runs have only evolved. -/
theorem settle_done (T : F) : ∀ (fuel : Nat) (S : UState F), mu S < fuel →
    nextDue (settle C S T fuel) T = none ∧ REvo S (settle C S T fuel)
  | 0, S, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, S, h => by
    simp only [settle]
    split
    · rename_i hn; exact ⟨hn, REvo.refl S⟩
    · rename_i r d hn
      have IH : ∀ X : UState F, REvo S X ∧ mu X < mu S →
          nextDue (settle C X T fuel) T = none ∧ REvo S (settle C X T fuel) := by
        intro X ⟨e, hlt⟩
        obtain ⟨h1, h2⟩ := settle_done T fuel X (by omega)
        exact ⟨h1, e.trans h2⟩
      exact IH _ (settle_step C S T r d hn _)

theorem frame_tail_runs (T : F) (S : UState F) : ∀ (l : List Nat) (S0 : UState F), S0.runs = S.runs →
    (l.foldl (fun S r =>
      match S.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.cfg x.cfg).tick && tm.start < T then
            S.addLog x.el (.tick (tm.progress T))
          else S
        | _ => S
      | none => S) S0).runs = S.runs := by
  intro l
  induction l with
  | nil => intro S0 h; exact h
  | cons r l ih =>
    intro S0 h
    simp only [List.foldl_cons]
    apply ih
    split
    · split
      · split <;> simp [UState.addLog, h]
      · exact h
    · exact h

/-- **After an animation frame at `T`, nothing is due at or before `T`** (sec-runtransition step 6,
    sec-startrun step 10): every run that is not aborted has finished, or waits for a delay or
    plays an animation that ends after `T`; and the frame only evolved the runs. -/
theorem frame_nothing_due (S : UState F) (T : F) :
    (∀ (r : Nat) (y : URun F), (frame C S T).runs[r]? = some y → y.aborted = false →
      (∀ a, y.phase = .wait a → T < a) ∧ (∀ tm, y.phase = .play tm → T < tm.endsAt)) ∧
    REvo S (frame C S T) := by
  obtain ⟨h1, h2⟩ := settle_done C T (fuelOf S) S (by have := mu_le_len S; unfold fuelOf; omega)
  have er : (frame C S T).runs = (settle C S T (fuelOf S)).runs := by
    unfold MotionU.frame
    exact frame_tail_runs C T _ _ _ rfl
  refine ⟨fun r y hy hab => nextDue_none _ T h1 r y (by rw [← er]; exact hy) hab, ?_⟩
  exact h2.trans (REvo.of_eq er)

/-! ## Two frames finish every run -/

theorem lt_le_false {a b : F} (h1 : a < b) (h2 : b ≤ a) : False := by grind

theorem exists_ub : ∀ (l : List F), ∃ B : F, ∀ a ∈ l, a ≤ B
  | [] => ⟨0, fun _ h => by cases h⟩
  | a :: l => by
    obtain ⟨B, hB⟩ := exists_ub l
    rcases (Std.le_total : a ≤ B ∨ B ≤ a) with h | h
    · exact ⟨B, fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · subst e; exact h
        · exact hB x e⟩
    · exact ⟨a, fun x hx => by
        rcases List.mem_cons.mp hx with e | e
        · subst e; exact Std.le_refl _
        · exact Std.le_trans (hB x e) h⟩

/-- The due times of the waiting runs (sec-runtransition step 6). -/
def waitDues (S : UState F) : List F :=
  S.runs.filterMap (fun x => if x.aborted then none else match x.phase with
    | .wait a => some a
    | _ => none)

/-- The end times of the playing runs (sec-startrun step 10). -/
def playEnds (S : UState F) : List F :=
  S.runs.filterMap (fun x => if x.aborted then none else match x.phase with
    | .play tm => some tm.endsAt
    | _ => none)

theorem mem_waitDues {S : UState F} {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (hab : x.aborted = false) {a : F} (hp : x.phase = .wait a) : a ∈ waitDues S := by
  unfold waitDues
  rw [List.mem_filterMap]
  exact ⟨x, List.mem_of_getElem? hx, by simp [hab, hp]⟩

theorem mem_playEnds {S : UState F} {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (hab : x.aborted = false) {tm : Timing F} (hp : x.phase = .play tm) : tm.endsAt ∈ playEnds S := by
  unfold playEnds
  rw [List.mem_filterMap]
  exact ⟨x, List.mem_of_getElem? hx, by simp [hab, hp]⟩

/-- **A frame after the end of every delay starts every waiting run** (sec-runtransition step 6,
    sec-startrun): after a frame at a time not earlier than the due time of every run that waits,
    no run that is not aborted waits. -/
theorem frame_starts_all (S : UState F) (T : F) (hT : ∀ a ∈ waitDues S, a ≤ T) :
    ∀ (r : Nat) (y : URun F), (frame C S T).runs[r]? = some y → y.aborted = false →
      ∀ a, y.phase = .wait a → False := by
  intro r y hy hab a hp
  obtain ⟨hn, e⟩ := frame_nothing_due C S T
  obtain ⟨x, hx, ex⟩ := e.back hy
  have hxa := ex.ab hab
  have hxp := ex.wa a hp
  exact lt_le_false ((hn r y hy hab).1 a hp) (hT a (mem_waitDues hx hxa hxp))

/-- **A frame after the end of every animation finishes every run** (sec-startrun step 10,
    sec-finishrun): from a state in which no run that is not aborted waits, after a frame at a
    time not earlier than the end of every run that plays, every run has finished or been
    aborted. -/
theorem frame_finishes_all (S : UState F) (T : F)
    (hw : ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.aborted = false → ∀ a, x.phase = .wait a → False)
    (hT : ∀ e ∈ playEnds S, e ≤ T) :
    ∀ (r : Nat) (y : URun F), (frame C S T).runs[r]? = some y → y.aborted = true ∨ y.phase.isFin = true := by
  intro r y hy
  obtain ⟨hn, e⟩ := frame_nothing_due C S T
  obtain ⟨x, hx, ex⟩ := e.back hy
  cases hab : y.aborted
  · right
    have hxa := ex.ab hab
    cases hp : y.phase with
    | fin => rfl
    | wait a => exact (hw r x hx hxa a (ex.wa a hp)).elim
    | play tm =>
      rcases ex.pl tm hp with hq | ⟨a, hq⟩
      · exact (lt_le_false ((hn r y hy hab).2 tm hp) (hT _ (mem_playEnds hx hxa hq))).elim
      · exact (hw r x hx hxa a hq).elim
  · left; rfl

/-- **Two frames settle every run** (sec-runtransition step 6, sec-startrun, sec-finishrun): from
    any state there is a time `B1` such that, after a frame at any `T1 ≥ B1`, there is a time `B2`
    such that, after a further frame at any `T2 ≥ B2`, every run has finished or been aborted.
    `B1` is the latest due time of a waiting run and `B2` the latest end of a run that plays
    after the first frame (both at least the current time). -/
theorem two_frames_settle (S : UState F) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      ∀ (r : Nat) (y : URun F), (frame C (frame C S T1) T2).runs[r]? = some y →
        y.aborted = true ∨ y.phase.isFin = true := by
  obtain ⟨B1, hB1⟩ := exists_ub (S.now :: waitDues S)
  refine ⟨B1, hB1 _ List.mem_cons_self, fun T1 h1 => ?_⟩
  obtain ⟨B2, hB2⟩ := exists_ub (T1 :: playEnds (frame C S T1))
  refine ⟨B2, hB2 _ List.mem_cons_self, fun T2 h2 => ?_⟩
  apply frame_finishes_all C _ T2
  · exact frame_starts_all C S T1 (fun a ha => Std.le_trans (hB1 a (List.mem_cons_of_mem _ ha)) h1)
  · exact fun e he => Std.le_trans (hB2 e (List.mem_cons_of_mem _ he)) h2

end Liveness
end MotionU
end SvelteRender
