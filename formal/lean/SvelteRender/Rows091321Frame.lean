/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the animation frame of the machine of removable
  units (`MotionUnits.lean`) at the clock time of the frame (sec-runtransition step 6.a.iii,
  sec-startrun steps 7, 8 and 10, sec-finishrun, transition.run.tick).

  `frame` of `MotionUnits.lean` performs StartRun and FinishRun of a due run at its due time: a
  delayed run starts, and a run finishes, inside a later frame as if at the earlier time. A host
  performs them when the animation clock reaches the frame (`requestAnimationFrame`, the timeline
  of Web Animations): the delay of step 6.a.iii of RunTransition ends, and the animation of step 7
  of StartRun finishes, at that frame, and the animation that StartRun creates there measures its
  elapsed time (step 8) from the time of that frame. `frameF` is that frame: every run that is due
  at or before the frame time `T` is processed in order of its due time (earliest first, then
  creation order) with the clock at `T`; then `tick` is called for every run that plays and has
  started by `T`. `FReach` is `Reach` of `MotionIntReach.lean` with `frameF` in place of `frame`.

  Every invariant of the machine (`TInv`, `Dead`, `Shape`, `TRI`, `TSw` and `LInv`) is kept by
  `frameF` (`alli_frameF`), so the theorems on reachable states hold on `FReach`, and a run that
  is not aborted is due after the frame (`frameF_nothing_due`).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-frame.
-/
import SvelteRender.MotionLiveReach

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Rows091321

open Lean.Grind
open Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The frame at the clock time of the frame -/

/-- Whether the counterpart of a waiting run plays (sec-transition-reversal; recorded in `dues`
    for the executable only). -/
def cpPlays (S : UState F) (r : Nat) : Bool :=
  match S.run? r with
  | some x => match x.phase, x.cp with
    | .wait _, some c => match S.run? c with
      | some y => match y.phase with | .play _ => true | _ => false
      | none => false
    | _, _ => false
  | none => false

/-- The processing of a due run (sec-runtransition step 6.a.iii: StartRun when its delay has
    elapsed; sec-startrun step 10: FinishRun when its animation finishes). -/
def stepAt (C : UCtx F) (S : UState F) (r : Nat) : UState F :=
  match S.run? r with
  | some x => match x.phase with
    | .wait _ => startRun C S r
    | _ => finishRun C S r
  | none => S

/-- The runs due at or before the frame time `T`, processed in order of due time with the clock
    at `T` (sec-runtransition step 6.a.iii, sec-startrun steps 7, 8 and 10, sec-finishrun), each
    followed by the destruction of the units that became finished (sec-outros). -/
def settleF (C : UCtx F) (S : UState F) (T : F) : Nat → UState F
  | 0 => S
  | fuel + 1 =>
    match nextDue S T with
    | none => S
    | some (r, _) =>
      settleF C (sweep (stepAt C { S with now := T, dues := S.dues ++ [(r, T, cpPlays S r)] } r)) T fuel

/-- The `tick` calls of a frame at `T` (sec-startrun step 9, transition.run.tick): every run that
    plays, is not aborted, has a `tick` function and started at or before `T`, including a run
    that this frame started, is given its progress at `T`. -/
def tickRuns (C : UCtx F) (T : F) (S : UState F) : UState F :=
  (List.range S.runs.length).foldl (fun S r =>
    match S.run? r with
    | some x =>
      match x.phase with
      | .play tm =>
        if !x.aborted && (C.cfg x.cfg).tick && !(T < tm.start) then
          S.addLog x.el (.tick (tm.progress T))
        else S
      | _ => S
    | none => S) S

/-- An animation frame at clock time `T` (`requestAnimationFrame`, sec-transition-run-requirements): the due
    runs are processed at `T`, the clock is `T`, and `tick` is called. -/
def frameF (C : UCtx F) (S : UState F) (T : F) : UState F :=
  tickRuns C T { settleF C S T (fuelOf S) with now := T }

theorem tickRuns_eq (C : UCtx F) (T : F) : ∀ (l : List Nat) (S : UState F),
    let S' := l.foldl (fun S r =>
      match S.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.cfg x.cfg).tick && !(T < tm.start) then
            S.addLog x.el (.tick (tm.progress T))
          else S
        | _ => S
      | none => S) S
    S'.runs = S.runs ∧ S'.pends = S.pends ∧ S'.mgrs = S.mgrs ∧ S'.failed = S.failed ∧ S'.anims = S.anims ∧
      S'.tree = S.tree ∧ S'.now = S.now
  | [], S => by simp
  | r :: l, S => by
    simp only [List.foldl_cons]
    obtain ⟨a, b, c, d, e, f, g⟩ := tickRuns_eq C T l (match S.run? r with
      | some x =>
        match x.phase with
        | .play tm =>
          if !x.aborted && (C.cfg x.cfg).tick && !(T < tm.start) then
            S.addLog x.el (.tick (tm.progress T))
          else S
        | _ => S
      | none => S)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · first
      | (rw [a]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [b]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [c]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [d]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [e]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [f]; split <;> (try split) <;> (try split) <;> rfl)
      | (rw [g]; split <;> (try split) <;> (try split) <;> rfl)

/-- The `tick` calls change only the log. -/
theorem frameF_tail (C : UCtx F) (S : UState F) (T : F) :
    let S1 := settleF C S T (fuelOf S)
    (frameF C S T).runs = S1.runs ∧ (frameF C S T).pends = S1.pends ∧ (frameF C S T).mgrs = S1.mgrs ∧
      (frameF C S T).failed = S1.failed ∧ (frameF C S T).anims = S1.anims ∧ (frameF C S T).tree = S1.tree ∧
      (frameF C S T).now = T :=
  tickRuns_eq C T _ _

/-! ## The invariants of the machine are kept -/

/-- The invariants of the states of the machine (sec-annex-d-render-motion-int,
    sec-annex-d-render-motion-live): the accounting of removals (`TInv`, `Dead`), the shape of the
    tree (`Shape`), the removals of the tree (`TRI`), a swept tree (`TSw`) and `LInv`. -/
def AllI (C : UCtx F) (S : UState F) : Prop :=
  (TInv S ∧ Dead S) ∧ Shape C S ∧ TRI S ∧ TSw S ∧ LInv S

/-- Setting the clock and the record of due runs keeps the invariants. -/
theorem AllI.clock {C : UCtx F} {S : UState F} (h : AllI C S) (t : F) (l : List (Nat × F × Bool)) :
    AllI C ({ S with now := t, dues := l } : UState F) := by
  obtain ⟨⟨I, hd⟩, hs, tr, tw, li⟩ := h
  have I0 : Inv S (ownL S.tree) := I
  exact ⟨⟨I0.of_eq rfl rfl rfl rfl rfl, hd.of_eq rfl rfl⟩, hs, (tr : RI S (remsL S.tree)).of_pends rfl,
    (tw : Swept S S.tree).of_pends rfl, li⟩

/-- **One processed run keeps the invariants** (sec-startrun, sec-finishrun, sec-outros), whatever
    the clock: StartRun or FinishRun of a run that is neither aborted nor finished, then the sweep. -/
theorem alli_step {C : UCtx F} {S : UState F} (h : AllI C S) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (ha : x.aborted = false) (hfin : x.phase.isFin = false) : AllI C (sweep (stepAt C S r)) := by
  obtain ⟨⟨I, hd⟩, hs, tr, -, li⟩ := h
  have tr' : RI S (remsL S.tree) := tr
  have h2 : (TInv (stepAt C S r) ∧ Dead (stepAt C S r)) ∧ Shape C (stepAt C S r) ∧ TRI (stepAt C S r) ∧
      LInv (stepAt C S r) := by
    unfold stepAt
    simp only [UState.run?, hx]
    split
    · refine ⟨tinv_start I hd hx ha hfin, fun hf => ?_, ?_, ?_⟩
      · rw [startRun_failed] at hf; rw [startRun_tree]; exact hs hf
      · show RI _ (remsL _); rw [startRun_tree]; exact tr'.of_dec (dec_startRun (C := C) S r)
      · exact ⟨pk_startRun (C := C) S r li.1, by rw [startRun_tree]; exact li.2⟩
    · refine ⟨tinv_finish I hd hx ha hfin, fun hf => ?_, ?_, ?_⟩
      · rw [finishRun_failed] at hf; rw [finishRun_tree]; exact hs hf
      · show RI _ (remsL _); rw [finishRun_tree]; exact tr'.of_dec (dec_finishRun (C := C) S r)
      · exact ⟨pk_finishRun (C := C) S r li.1, by rw [finishRun_tree]; exact li.2⟩
  obtain ⟨⟨I2, hd2⟩, hs2, tr2, li2⟩ := h2
  obtain ⟨I3, d3⟩ := tinv_sweep I2
  obtain ⟨tr3, tw3⟩ := tsw_sweep tr2
  exact ⟨⟨I3, hd2.of_dstep d3⟩, shape_sweep I2 hs2, tr3, tw3, linv_sweep li2⟩

/-- `settleF` keeps the invariants. -/
theorem alli_settleF {C : UCtx F} (T : F) : ∀ (fuel : Nat) (S : UState F), AllI C S → AllI C (settleF C S T fuel)
  | 0, S, h => by simp only [settleF]; exact h
  | fuel + 1, S, h => by
    simp only [settleF]
    split
    · exact h
    · rename_i r d hn
      obtain ⟨x, hx, ha, hfin⟩ := nextDue_spec S T hn
      exact alli_settleF T fuel _ (alli_step (h.clock T _) hx ha hfin)

/-- **An animation frame keeps the invariants** (sec-startrun, sec-finishrun, transition.run.tick). -/
theorem alli_frameF {C : UCtx F} {S : UState F} (h : AllI C S) (T : F) : AllI C (frameF C S T) := by
  have h1 := alli_settleF (C := C) T (fuelOf S) S h
  obtain ⟨a, b, c, d, e, f, -⟩ := frameF_tail C S T
  generalize settleF C S T (fuelOf S) = S1 at h1 a b c d e f
  obtain ⟨⟨I, hd⟩, hs, tr, tw, li⟩ := h1
  have I0 : Inv S1 (ownL S1.tree) := I
  refine ⟨⟨?_, hd.of_eq b d⟩, fun hf => ?_, ?_, ?_, ⟨by rw [b]; exact li.1, by rw [f]; exact li.2⟩⟩
  · show Inv _ (ownL _); rw [f]; exact I0.of_eq a b c d e
  · rw [f]; exact hs (by rw [← d]; exact hf)
  · show RI _ (remsL _); rw [f]; exact (tr : RI S1 (remsL S1.tree)).of_pends b
  · show Swept _ _; rw [f]; exact (tw : Swept S1 S1.tree).of_pends b

/-- The states that `mount` (or `hydrate`) and then any sequence of flushes, animation frames at
    the clock time of the frame and settlements of `later` content reach (sec-flush,
    sec-transition-run-requirements, transition.intro.async). -/
inductive FReach (C : UCtx F) : UState F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) : FReach C (mount C env0 intro)
  | flush {S : UState F} (writes : List (Nat × Val)) : FReach C S → FReach C (flush C S writes)
  | frame {S : UState F} (T : F) : FReach C S → FReach C (frameF C S T)
  | resolve {S : UState F} : FReach C S → FReach C (resolve C S)

/-- **The invariants hold on every reachable state** of `FReach`. -/
theorem freach_all {C : UCtx F} {S : UState F} (h : FReach C S) : AllI C S := by
  induction h with
  | mount env0 intro =>
    exact ⟨tinv_mount C env0 intro, shape_mount C env0 intro, tri_mount C env0 intro, tsw_mount C env0 intro,
      linv_mount C env0 intro⟩
  | flush writes _ ih =>
    obtain ⟨⟨I, hd⟩, hs, tr, tw, li⟩ := ih
    exact ⟨tinv_flush I hd hs writes, shape_flush I hs writes, tri_flush tr hs writes, tsw_flush tr tw hs writes,
      linv_flush li hs writes⟩
  | frame T _ ih => exact alli_frameF ih T
  | resolve _ ih =>
    obtain ⟨⟨I, hd⟩, hs, tr, tw, li⟩ := ih
    exact ⟨tinv_resolve I hd, shape_resolve I hs, tri_resolve tr, tsw_resolve tr tw, linv_resolve li hs⟩

/-! ## A state whose runs have all finished has no removal left -/

/-- Every run has finished or been aborted (sec-finishrun, sec-abortrun). -/
def Settled (S : UState F) : Prop :=
  ∀ (r : Nat) (y : URun F), S.runs[r]? = some y → y.aborted = true ∨ y.phase.isFin = true

/-- **A state of the invariants whose runs have all finished or been aborted has no pending
    removal and no unit being removed** (sec-pausetransitions, sec-outros,
    transition.outro.each-group): `settled_done` of `Rows091321Live.lean` for the invariants. -/
theorem alli_settled_done {C : UCtx F} {S2 : UState F} (hA : AllI C S2) (hruns : Settled S2) :
    (∀ q, pendb S2 q = false) ∧ (∀ blk ∈ blocksL S2.tree, ∀ u ∈ blk, u.st = .on) := by
  obtain ⟨⟨I, hd⟩, -, tr, tw, li⟩ := hA
  have hpend : ∀ q, pendb S2 q = false := by
    intro q
    cases hq : pendb S2 q
    · rfl
    · exfalso
      cases hf : S2.failed
      · have e1 := inv_counts ⟨I, hd⟩ hf q hq
        have e2 : 1 ≤ rem S2 q := by
          have hp := li.1
          unfold pendb at hq; unfold rem
          cases hx : S2.pends[q]? with
          | none => rw [hx] at hq; cases hq
          | some x =>
            rw [hx] at hq
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
            have := hp x (List.mem_of_getElem? hx)
            simp only
            rcases Nat.eq_zero_or_pos x.remaining with e | e
            · rw [this e] at hq; cases hq.2
            · exact e
        rw [cnt_zero_of_settled hruns q] at e1
        omega
      · have := hd hf q
        rw [pendb_live S2 q hq] at this; cases this
  refine ⟨hpend, fun blk hb u hu => ?_⟩
  have trI : RI S2 (remsL S2.tree) := tr
  cases e : u.st with
  | on => rfl
  | leaving p =>
    exfalso
    have hl : liveb S2 p = true := trI.lv p (blocksL_own S2.tree blk hb p (by
      simp only [ownR, List.mem_flatMap]; exact ⟨u, hu, by simp [e, stOwner]⟩))
    have hd' : unitDone S2 u = true := by
      have hp := hpend p
      simp only [liveb] at hl
      unfold pendb at hp
      simp only [unitDone, e]
      cases hx : S2.pends[p]? with
      | none => rw [hx] at hl; cases hl
      | some x =>
        rw [hx] at hl hp
        simp only at hl hp ⊢
        simp [hl] at hp
        simp [hl, hp]
    obtain ⟨g, -, w, hw, hwg, hwd⟩ := waiting_of ((tw : Swept S2 S2.tree) blk hb u hu) hd'
    -- the unfinished item of the group is being removed by a pending removal
    have hwl : ∃ p', w.st = .leaving p' := by
      cases ew : w.st with
      | leaving p' => exact ⟨p', rfl⟩
      | on => rw [gL_blocks S2.tree li.2 blk hb w hw ew] at hwg; cases hwg
    obtain ⟨p', hp'⟩ := hwl
    have hl' : liveb S2 p' = true := trI.lv p' (blocksL_own S2.tree blk hb p' (by
      simp only [ownR, List.mem_flatMap]; exact ⟨w, hw, by simp [hp', stOwner]⟩))
    simp only [unitDone, hp'] at hwd
    have hq := hpend p'
    simp only [liveb] at hl'
    unfold pendb at hq
    cases hx : S2.pends[p']? with
    | none => rw [hx] at hl'; cases hl'
    | some x =>
      rw [hx] at hl' hwd hq
      simp only at hl' hwd hq
      simp [hl'] at hwd hq
      rw [hwd] at hq; cases hq

/-! ## The runs only evolve, and nothing is due after the frame -/

/-- One processed run evolves the runs and decreases the weight of the state. -/
theorem settleF_step (C : UCtx F) (S : UState F) (T : F) (r : Nat) (d : F) (hn : nextDue S T = some (r, d))
    (t : F) (l : List (Nat × F × Bool)) :
    REvo S (sweep (stepAt C { S with now := t, dues := l } r)) ∧
      mu (sweep (stepAt C { S with now := t, dues := l } r)) < mu S := by
  obtain ⟨x, hx, hab, hfin⟩ := Live.nextDue_spec S T hn
  generalize hS1 : ({ S with now := t, dues := l } : UState F) = S1
  have e1 : REvo S S1 := REvo.of_eq (by rw [← hS1])
  have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
  have step : REvo S1 (stepAt C S1 r) ∧ ∀ y, (stepAt C S1 r).runs[r]? = some y → wt y < wt x := by
    unfold stepAt
    simp only [UState.run?, hx1]
    cases hp : x.phase with
    | wait a =>
      simp only
      obtain ⟨h1, h2⟩ := startRun_evo C S1 r x hx1 a hp
      refine ⟨h1, fun y hy => ?_⟩
      have := h2 y hy
      have : wt x = 2 := by simp [wt, hab, hp]
      omega
    | play tm =>
      simp only
      obtain ⟨h1, h2⟩ := finishRun_evo C S1 r
      refine ⟨h1, fun y hy => ?_⟩
      have := h2 y hy ⟨x, hx1⟩
      have : wt x = 1 := by simp [wt, hab, hp]
      omega
    | fin => simp [Phase.isFin, hp] at hfin
  have e3 := REvo.sweep (stepAt C S1 r)
  have e := (e1.trans step.1).trans e3
  obtain ⟨y, hy, -⟩ := e.get hx
  obtain ⟨z, hz, ez⟩ := e3.back hy
  exact ⟨e, e.mu_lt hx hy (Nat.lt_of_le_of_lt ez.wt_le (step.2 z hz))⟩

/-- **`settleF` processes every due run within its fuel** (sec-runtransition step 6.a.iii,
    sec-startrun step 10, sec-finishrun): with more fuel than the weight of the state, nothing is
    due at or before `T` afterwards, and the runs have only evolved. -/
theorem settleF_done (C : UCtx F) (T : F) : ∀ (fuel : Nat) (S : UState F), mu S < fuel →
    nextDue (settleF C S T fuel) T = none ∧ REvo S (settleF C S T fuel)
  | 0, S, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, S, h => by
    simp only [settleF]
    split
    · rename_i hn; exact ⟨hn, REvo.refl S⟩
    · rename_i r d hn
      obtain ⟨e, hlt⟩ := settleF_step C S T r d hn T (S.dues ++ [(r, T, cpPlays S r)])
      obtain ⟨h1, h2⟩ := settleF_done C T fuel
        (sweep (stepAt C { S with now := T, dues := S.dues ++ [(r, T, cpPlays S r)] } r)) (by omega)
      exact ⟨h1, e.trans h2⟩

theorem mu_lt_fuelOf (S : UState F) : mu S < fuelOf S := by
  have := mu_le_len S; unfold fuelOf; omega

/-- **After an animation frame at `T`, nothing is due at or before `T`** (sec-runtransition
    step 6.a.iii, sec-startrun step 10): every run that is not aborted has finished, or waits for a
    delay or plays an animation that ends after `T`; and the frame only evolved the runs. -/
theorem frameF_nothing_due (C : UCtx F) (S : UState F) (T : F) :
    (∀ (r : Nat) (y : URun F), (frameF C S T).runs[r]? = some y → y.aborted = false →
      (∀ a, y.phase = .wait a → T < a) ∧ (∀ tm, y.phase = .play tm → T < tm.endsAt)) ∧
    REvo S (frameF C S T) := by
  obtain ⟨h1, h2⟩ := settleF_done C T (fuelOf S) S (mu_lt_fuelOf S)
  have er := (frameF_tail C S T).1
  refine ⟨fun r y hy hab => nextDue_none _ T h1 r y (by rw [← er]; exact hy) hab, ?_⟩
  exact h2.trans (REvo.of_eq er)

/-- **A frame after the end of every delay starts every waiting run** (sec-runtransition
    step 6.a.iii, sec-startrun): after a frame at a time not earlier than the due time of every run
    that waits, no run that is not aborted waits. -/
theorem frameF_starts_all (C : UCtx F) (S : UState F) (T : F) (hT : ∀ a ∈ waitDues S, a ≤ T) :
    ∀ (r : Nat) (y : URun F), (frameF C S T).runs[r]? = some y → y.aborted = false →
      ∀ a, y.phase = .wait a → False := by
  intro r y hy hab a hp
  obtain ⟨hn, e⟩ := frameF_nothing_due C S T
  obtain ⟨x, hx, ex⟩ := e.back hy
  exact lt_le_false ((hn r y hy hab).1 a hp) (hT a (mem_waitDues hx (ex.ab hab) (ex.wa a hp)))

/-- **A frame after the end of every animation finishes every run** (sec-startrun step 10,
    sec-finishrun): from a state in which no run that is not aborted waits, after a frame at a
    time not earlier than the end of every run that plays, every run has finished or been
    aborted. -/
theorem frameF_finishes_all (C : UCtx F) (S : UState F) (T : F)
    (hw : ∀ (r : Nat) (x : URun F), S.runs[r]? = some x → x.aborted = false → ∀ a, x.phase = .wait a → False)
    (hT : ∀ e ∈ playEnds S, e ≤ T) : Settled (frameF C S T) := by
  intro r y hy
  obtain ⟨hn, e⟩ := frameF_nothing_due C S T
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

/-- **Liveness of outros with frames at their clock times** (transition.outro.wait,
    sec-pausetransitions, sec-outros, transition.outro.each-group): from every reachable state of
    `FReach` there is a time `B1` such that, after an animation frame at any time `T1 ≥ B1`, there
    is a time `B2` such that, after a further frame at any time `T2 ≥ B2`, every run has finished
    or been aborted, no removal is pending and no unit of the tree is being removed. The first
    frame starts every run whose delay has ended; a run that it starts plays from `T1`, so a
    second frame is needed to finish it. -/
theorem freach_live {C : UCtx F} {S : UState F} (h : FReach C S) :
    ∃ B1 : F, S.now ≤ B1 ∧ ∀ T1 : F, B1 ≤ T1 → ∃ B2 : F, T1 ≤ B2 ∧ ∀ T2 : F, B2 ≤ T2 →
      Settled (frameF C (frameF C S T1) T2) ∧ (∀ q, pendb (frameF C (frameF C S T1) T2) q = false) ∧
      (∀ blk ∈ blocksL (frameF C (frameF C S T1) T2).tree, ∀ u ∈ blk, u.st = .on) := by
  obtain ⟨B1, hB1⟩ := exists_ub (S.now :: waitDues S)
  refine ⟨B1, hB1 _ List.mem_cons_self, fun T1 h1 => ?_⟩
  obtain ⟨B2, hB2⟩ := exists_ub (T1 :: playEnds (frameF C S T1))
  refine ⟨B2, hB2 _ List.mem_cons_self, fun T2 h2 => ?_⟩
  have hs : Settled (frameF C (frameF C S T1) T2) := by
    apply frameF_finishes_all C _ T2
    · exact frameF_starts_all C S T1 (fun a ha => Std.le_trans (hB1 a (List.mem_cons_of_mem _ ha)) h1)
    · exact fun e he => Std.le_trans (hB2 e (List.mem_cons_of_mem _ he)) h2
  exact ⟨hs, alli_settled_done (freach_all (FReach.frame T2 (FReach.frame T1 h))) hs⟩

end Rows091321
end MotionU
end SvelteRender
