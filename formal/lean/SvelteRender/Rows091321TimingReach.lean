/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the timing theorems of the machine of removable
  units (`MotionUnits.lean`) on its reachable states with a clock that does not go back and frames
  at their clock times (`MReach`, `Rows091321Timing.lean`), when delays and durations are not negative (`CfgOK`) and easing
  functions map [0, 1] into [0, 1] (`EasOK`).

  * Reversal (sec-transition-reversal, transition.reverse.intro-to-outro,
    transition.reverse.outro-to-intro): a run that plays started from the progress that its
    counterpart had when it started, and lasts `duration` × |target − t1| (sec-startrun step 4).
  * Progress (sec-runprogress, transition.run.easing, transition.run.tick): the progress of every
    run that plays, at every time from its start, is in [0, 1].
  * Counterpart (sec-transition-reversal, sec-transitionin, sec-transitionout): the counterpart of
    a run is an earlier run of the same manager, and so of the same element, in the opposite
    direction.
  * Two-frame liveness (sec-runtransition step 6.a.iii, sec-startrun step 10, sec-finishrun,
    sec-pausetransitions): from every reachable state there is a bound such that a frame at any
    time `T` at or after it, then a frame at any time at or after `T` plus the longest duration,
    finish or abort every run, complete every removal and leave no unit being removed. The frames
    are those of `Rows091321Frame.lean`: a run whose delay ends before a frame starts at the time
    of that frame.

  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-timing.
-/
import SvelteRender.Rows091321Timing

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Rows091321

open Lean.Grind
open SvelteRender.Motion (Timing startTiming Config fabs)
open Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

variable {C : UCtx F}

/-- Easing functions map [0, 1] into [0, 1] (transition.run.easing: the configurations of the
    built-in transitions and of `svelte/easing` do; a user easing may overshoot, which the
    theorems below exclude). -/
def EasOK (C : UCtx F) : Prop :=
  ∀ (i : Nat) (x : F), 0 ≤ x → x ≤ 1 → 0 ≤ (C.cfg i).easing x ∧ (C.cfg i).easing x ≤ 1

theorem tgt01 (x : URun F) : tgt x = 0 ∨ tgt x = 1 := by
  unfold tgt; split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- **The start point of every run that plays is in [0, 1]** (sec-startrun step 3): 1 − target
    without a counterpart, otherwise the progress of the counterpart when the run started. -/
theorem TI.t1_unit {S : UState F} (I : TI C S) (hE : EasOK C) :
    ∀ (r : Nat) (x : URun F) (tm : Timing F), S.runs[r]? = some x → x.phase = .play tm →
      0 ≤ tm.t1 ∧ tm.t1 ≤ 1 := by
  intro r
  induction r using Nat.strongRecOn with
  | _ r ih =>
    intro x tm hx hp
    obtain ⟨-, -, hn, hc⟩ := I.tm r x tm hx hp
    cases hcp : x.cp with
    | none =>
      rw [hn hcp]
      rcases tgt01 x with h | h <;> rw [h] <;> constructor <;> grind
    | some c =>
      obtain ⟨w, hw, -, ht, hst⟩ := hc c hcp
      rw [ht]
      unfold progR
      cases hwp : w.phase with
      | wait a => simp only; split <;> constructor <;> grind
      | fin => simp only; split <;> constructor <;> grind
      | play tm' =>
        simp only
        have h1 := ih c (I.cpl r x c hx hcp) w tm' hw hwp
        obtain ⟨e', -, -, -⟩ := I.tm c w tm' hw hwp
        have := Motion.progress_bounds (C.cfg w.cfg) (tgt w) tm'.t1 tm'.start tm.start (tgt01 w) h1.1 h1.2
          (hst tm' hwp) (hE w.cfg)
        rw [← e'] at this
        exact this

/-- **The progress of every run that plays is in [0, 1] at every time from its start**
    (sec-runprogress, transition.run.easing; the value given to `tick`, transition.run.tick). -/
theorem TI.progress_unit {S : UState F} (I : TI C S) (hE : EasOK C) {r : Nat} {x : URun F} {tm : Timing F}
    (hx : S.runs[r]? = some x) (hp : x.phase = .play tm) (T : F) (hT : tm.start ≤ T) :
    0 ≤ tm.progress T ∧ tm.progress T ≤ 1 := by
  have h1 := I.t1_unit hE r x tm hx hp
  obtain ⟨e, -, -, -⟩ := I.tm r x tm hx hp
  have := Motion.progress_bounds (C.cfg x.cfg) (tgt x) tm.t1 tm.start T (tgt01 x) h1.1 h1.2 hT (hE x.cfg)
  rw [← e] at this
  exact this

theorem fabs_le_one (g t : F) (hg : g = 0 ∨ g = 1) (h0 : 0 ≤ t) (h1 : t ≤ 1) : fabs (g - t) ≤ 1 := by
  simp only [Motion.fabs]; split <;> rcases hg with rfl | rfl <;> grind

/-- **A run that plays lasts at most its `duration`** (sec-startrun step 4: `duration` × |Δ| with
    |Δ| ≤ 1). -/
theorem TI.dur_le {S : UState F} (I : TI C S) (hC : CfgOK C) (hE : EasOK C) {r : Nat} {x : URun F}
    {tm : Timing F} (hx : S.runs[r]? = some x) (hp : x.phase = .play tm) : tm.dur ≤ (C.cfg x.cfg).duration := by
  have h1 := I.t1_unit hE r x tm hx hp
  obtain ⟨e, -, -, -⟩ := I.tm r x tm hx hp
  rw [e]
  simp only [Motion.startTiming]
  have hf := fabs_le_one (tgt x) tm.t1 (tgt01 x) h1.1 h1.2
  have hd := (hC x.cfg).2
  have : 0 ≤ (C.cfg x.cfg).duration * (1 - fabs (tgt x - tm.t1)) := OrderedRing.mul_nonneg hd (by grind)
  grind

/-! ## The theorems on reachable states -/

/-! ## The counterpart of a run -/

/-- **The counterpart of a run is the run of the same manager in the opposite direction**
    (sec-transition-reversal, sec-transitionin step 4, sec-transitionout step 3, sec-runtransition
    step 3): on every reachable state, a run with a counterpart `c` belongs to a manager `m`; `c` is
    an earlier run of `m` in the opposite direction, of the element of `m`, which is the element of
    the run. -/
theorem reach_counterpart (hC : CfgOK C) {S : UState F} (h : MReach C S) {r : Nat} {x : URun F} {c : Nat}
    (hx : S.runs[r]? = some x) (hc : x.cp = some c) :
    c < r ∧ ∃ (m : Nat) (w : URun F) (y : UMgr), x.mgr = some m ∧ S.runs[c]? = some w ∧ w.mgr = some m ∧
      w.intro = !x.intro ∧ S.mgrs[m]? = some y ∧ y.el = x.el ∧ w.el = x.el := by
  have I := mreach_ti hC h
  refine ⟨I.cpl r x c hx hc, ?_⟩
  obtain ⟨w, hw, h1, h2, h3⟩ := I.cpm r x c hx hc
  cases hm : x.mgr with
  | none => rw [hm] at h1; cases h1
  | some m =>
    obtain ⟨y, hy, ey⟩ := I.rel r x m hx hm
    obtain ⟨y', hy', ey'⟩ := I.rel c w m hw (by rw [h2, hm])
    rw [hy] at hy'; cases hy'
    exact ⟨m, w, y, rfl, hw, by rw [h2, hm], h3, hy, ey, by rw [← ey', ey]⟩

/-- **Reversal on every reachable state** (sec-transition-reversal, sec-startrun steps 3, 4 and 8,
    transition.reverse.intro-to-outro, transition.reverse.outro-to-intro): every run that plays
    has the timing of StartRun for its configuration and direction, started at or before the
    current time; without a counterpart it starts from 1 − target, and with one it starts from the
    progress that the counterpart (aborted since, sec-abortrun) had at that time, and lasts
    `duration` × |target − that progress|. The counterpart is an earlier run of the same manager and
    element in the opposite direction (`reach_counterpart`). -/
theorem reach_reverse (hC : CfgOK C) {S : UState F} (h : MReach C S) {r : Nat} {x : URun F} {tm : Timing F}
    (hx : S.runs[r]? = some x) (hp : x.phase = .play tm) :
    tm.start ≤ S.now ∧
    (x.cp = none → tm = startTiming (C.cfg x.cfg) (tgt x) (1 - tgt x) tm.start) ∧
    (∀ c, x.cp = some c → c < r ∧ ∃ w, S.runs[c]? = some w ∧ w.aborted = true ∧
      w.mgr = x.mgr ∧ w.el = x.el ∧ w.intro = !x.intro ∧
      tm = startTiming (C.cfg x.cfg) (tgt x) (progR w tm.start) tm.start ∧
      tm.dur = (C.cfg x.cfg).duration * fabs (tgt x - progR w tm.start)) := by
  have I := mreach_ti hC h
  obtain ⟨e, hs, hn, hc⟩ := I.tm r x tm hx hp
  refine ⟨hs, fun h0 => by rw [← hn h0]; exact e, fun c hcp => ⟨I.cpl r x c hx hcp, ?_⟩⟩
  obtain ⟨w, hw, hab, ht, -⟩ := hc c hcp
  obtain ⟨-, m, w', y, hm, hw', hm', hi, -, -, hel⟩ := reach_counterpart hC h hx hcp
  rw [hw] at hw'; cases hw'
  refine ⟨w, hw, hab, by rw [hm', hm], hel, hi, by rw [← ht]; exact e, ?_⟩
  rw [e]; simp only [Motion.startTiming]; rw [ht]

/-- **Progress on every reachable state** (sec-runprogress, transition.run.easing,
    transition.run.tick): the progress of every run that plays is in [0, 1] at every time from its
    start, in particular the value that a frame gives to `tick`. -/
theorem reach_progress (hC : CfgOK C) (hE : EasOK C) {S : UState F} (h : MReach C S) {r : Nat} {x : URun F}
    {tm : Timing F} (hx : S.runs[r]? = some x) (hp : x.phase = .play tm) (T : F) (hT : tm.start ≤ T) :
    0 ≤ tm.progress T ∧ tm.progress T ≤ 1 :=
  (mreach_ti hC h).progress_unit hE hx hp T hT

/-- **Every run is due at or after the current time on every reachable state**
    (sec-runtransition step 6, sec-startrun step 10): no delay and no animation ends in the past
    of the clock. -/
theorem reach_due_ge (hC : CfgOK C) {S : UState F} (h : MReach C S) {r : Nat} {x : URun F} {e : F}
    (hx : S.runs[r]? = some x) (hab : x.aborted = false) (hd : Due x e) : S.now ≤ e :=
  (mreach_ti hC h).due_ge hx hab hd

/-! ## Two frames with bounded durations -/

/-- **Liveness in two frames on every reachable state** (sec-runtransition step 6.a.iii,
    sec-startrun steps 7, 8 and 10, sec-finishrun, sec-pausetransitions, sec-outros,
    transition.outro.each-group): when delays and durations are not negative and durations are at
    most `D`, and easing functions map [0, 1] into [0, 1], there is a bound `B` (the clock and the
    latest end of a delay) such that one frame at any `T ≥ B` starts every waiting run, at `T`, and a
    second frame at any `T' ≥ T + D` finishes or aborts every run, leaving no pending removal and no
    unit being removed. A run that the first frame starts with a positive duration still plays after
    it, so one frame does not suffice. -/
theorem reach_live_two (hC : CfgOK C) (hE : EasOK C) (D : F) (hD : ∀ i, (C.cfg i).duration ≤ D)
    {S : UState F} (h : MReach C S) :
    ∃ B : F, S.now ≤ B ∧ ∀ T : F, B ≤ T → ∀ T' : F, T + D ≤ T' →
      Settled (frameF C (frameF C S T) T') ∧ (∀ q, pendb (frameF C (frameF C S T) T') q = false) ∧
      (∀ blk ∈ blocksL (frameF C (frameF C S T) T').tree, ∀ u ∈ blk, u.st = .on) := by
  obtain ⟨B, hB⟩ := exists_ub (S.now :: waitDues S)
  refine ⟨B, hB _ List.mem_cons_self, fun T hT T' hT' => ?_⟩
  have hST : S.now ≤ T := Std.le_trans (hB _ List.mem_cons_self) hT
  have h1 : MReach C (frameF C S T) := MReach.frame T h hST
  obtain ⟨I1, hn1⟩ := ti_frameF hC S T (mreach_ti hC h) hST
  have hw := frameF_starts_all C S T (fun a ha => Std.le_trans (hB a (List.mem_cons_of_mem _ ha)) hT)
  have hs : Settled (frameF C (frameF C S T) T') := by
    refine frameF_finishes_all C _ T' hw (fun e he => ?_)
    unfold playEnds at he
    obtain ⟨y, hy, hy'⟩ := List.mem_filterMap.mp he
    obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hy
    cases hab : y.aborted
    · simp only [hab, Bool.false_eq_true, ite_false] at hy'
      cases hp : y.phase with
      | play tm =>
        rw [hp] at hy'; cases hy'
        have e1 := (I1.tm r y tm hr hp).2.1
        have e2 := I1.dur_le hC hE hr hp
        have e3 := hD y.cfg
        rw [hn1] at e1
        simp only [Motion.Timing.endsAt]
        grind
      | wait a => rw [hp] at hy'; cases hy'
      | fin => rw [hp] at hy'; cases hy'
    · simp [hab] at hy'
  exact ⟨hs, alli_settled_done (freach_all (FReach.frame T' h1.freach)) hs⟩

end Rows091321
end MotionU
end SvelteRender
