/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the timing of the runs of the machine of removable
  units (`MotionUnits.lean`) on its reachable states with a clock that does not go back
  (sec-transition-run-requirements, sec-startrun, sec-runprogress, sec-transition-reversal).

  `TI` is an invariant of the runs: a run that plays has the timing that StartRun gives to its
  configuration (sec-startrun steps 3, 4 and 8): it started at or before the current time from
  `t1`, which is 1 − target without a counterpart, and otherwise the progress that its counterpart,
  aborted since then and so frozen, had at the start time (transition.reverse.intro-to-outro,
  transition.reverse.outro-to-intro, transition.reverse.delay); a run that waits is due at or
  after the current time, and one that plays ends at or after it. The proof follows every
  operation of the machine. A phase changes only by StartRun and FinishRun of a run that is not
  aborted (the run that `nextDue` returns, or a run just created by RunTransition), so the
  counterpart of a playing run, which StartRun aborted, keeps its phase.

  The theorems on reachable states (`MReach`: the clock of the frames does not go back, and
  delays and durations are not negative) are in `Rows091321TimingReach.lean`.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-091321-timing.
-/
import SvelteRender.Rows091321Live

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SvelteRender
namespace MotionU
namespace Rows091321

open Lean.Grind
open SvelteRender.Motion (Timing startTiming Config)
open Live Liveness

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-! ## The invariant -/

/-- The target of a run (sec-startrun step 3): 1 for an intro or an animation, 0 for an outro. -/
def tgt (x : URun F) : F := if x.intro then 1 else 0

/-- RunProgress of a run record at clock time `T` (sec-runprogress): `t1`... of its phase. -/
def progR (x : URun F) (T : F) : F :=
  match x.phase with
  | .wait _ => if x.intro then 0 else 1
  | .play tm => tm.progress T
  | .fin => if x.intro then 1 else 0

theorem progressOf_eq (S : UState F) (r : Nat) (T : F) :
    progressOf S r T = match S.runs[r]? with
      | none => 0
      | some x => progR x T := by
  unfold progressOf UState.run? progR
  cases S.runs[r]? <;> rfl

/-- Delays and durations are not negative (sec-transition-configuration). -/
def CfgOK (C : UCtx F) : Prop := ∀ i, 0 ≤ (C.cfg i).delay ∧ 0 ≤ (C.cfg i).duration

/-- The timing of a run that plays (sec-startrun steps 3, 4 and 8, sec-transition-reversal). -/
def PlayOK (C : UCtx F) (S : UState F) (x : URun F) (tm : Timing F) : Prop :=
  tm = startTiming (C.cfg x.cfg) (tgt x) tm.t1 tm.start ∧ tm.start ≤ S.now ∧
  (x.cp = none → tm.t1 = 1 - tgt x) ∧
  (∀ c, x.cp = some c → ∃ w, S.runs[c]? = some w ∧ w.aborted = true ∧ tm.t1 = progR w tm.start ∧
    ∀ tm', w.phase = .play tm' → tm'.start ≤ tm.start)

/-- The invariant of the timing of the runs, with a lower bound `lo` of the due times: `lo` is
    the clock, except inside an animation frame, where the clock is the time of the frame and
    `lo` the time before it (sec-runtransition step 6.a.iii, sec-startrun step 10).

    * `cpl`, `mi`, `mo`: a counterpart is an earlier run, and the runs of the managers exist.
    * `wn`, `pn`: a run that is not aborted is due at or after `lo`.
    * `tm`: a run that plays has the timing of StartRun (`PlayOK`).
    * `rel`, `cpm`, `mil`, `mol` (sec-transition-reversal, sec-transitionin step 4,
      sec-transitionout step 3): a run of a manager belongs to the element of the manager; the
      counterpart of a run is a run of the same manager in the opposite direction; the
      [[IntroRun]] of a manager is an intro of that manager, and its [[OutroRun]] an outro. -/
structure TIL (C : UCtx F) (S : UState F) (lo : F) : Prop where
  cpl : ∀ (r : Nat) (x : URun F) (c : Nat), S.runs[r]? = some x → x.cp = some c → c < r
  mi : ∀ (m : Nat) (y : UMgr) (r : Nat), S.mgrs[m]? = some y → y.introRun = some r → r < S.runs.length
  mo : ∀ (m : Nat) (y : UMgr) (r : Nat), S.mgrs[m]? = some y → y.outroRun = some r → r < S.runs.length
  lon : lo ≤ S.now
  wn : ∀ (r : Nat) (x : URun F) (a : F), S.runs[r]? = some x → x.aborted = false → x.phase = .wait a →
    lo ≤ a
  pn : ∀ (r : Nat) (x : URun F) (tm : Timing F), S.runs[r]? = some x → x.aborted = false →
    x.phase = .play tm → lo ≤ tm.endsAt
  tm : ∀ (r : Nat) (x : URun F) (tm : Timing F), S.runs[r]? = some x → x.phase = .play tm → PlayOK C S x tm
  rel : ∀ (r : Nat) (x : URun F) (m : Nat), S.runs[r]? = some x → x.mgr = some m →
    ∃ y, S.mgrs[m]? = some y ∧ y.el = x.el
  cpm : ∀ (r : Nat) (x : URun F) (c : Nat), S.runs[r]? = some x → x.cp = some c →
    ∃ w, S.runs[c]? = some w ∧ x.mgr.isSome = true ∧ w.mgr = x.mgr ∧ w.intro = !x.intro
  mil : ∀ (m : Nat) (y : UMgr) (i : Nat), S.mgrs[m]? = some y → y.introRun = some i →
    ∃ w, S.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = true
  mol : ∀ (m : Nat) (y : UMgr) (i : Nat), S.mgrs[m]? = some y → y.outroRun = some i →
    ∃ w, S.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = false

/-- The invariant of the timing of the runs: `TIL` with the clock as the lower bound. -/
abbrev TI (C : UCtx F) (S : UState F) : Prop := TIL C S S.now

/-! ## Changes that keep the invariant -/

/-- A change of a run that keeps its phase, counterpart, configuration, direction, manager and
    element, and does not un-abort it (AbortRun, DeactivateRun, the styles of the run). -/
def KeepR (y x : URun F) : Prop :=
  y.phase = x.phase ∧ y.cp = x.cp ∧ y.cfg = x.cfg ∧ y.intro = x.intro ∧ (x.aborted = true → y.aborted = true) ∧
    y.mgr = x.mgr ∧ y.el = x.el

theorem progR_keep {x y : URun F} (h : KeepR y x) (T : F) : progR y T = progR x T := by
  unfold progR; rw [h.1, h.2.2.2.1]

theorem tgt_keep {x y : URun F} (h : KeepR y x) : tgt y = tgt x := by
  unfold tgt; rw [h.2.2.2.1]

variable {C : UCtx F}

theorem KeepR.unab {x y : URun F} (k : KeepR y x) (hab : y.aborted = false) : x.aborted = false := by
  cases e : x.aborted
  · rfl
  · rw [k.2.2.2.2.1 e] at hab; cases hab

/-- The invariant is kept when the runs only change as `KeepR` allows, the managers do not change
    and the clock does not move. -/
theorem TIL.keep {S S' : UState F} {lo : F} (I : TIL C S lo) (hn : S'.now = S.now) (hm : S'.mgrs = S.mgrs)
    (hl : S'.runs.length = S.runs.length)
    (hk : ∀ (i : Nat) (y : URun F), S'.runs[i]? = some y → ∃ x, S.runs[i]? = some x ∧ KeepR y x) :
    TIL C S' lo := by
  have fwd : ∀ (c : Nat) (w : URun F), S.runs[c]? = some w → ∃ w', S'.runs[c]? = some w' ∧ KeepR w' w := by
    intro c w hw
    have hc' : c < S'.runs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hw).1
    obtain ⟨w', hw'⟩ : ∃ w', S'.runs[c]? = some w' := ⟨_, List.getElem?_eq_getElem hc'⟩
    obtain ⟨w0, hw0, kw⟩ := hk c w' hw'
    rw [hw] at hw0; cases hw0
    exact ⟨w', hw', kw⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r y c hy hc
    obtain ⟨x, hx, k⟩ := hk r y hy
    exact I.cpl r x c hx (by rw [← k.2.1]; exact hc)
  · intro m y r hy hr; rw [hm] at hy; rw [hl]; exact I.mi m y r hy hr
  · intro m y r hy hr; rw [hm] at hy; rw [hl]; exact I.mo m y r hy hr
  · rw [hn]; exact I.lon
  · intro r y a hy hab hp
    obtain ⟨x, hx, k⟩ := hk r y hy
    exact I.wn r x a hx (k.unab hab) (by rw [← k.1]; exact hp)
  · intro r y tm hy hab hp
    obtain ⟨x, hx, k⟩ := hk r y hy
    exact I.pn r x tm hx (k.unab hab) (by rw [← k.1]; exact hp)
  · intro r y tm hy hp
    obtain ⟨x, hx, k⟩ := hk r y hy
    obtain ⟨a1, a2, a3, a4⟩ := I.tm r x tm hx (by rw [← k.1]; exact hp)
    refine ⟨by rw [k.2.2.1, tgt_keep k]; exact a1, by rw [hn]; exact a2,
      fun e => by rw [tgt_keep k]; exact a3 (by rw [← k.2.1]; exact e), fun c hc => ?_⟩
    obtain ⟨w, hw, wa, wt, ws⟩ := a4 c (by rw [← k.2.1]; exact hc)
    obtain ⟨w', hw', kw⟩ := fwd c w hw
    exact ⟨w', hw', kw.2.2.2.2.1 wa, by rw [progR_keep kw]; exact wt, fun tm' e => ws tm' (by rw [← kw.1]; exact e)⟩
  · intro r y m hy hm'
    obtain ⟨x, hx, k⟩ := hk r y hy
    obtain ⟨z, hz, ez⟩ := I.rel r x m hx (by rw [← k.2.2.2.2.2.1]; exact hm')
    exact ⟨z, by rw [hm]; exact hz, by rw [ez, k.2.2.2.2.2.2]⟩
  · intro r y c hy hc
    obtain ⟨x, hx, k⟩ := hk r y hy
    obtain ⟨w, hw, h1, h2, h3⟩ := I.cpm r x c hx (by rw [← k.2.1]; exact hc)
    obtain ⟨w', hw', kw⟩ := fwd c w hw
    exact ⟨w', hw', by rw [k.2.2.2.2.2.1]; exact h1, by rw [kw.2.2.2.2.2.1, k.2.2.2.2.2.1]; exact h2,
      by rw [kw.2.2.2.1, k.2.2.2.1]; exact h3⟩
  · intro m y i hy hi
    rw [hm] at hy
    obtain ⟨w, hw, h1, h2⟩ := I.mil m y i hy hi
    obtain ⟨w', hw', kw⟩ := fwd i w hw
    exact ⟨w', hw', by rw [kw.2.2.2.2.2.1]; exact h1, by rw [kw.2.2.2.1]; exact h2⟩
  · intro m y i hy hi
    rw [hm] at hy
    obtain ⟨w, hw, h1, h2⟩ := I.mol m y i hy hi
    obtain ⟨w', hw', kw⟩ := fwd i w hw
    exact ⟨w', hw', by rw [kw.2.2.2.2.2.1]; exact h1, by rw [kw.2.2.2.1]; exact h2⟩

theorem KeepR.refl (x : URun F) : KeepR x x := ⟨rfl, rfl, rfl, rfl, id, rfl, rfl⟩

theorem TIL.of_eq {S S' : UState F} {lo : F} (I : TIL C S lo) (hn : S'.now = S.now) (hm : S'.mgrs = S.mgrs)
    (hr : S'.runs = S.runs) : TIL C S' lo :=
  I.keep hn hm (by rw [hr]) (fun i y hy => ⟨y, by rw [← hr]; exact hy, KeepR.refl y⟩)

/-- `setRun` with a change that keeps the phase, counterpart, configuration, direction, manager
    and element. -/
theorem TIL.setRun {S : UState F} {lo : F} (I : TIL C S lo) (r : Nat) (f : URun F → URun F)
    (hf : ∀ x, KeepR (f x) x) : TIL C (S.setRun r f) lo := by
  refine I.keep rfl rfl (by simp [UState.setRun]) (fun i y hy => ?_)
  obtain ⟨x, hx, e | ⟨-, e⟩⟩ := setRun_get S r f i y hy
  · subst e; exact ⟨y, hx, KeepR.refl y⟩
  · subst e; exact ⟨x, hx, hf x⟩

theorem TIL.abortRun {S : UState F} {lo : F} (I : TIL C S lo) (r : Nat) : TIL C (MotionU.abortRun S r) lo :=
  I.setRun r _ (fun _ => ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩)

theorem TIL.abortOpt {S : UState F} {lo : F} (I : TIL C S lo) (o : Option Nat) : TIL C (MotionU.abortOpt S o) lo := by
  cases o with
  | none => exact I
  | some r => exact I.abortRun r

theorem abortOpt_now (S : UState F) (o : Option Nat) : (MotionU.abortOpt S o).now = S.now := by
  cases o <;> rfl

theorem abortOpt_mgrs (S : UState F) (o : Option Nat) : (MotionU.abortOpt S o).mgrs = S.mgrs := by
  cases o <;> rfl

theorem abortOpt_get (S : UState F) (o : Option Nat) (i : Nat) (y : URun F)
    (hy : (MotionU.abortOpt S o).runs[i]? = some y) : ∃ x, S.runs[i]? = some x ∧ KeepR y x ∧
      y.active = x.active ∧ y.el = x.el ∧ y.mgr = x.mgr ∧ y.pend = x.pend ∧ (o ≠ some i → y = x) := by
  cases o with
  | none => exact ⟨y, hy, KeepR.refl y, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | some r =>
    obtain ⟨x, hx, e | ⟨er, e⟩⟩ := setRun_get S r _ i y hy
    · subst e; exact ⟨y, hx, KeepR.refl y, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    · subst e; subst er
      exact ⟨x, hx, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, fun h => absurd rfl h⟩

/-- The runs of a manager `m` (sec-transitionin, sec-transitionout): its [[IntroRun]] is an intro
    of `m` and its [[OutroRun]] an outro of `m`. -/
def MOK (S : UState F) (m : Nat) (y : UMgr) : Prop :=
  (∀ i, y.introRun = some i → ∃ w, S.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = true) ∧
  (∀ i, y.outroRun = some i → ∃ w, S.runs[i]? = some w ∧ w.mgr = some m ∧ w.intro = false)

theorem setMgr_get (S : UState F) (m : Nat) (f : UMgr → UMgr) (i : Nat) (y : UMgr)
    (hy : (S.setMgr m f).mgrs[i]? = some y) : ∃ x, S.mgrs[i]? = some x ∧ ((m = i ∧ y = f x) ∨ (m ≠ i ∧ y = x)) := by
  simp only [UState.setMgr, List.getElem?_modify] at hy
  cases hx : S.mgrs[i]? with
  | none => rw [hx] at hy; cases hy
  | some x =>
    rw [hx] at hy
    by_cases e : m = i
    · subst e; simp at hy; exact ⟨x, rfl, Or.inl ⟨rfl, hy.symm⟩⟩
    · simp [e] at hy; exact ⟨x, rfl, Or.inr ⟨e, hy.symm⟩⟩

theorem setMgr_fwd (S : UState F) (m : Nat) (f : UMgr → UMgr) (i : Nat) (x : UMgr)
    (hx : S.mgrs[i]? = some x) : ∃ y, (S.setMgr m f).mgrs[i]? = some y ∧ ((m = i ∧ y = f x) ∨ (m ≠ i ∧ y = x)) := by
  simp only [UState.setMgr, List.getElem?_modify, hx]
  by_cases e : m = i
  · subst e; exact ⟨f x, by simp, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨x, by simp [e], Or.inr ⟨e, rfl⟩⟩

/-- `setMgr` with a change that keeps the element of the manager and its runs among the runs of
    the state, in their directions. -/
theorem TIL.setMgr {S : UState F} {lo : F} (I : TIL C S lo) (m : Nat) (f : UMgr → UMgr)
    (hf : ∀ y, S.mgrs[m]? = some y → MOK S m (f y)) (hel : ∀ y, (f y).el = y.el) : TIL C (S.setMgr m f) lo := by
  have pt : ∀ (i : Nat) (y : UMgr), (S.setMgr m f).mgrs[i]? = some y → MOK S i y := by
    intro i y hy
    obtain ⟨x, hx, ⟨e1, e2⟩ | ⟨-, e2⟩⟩ := setMgr_get S m f i y hy
    · subst e1; rw [e2]; exact hf x hx
    · rw [e2]; exact ⟨fun q hq => I.mil i x q hx hq, fun q hq => I.mol i x q hx hq⟩
  refine ⟨I.cpl, ?_, ?_, I.lon, I.wn, I.pn, I.tm, ?_, I.cpm, ?_, ?_⟩
  · intro i y r hy hr
    obtain ⟨w, hw, -⟩ := (pt i y hy).1 r hr
    exact (List.getElem?_eq_some_iff.mp hw).1
  · intro i y r hy hr
    obtain ⟨w, hw, -⟩ := (pt i y hy).2 r hr
    exact (List.getElem?_eq_some_iff.mp hw).1
  · intro r x mm hx hm
    obtain ⟨y, hy, ey⟩ := I.rel r x mm hx hm
    obtain ⟨y', hy', ⟨-, e2⟩ | ⟨-, e2⟩⟩ := setMgr_fwd S m f mm y hy
    · exact ⟨y', hy', by rw [e2, hel, ey]⟩
    · exact ⟨y', hy', by rw [e2, ey]⟩
  · intro i y q hy hq; exact (pt i y hy).1 q hq
  · intro i y q hy hq; exact (pt i y hy).2 q hq

theorem TIL.addLog {S : UState F} {lo : F} (I : TIL C S lo) (el : Nat) (e : ULog F) : TIL C (S.addLog el e) lo :=
  I.of_eq rfl rfl rfl

/-- A new run that waits for a delay that ends at or after `lo`, whose counterpart is a run of
    the same manager in the opposite direction, and whose element is that of its manager
    (sec-runtransition step 6). -/
theorem TIL.push {S : UState F} {lo : F} (I : TIL C S lo) (nr : URun F) (a : F) (hp : nr.phase = .wait a)
    (ha : lo ≤ a)
    (hc : ∀ c, nr.cp = some c → ∃ w, S.runs[c]? = some w ∧ nr.mgr.isSome = true ∧ w.mgr = nr.mgr ∧
      w.intro = !nr.intro)
    (hrel : ∀ m, nr.mgr = some m → ∃ y, S.mgrs[m]? = some y ∧ y.el = nr.el) :
    TIL C ({ S with runs := S.runs ++ [nr] } : UState F) lo := by
  have get : ∀ (i : Nat) (y : URun F), (S.runs ++ [nr])[i]? = some y →
      (S.runs[i]? = some y) ∨ (i = S.runs.length ∧ y = nr) := by
    intro i y hy
    rcases Nat.lt_or_ge i S.runs.length with h | h
    · left; rw [List.getElem?_append_left h] at hy; exact hy
    · right
      rw [List.getElem?_append_right h] at hy
      have : i - S.runs.length = 0 := by
        cases e : i - S.runs.length with
        | zero => rfl
        | succ k => rw [e] at hy; simp at hy
      rw [this] at hy; simp at hy
      exact ⟨by omega, hy.symm⟩
  have old : ∀ (i : Nat) (y : URun F), S.runs[i]? = some y → (S.runs ++ [nr])[i]? = some y := by
    intro i y hy; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]; exact hy
  refine ⟨?_, ?_, ?_, I.lon, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r y c hy hc'
    rcases get r y hy with e | ⟨er, e⟩
    · exact I.cpl r y c e hc'
    · subst e; rw [er]
      obtain ⟨w, hw, -⟩ := hc c hc'
      exact (List.getElem?_eq_some_iff.mp hw).1
  · intro m y r hy hr; simp only [List.length_append]; have := I.mi m y r hy hr; omega
  · intro m y r hy hr; simp only [List.length_append]; have := I.mo m y r hy hr; omega
  · intro r y b hy hab hb
    rcases get r y hy with e | ⟨-, e⟩
    · exact I.wn r y b e hab hb
    · subst e; rw [hp] at hb; cases hb; exact ha
  · intro r y tm hy hab htm
    rcases get r y hy with e | ⟨-, e⟩
    · exact I.pn r y tm e hab htm
    · subst e; rw [hp] at htm; cases htm
  · intro r y tm hy htm
    rcases get r y hy with e | ⟨-, e⟩
    · obtain ⟨a1, a2, a3, a4⟩ := I.tm r y tm e htm
      refine ⟨a1, a2, a3, fun c hc => ?_⟩
      obtain ⟨w, hw, h1, h2, h3⟩ := a4 c hc
      exact ⟨w, old c w hw, h1, h2, h3⟩
    · subst e; rw [hp] at htm; cases htm
  · intro r y m hy hm
    rcases get r y hy with e | ⟨-, e⟩
    · exact I.rel r y m e hm
    · subst e; exact hrel m hm
  · intro r y c hy hc'
    rcases get r y hy with e | ⟨-, e⟩
    · obtain ⟨w, hw, h1⟩ := I.cpm r y c e hc'
      exact ⟨w, old c w hw, h1⟩
    · subst e
      obtain ⟨w, hw, h1⟩ := hc c hc'
      exact ⟨w, old c w hw, h1⟩
  · intro m y i hy hi
    obtain ⟨w, hw, h1⟩ := I.mil m y i hy hi
    exact ⟨w, old i w hw, h1⟩
  · intro m y i hy hi
    obtain ⟨w, hw, h1⟩ := I.mol m y i hy hi
    exact ⟨w, old i w hw, h1⟩

/-- A change of the phase of a run that is not aborted (StartRun, FinishRun), with the facts that
    the run needs in its new phase. The counterpart of a playing run is aborted, so it is not the
    changed run, and keeps its phase. -/
theorem TIL.setPhase {S : UState F} {lo : F} (I : TIL C S lo) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (hab : x.aborted = false) (f : URun F → URun F) (hc : (f x).cp = x.cp)
    (hm : (f x).mgr = x.mgr) (hi : (f x).intro = x.intro) (he : (f x).el = x.el)
    (hw : ∀ a, (f x).phase = .wait a → (f x).aborted = false → lo ≤ a)
    (hp : ∀ tm, (f x).phase = .play tm → (f x).aborted = false → lo ≤ tm.endsAt)
    (ht : ∀ tm, (f x).phase = .play tm → PlayOK C (S.setRun r f) (f x) tm) :
    TIL C (S.setRun r f) lo := by
  have hr' : (S.setRun r f).runs[r]? = some (f x) := by simp [UState.setRun, hx]
  have other : ∀ i, i ≠ r → (S.setRun r f).runs[i]? = S.runs[i]? := by
    intro i hi; simp [UState.setRun, List.getElem?_modify, Ne.symm hi]
  have cases_get : ∀ i y, (S.setRun r f).runs[i]? = some y → (i = r ∧ y = f x) ∨ (i ≠ r ∧ S.runs[i]? = some y) := by
    intro i y hy
    by_cases e : i = r
    · subst e; rw [hr'] at hy; cases hy; exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨e, by rw [← other i e]; exact hy⟩
  have fwd : ∀ (c : Nat) (w : URun F), S.runs[c]? = some w →
      ∃ w', (S.setRun r f).runs[c]? = some w' ∧ w'.mgr = w.mgr ∧ w'.intro = w.intro := by
    intro c w hw
    by_cases e : c = r
    · subst e; rw [hx] at hw; cases hw; exact ⟨f x, hr', hm, hi⟩
    · exact ⟨w, by rw [other c e]; exact hw, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, I.lon, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i y c hy hcy
    rcases cases_get i y hy with ⟨e1, e2⟩ | ⟨_, e2⟩
    · subst e1; subst e2; exact I.cpl i x c hx (by rw [← hc]; exact hcy)
    · exact I.cpl i y c e2 hcy
  · intro m y q hy hq; simp only [UState.setRun, List.length_modify]; exact I.mi m y q hy hq
  · intro m y q hy hq; simp only [UState.setRun, List.length_modify]; exact I.mo m y q hy hq
  · intro i y a hy hya hp'
    rcases cases_get i y hy with ⟨_, e2⟩ | ⟨_, e2⟩
    · subst e2; exact hw a hp' hya
    · exact I.wn i y a e2 hya hp'
  · intro i y tm hy hya hp'
    rcases cases_get i y hy with ⟨_, e2⟩ | ⟨_, e2⟩
    · subst e2; exact hp tm hp' hya
    · exact I.pn i y tm e2 hya hp'
  · intro i y tm hy hp'
    rcases cases_get i y hy with ⟨_, e2⟩ | ⟨_, e2⟩
    · subst e2; exact ht tm hp'
    · obtain ⟨a1, a2, a3, a4⟩ := I.tm i y tm e2 hp'
      refine ⟨a1, a2, a3, fun c hcy => ?_⟩
      obtain ⟨w, hw', wa, wt, ws⟩ := a4 c hcy
      have hcr : c ≠ r := by
        intro e; subst e; rw [hx] at hw'; cases hw'; rw [hab] at wa; cases wa
      exact ⟨w, by rw [other c hcr]; exact hw', wa, wt, ws⟩
  · intro i y mm hy hmm
    rcases cases_get i y hy with ⟨e1, e2⟩ | ⟨_, e2⟩
    · subst e1; subst e2
      obtain ⟨z, hz, ez⟩ := I.rel i x mm hx (by rw [← hm]; exact hmm)
      exact ⟨z, hz, by rw [ez, he]⟩
    · exact I.rel i y mm e2 hmm
  · intro i y c hy hcy
    rcases cases_get i y hy with ⟨e1, e2⟩ | ⟨_, e2⟩
    · subst e1; subst e2
      obtain ⟨w, hw, h1, h2, h3⟩ := I.cpm i x c hx (by rw [← hc]; exact hcy)
      obtain ⟨w', hw', k1, k2⟩ := fwd c w hw
      exact ⟨w', hw', by rw [hm]; exact h1, by rw [k1, hm]; exact h2, by rw [k2, hi]; exact h3⟩
    · obtain ⟨w, hw, h1, h2, h3⟩ := I.cpm i y c e2 hcy
      obtain ⟨w', hw', k1, k2⟩ := fwd c w hw
      exact ⟨w', hw', h1, by rw [k1]; exact h2, by rw [k2]; exact h3⟩
  · intro m y i hy hq
    obtain ⟨w, hw, h1, h2⟩ := I.mil m y i hy hq
    obtain ⟨w', hw', k1, k2⟩ := fwd i w hw
    exact ⟨w', hw', by rw [k1]; exact h1, by rw [k2]; exact h2⟩
  · intro m y i hy hq
    obtain ⟨w, hw, h1, h2⟩ := I.mol m y i hy hq
    obtain ⟨w', hw', k1, k2⟩ := fwd i w hw
    exact ⟨w', hw', by rw [k1]; exact h1, by rw [k2]; exact h2⟩

/-- FinishRun's change of the phase of a run that is not aborted (sec-finishrun). -/
theorem TIL.fin {S : UState F} {lo : F} (I : TIL C S lo) {r : Nat} {x : URun F} (hx : S.runs[r]? = some x)
    (hab : x.aborted = false) : TIL C (S.setRun r (fun x => { x with phase := .fin })) lo :=
  I.setPhase hx hab _ rfl rfl rfl rfl (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)

/-! ## The operations of the machine -/

/-- A step keeps the clock and the invariant, for every lower bound. -/
def TK (C : UCtx F) (S S' : UState F) : Prop := S'.now = S.now ∧ ∀ {lo : F}, TIL C S lo → TIL C S' lo

theorem TK.refl (S : UState F) : TK C S S := ⟨rfl, fun I => I⟩

theorem TK.trans {S1 S2 S3 : UState F} (h1 : TK C S1 S2) (h2 : TK C S2 S3) : TK C S1 S3 :=
  ⟨by rw [h2.1, h1.1], fun I => h2.2 (h1.2 I)⟩

theorem TK.of_eq {S S' : UState F} (hn : S'.now = S.now) (hm : S'.mgrs = S.mgrs) (hr : S'.runs = S.runs) :
    TK C S S' := ⟨hn, fun I => I.of_eq hn hm hr⟩

/-- A step keeps `TI`. -/
theorem TK.ti {S S' : UState F} (k : TK C S S') (I : TI C S) : TI C S' := by
  have h := k.2 I
  show TIL C S' S'.now
  rw [k.1]; exact h

theorem tk_addLog (S : UState F) (el : Nat) (e : ULog F) : TK C S (S.addLog el e) := TK.of_eq rfl rfl rfl

theorem tk_abortOpt (S : UState F) (o : Option Nat) : TK C S (MotionU.abortOpt S o) :=
  ⟨abortOpt_now S o, fun I => I.abortOpt o⟩

theorem tk_abortRun (S : UState F) (r : Nat) : TK C S (MotionU.abortRun S r) := ⟨rfl, fun I => I.abortRun r⟩

theorem tk_setRun (S : UState F) (r : Nat) (f : URun F → URun F) (hf : ∀ x, KeepR (f x) x) :
    TK C S (S.setRun r f) := ⟨rfl, fun I => I.setRun r f hf⟩

theorem decr_now (S : UState F) (p : Nat) : (MotionU.decr S p).now = S.now := by
  unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl

theorem decr_mgrs (S : UState F) (p : Nat) : (MotionU.decr S p).mgrs = S.mgrs := by
  unfold MotionU.decr; split <;> (try split) <;> (try split) <;> rfl

theorem tk_decr (S : UState F) (p : Nat) : TK C S (MotionU.decr S p) :=
  TK.of_eq (decr_now S p) (decr_mgrs S p) (Live.decr_runs S p)

theorem tk_cancel (S : UState F) (p : Nat) (f : UPend → UPend) : TK C S (S.setPend p f) := TK.of_eq rfl rfl rfl

/-- FinishRun of a run that is not aborted (sec-finishrun) keeps the invariant. -/
theorem tk_finishRun (S : UState F) (r : Nat) (hr : ∀ x, S.runs[r]? = some x → x.aborted = false) :
    TK C S (finishRun C S r) := by
  unfold MotionU.finishRun
  cases hx : S.run? r with
  | none => exact TK.refl S
  | some x =>
    simp only
    have hx' : S.runs[r]? = some x := hx
    have I1 : TK C S (S.setRun r fun x => { x with phase := Phase.fin }) := ⟨rfl, fun I => I.fin hx' (hr x hx')⟩
    generalize hS2 : (if (C.cfg x.cfg).tick = true then (S.setRun r fun x => { x with phase := Phase.fin }).addLog
        x.el (ULog.tick (if x.intro = true then 1 else 0)) else S.setRun r fun x => { x with phase := Phase.fin }) = S2
    have e2 : TK C S S2 := by
      rw [← hS2]; split
      · exact I1.trans (tk_addLog _ _ _)
      · exact I1
    have k : ∀ S3 : UState F, TK C S2 S3 → TK C S S3 := fun S3 h => e2.trans h
    apply k
    split
    · exact TK.refl _
    · split
      · exact ⟨rfl, fun I => { (I.abortRun r) with }⟩
      · split
        · rename_i m _ _
          refine (tk_addLog S2 x.el (.event "introend")).trans ?_
          have hset : ∀ (f : UMgr → UMgr), (∀ y, (f y).introRun = none ∧ (f y).outroRun = y.outroRun ∧
                (f y).el = y.el) →
              ∀ S4 : UState F, TK C (S2.addLog x.el (.event "introend")) S4 →
                TK C (S2.addLog x.el (.event "introend")) (S4.setMgr m f) := by
            intro f hf S4 h
            refine h.trans ⟨rfl, fun I => I.setMgr m _ (fun y hy => ⟨?_, ?_⟩) (fun y => (hf y).2.2)⟩
            · intro q hq; rw [(hf y).1] at hq; cases hq
            · intro q hq; rw [(hf y).2.1] at hq; exact I.mol m y q hy hq
          apply hset (fun y => { y with introRun := none, cfg := none }) (fun y => ⟨rfl, rfl, rfl⟩)
          split
          · exact tk_abortOpt _ _
          · exact TK.refl _
        · split
          · exact (tk_addLog _ _ _).trans (tk_decr _ _)
          · exact tk_addLog _ _ _

theorem finishRun_now (S : UState F) (r : Nat) : (finishRun C S r).now = S.now := by
  unfold MotionU.finishRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> (try split) <;> (try split) <;> (try split) <;>
      simp [UState.setRun, UState.addLog, UState.setMgr, MotionU.abortRun, decr_now, abortOpt_now, apply_ite]

theorem startRun_now (S : UState F) (r : Nat) : (startRun C S r).now = S.now := by
  unfold MotionU.startRun
  cases h : S.run? r with
  | none => rfl
  | some x =>
    simp only
    split <;> simp [finishRun_now, UState.setRun, UState.addLog, abortOpt_now, apply_ite]

/-- StartRun of a run that is not aborted (sec-startrun) keeps the invariant: the run plays with
    the timing of steps 3 and 4 from the progress of its counterpart, which it aborts. -/
theorem tk_startRun (hC : CfgOK C) (S : UState F) (r : Nat) (hr : ∀ x, S.runs[r]? = some x → x.aborted = false) :
    TK C S (startRun C S r) := by
  refine ⟨startRun_now S r, fun {lo} I => ?_⟩
  unfold MotionU.startRun
  cases hx : S.run? r with
  | none => exact I
  | some x =>
    simp only
    have hx' : S.runs[r]? = some x := hx
    have hab := hr x hx'
    generalize hT : (if x.mgr.isSome = true then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro = true then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = T
    have eT : T.runs = S.runs ∧ T.mgrs = S.mgrs ∧ T.now = S.now := by
      rw [← hT]; split <;> exact ⟨rfl, rfl, rfl⟩
    have IT : TIL C T lo := I.of_eq eT.2.2 eT.2.1 eT.1
    have IT1 : TIL C (MotionU.abortOpt T x.cp) lo := IT.abortOpt x.cp
    have hx1 : (MotionU.abortOpt T x.cp).runs[r]? = some x := by
      cases hc : x.cp with
      | none => show T.runs[r]? = some x; rw [eT.1]; exact hx'
      | some c =>
        have hcr : c < r := I.cpl r x c hx' hc
        simp [MotionU.abortOpt, MotionU.abortRun, UState.setRun, List.getElem?_modify,
          show c ≠ r from Nat.ne_of_lt hcr, eT.1, hx']
    have n1 : (MotionU.abortOpt T x.cp).now = S.now := by rw [abortOpt_now, eT.2.2]
    have htg : (if x.intro = true then (1 : F) else 0) = tgt x := rfl
    rw [htg]
    -- the two cases of the duration (step 5)
    have zero : ∀ (S1 : UState F), TIL C S1 lo → S1.runs[r]? = some x →
        TIL C (finishRun C (S1.setRun r fun z => { z with styled := (C.cfg x.cfg).css && !z.intro }) r) lo := by
      intro S1 I1 h1
      have I2 := I1.setRun r (fun z => { z with styled := (C.cfg x.cfg).css && !z.intro })
        (fun _ => ⟨rfl, rfl, rfl, rfl, id, rfl, rfl⟩)
      refine (tk_finishRun _ r (fun z hz => ?_)).2 I2
      simp [UState.setRun, List.getElem?_modify, h1] at hz
      subst hz; exact hab
    have play : ∀ (t1 : F), (x.cp = none → t1 = 1 - tgt x) →
        (∀ c, x.cp = some c → t1 = progressOf T c T.now) →
        TIL C ((MotionU.abortOpt T x.cp).setRun r fun z => { z with
          phase := Phase.play (startTiming (C.cfg x.cfg) (tgt x) t1 (MotionU.abortOpt T x.cp).now),
          styled := (C.cfg x.cfg).css }) lo := by
      intro t1 ht0 ht1
      refine IT1.setPhase hx1 hab _ rfl rfl rfl rfl ?_ ?_ ?_
      · intro a h; cases h
      · intro tm htm _
        simp only [Phase.play.injEq] at htm
        subst htm
        simp only [Timing.endsAt, startTiming, n1]
        have := OrderedRing.mul_nonneg (hC x.cfg).2 (Motion.fabs_nonneg (tgt x - t1))
        have := I.lon
        grind
      · intro tm htm
        simp only [Phase.play.injEq] at htm
        subst htm
        refine ⟨by simp [tgt, startTiming], by simp [startTiming, UState.setRun, n1] <;> exact Std.le_refl _,
          fun e => by simp [startTiming, ht0 e, tgt], fun c hc0 => ?_⟩
        have hc : x.cp = some c := hc0
        have hcr : c < r := I.cpl r x c hx' hc
        have hcl : c < S.runs.length := Nat.lt_trans hcr (List.getElem?_eq_some_iff.mp hx').1
        obtain ⟨w, hw⟩ : ∃ w, S.runs[c]? = some w := ⟨_, List.getElem?_eq_getElem hcl⟩
        refine ⟨{ w with aborted := true, styled := false }, ?_, rfl, ?_, ?_⟩
        · simp [hc, UState.setRun, MotionU.abortOpt, MotionU.abortRun, List.getElem?_modify, eT.1, hw,
            Nat.ne_of_gt hcr]
        · simp only [startTiming, ht1 c hc, progressOf_eq, eT.1, hw, eT.2.2, n1]
          rfl
        · intro tm' htm'
          simp only [startTiming, n1]
          exact (I.tm c w tm' hw htm').2.1
    cases hc : x.cp with
    | none =>
      simp only
      split
      · rw [hc] at IT1 hx1; exact zero _ IT1 hx1
      · have := play (1 - tgt x) (fun _ => rfl) (fun c e => by rw [hc] at e; cases e)
        rw [hc] at this; exact this
    | some c =>
      simp only
      split
      · rw [hc] at IT1 hx1; exact zero _ IT1 hx1
      · have := play (progressOf T c T.now) (fun e => by rw [hc] at e; cases e)
          (fun c' e => by rw [hc] at e; cases e; rfl)
        rw [hc] at this; exact this

theorem tk_setMgr_keep (S : UState F) (m : Nat) (f : UMgr → UMgr)
    (hf : ∀ y, (f y).introRun = y.introRun ∧ (f y).outroRun = y.outroRun ∧ (f y).el = y.el) : TK C S (S.setMgr m f) :=
  ⟨rfl, fun I => I.setMgr m f (fun y hy => ⟨fun q hq => by rw [(hf y).1] at hq; exact I.mil m y q hy hq,
    fun q hq => by rw [(hf y).2.1] at hq; exact I.mol m y q hy hq⟩) (fun y => (hf y).2.2)⟩

/-- GetTransitionConfiguration (sec-gettransitionconfiguration) keeps the invariant. -/
theorem tk_getConfig (S : UState F) (m : Nat) : TK C S (getConfig C S m).1 := by
  unfold MotionU.getConfig
  split
  · exact TK.refl S
  · split
    · exact TK.refl S
    · simp only
      split
      · exact tk_addLog _ _ _
      · exact (tk_addLog _ _ _).trans (tk_setMgr_keep _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩))

/-- The run that RunTransition creates is the last one. -/
theorem rt_facts (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool)
    (cp pend : Option Nat) :
    (runTransition C S el m c deferred intro cp pend).2 = S.runs.length ∧
    (runTransition C S el m c deferred intro cp pend).1.runs.length = S.runs.length + 1 := by
  unfold MotionU.runTransition
  simp only
  have e1 : (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs := by split <;> rfl
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at e1 ⊢
  have tail : ∀ (T : UState F), T.runs.length = S.runs.length + 1 →
      (if (C.cfg c).immediate = true then (startRun C T S1.runs.length, S1.runs.length)
        else if (intro && cp.isNone) = true then
          ((if (C.cfg c).tick = true then T.addLog el (.tick 0) else T).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (T, S1.runs.length)).2 = S.runs.length ∧
      (if (C.cfg c).immediate = true then (startRun C T S1.runs.length, S1.runs.length)
        else if (intro && cp.isNone) = true then
          ((if (C.cfg c).tick = true then T.addLog el (.tick 0) else T).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (T, S1.runs.length)).1.runs.length = S.runs.length + 1 := by
    intro T hT
    split
    · exact ⟨by rw [e1], by rw [startRun_len C T, hT]⟩
    · split
      · refine ⟨by rw [e1], ?_⟩
        split <;> simp [UState.setRun, UState.addLog, hT]
      · exact ⟨by rw [e1], hT⟩
  cases cp with
  | none => exact tail _ (by simp [e1])
  | some q => exact tail _ (by simp [UState.setRun, e1])

/-! ### The manager, direction and element of the runs do not change -/

/-- The runs of `S'` are those of `S` with the same manager, direction and element. -/
def RId (S S' : UState F) : Prop :=
  S'.runs.length = S.runs.length ∧ ∀ (i : Nat) (x y : URun F), S.runs[i]? = some x → S'.runs[i]? = some y →
    y.mgr = x.mgr ∧ y.intro = x.intro ∧ y.el = x.el

theorem RId.refl (S : UState F) : RId S S :=
  ⟨rfl, fun _ x y hx hy => by rw [hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩⟩

theorem RId.of_eq {S S' : UState F} (h : S'.runs = S.runs) : RId S S' :=
  ⟨by rw [h], fun _ x y hx hy => by rw [h, hx] at hy; cases hy; exact ⟨rfl, rfl, rfl⟩⟩

theorem RId.trans {S1 S2 S3 : UState F} (h1 : RId S1 S2) (h2 : RId S2 S3) : RId S1 S3 := by
  refine ⟨h2.1.trans h1.1, fun i x z hx hz => ?_⟩
  have hi : i < S2.runs.length := by
    have := (List.getElem?_eq_some_iff.mp hx).1; rw [h1.1]; exact this
  obtain ⟨y, hy⟩ : ∃ y, S2.runs[i]? = some y := ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨a1, a2, a3⟩ := h1.2 i x y hx hy
  obtain ⟨b1, b2, b3⟩ := h2.2 i y z hy hz
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

theorem RId.setRun (S : UState F) (r : Nat) (f : URun F → URun F)
    (hf : ∀ x, (f x).mgr = x.mgr ∧ (f x).intro = x.intro ∧ (f x).el = x.el) : RId S (S.setRun r f) := by
  refine ⟨by simp [UState.setRun], fun i x y hx hy => ?_⟩
  obtain ⟨x', hx', e | ⟨-, e⟩⟩ := setRun_get S r f i y hy
  · rw [hx] at hx'; cases hx'; subst e; exact ⟨rfl, rfl, rfl⟩
  · rw [hx] at hx'; cases hx'; subst e; exact hf x

theorem RId.abortOpt (S : UState F) (o : Option Nat) : RId S (MotionU.abortOpt S o) := by
  cases o with
  | none => exact RId.refl S
  | some r => refine RId.setRun S r _ (fun _ => ?_); exact ⟨rfl, rfl, rfl⟩

theorem finishRun_rid (S : UState F) (r : Nat) : RId S (finishRun C S r) := by
  unfold MotionU.finishRun
  cases hx : S.run? r with
  | none => exact RId.refl S
  | some x =>
    simp only
    have e1 : RId S (S.setRun r (fun x => { x with phase := .fin })) := by
      refine RId.setRun S r _ (fun _ => ?_); exact ⟨rfl, rfl, rfl⟩
    generalize S.setRun r (fun x => { x with phase := .fin }) = S1 at e1
    have e2 : RId S1 (if (C.cfg x.cfg).tick = true then S1.addLog x.el (ULog.tick (if x.intro = true then 1 else 0))
        else S1) := by
      split
      · exact RId.of_eq rfl
      · exact RId.refl S1
    generalize (if (C.cfg x.cfg).tick = true then S1.addLog x.el (ULog.tick (if x.intro = true then 1 else 0))
      else S1) = S2 at e2
    refine (e1.trans e2).trans ?_
    split
    · exact RId.refl S2
    · split
      · refine (RId.setRun S2 r _ (fun _ => ?_)).trans (RId.of_eq rfl) <;> exact ⟨rfl, rfl, rfl⟩
      · split
        · refine RId.trans ?_ (RId.of_eq rfl)
          refine (RId.of_eq (S' := S2.addLog x.el (.event "introend")) rfl).trans ?_
          split
          · exact RId.abortOpt _ _
          · exact RId.refl _
        · refine (RId.of_eq (S' := S2.addLog x.el (.event "outroend")) rfl).trans ?_
          split
          · exact RId.of_eq (Live.decr_runs _ _)
          · exact RId.refl _

theorem startRun_rid (S : UState F) (r : Nat) : RId S (startRun C S r) := by
  unfold MotionU.startRun
  cases hx : S.run? r with
  | none => exact RId.refl S
  | some x =>
    simp only
    generalize hT : (if x.mgr.isSome = true then
        ({ S with starts := S.starts ++ [(x.el, S.now)] } : UState F).addLog x.el
          (.event (if x.intro = true then "introstart" else "outrostart"))
        else { S with starts := S.starts ++ [(x.el, S.now)] }) = T
    have e0 : RId S T := RId.of_eq (by rw [← hT]; split <;> rfl)
    have e1 := e0.trans (RId.abortOpt T x.cp)
    generalize MotionU.abortOpt T x.cp = T1 at e1
    refine e1.trans ?_
    repeat' split
    all_goals first
      | (refine (RId.setRun T1 r _ (fun _ => ?_)).trans (finishRun_rid _ r) <;> exact ⟨rfl, rfl, rfl⟩)
      | (refine RId.setRun T1 r _ (fun _ => ?_) <;> exact ⟨rfl, rfl, rfl⟩)

/-- The run that RunTransition creates has the manager, direction and element of the request. -/
theorem rt_last (S : UState F) (el : Nat) (m : Option Nat) (c : Nat) (deferred intro : Bool)
    (cp pend : Option Nat) :
    ∃ z, (runTransition C S el m c deferred intro cp pend).1.runs[(runTransition C S el m c deferred intro cp pend).2]? =
      some z ∧ z.mgr = m ∧ z.intro = intro ∧ z.el = el := by
  rw [(rt_facts (C := C) S el m c deferred intro cp pend).1]
  unfold MotionU.runTransition
  simp only
  have e1 : (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs := by split <;> rfl
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at e1 ⊢
  have tail : ∀ (T : UState F), RId ({ S1 with runs := S1.runs ++ [⟨el, m, intro, c, cp,
        .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩] } : UState F) T →
      ∃ z, (if (C.cfg c).immediate = true then (startRun C T S1.runs.length, S1.runs.length)
        else if (intro && cp.isNone) = true then
          ((if (C.cfg c).tick = true then T.addLog el (.tick 0) else T).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (T, S1.runs.length)).1.runs[S.runs.length]? = some z ∧ z.mgr = m ∧ z.intro = intro ∧ z.el = el := by
    intro T hT
    have h0 : ({ S1 with runs := S1.runs ++ [⟨el, m, intro, c, cp,
        .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩] } : UState F).runs[S.runs.length]? =
        some ⟨el, m, intro, c, cp, .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩ := by
      simp [e1]
    have fin : ∀ X : UState F, RId T X → ∃ z, X.runs[S.runs.length]? = some z ∧ z.mgr = m ∧ z.intro = intro ∧
        z.el = el := by
      intro X hX
      have hXl := (hT.trans hX).1
      have hi : S.runs.length < X.runs.length := by rw [hXl]; simp [e1]
      obtain ⟨z, hz⟩ : ∃ z, X.runs[S.runs.length]? = some z := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨a1, a2, a3⟩ := (hT.trans hX).2 _ _ z h0 hz
      exact ⟨z, hz, a1, a2, a3⟩
    apply fin
    split
    · exact startRun_rid T _
    · split
      · refine RId.trans ?_ (RId.setRun _ _ _ (fun _ => ?_))
        · split
          · exact RId.of_eq rfl
          · exact RId.refl _
        · exact ⟨rfl, rfl, rfl⟩
      · exact RId.refl _
  cases cp with
  | none => exact tail _ (RId.refl _)
  | some q => refine tail _ (RId.setRun _ q _ (fun _ => ?_)); exact ⟨rfl, rfl, rfl⟩

/-- RunTransition (sec-runtransition) keeps the invariant: the new run waits for a delay that ends
    at or after the current time, its counterpart is an earlier run of the same manager in the
    opposite direction, and a run without delay and duration starts at once. -/
theorem tk_runTransition (hC : CfgOK C) (S : UState F) (el : Nat) (m : Option Nat) (c : Nat)
    (deferred intro : Bool) (cp pend : Option Nat)
    (hcp : ∀ {lo : F}, TIL C S lo → ∀ q, cp = some q →
      ∃ w, S.runs[q]? = some w ∧ m.isSome = true ∧ w.mgr = m ∧ w.intro = !intro)
    (hrel : ∀ {lo : F}, TIL C S lo → ∀ mm, m = some mm → ∃ y, S.mgrs[mm]? = some y ∧ y.el = el) :
    TK C S (runTransition C S el m c deferred intro cp pend).1 := by
  unfold MotionU.runTransition
  simp only
  have e1 : TK C S (if deferred = true then S.addLog el (.deferred intro) else S) ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).runs = S.runs ∧
      (if deferred = true then S.addLog el (.deferred intro) else S).mgrs = S.mgrs := by
    split
    · exact ⟨tk_addLog _ _ _, rfl, rfl⟩
    · exact ⟨TK.refl _, rfl, rfl⟩
  obtain ⟨k1, er, em⟩ := e1
  generalize (if deferred = true then S.addLog el (.deferred intro) else S) = S1 at k1 er em ⊢
  have k2 : ∀ nr : URun F, nr.phase = .wait (S1.now + (C.cfg c).delay) → nr.cp = cp → nr.mgr = m →
      nr.intro = intro → nr.el = el → TK C S ({ S1 with runs := S1.runs ++ [nr] } : UState F) := by
    intro nr hp hc hm hi he
    refine ⟨k1.1, fun I => (k1.2 I).push nr _ hp (by have := (hC c).1; have := I.lon; rw [k1.1]; grind)
      (fun q hq => ?_) (fun mm hmm => ?_)⟩
    · obtain ⟨w, hw, h1, h2, h3⟩ := hcp I q (by rw [← hc]; exact hq)
      exact ⟨w, by rw [er]; exact hw, by rw [hm]; exact h1, by rw [hm]; exact h2, by rw [hi]; exact h3⟩
    · obtain ⟨y, hy, ey⟩ := hrel I mm (by rw [← hm]; exact hmm)
      exact ⟨y, by rw [em]; exact hy, by rw [he]; exact ey⟩
  have tail : ∀ (T : UState F), TK C S T → (∀ {lo : F}, TIL C S lo → T.runs[S1.runs.length]? = some ⟨el, m, intro, c, cp,
        .wait (S1.now + (C.cfg c).delay), true, false, false, pend⟩) →
      TK C S (if (C.cfg c).immediate = true then (startRun C T S1.runs.length, S1.runs.length)
        else if (intro && cp.isNone) = true then
          ((if (C.cfg c).tick = true then T.addLog el (.tick 0) else T).setRun S1.runs.length
            (fun x => { x with styled := (C.cfg c).css }), S1.runs.length)
        else (T, S1.runs.length)).1 := by
    intro T kT hT
    split
    · exact ⟨by rw [startRun_now, kT.1], fun I => (tk_startRun hC T _
        (fun z hz => by rw [hT I] at hz; cases hz; rfl)).2 (kT.2 I)⟩
    · split
      · refine kT.trans ?_
        refine TK.trans (S2 := if (C.cfg c).tick = true then T.addLog el (.tick 0) else T) ?_
          (tk_setRun _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, id, rfl, rfl⟩))
        split
        · exact tk_addLog _ _ _
        · exact TK.refl _
      · exact kT
  cases cp with
  | none =>
    exact tail _ (k2 _ rfl rfl rfl rfl rfl) (fun _ => by simp)
  | some q =>
    refine tail _ ((k2 _ rfl rfl rfl rfl rfl).trans (tk_setRun _ _ _ (fun _ => ⟨rfl, rfl, rfl, rfl, id, rfl, rfl⟩)))
      (fun I => ?_)
    obtain ⟨w, hw, -⟩ := hcp I q rfl
    have hq : q < S1.runs.length := by rw [er]; exact (List.getElem?_eq_some_iff.mp hw).1
    simp [UState.setRun, List.getElem?_modify, Nat.ne_of_lt hq]

theorem tk_foldl {β : Type} (f : UState F → β → UState F) (hf : ∀ S b, TK C S (f S b)) :
    ∀ (l : List β) (S : UState F), TK C S (l.foldl f S)
  | [], S => TK.refl S
  | b :: l, S => (hf S b).trans (tk_foldl f hf l _)

theorem tk_inert (S : UState F) (l : List Nat) : TK C S ({ S with inert := l } : UState F) := TK.of_eq rfl rfl rfl

theorem getConfig_mgr (S : UState F) (m : Nat) :
    ∀ y, (getConfig C S m).1.mgrs[m]? = some y → ∃ y0, S.mgrs[m]? = some y0 ∧
      y.introRun = y0.introRun ∧ y.outroRun = y0.outroRun := by
  intro y hy
  unfold MotionU.getConfig at hy
  split at hy
  · exact ⟨y, hy, rfl, rfl⟩
  · split at hy
    · exact ⟨y, hy, rfl, rfl⟩
    · simp only at hy
      split at hy
      · exact ⟨y, hy, rfl, rfl⟩
      · simp only [UState.setMgr, UState.addLog, List.getElem?_modify] at hy
        cases h0 : S.mgrs[m]? with
        | none => rw [h0] at hy; cases hy
        | some y0 => rw [h0] at hy; simp at hy; subst hy; exact ⟨y0, rfl, rfl, rfl⟩

/-- GetTransitionConfiguration keeps the element of every manager. -/
theorem getConfig_el (S : UState F) (m : Nat) (y0 : UMgr) (h0 : S.mgrs[m]? = some y0) :
    ∃ y, (getConfig C S m).1.mgrs[m]? = some y ∧ y.el = y0.el := by
  unfold MotionU.getConfig
  split
  · exact ⟨y0, h0, rfl⟩
  · split
    · exact ⟨y0, h0, rfl⟩
    · simp only
      split
      · exact ⟨y0, h0, rfl⟩
      · simp [UState.setMgr, UState.addLog, List.getElem?_modify, h0]

theorem getConfig_runs (S : UState F) (m : Nat) : (getConfig C S m).1.runs = S.runs := by
  unfold MotionU.getConfig
  split
  · rfl
  · split
    · rfl
    · simp only; split <;> rfl

/-- The step of TransitionIn and TransitionOut after GetTransitionConfiguration: RunTransition
    with the other run of the manager as counterpart, then the new run as [[IntroRun]] or
    [[OutroRun]] of the manager. -/
theorem tk_rtStep (hC : CfgOK C) (SG : UState F) (el m cc : Nat) (d intro : Bool) (pend : Option Nat)
    (cp : Option Nat)
    (hcp : ∀ {lo : F}, TIL C SG lo → ∀ q, cp = some q →
      ∃ w, SG.runs[q]? = some w ∧ w.mgr = some m ∧ w.intro = !intro)
    (hrel : ∀ {lo : F}, TIL C SG lo → ∃ y, SG.mgrs[m]? = some y ∧ y.el = el)
    (f : Nat → UMgr → UMgr)
    (hf : ∀ rr y, ((f rr y).introRun = y.introRun ∨ (intro = true ∧ (f rr y).introRun = some rr)) ∧
      ((f rr y).outroRun = y.outroRun ∨ (intro = false ∧ (f rr y).outroRun = some rr)) ∧ (f rr y).el = y.el) :
    TK C SG ((runTransition C SG el (some m) cc d intro cp pend).1.setMgr m
      (f (runTransition C SG el (some m) cc d intro cp pend).2)) := by
  have k3 := tk_runTransition (C := C) hC SG el (some m) cc d intro cp pend
    (fun I q hq => by obtain ⟨w, hw, h1, h2⟩ := hcp I q hq; exact ⟨w, hw, rfl, h1, h2⟩)
    (fun I mm hm => by cases hm; exact hrel I)
  have hlast := rt_last (C := C) SG el (some m) cc d intro cp pend
  generalize runTransition C SG el (some m) cc d intro cp pend = R at k3 hlast ⊢
  obtain ⟨SR, rr⟩ := R
  simp only at k3 hlast ⊢
  obtain ⟨z, hz, z1, z2, -⟩ := hlast
  refine k3.trans ⟨rfl, fun I => I.setMgr m _ (fun y hy => ⟨fun q hq => ?_, fun q hq => ?_⟩) (fun y => (hf rr y).2.2)⟩
  · rcases (hf rr y).1 with e | ⟨ei, e⟩ <;> rw [e] at hq
    · exact I.mil m y q hy hq
    · simp only [Option.some.injEq] at hq; subst hq; exact ⟨z, hz, z1, by rw [z2, ei]⟩
  · rcases (hf rr y).2.1 with e | ⟨ei, e⟩ <;> rw [e] at hq
    · exact I.mol m y q hy hq
    · simp only [Option.some.injEq] at hq; subst hq; exact ⟨z, hz, z1, by rw [z2, ei]⟩

theorem tk_cfg_get {S1 SG : UState F} {m : Nat} {o : Option (Nat × Bool)} (heq : getConfig C S1 m = (SG, o)) :
    TK C S1 SG := by
  have k2 := tk_getConfig (C := C) S1 m
  rw [heq] at k2
  exact k2

/-- TransitionIn (sec-transitionin) keeps the invariant. -/
theorem tk_transitionIn (hC : CfgOK C) (S : UState F) (m : Nat) : TK C S (transitionIn C S m) := by
  unfold MotionU.transitionIn
  split
  · exact TK.refl S
  · split
    · exact TK.refl S
    · rename_i x hx
      simp only
      refine (tk_inert S (S.inert.filter (· != x.el))).trans ?_
      split
      · split
        · rename_i r _
          refine (tk_abortRun _ r).trans ?_
          split
          · split
            · exact tk_addLog _ _ _
            · exact TK.refl _
          · exact TK.refl _
        · exact TK.refl _
      · split
        · rename_i SG heq
          exact TK.trans (by split <;> first | exact tk_abortOpt _ _ | exact TK.refl _)
            ((tk_cfg_get heq).trans (TK.of_eq rfl rfl rfl))
        · rename_i SG cc d heq
          refine TK.trans (by split <;> first | exact tk_abortOpt _ _ | exact TK.refl _) ((tk_cfg_get heq).trans ?_)
          refine tk_rtStep hC SG x.el m cc d true none _ (fun I q hq => ?_) (fun I => ?_)
            (fun rr y => { y with introRun := some rr }) (fun rr y => ⟨Or.inr ⟨rfl, rfl⟩, Or.inl rfl, rfl⟩)
          · split at hq
            · rename_i y hy
              obtain ⟨w, hw, h1, h2⟩ := I.mol m y q hy hq
              exact ⟨w, hw, h1, by rw [h2]; rfl⟩
            · cases hq
          · have key : ∀ (S0 : UState F) (o : Option (Nat × Bool)), getConfig C S0 m = (SG, o) →
                S0.mgrs = S.mgrs → ∃ y, SG.mgrs[m]? = some y ∧ y.el = x.el := by
              intro S0 o h e
              have := getConfig_el (C := C) S0 m x (by rw [e]; exact hx)
              rw [h] at this; exact this
            exact key _ _ heq (by split <;> first | rfl | exact abortOpt_mgrs _ _)

/-- TransitionOut (sec-transitionout) keeps the invariant. -/
theorem tk_transitionOut (hC : CfgOK C) (S : UState F) (m p : Nat) : TK C S (transitionOut C S m p) := by
  unfold MotionU.transitionOut
  split
  · exact TK.refl S
  · split
    · exact TK.refl S
    · rename_i x hx
      simp only
      split
      · exact (tk_decr S p).trans (tk_setMgr_keep _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩))
      · refine (tk_inert S (x.el :: S.inert.filter (· != x.el))).trans ?_
        split
        · rename_i SG heq
          exact TK.trans (by split <;> first | exact TK.of_eq rfl rfl rfl | exact TK.refl _)
            ((tk_cfg_get heq).trans (TK.of_eq rfl rfl rfl))
        · rename_i SG cc d heq
          refine TK.trans (by split <;> first | exact TK.of_eq rfl rfl rfl | exact TK.refl _)
            ((tk_cfg_get heq).trans ?_)
          refine tk_rtStep hC SG x.el m cc d false (some p) _ (fun I q hq => ?_) (fun I => ?_)
            (fun rr y => { y with outroRun := some rr }) (fun rr y => ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩, rfl⟩)
          · split at hq
            · rename_i y hy
              obtain ⟨w, hw, h1, h2⟩ := I.mil m y q hy hq
              exact ⟨w, hw, h1, by rw [h2]; rfl⟩
            · cases hq
          · have key : ∀ (S0 : UState F) (o : Option (Nat × Bool)), getConfig C S0 m = (SG, o) →
                S0.mgrs = S.mgrs → ∃ y, SG.mgrs[m]? = some y ∧ y.el = x.el := by
              intro S0 o h e
              have := getConfig_el (C := C) S0 m x (by rw [e]; exact hx)
              rw [h] at this; exact this
            exact key _ _ heq (by split <;> rfl)

theorem tk_intros (hC : CfgOK C) (S : UState F) (ms : List Nat) : TK C S (intros C S ms) :=
  tk_foldl _ (fun S m => tk_transitionIn hC S m) ms S

/-- PauseTransitions (sec-pausetransitions) keeps the invariant. -/
theorem tk_pauseUnit (hC : CfgOK C) (S : UState F) (grp : Option Nat) (u : IUnit) :
    TK C S (pauseUnit C S grp u).1 := by
  obtain ⟨k, st, g, kids⟩ := u
  simp only [MotionU.pauseUnit]
  refine (TK.of_eq (C := C) (S := S) (S' := ({ S with pends := S.pends ++ [⟨(tOfL S true kids).length, true,
    (tOfL S true kids).isEmpty, S.view⟩] } : UState F)) rfl rfl rfl).trans ?_
  exact tk_foldl _ (fun S' m => tk_transitionOut hC S' m S.pends.length) _ _

/-- ResumeTransitions (sec-resumetransitions) keeps the invariant. -/
theorem tk_resumeUnit (hC : CfgOK C) (S : UState F) (u : IUnit) : TK C S (resumeUnit C S u).1 := by
  obtain ⟨k, st, g, kids⟩ := u
  cases st with
  | on => exact TK.refl S
  | leaving p =>
    simp only [MotionU.resumeUnit]
    exact (tk_cancel S p _).trans (tk_foldl _ (fun S m => tk_transitionIn hC S m) _ _)

/-- The end of ApplyAnimation (sec-applyanimation step 7). -/
theorem tk_animTail (hC : CfgOK C) (S1 : UState F) (iid a f t : Nat) :
    TK C S1 (let S := S1.addLog iid (.anim f t)
      let (S, r) := runTransition C S iid none a false true none none
      { S with anims := S.anims.filter (·.1 != iid) ++ [(iid, r)] }) := by
  show TK C S1 (match runTransition C (S1.addLog iid (.anim f t)) iid none a false true none none with
    | (S, r) => { S with anims := S.anims.filter (·.1 != iid) ++ [(iid, r)] })
  have k := tk_runTransition (C := C) hC (S1.addLog iid (ULog.anim f t : ULog F)) iid none a false true none none
    (fun _ q hq => by cases hq) (fun _ mm hm => by cases hm)
  generalize runTransition C (S1.addLog iid (ULog.anim f t : ULog F)) iid none a false true none none = R at k ⊢
  obtain ⟨SR, rr⟩ := R
  exact (tk_addLog _ _ _).trans (k.trans (TK.of_eq rfl rfl rfl))

/-- ApplyAnimation (sec-applyanimation) keeps the invariant. -/
theorem tk_applyAnimation (hC : CfgOK C) (S : UState F) (iid a f t : Nat) :
    TK C S (applyAnimation C S iid a f t) := by
  have e : applyAnimation C S iid a f t =
      (let S := match S.anims.lookup iid with
        | some r => { abortRun S r with anims := S.anims.filter (·.1 != iid) }
        | none => S
      if f == t then S else
        let S := S.addLog iid (.anim f t)
        let (S, r) := runTransition C S iid none a false true none none
        { S with anims := S.anims.filter (·.1 != iid) ++ [(iid, r)] }) := rfl
  rw [e]
  cases h : S.anims.lookup iid with
  | none =>
    show TK C S (if f == t then S else _)
    split
    · exact TK.refl _
    · exact tk_animTail hC S iid a f t
  | some r =>
    show TK C S (if f == t then ({ abortRun S r with anims := S.anims.filter (·.1 != iid) } : UState F) else _)
    split
    · exact (tk_abortRun S r).trans (TK.of_eq rfl rfl rfl)
    · exact (tk_abortRun S r).trans ((TK.of_eq (C := C) (S := abortRun S r)
        (S' := ({ abortRun S r with anims := S.anims.filter (·.1 != iid) } : UState F)) rfl rfl rfl).trans
        (tk_animTail hC _ iid a f t))

/-! ## Destruction and the sweep (sec-destroyeffect, sec-stoptransitions, sec-outros) -/

theorem tk_stopFold : ∀ (l : List Nat) (S : UState F), TK C S (l.foldl (fun S m =>
      let S := match S.mgr? m with
        | some x => MotionU.abortOpt (MotionU.abortOpt S x.introRun) x.outroRun
        | none => S
      S.setMgr m (fun x => { x with alive := false })) S)
  | [], S => TK.refl S
  | m :: l, S => by
    simp only [List.foldl_cons]
    refine TK.trans ?_ (tk_stopFold l _)
    refine TK.trans ?_ (tk_setMgr_keep _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩))
    split
    · exact (tk_abortOpt _ _).trans (tk_abortOpt _ _)
    · exact TK.refl _

theorem tk_destroyEl (S : UState F) (v : List (Nat × Val)) (iid : Nat) (ms : List Nat) :
    TK C S (destroyEl S v iid ms) := by
  rw [Live.destroyEl_eq]
  refine (tk_stopFold ms S).trans ?_
  generalize ms.foldl _ S = X
  refine TK.trans (S2 := Live.dAnim X iid) ?_ ?_
  · unfold Live.dAnim; split
    · exact (tk_abortRun _ _).trans (TK.of_eq rfl rfl rfl)
    · exact TK.refl _
  · refine TK.trans (S2 := Live.dTd (Live.dAnim X iid) v iid) ?_ (TK.of_eq rfl rfl rfl)
    unfold Live.dTd; split
    · exact tk_addLog _ _ _
    · exact TK.refl _

mutual
theorem tk_destroyL (v : List (Nat × Val)) : ∀ (ns : List INode) (S : UState F), TK C S (destroyL S v ns)
  | [], S => by simp only [MotionU.destroyL]; exact TK.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.destroyL]
    exact ((tk_destroyEl S v iid ms).trans (tk_destroyL v kids _)).trans (tk_destroyL v rest _)
  | .slot _ us :: rest, S => by
    simp only [MotionU.destroyL]
    exact (tk_destroyU v us S).trans (tk_destroyL v rest _)
theorem tk_destroyU (v : List (Nat × Val)) : ∀ (us : List IUnit) (S : UState F), TK C S (destroyU S v us)
  | [], S => by simp only [MotionU.destroyU]; exact TK.refl S
  | .mk k st g kids :: rest, S => by
    cases st with
    | leaving p =>
      simp only [MotionU.destroyU]
      exact (tk_cancel S p _).trans ((tk_destroyL v kids _).trans (tk_destroyU v rest _))
    | on =>
      simp only [MotionU.destroyU]
      exact (tk_destroyL v kids _).trans (tk_destroyU v rest _)
end

mutual
theorem tk_sweepL : ∀ (ns : List INode) (S : UState F), TK C S (sweepL S ns).1
  | [], S => by simp only [MotionU.sweepL]; exact TK.refl S
  | .el iid ms kids :: rest, S => by
    simp only [MotionU.sweepL]
    exact (tk_sweepL kids S).trans (tk_sweepL rest _)
  | .slot sc us :: rest, S => by
    simp only [MotionU.sweepL]
    exact (tk_sweepU us us S).trans (tk_sweepL rest _)
theorem tk_sweepU (all : List IUnit) : ∀ (us : List IUnit) (S : UState F), TK C S (sweepU S all us).1
  | [], S => by simp only [MotionU.sweepU]; exact TK.refl S
  | .mk k st g kids :: rest, S => by
    simp only [MotionU.sweepU]
    split
    · exact (tk_destroyL _ kids S).trans (tk_sweepU all rest _)
    · exact (tk_sweepL kids S).trans (tk_sweepU all rest _)
end

theorem tk_sweep (S : UState F) : TK C S (sweep S) := by
  unfold MotionU.sweep
  exact (tk_sweepL S.tree S).trans (TK.of_eq rfl rfl rfl)

theorem tk_failCheck (S : UState F) : TK C S (failCheck S) := by
  unfold MotionU.failCheck
  split
  · exact (tk_destroyL S.view S.tree S).trans (TK.of_eq rfl rfl rfl)
  · exact TK.refl S

/-! ## Instantiation (sec-instantiatefragment, sec-createtransitionmanager) -/

/-- New managers have no runs. -/
theorem TIL.ext {S S' : UState F} {lo : F} (I : TIL C S lo) (h : Ext S S') (hn : S'.now = S.now) : TIL C S' lo := by
  obtain ⟨nw, e, hnw⟩ := h.m
  have hr := h.r
  have pre : ∀ (m : Nat) (y : UMgr), S.mgrs[m]? = some y → S'.mgrs[m]? = some y := by
    intro m y hy; rw [e, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]; exact hy
  have cases_m : ∀ (m : Nat) (y : UMgr), S'.mgrs[m]? = some y →
      S.mgrs[m]? = some y ∨ (y.introRun = none ∧ y.outroRun = none) := by
    intro m y hy
    rw [e] at hy
    rcases Nat.lt_or_ge m S.mgrs.length with hl | hl
    · rw [List.getElem?_append_left hl] at hy; exact Or.inl hy
    · rw [List.getElem?_append_right hl] at hy; exact Or.inr (hnw y (List.mem_of_getElem? hy))
  refine ⟨?_, ?_, ?_, by rw [hn]; exact I.lon, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r x c hx hc; rw [hr] at hx; exact I.cpl r x c hx hc
  · intro m y r hy hq
    rcases cases_m m y hy with h1 | h1
    · rw [hr]; exact I.mi m y r h1 hq
    · rw [h1.1] at hq; cases hq
  · intro m y r hy hq
    rcases cases_m m y hy with h1 | h1
    · rw [hr]; exact I.mo m y r h1 hq
    · rw [h1.2] at hq; cases hq
  · intro r x a hx ha hp; rw [hr] at hx; exact I.wn r x a hx ha hp
  · intro r x tm hx ha hp; rw [hr] at hx; exact I.pn r x tm hx ha hp
  · intro r x tm hx hp
    rw [hr] at hx
    obtain ⟨a1, a2, a3, a4⟩ := I.tm r x tm hx hp
    exact ⟨a1, by rw [hn]; exact a2, a3, fun c hc => by rw [hr]; exact a4 c hc⟩
  · intro r x m hx hm
    rw [hr] at hx
    obtain ⟨y, hy, ey⟩ := I.rel r x m hx hm
    exact ⟨y, pre m y hy, ey⟩
  · intro r x c hx hc; rw [hr] at hx ⊢; exact I.cpm r x c hx hc
  · intro m y i hy hq
    rcases cases_m m y hy with h1 | h1
    · rw [hr]; exact I.mil m y i h1 hq
    · rw [h1.1] at hq; cases hq
  · intro m y i hy hq
    rcases cases_m m y hy with h1 | h1
    · rw [hr]; exact I.mol m y i h1 hq
    · rw [h1.2] at hq; cases hq

theorem instL_now : ∀ (ns : List UNode) (inn : Option Bool) (path : List Nat) (S : UState F),
    (instL C S inn path ns).1.now = S.now
  | [], inn, path, S => by simp only [instL]
  | .el id dirs an td kids :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest, instL_now kids]; rfl
  | .ifb id v kids :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest]
    split
    · exact instL_now kids _ _ _
    · rfl
  | .keyb id v kids :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest, instL_now kids]
  | .each id v body :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest]
    have key : ∀ (ks : List Nat) (P : UState F × List IUnit × List Nat),
        (ks.foldl (fun acc k =>
          ((instL C acc.fst (some false) (path ++ [k]) body).fst,
            acc.2.fst ++ [IUnit.mk [k] USt.on none (instL C acc.fst (some false) (path ++ [k]) body).2.fst],
            acc.2.snd ++ (instL C acc.fst (some false) (path ++ [k]) body).2.snd)) P).1.now = P.1.now := by
      intro ks
      induction ks with
      | nil => intro P; rfl
      | cons k ks ih => intro P; simp only [List.foldl_cons]; rw [ih]; exact instL_now body _ _ _
    exact key _ _
  | .dyn id v dirs td kids :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest]
    split
    · rw [instL_now kids]; rfl
    · rfl
  | .later kids :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest]
  | .nested :: rest, inn, path, S => by
    simp only [instL]
    rw [instL_now rest]

theorem tk_instL (S : UState F) (inn : Option Bool) (path : List Nat) (ns : List UNode) :
    TK C S (instL C S inn path ns).1 :=
  ⟨instL_now ns inn path S, fun I => I.ext (Live.inst_facts (C := C) ns inn path S).1 (instL_now ns inn path S)⟩

theorem tk_create (hC : CfgOK C) (S : UState F) (inn : Option Bool) (path : List Nat) (ns : List UNode) :
    TK C S (intros C (instL C S inn path ns).1 (instL C S inn path ns).2.2) :=
  (tk_instL S inn path ns).trans (tk_intros hC _ _)

theorem tk_newEl (S : UState F) (id : Nat) (path : List Nat) (td : Option Nat) : TK C S (newEl S id path td).1 :=
  TK.of_eq rfl rfl rfl

theorem tk_newMgrs (S : UState F) (iid : Nat) (dirs : List UDir) (inn : Option Bool) :
    TK C S (newMgrs S iid dirs inn).1 :=
  ⟨rfl, fun I => I.ext (Live.newMgrs_facts S iid dirs inn).1 rfl⟩

/-! ## The update of content (sec-createifblock, sec-createeachblock, sec-createsvelteelement) -/

theorem tk_foldP {α β : Type} (f : UState F × β → α → UState F × β) (hf : ∀ acc a, TK C acc.1 (f acc a).1) :
    ∀ (l : List α) (acc : UState F × β), TK C acc.1 (l.foldl f acc).1
  | [], _ => TK.refl _
  | a :: l, acc => (hf acc a).trans (tk_foldP f hf l _)

theorem tk_slotUpd (hC : CfgOK C) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode)
    (hc : ∀ S k, TK C S (create S k).1) (hu : ∀ S ks, TK C S (upd S ks).1) (us : List IUnit) (S : UState F) :
    TK C S (slotUpd C S want create upd us).1 := by
  unfold MotionU.slotUpd
  simp only
  refine TK.trans ?_ (tk_foldP _ ?_ _ _)
  · split
    · exact TK.refl _
    · split
      · refine tk_foldP _ ?_ _ (S, [])
        intro acc u
        obtain ⟨S1, out⟩ := acc
        obtain ⟨k', st, g, kids⟩ := u
        simp only
        split
        · cases st with
          | leaving p => exact tk_resumeUnit hC _ _
          | on => exact TK.refl _
        · exact TK.refl _
      · exact hc _ _
  · intro acc u
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k', st, g, kids⟩ := u
    simp only
    split
    · cases st with
      | on => exact hu _ _
      | leaving p => exact TK.refl _
    · cases st with
      | on => exact tk_pauseUnit hC _ _ _
      | leaving p => exact TK.refl _

theorem tk_eachUpd (hC : CfgOK C) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode)
    (hc : ∀ S k, TK C S (create S k).1) (hu : ∀ S k ks, TK C S (upd S k ks).1) (us : List IUnit) (S : UState F) :
    TK C S (eachUpd C S anim oldKs ks create upd us).1 := by
  have hg : ∀ (S1 : UState F) (c : Bool), TK C S1 (if c = true then S1 else { S1 with ngroups := S1.ngroups + 1 }) := by
    intro S1 c; split
    · exact TK.refl _
    · exact TK.of_eq rfl rfl rfl
  have hfix : ∀ (S1 : UState F) (rm : List IUnit),
      TK C S1 (rm.foldl (fun S u => match itemEl u.kids with
        | some iid => if hasAnimation S iid = true then { S with unfixed := S.unfixed ++ [iid] }
          else { S with fixed := S.fixed ++ [iid] }
        | none => S) S1) := by
    intro S1 rm
    refine tk_foldl _ (fun S u => ?_) rm S1
    split
    · split
      · exact TK.of_eq rfl rfl rfl
      · exact TK.of_eq rfl rfl rfl
    · exact TK.refl _
  have hstep : ∀ (g : Nat) (acc : UState F × List IUnit × List Val) (u : IUnit),
      TK C acc.1 (if selected ks u = true then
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
            | USt.leaving _ => (acc.1, acc.2.1 ++ [u], acc.2.2)).1 := by
    intro g acc u
    obtain ⟨S1, out, res⟩ := acc
    obtain ⟨k, st, g0, kids⟩ := u
    simp only [IUnit.st, IUnit.kids, IUnit.key]
    split
    · cases st with
      | leaving p =>
        simp only
        refine TK.trans ?_ (tk_resumeUnit hC _ _)
        split
        · exact TK.of_eq rfl rfl rfl
        · exact TK.refl _
      | on => exact hu _ _ _
    · cases st with
      | on => exact tk_pauseUnit hC _ _ _
      | leaving p => exact TK.refl _
  have hcr : ∀ (acc : UState F × List IUnit) (k : Nat),
      TK C acc.1 (if (acc.2.any fun u => u.key == [k]) = true then (acc.1, acc.2)
        else ((create acc.1 k).1, acc.2 ++ [IUnit.mk [k] USt.on none (create acc.1 k).2])).1 := by
    intro acc k
    split
    · exact TK.refl _
    · exact hc _ _
  unfold MotionU.eachUpd
  cases anim with
  | none =>
    simp only
    exact ((hg _ _).trans (tk_foldP _ (hstep S.ngroups) us (_, [], []))).trans (tk_foldP _ hcr ks (_, _))
  | some a =>
    simp only
    have hanim : ∀ (o : Option IUnit) (cnd : Bool) (f t : Nat) (S1 : UState F),
        TK C S1 (match o with
          | some u => match itemEl u.kids with
            | some iid => if cnd = true then applyAnimation C S1 iid a f t else S1
            | none => S1
          | none => S1) := by
      intro o cnd f t S1
      rcases o with _ | u
      · exact TK.refl _
      · simp only
        rcases itemEl u.kids with _ | iid
        · exact TK.refl _
        · simp only
          cases cnd
          · exact TK.refl _
          · exact tk_applyAnimation hC _ _ _ _ _
    exact ((((hg _ _).trans (hfix _ _)).trans (tk_foldP _ (hstep S.ngroups) us (_, [], []))).trans
      (tk_foldP _ hcr ks (_, _))).trans (tk_foldl _ (fun S k => hanim _ _ _ _ _) ks _)

theorem tk_destroyOn (us : List IUnit) (S : UState F) :
    TK C S (us.foldl (fun S u => if (u.st == USt.on) = true then destroyL S S.view u.kids else S) S) := by
  refine tk_foldl _ (fun S u => ?_) us S
  split
  · exact tk_destroyL _ _ _
  · exact TK.refl _

/-- The update of content keeps the invariant (sec-createifblock, sec-createkeyblock,
    sec-createsvelteelement, sec-createeachblock). -/
theorem tk_updL (hC : CfgOK C) : ∀ (ns : List UNode) (path : List Nat) (is : List INode) (S : UState F),
    TK C S (updL C S path ns is).1
  | [], path, is, S => by rw [updL.eq_1]; exact TK.refl _
  | n :: ns, path, [], S => by rw [updL.eq_10]; exact TK.refl _
  | .el id dirs an td kidsT :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_2]
    exact (tk_updL hC kidsT path kids S).trans (tk_updL hC restT path rest _)
  | .ifb id v kidsT :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_3]
    exact TK.trans (tk_slotUpd hC _ _ _ (fun S k => tk_create hC S _ _ _)
      (fun S ks => tk_updL hC kidsT path ks S) us S) (tk_updL hC restT path rest _)
  | .keyb id v kidsT :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_4]
    exact TK.trans (tk_slotUpd hC _ _ _ (fun S k => tk_create hC S _ _ _)
      (fun S ks => tk_updL hC kidsT _ ks S) us S) (tk_updL hC restT path rest _)
  | .dyn id v dirs td kidsT :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_5]
    simp only
    refine TK.trans ?_ (tk_updL hC restT path rest _)
    have hcr : ∀ (S : UState F) (k : Val), TK C S
        (intros C (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
          (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).1
        ((newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs (some true)).2.2 ++
          (instL C (newMgrs (newEl S id (path ++ [k.headD 0]) td).1 (newEl S id (path ++ [k.headD 0]) td).2 dirs
            (some true)).1 (some true) (path ++ [k.headD 0]) kidsT).2.2)) := fun S k =>
      ((tk_newEl _ _ _ _).trans (tk_newMgrs _ _ _ _)).trans ((tk_instL _ _ _ _).trans (tk_intros hC _ _))
    have hu : ∀ (S' : UState F) (ks : List INode),
        TK C S' (match firstEl ks with
          | some (iid, ms, kids) =>
            ((updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).1,
              [INode.el iid ms (updL C S' (path ++ [List.headD (S.var v) 0]) kidsT kids).2])
          | none => (S', ks)).1 := by
      intro S' ks
      split
      · exact tk_updL hC kidsT _ _ S'
      · exact TK.refl _
    refine ite_and (fun (R : UState F × List IUnit) => TK C S R.1) ?_ ?_
    · have hie : ∀ (X : UState F) (b : Bool), TK C X ({ X with ie := b } : UState F) :=
        fun X b => TK.of_eq rfl rfl rfl
      exact ((tk_destroyOn us S).trans (hie _ false)).trans ((tk_slotUpd hC _ _ _ hcr hu _ _).trans (hie _ _))
    · exact tk_slotUpd hC _ _ _ hcr hu us S
  | .each id v body :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_def]
    simp only
    exact TK.trans (tk_eachUpd hC _ _ _ _ _ (fun S k => tk_create hC S _ _ _)
      (fun S k ks => tk_updL hC body _ ks S) us S) (tk_updL hC restT path rest _)
  | .later kidsT :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_8]
    refine TK.trans (tk_foldP _ ?_ us (S, [])) (tk_updL hC restT path rest _)
    intro acc u
    obtain ⟨S1, out⟩ := acc
    obtain ⟨k, st, g, kids⟩ := u
    cases st with
    | on => exact tk_updL hC kidsT path kids S1
    | leaving p => exact TK.refl _
  | .el id dirs an td kidsT :: restT, path, .slot sc us :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .ifb id v kidsT :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .keyb id v kidsT :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .dyn id v dirs td kidsT :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .each id v body :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .later kidsT :: restT, path, .el iid ms kids :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S
  | .nested :: restT, path, i :: rest, S => by
    rw [updL.eq_9 _ _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)
      (by intros; simp_all) (by intros; simp_all) (by intros; simp_all)]
    exact tk_updL hC restT path rest S

/-! ## The clock (sec-runtransition step 6, sec-startrun step 10) -/

/-- The time at which a run that is not aborted is due: the end of its delay or of its animation. -/
def Due (x : URun F) (e : F) : Prop := x.phase = .wait e ∨ ∃ tm, x.phase = .play tm ∧ tm.endsAt = e

/-- The step of `nextDue` for a run due at `e`. -/
def ndCore (T : F) (acc : Option (Nat × F)) (i : Nat) (e : F) : Option (Nat × F) :=
  if T < e then acc else
  match acc with
  | some (_, d') => if e < d' then some (i, e) else acc
  | none => some (i, e)

def dueOf (x : URun F) : Option F :=
  match x.phase with
  | .wait a => some a
  | .play tm => some tm.endsAt
  | .fin => none

def ndStep (S : UState F) (T : F) (acc : Option (Nat × F)) (i : Nat) : Option (Nat × F) :=
  match S.runs[i]? with
  | some x => if x.aborted then acc else
    match dueOf x with
    | some e => ndCore T acc i e
    | none => acc
  | none => acc

theorem nextDue_eq (S : UState F) (T : F) : nextDue S T = (List.range S.runs.length).foldl (ndStep S T) none := rfl

theorem dueOf_some {x : URun F} {e : F} (h : dueOf x = some e) : Due x e := by
  unfold dueOf at h
  cases hp : x.phase with
  | wait a => rw [hp] at h; cases h; exact Or.inl hp
  | play tm => rw [hp] at h; cases h; exact Or.inr ⟨tm, hp, rfl⟩
  | fin => rw [hp] at h; cases h

theorem due_dueOf {x : URun F} {e : F} (h : Due x e) : dueOf x = some e := by
  rcases h with h | ⟨tm, h, he⟩
  · unfold dueOf; rw [h]
  · subst he; unfold dueOf; rw [h]

/-- What `nextDue` has seen after the runs of `D`. -/
def NdGood (S : UState F) (T : F) (acc : Option (Nat × F)) (D : Nat → Prop) : Prop :=
  (∀ r d, acc = some (r, d) → d ≤ T ∧ (∃ x, S.runs[r]? = some x ∧ x.aborted = false ∧ Due x d) ∧
    ∀ i y e, D i → S.runs[i]? = some y → y.aborted = false → Due y e → e ≤ T → d ≤ e) ∧
  (acc = none → ∀ i y e, D i → S.runs[i]? = some y → y.aborted = false → Due y e → T < e)

theorem ndGood_step (S : UState F) (T : F) (acc : Option (Nat × F)) (D : Nat → Prop) (i : Nat)
    (h : NdGood S T acc D) : NdGood S T (ndStep S T acc i) (fun j => D j ∨ j = i) := by
  -- the new run `i` is not due by `T`: the result is `acc`
  have keep : (∀ y e, S.runs[i]? = some y → y.aborted = false → Due y e → T < e) →
      NdGood S T acc (fun j => D j ∨ j = i) := by
    intro hi
    refine ⟨fun r d e => ?_, fun e => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h.1 r d e
      refine ⟨a1, a2, fun j y e' hj hy hab hd hle => ?_⟩
      rcases hj with hj | rfl
      · exact a3 j y e' hj hy hab hd hle
      · have := hi y e' hy hab hd; grind
    · intro j y e' hj hy hab hd
      rcases hj with hj | rfl
      · exact h.2 e j y e' hj hy hab hd
      · exact hi y e' hy hab hd
  unfold ndStep
  cases hx : S.runs[i]? with
  | none => exact keep (fun y e hy => by rw [hx] at hy; cases hy)
  | some x =>
    simp only
    cases hab : x.aborted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hd : dueOf x with
      | none =>
        refine keep (fun y e hy _ hde => ?_)
        rw [hx] at hy; cases hy; rw [due_dueOf hde] at hd; cases hd
      | some e =>
        simp only
        have hde := dueOf_some hd
        have uniq : ∀ y e', S.runs[i]? = some y → Due y e' → e' = e := by
          intro y e' hy hd'
          rw [hx] at hy; cases hy; rw [due_dueOf hd'] at hd; cases hd; rfl
        unfold ndCore
        by_cases hTe : T < e
        · simp only [hTe, ↓reduceIte]
          exact keep (fun y e' hy _ hd' => by rw [uniq y e' hy hd']; exact hTe)
        · simp only [hTe, Bool.false_eq_true, ↓reduceIte]
          have heT : e ≤ T := by grind
          cases acc with
          | none =>
            simp only
            refine ⟨fun r d hrd => ?_, fun e => by cases e⟩
            cases hrd
            refine ⟨heT, ⟨x, hx, hab, hde⟩, fun j y e' hj hy hab' hd' hle => ?_⟩
            rcases hj with hj | rfl
            · have := h.2 rfl j y e' hj hy hab' hd'; grind
            · rw [uniq y e' hy hd']; grind
          | some p =>
            obtain ⟨r0, d0⟩ := p
            obtain ⟨a1, a2, a3⟩ := h.1 r0 d0 rfl
            simp only
            by_cases hed : e < d0
            · simp only [hed, ↓reduceIte]
              refine ⟨fun r d hrd => ?_, fun e => by cases e⟩
              cases hrd
              refine ⟨heT, ⟨x, hx, hab, hde⟩, fun j y e' hj hy hab' hd' hle => ?_⟩
              rcases hj with hj | rfl
              · have := a3 j y e' hj hy hab' hd' hle; grind
              · rw [uniq y e' hy hd']; grind
            · simp only [hed, Bool.false_eq_true, ↓reduceIte]
              refine ⟨fun r d hrd => ?_, fun e => by cases e⟩
              cases hrd
              refine ⟨a1, a2, fun j y e' hj hy hab' hd' hle => ?_⟩
              rcases hj with hj | rfl
              · exact a3 j y e' hj hy hab' hd' hle
              · rw [uniq y e' hy hd']; grind
    · simp only [↓reduceIte]
      exact keep (fun y e hy hab' => by rw [hx] at hy; cases hy; rw [hab] at hab'; cases hab')

theorem ndGood_fold (S : UState F) (T : F) : ∀ (l : List Nat) (acc : Option (Nat × F)) (D : Nat → Prop),
    NdGood S T acc D → NdGood S T (l.foldl (ndStep S T) acc) (fun j => D j ∨ j ∈ l)
  | [], acc, D, h => by
    refine ⟨fun r d e => ?_, fun e => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := h.1 r d e
      exact ⟨a1, a2, fun j y e' hj => by rcases hj with hj | hj; exact a3 j y e' hj; cases hj⟩
    · intro j y e' hj; rcases hj with hj | hj; exact h.2 e j y e' hj; cases hj
  | i :: l, acc, D, h => by
    have := ndGood_fold S T l _ _ (ndGood_step S T acc D i h)
    simp only [List.foldl_cons]
    refine ⟨fun r d e => ?_, fun e => ?_⟩
    · obtain ⟨a1, a2, a3⟩ := this.1 r d e
      exact ⟨a1, a2, fun j y e' hj => a3 j y e' (by rcases hj with hj | hj; exact Or.inl (Or.inl hj); rcases List.mem_cons.mp hj with rfl | hj; exact Or.inl (Or.inr rfl); exact Or.inr hj)⟩
    · intro j y e' hj; exact this.2 e j y e' (by rcases hj with hj | hj; exact Or.inl (Or.inl hj); rcases List.mem_cons.mp hj with rfl | hj; exact Or.inl (Or.inr rfl); exact Or.inr hj)

/-- **The run that `nextDue` returns is the earliest** (sec-runtransition step 6, sec-startrun
    step 10): it is not aborted and due at `d` ≤ `T`, and every run that is not aborted is due at
    or after `d`. -/
theorem nextDue_min (S : UState F) (T : F) {r : Nat} {d : F} (h : nextDue S T = some (r, d)) :
    d ≤ T ∧ (∃ x, S.runs[r]? = some x ∧ x.aborted = false ∧ Due x d) ∧
    ∀ (i : Nat) (y : URun F) (e : F), S.runs[i]? = some y → y.aborted = false → Due y e → d ≤ e := by
  rw [nextDue_eq] at h
  have g := ndGood_fold S T (List.range S.runs.length) none (fun _ => False)
    ⟨fun r d e => (by cases e), fun _ i _ _ hi => absurd hi id⟩
  obtain ⟨a1, a2, a3⟩ := g.1 r d h
  refine ⟨a1, a2, fun i y e hy hab hd => ?_⟩
  have hi : i ∈ List.range S.runs.length := List.mem_range.mpr (List.getElem?_eq_some_iff.mp hy).1
  by_cases hle : e ≤ T
  · exact a3 i y e (Or.inr hi) hy hab hd hle
  · grind

/-- Advancing the clock, and the lower bound to a time at or before every due time and the new
    clock, keeps the invariant. -/
theorem TIL.advance {S S' : UState F} {lo lo' : F} (I : TIL C S lo) (hm : S'.mgrs = S.mgrs) (hr : S'.runs = S.runs)
    (hle : S.now ≤ S'.now) (hlo : lo' ≤ S'.now)
    (hd : ∀ (r : Nat) (x : URun F) (e : F), S.runs[r]? = some x → x.aborted = false → Due x e → lo' ≤ e) :
    TIL C S' lo' := by
  refine ⟨?_, ?_, ?_, hlo, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r x c hx hc; rw [hr] at hx; exact I.cpl r x c hx hc
  · intro m y r hy hq; rw [hm] at hy; rw [hr]; exact I.mi m y r hy hq
  · intro m y r hy hq; rw [hm] at hy; rw [hr]; exact I.mo m y r hy hq
  · intro r x a hx ha hp; rw [hr] at hx; exact hd r x a hx ha (Or.inl hp)
  · intro r x tm hx ha hp; rw [hr] at hx; exact hd r x _ hx ha (Or.inr ⟨tm, hp, rfl⟩)
  · intro r x tm hx hp
    rw [hr] at hx
    obtain ⟨a1, a2, a3, a4⟩ := I.tm r x tm hx hp
    exact ⟨a1, by grind, a3, fun c hc => by rw [hr]; exact a4 c hc⟩
  · intro r x m hx hmm; rw [hr] at hx; rw [hm]; exact I.rel r x m hx hmm
  · intro r x c hx hc; rw [hr] at hx ⊢; exact I.cpm r x c hx hc
  · intro m y i hy hq; rw [hm] at hy; rw [hr]; exact I.mil m y i hy hq
  · intro m y i hy hq; rw [hm] at hy; rw [hr]; exact I.mol m y i hy hq

/-- A run that is not aborted is due at or after the lower bound. -/
theorem TIL.due_ge {S : UState F} {lo : F} (I : TIL C S lo) {r : Nat} {x : URun F} {e : F}
    (hx : S.runs[r]? = some x) (hab : x.aborted = false) (hd : Due x e) : lo ≤ e := by
  rcases hd with hp | ⟨tm, hp, he⟩
  · exact I.wn r x e hx hab hp
  · rw [← he]; exact I.pn r x tm hx hab hp

/-- Moving the clock forward keeps the invariant with the same lower bound. -/
theorem TIL.raise {S S' : UState F} {lo : F} (I : TIL C S lo) (hm : S'.mgrs = S.mgrs) (hr : S'.runs = S.runs)
    (hle : S.now ≤ S'.now) : TIL C S' lo :=
  I.advance hm hr hle (Std.le_trans I.lon hle) (fun _ _ _ hx hab hd => I.due_ge hx hab hd)

/-- One step of `settle` keeps the invariant and moves the clock to the due time. -/
theorem ti_settleStep (hC : CfgOK C) (S : UState F) (T : F) (r : Nat) (d : F) (hn : nextDue S T = some (r, d))
    (b : Bool) (I : TI C S) :
    let S1 : UState F := { S with now := d, dues := S.dues ++ [(r, d, b)] }
    let S2 := match S1.run? r with
      | some x => match x.phase with
        | .wait _ => startRun C S1 r
        | _ => finishRun C S1 r
      | none => S1
    TI C (sweep S2) ∧ (sweep S2).now = d ∧ S.now ≤ d ∧ d ≤ T := by
  intro S1 S2
  obtain ⟨hdT, ⟨x, hx, hab, hdx⟩, hmin⟩ := nextDue_min S T hn
  have hle : S.now ≤ d := I.due_ge hx hab hdx
  have I1 : TI C S1 := I.advance rfl rfl hle (Std.le_refl _) (fun i y e hy hab hd => hmin i y e hy hab hd)
  have hx1 : S1.run? r = some x := hx
  have hr1 : ∀ y, S1.runs[r]? = some y → y.aborted = false := by
    intro y hy; have : S.runs[r]? = some y := hy; rw [hx] at this; cases this; exact hab
  have k : TK C S1 S2 := by
    show TK C S1 (match S1.run? r with
      | some x => match x.phase with
        | .wait _ => startRun C S1 r
        | _ => finishRun C S1 r
      | none => S1)
    rw [hx1]
    simp only
    split
    · exact tk_startRun hC S1 r hr1
    · exact tk_finishRun S1 r hr1
  have k2 := k.trans (tk_sweep (C := C) S2)
  exact ⟨k2.ti I1, k2.1, hle, hdT⟩

/-- **`settle` keeps the invariant** and its clock stays between the current time and `T`. -/
theorem ti_settle (hC : CfgOK C) (T : F) : ∀ (fuel : Nat) (S : UState F), TI C S → S.now ≤ T →
    TI C (settle C S T fuel) ∧ S.now ≤ (settle C S T fuel).now ∧ (settle C S T fuel).now ≤ T
  | 0, S, I, h => by simp only [settle]; exact ⟨I, by grind, h⟩
  | fuel + 1, S, I, h => by
    simp only [settle]
    split
    · exact ⟨I, by grind, h⟩
    · rename_i r d hn
      have IH : ∀ X : UState F, TI C X ∧ X.now = d ∧ S.now ≤ d ∧ d ≤ T →
          TI C (settle C X T fuel) ∧ S.now ≤ (settle C X T fuel).now ∧ (settle C X T fuel).now ≤ T := by
        intro X ⟨IX, hX, h1, h2⟩
        obtain ⟨b1, b2, b3⟩ := ti_settle hC T fuel X IX (by rw [hX]; exact h2)
        exact ⟨b1, by rw [hX] at b2; grind, b3⟩
      exact IH _ (ti_settleStep hC S T r d hn _ I)

theorem mu_lt_fuel (S : UState F) : mu S < fuelOf S := by
  have := mu_le_len S; unfold fuelOf; omega

/-- `settleF` keeps the invariant with the lower bound of the state before the frame, and its
    clock is at most `T` (sec-runtransition step 6.a.iii, sec-startrun, sec-finishrun). -/
theorem ti_settleF (hC : CfgOK C) (T : F) : ∀ (fuel : Nat) (S : UState F) {lo : F}, TIL C S lo → S.now ≤ T →
    TIL C (settleF C S T fuel) lo ∧ (settleF C S T fuel).now ≤ T
  | 0, S, lo, I, h => by simp only [settleF]; exact ⟨I, h⟩
  | fuel + 1, S, lo, I, h => by
    simp only [settleF]
    split
    · exact ⟨I, h⟩
    · rename_i r d hn
      obtain ⟨-, ⟨x, hx, hab, -⟩, -⟩ := nextDue_min S T hn
      have I1 : TIL C ({ S with now := T, dues := S.dues ++ [(r, T, cpPlays S r)] } : UState F) lo :=
        I.raise rfl rfl h
      generalize hS1 : ({ S with now := T, dues := S.dues ++ [(r, T, cpPlays S r)] } : UState F) = S1 at I1
      have hx1 : S1.runs[r]? = some x := by rw [← hS1]; exact hx
      have hn1 : S1.now = T := by rw [← hS1]
      have hr1 : ∀ y, S1.runs[r]? = some y → y.aborted = false := by
        intro y hy; rw [hx1] at hy; cases hy; exact hab
      have k : TK C S1 (stepAt C S1 r) := by
        unfold stepAt
        simp only [UState.run?, hx1]
        split
        · exact tk_startRun hC S1 r hr1
        · exact tk_finishRun S1 r hr1
      have k2 := k.trans (tk_sweep (C := C) (stepAt C S1 r))
      exact ti_settleF hC T fuel _ (k2.2 I1) (by rw [k2.1, hn1]; exact Std.le_refl _)

/-- **An animation frame at a time `T` at or after the clock keeps the invariant** and sets the
    clock to `T` (sec-runtransition step 6.a.iii, sec-startrun steps 7, 8 and 10, sec-finishrun,
    transition.run.tick): inside the frame the runs are processed at `T`, with the clock before the
    frame as the lower bound of the due times; after it nothing is due at or before `T`. -/
theorem ti_frameF (hC : CfgOK C) (S : UState F) (T : F) (I : TI C S) (h : S.now ≤ T) :
    TI C (frameF C S T) ∧ (frameF C S T).now = T := by
  have h1 := ti_settleF hC T (fuelOf S) S I h
  have h2 := (settleF_done C T (fuelOf S) S (mu_lt_fuelOf S)).1
  unfold frameF tickRuns
  generalize settleF C S T (fuelOf S) = S1 at h1 h2
  have I1 : TI C ({ S1 with now := T } : UState F) := by
    refine h1.1.advance rfl rfl h1.2 (Std.le_refl _) (fun i y e hy hab hd => ?_)
    obtain ⟨n1, n2⟩ := nextDue_none S1 T h2 i y hy hab
    rcases hd with hp | ⟨tm, hp, he⟩
    · have := n1 e hp; grind
    · have := n2 tm hp; rw [← he]; grind
  refine ⟨(tk_foldl (C := C) _ (fun S r => ?_) _ _).ti I1, (tk_foldl (C := C) _ (fun S r => ?_) _ _).1⟩ <;>
  · split
    · split
      · split
        · exact tk_addLog _ _ _
        · exact TK.refl _
      · exact TK.refl _
    · exact TK.refl _

/-- Ending a step of the client keeps the invariant and the clock. -/
theorem ti_finish (hC : CfgOK C) (S : UState F) (I : TI C S) : TI C (finish C S) ∧ (finish C S).now = S.now := by
  unfold MotionU.finish
  have k := (tk_failCheck (C := C) S).trans (tk_sweep (failCheck S))
  have I1 := k.ti I
  have h := ti_settle hC (sweep (failCheck S)).now (fuelOf (sweep (failCheck S))) _ I1 (by grind)
  refine ⟨h.1, ?_⟩
  have := h.2.1; have := h.2.2; rw [← k.1]; grind

/-! ## The steps of the client (sec-flush, mount, transition.intro.async) -/

/-- Showing `later` content keeps the invariant (transition.intro.async). -/
theorem tk_resolveL (hC : CfgOK C) : ∀ (ns : List UNode) (is : List INode) (S : UState F), TK C S (resolveL C S ns is).1
  | [], is, S => by rw [resolveL.eq_1]; exact TK.refl _
  | n :: ns, [], S => by rw [resolveL.eq_5]; exact TK.refl _
  | .el id dirs an td kidsT :: restT, .el iid ms kids :: rest, S => by
    rw [resolveL.eq_2]
    exact (tk_resolveL hC kidsT kids S).trans (tk_resolveL hC restT rest _)
  | .later kidsT :: restT, .slot sc [] :: rest, S => by
    rw [resolveL.eq_3]
    have hie : ∀ (X : UState F) (b : Bool), TK C X ({ X with ie := b } : UState F) :=
      fun X b => TK.of_eq rfl rfl rfl
    exact ((hie S _).trans ((tk_instL _ _ _ _).trans ((hie _ _).trans (tk_intros hC _ _)))).trans
      (tk_resolveL hC restT rest _)
  | .later kidsT :: restT, .slot sc (u :: us) :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .later kidsT :: restT, .el iid ms kids :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .el id dirs an td kidsT :: restT, .slot sc us :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .ifb id v kidsT :: restT, i :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .keyb id v kidsT :: restT, i :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .each id v kidsT :: restT, i :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .dyn id v dirs td kidsT :: restT, i :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S
  | .nested :: restT, i :: rest, S => by
    rw [resolveL.eq_4 _ _ _ _ _ _ (by intros; simp_all) (by intros; simp_all)]
    exact tk_resolveL hC restT rest S

/-- The state at the start of `mount` has no run. -/
theorem ti_init (env0 : List (Nat × Val)) (intro : Bool) :
    TI C (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [], [], []⟩ : UState F) := by
  refine ⟨?_, ?_, ?_, Std.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp_all

theorem ti_mount (hC : CfgOK C) (env0 : List (Nat × Val)) (intro : Bool) :
    TI C (mount C env0 intro) ∧ (mount C env0 intro).now = 0 := by
  unfold MotionU.mount
  simp only
  have key : ∀ X : UState F, TK C (⟨0, env0, [], intro, intro, [], [], [], [], [], [], [], [], [], [], false, 0, [], [],
      [], []⟩ : UState F) X → TI C (finish C X) ∧ (finish C X).now = 0 := fun X k =>
    have h := ti_finish hC X (k.ti (ti_init env0 intro))
    ⟨h.1, by rw [h.2, k.1]⟩
  apply key
  refine TK.trans (tk_instL _ none [] C.prog) ?_
  refine TK.trans ?_ (tk_intros hC _ _)
  exact TK.of_eq rfl rfl rfl

theorem ti_flush (hC : CfgOK C) (S : UState F) (writes : List (Nat × Val)) (I : TI C S) :
    TI C (flush C S writes) ∧ (flush C S writes).now = S.now := by
  unfold MotionU.flush
  simp only
  split
  · exact ⟨I.of_eq rfl rfl rfl, rfl⟩
  · have key : ∀ S' : UState F, S'.now = S.now → S'.runs = S.runs → S'.mgrs = S.mgrs →
        TI C (finish C ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F)) ∧
        (finish C ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } :
          UState F)).now = S.now := by
      intro S' hn hr hm
      have k : TK C S' ({ (updL C S' [] C.prog S'.tree).1 with tree := (updL C S' [] C.prog S'.tree).2 } : UState F) :=
        (tk_updL hC _ _ _ _).trans (TK.of_eq rfl rfl rfl)
      have h := ti_finish hC _ (k.ti ((TK.of_eq (C := C) hn hm hr).ti I))
      exact ⟨h.1, by rw [h.2, k.1, hn]⟩
    exact key _ rfl rfl rfl

theorem ti_resolve (hC : CfgOK C) (S : UState F) (I : TI C S) :
    TI C (resolve C S) ∧ (resolve C S).now = S.now := by
  unfold MotionU.resolve
  split
  · exact ⟨I, rfl⟩
  · simp only
    have k : TK C S ({ (resolveL C S C.prog S.tree).1 with tree := (resolveL C S C.prog S.tree).2 } : UState F) :=
      (tk_resolveL (C := C) hC C.prog S.tree S).trans (TK.of_eq rfl rfl rfl)
    have := ti_finish hC _ (k.ti I)
    exact ⟨this.1, by rw [this.2, k.1]⟩

/-! ## The reachable states with a clock that does not go back -/

/-- The states that `mount`, flushes, the resolution of `later` content and animation frames
    (`frameF`: the due runs are processed at the time of the frame) reach when the time of each
    frame is at or after the clock (`requestAnimationFrame` gives nondecreasing times,
    transition.run.tick). -/
inductive MReach (C : UCtx F) : UState F → Prop where
  | mount (env0 : List (Nat × Val)) (intro : Bool) : MReach C (mount C env0 intro)
  | flush {S : UState F} (writes : List (Nat × Val)) : MReach C S → MReach C (flush C S writes)
  | frame {S : UState F} (T : F) : MReach C S → S.now ≤ T → MReach C (frameF C S T)
  | resolve {S : UState F} : MReach C S → MReach C (resolve C S)

theorem MReach.freach {S : UState F} (h : MReach C S) : FReach C S := by
  induction h with
  | mount env0 intro => exact .mount env0 intro
  | flush writes _ ih => exact .flush writes ih
  | frame T _ _ ih => exact .frame T ih
  | resolve _ ih => exact .resolve ih

/-- **The timing invariant holds on every reachable state** when delays and durations are not
    negative (sec-startrun, sec-transition-reversal). -/
theorem mreach_ti (hC : CfgOK C) {S : UState F} (h : MReach C S) : TI C S := by
  induction h with
  | mount env0 intro => exact (ti_mount hC env0 intro).1
  | flush writes _ ih => exact (ti_flush hC _ writes ih).1
  | frame T _ hT ih => exact (ti_frameF hC _ T ih hT).1
  | resolve _ ih => exact (ti_resolve hC _ ih).1

end Rows091321
end MotionU
end SvelteRender
