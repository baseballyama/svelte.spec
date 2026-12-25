/-
  Annex D.6 (SvelteRender), area render-motion: the timing of one transition run on the fake
  clock (sec-transition-run): the configuration with its defaults (sec-transition-configuration),
  StartRun (sec-startrun), FinishRun (sec-finishrun), RunProgress (sec-runprogress), the keyframes
  of TransitionKeyframes (sec-transitionkeyframes) and reversal (sec-transition-reversal).

  Numbers (times in milliseconds of the fake clock, progress) are elements of an ordered field `F`
  (the executable uses `Rat`); IEEE 754 rounding is not modelled. The easing function and the
  `css` and `tick` functions of a configuration are user JavaScript: they are parameters, and the
  theorems state the hypotheses they need (for example `easing 0 = 0`).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion.
-/
import SvelteStdlib.Motion

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace Motion

open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F]

/-- Math.abs (used by step 4 of StartRun, sec-startrun). -/
def fabs (x : F) : F := if x < 0 then -x else x

theorem fabs_nonneg (x : F) : 0 ≤ fabs x := by
  simp only [fabs]; split <;> grind

theorem fabs_of_nonneg (x : F) (h : 0 ≤ x) : fabs x = x := by
  simp only [fabs]; split <;> grind

theorem fabs_of_nonpos (x : F) (h : x ≤ 0) : fabs x = -x := by
  simp only [fabs]; split <;> grind

/-- A transition configuration after its defaults (sec-transition-configuration,
    transition.config.defaults): `delay` and `duration` default to 0, `easing` to the identity,
    and `css` and `tick` are present or absent (only their presence matters to the timing;
    their values are the parameters of the observations). A configuration that is `undefined`,
    `null` or has none of the properties is `Config.none`. -/
structure Config (F : Type) where
  delay : F
  duration : F
  easing : F → F
  css : Bool
  tick : Bool

/-- The configuration of transition.config.defaults. -/
def Config.none : Config F := ⟨0, 0, fun t => t, false, false⟩

/-- Step 5 of RunTransition (sec-runtransition): a run starts synchronously when neither
    `duration` nor `delay` is truthy (transition.run.zero). -/
def Config.immediate (c : Config F) : Bool := c.duration == 0 && c.delay == 0

/-- The timing of a run from StartRun on (sec-startrun steps 3, 4 and 8): it starts at clock time
    `start` from progress `t1` towards `target` (1 for an intro or an animation, 0 for an outro)
    and lasts `dur` = `duration` × |`target` − `t1`|. -/
structure Timing (F : Type) where
  t1 : F
  target : F
  start : F
  dur : F
  easing : F → F

/-- Δ of StartRun step 4 (sec-startrun): the target minus `t1`. -/
def Timing.delta (tm : Timing F) : F := tm.target - tm.t1

/-- The clock time at which the run finishes (sec-startrun step 10). -/
def Timing.endsAt (tm : Timing F) : F := tm.start + tm.dur

/-- StartRun steps 3 and 4 (sec-startrun): the timing of a run of configuration `c` started at
    clock time `s` from progress `t1` (the progress of its counterpart, or 1 − `target`). -/
def startTiming (c : Config F) (target t1 s : F) : Timing F :=
  { t1, target, start := s, dur := c.duration * fabs (target - t1), easing := c.easing }

/-- RunProgress of a started run at clock time `T` ≥ start (sec-runprogress): step 8 of StartRun
    while the run plays, and step 1 of FinishRun (the target) once it has finished. -/
def Timing.progress (tm : Timing F) (T : F) : F :=
  if T < tm.endsAt then tm.t1 + tm.delta * tm.easing ((T - tm.start) / tm.dur) else tm.target

/-- The duration of a run is `duration` × |Δ| (sec-startrun step 4). -/
theorem startTiming_dur (c : Config F) (target t1 s : F) :
    (startTiming c target t1 s).dur = c.duration * fabs (target - t1) := rfl

/-- **A run starts where its counterpart is** (sec-startrun steps 3 and 8,
    sec-transition-reversal): at its start time, the progress of a run that plays is `t1`, the
    progress that RunProgress gave for the run it replaces. -/
theorem progress_start (c : Config F) (target t1 s : F) (h0 : c.easing 0 = 0)
    (hd : 0 < (startTiming c target t1 s).dur) :
    (startTiming c target t1 s).progress s = t1 := by
  simp only [startTiming] at hd ⊢
  have hlt : s < s + c.duration * fabs (target - t1) := by grind
  simp only [Timing.progress, Timing.endsAt, hlt, ite_true]
  have hz : (s - s) / (c.duration * fabs (target - t1)) = 0 := by grind
  rw [hz, h0]; simp only [Timing.delta]; grind

/-- **A run ends at its target** (sec-finishrun step 1, transition.run.tick): from the time at
    which it finishes, the progress of a run is its target. -/
theorem progress_end (tm : Timing F) (T : F) (h : tm.endsAt ≤ T) : tm.progress T = tm.target := by
  have : ¬ T < tm.endsAt := by grind
  simp only [Timing.progress, this, ite_false]

/-- **Continuity at the end** (transition.run.tick, transition.run.easing): with an easing
    function that maps 1 to 1, the progress of step 8 of StartRun at the end of the run is its
    target, so FinishRun does not make the progress jump. -/
theorem progress_continuous_end (tm : Timing F) (h1 : tm.easing 1 = 1) (hd : 0 < tm.dur) :
    tm.t1 + tm.delta * tm.easing ((tm.endsAt - tm.start) / tm.dur) = tm.target := by
  have : (tm.endsAt - tm.start) / tm.dur = 1 := by simp only [Timing.endsAt]; grind
  rw [this, h1]; simp only [Timing.delta]; grind

/-- **Reversal: an outro that replaces an intro** (transition.reverse.intro-to-outro): started
    at progress `p`, it lasts `duration` × |p|, also when an easing function takes `p` out of
    [0, 1]. -/
theorem reverse_intro_to_outro_dur (c : Config F) (p s : F) :
    (startTiming c 0 p s).dur = c.duration * fabs p := by
  have h : fabs ((0 : F) - p) = fabs p := by simp only [fabs]; grind
  simp only [startTiming]; rw [h]

/-- **Reversal: an intro that replaces an outro** (transition.reverse.outro-to-intro): started at
    progress `p`, it lasts `duration` × |1 − p|. -/
theorem reverse_outro_to_intro_dur (c : Config F) (p s : F) :
    (startTiming c 1 p s).dur = c.duration * fabs (1 - p) := by
  simp only [startTiming]

/-- **Reversal keeps the speed** (sec-transition-reversal): with the linear easing, a run moves
    the progress by 1/`duration` per millisecond, wherever it starts, so a reversed run
    retraces the progress at the speed of a full run: for an intro from `t1` < 1, the progress
    at time `T` in its run is `t1` + (`T` − start)/`duration`. -/
theorem linear_intro_speed (c : Config F) (t1 s T : F) (hlin : c.easing = fun t => t)
    (hdur : 0 < c.duration) (ht1 : t1 < 1) (hT : T < (startTiming c 1 t1 s).endsAt) :
    (startTiming c 1 t1 s).progress T = t1 + (T - s) / c.duration := by
  simp only [Timing.progress, hT, ite_true]
  simp only [startTiming, Timing.delta, hlin]
  rw [fabs_of_nonneg _ (by grind)]
  have hne : (1 : F) - t1 ≠ 0 := by grind
  have hne2 : c.duration ≠ 0 := by grind
  grind

/-- The same for an outro from `t1` > 0 (sec-transition-reversal). -/
theorem linear_outro_speed (c : Config F) (t1 s T : F) (hlin : c.easing = fun t => t)
    (hdur : 0 < c.duration) (ht1 : 0 < t1) (hT : T < (startTiming c 0 t1 s).endsAt) :
    (startTiming c 0 t1 s).progress T = t1 - (T - s) / c.duration := by
  simp only [Timing.progress, hT, ite_true]
  simp only [startTiming, Timing.delta, hlin]
  rw [fabs_of_nonpos _ (by grind)]
  have hne : t1 ≠ 0 := by grind
  have hne2 : c.duration ≠ 0 := by grind
  grind

/-- **Progress stays in [0, 1]** (sec-transitions-terms): when the easing function maps [0, 1]
    into [0, 1] (all functions of svelte/easing but the back and elastic families), the progress
    of a run that starts in [0, 1] stays in [0, 1] from its start on. -/
theorem progress_bounds (c : Config F) (target t1 s T : F) (htg : target = 0 ∨ target = 1)
    (h0 : 0 ≤ t1) (h1 : t1 ≤ 1) (hs : s ≤ T)
    (he : ∀ x : F, 0 ≤ x → x ≤ 1 → 0 ≤ c.easing x ∧ c.easing x ≤ 1) :
    0 ≤ (startTiming c target t1 s).progress T ∧ (startTiming c target t1 s).progress T ≤ 1 := by
  simp only [Timing.progress]
  split
  · rename_i hT
    simp only [Timing.endsAt, startTiming] at hT
    have hdpos : 0 < c.duration * fabs (target - t1) := by grind
    have hx0 : 0 ≤ (T - s) / (c.duration * fabs (target - t1)) := by
      rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg (by grind)
        (Field.IsOrdered.inv_nonneg_iff.mpr (by grind))
    have hx1 : (T - s) / (c.duration * fabs (target - t1)) ≤ 1 := by
      rw [Field.div_eq_mul_inv]
      apply Classical.byContradiction
      intro hn
      have hlt : 1 < (T - s) * (c.duration * fabs (target - t1))⁻¹ := by grind
      have := (Field.IsOrdered.lt_mul_inv_iff_mul_lt 1 (T - s) hdpos).mp hlt
      grind
    obtain ⟨e0, e1⟩ := he _ hx0 hx1
    simp only [startTiming, Timing.delta]
    generalize c.easing ((T - s) / (c.duration * fabs (target - t1))) = e at e0 e1
    rcases htg with rfl | rfl
    · have a : 0 ≤ t1 * e := OrderedRing.mul_nonneg h0 e0
      have b : 0 ≤ t1 * (1 - e) := OrderedRing.mul_nonneg h0 (by grind)
      constructor <;> grind
    · have a : 0 ≤ (1 - t1) * e := OrderedRing.mul_nonneg (by grind) e0
      have b : 0 ≤ (1 - t1) * (1 - e) := OrderedRing.mul_nonneg (by grind) (by grind)
      constructor <;> grind
  · simp only [startTiming]; rcases htg with rfl | rfl <;> grind

/-- A natural number as an element of `F` (the integers k and n of TransitionKeyframes, sec-transitionkeyframes). -/
def natF : Nat → F
  | 0 => 0
  | k + 1 => natF k + 1

theorem natF_nonneg : ∀ n : Nat, (0 : F) ≤ natF n
  | 0 => by simp only [natF]; grind
  | k + 1 => by have : (0 : F) ≤ natF k := natF_nonneg k; simp only [natF]; grind

theorem natF_pos (n : Nat) (h : 0 < n) : (0 : F) < natF n := by
  cases n with
  | zero => omega
  | succ k => have := natF_nonneg (F := F) k; simp only [natF]; grind

/-- TransitionKeyframes (sec-transitionkeyframes), as the progress values at which `css` is
    called: keyframe `k` of `n` is `t1` + Δ × easing(k / n). -/
def keyframeProgress (tm : Timing F) (n : Nat) : List F :=
  (List.range (n + 1)).map (fun k => tm.t1 + tm.delta * tm.easing (natF k / natF n))

/-- **The keyframes start at `t1` and end at the target** (sec-transitionkeyframes, NOTE): with
    an easing function that maps 0 to 0 and 1 to 1, `css` is called with `t1` first and with the
    target last. -/
theorem keyframes_first_last (tm : Timing F) (n : Nat) (hn : 0 < n) (h0 : tm.easing 0 = 0)
    (h1 : tm.easing 1 = 1) :
    (keyframeProgress tm n).head? = some tm.t1 ∧
      (keyframeProgress tm n).getLast? = some tm.target := by
  have hnz : (natF n : F) ≠ 0 := by have := natF_pos (F := F) n hn; grind
  constructor
  · simp only [keyframeProgress]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.head?_cons]
    have : (natF 0 : F) / natF n = 0 := by simp only [natF]; grind
    rw [this, h0]; grind
  · simp only [keyframeProgress, List.getLast?_map, List.range_succ, List.getLast?_append,
      List.getLast?_singleton, Option.some_or, Option.map_some]
    have : (natF n : F) / natF n = 1 := by grind
    rw [this, h1]; simp only [Timing.delta]; grind

/-- The number of keyframes of the reference, ⌈`d` / (1000/60)⌉ (sec-transitionkeyframes, NOTE;
    implementation-defined): `d` × 60 / 1000 rounded up, for `d` a natural number of
    milliseconds. -/
def refKeyframes (d : Nat) : Nat := (d * 60 + 999) / 1000

end Motion
end SvelteRender
