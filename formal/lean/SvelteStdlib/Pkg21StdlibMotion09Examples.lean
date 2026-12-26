/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-09: the hypotheses of the theorems can be satisfied (sec-tween-set, sec-frame-tasks).
-/
import SvelteStdlib.Pkg21StdlibMotion09Delay
import SvelteStdlib.Pkg21StdlibMotion09Command

namespace SvelteStdlib
namespace Pkg21StdlibMotion09

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)

/-- A Number of the examples. (sec-stdlib-motion-conventions) -/
def exN (n : Nat) : Dbl := litD n 0

/-- `new Tween(0, { duration: 100 })`. (sec-tween-constructor) -/
def exTween : St := construct (.num (exN 0)) [("duration", .num (exN 100))]

/-- Options with a delay, a duration function and an `interpolate` function. (sec-tween-options) -/
def exOpts : Props := [("delay", .num (exN 20)), ("duration", ((userFn "fifty").map OVal.fn).getD .undef), ("interpolate", ((userFn "triple").map OVal.fn).getD .undef)]

/-- The state after a program that does not throw. (sec-tween) -/
def after (w : St) (ops : List Op) : St := (run w ops).getD w

theorem run_after {w : St} {ops : List Op} (h : (run w ops).isSome = true) : run w ops = some (after w ops) := by
  unfold after; cases e : run w ops with
  | none => rw [e] at h; cases h
  | some x => rfl

/-- A movement from 0 to 100 that has run for 10 ms. (sec-tween-set) -/
def exW : St := after exTween [.set (exN 0) (.num (exN 100)) [], .frame (exN 10) [0]]

theorem exW_reach : Reach exW := ⟨_, _, _, run_after (by decide +kernel)⟩

/-- The state before the first frame of the second movement, and the one after it. (sec-tween-set) -/
def exH : St := after (set exW (exN 10) (.num (exN 200)) exOpts) [.frame (exN 20) [0, 1]]
/-- The state after that frame. (sec-tween-set) -/
def exH' : St := after exH [.frame (exN 40) [0, 1]]

/-- lib.motion.tween.frames, .duration-fn, .interpolate-option, .supersede: a `FirstFrame` with an earlier movement that runs, a delay, a frame during the
    delay, a duration function and an `interpolate` function. -/
theorem exFirst : FirstFrame exW (exN 10) (.num (exN 200)) exOpts [.frame (exN 20) [0, 1]] exH (exN 40) [0, 1] exH' where
  reach := exW_reach
  moves := by decide +kernel
  ran := run_after (by decide +kernel)
  before := by
    intro op h t l e
    rw [List.mem_singleton] at h; subst h; cases e
    decide +kernel
  active := by decide +kernel
  started := by decide +kernel
  called := by decide +kernel
  newest := by
    have hk : exW.tasks.length = 1 := by decide +kernel
    rw [hk]
    exact (alone_newest (inv_set exW_reach.inv (exN 10) (.num (exN 200)) exOpts) (k := 1) (by decide +kernel)
      (ops := [.frame (exN 20) [0, 1]]) (by decide +kernel) (run_after (by decide +kernel)) _).1
  frame := by
    have : run exH [.frame (exN 40) [0, 1]] = some exH' := run_after (by decide +kernel)
    obtain ⟨w1, x, h1, h2⟩ := run_cons this
    cases h2
    simp only [step, Option.map_eq_some_iff] at h1
    obtain ⟨w2, h1, h⟩ := h1
    cases h; exact h1

/-- The options of the example are functions. (lib.motion.tween.duration-fn, lib.motion.tween.interpolate-option) -/
example : (∃ f, (merge exW.obj.defaults exOpts).duration = .fn f) ∧ ∃ f, (merge exW.obj.defaults exOpts).interpolate = some (.fn f) := by
  rw [merge_eq]; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- lib.motion.tween.supersede, .end, .duration-zero: the promise of the first movement stays pending, that of the second is resolved in the frame after
    its duration, and that of a `set` with duration 0 at once. -/
example :
    let w := after exH' [.frame (exN 81) [0, 1]]
    let z := after exH' [.set (exN 60) (.num (exN 7)) [("duration", .num (exN 0)), ("delay", .num (exN 9))], .frame (exN 200) [0, 1]]
    promise exH 0 = some .pending ∧ promise w 0 = some .pending ∧ promise exH' 1 = some .pending ∧ promise w 1 = some .fulfilled ∧
    promise z 0 = some .pending ∧ promise z 1 = some .pending ∧ promise z 2 = some .fulfilled := by decide +kernel

/-- lib.motion.tween.duration-zero: -0 is 0 too, and `null` and a function that returns 0 are not the Number 0. -/
example : (OVal.num (.zero true)).isZero = true ∧ OVal.null.isZero = false ∧ (((userFn "zero").map OVal.fn).getD .undef).isZero = false := by
  decide +kernel

/-- lib.motion.tween.delay: a program without a `set` whose frames are in the delay, and in which neither state throws. -/
example :
    let ops := [Op.frame (exN 20) [0, 1], .read .current, .frame (exN 29) [1, 0]]
    immediate (merge exW.obj.defaults exOpts) exW.obj.cur = false ∧ (∀ op ∈ ops, op.isSet = false) ∧
    (run (set exW (exN 10) (.num (exN 200)) exOpts) ops).isSome = true ∧ (run exW ops).isSome = true := by decide +kernel

/-- The start time of the example is 30, after the frames of that program. (lib.motion.tween.delay) -/
example : Before (moved exW (exN 10) (.num (exN 200)) exOpts).start [Op.frame (exN 20) [0, 1], .read .current, .frame (exN 29) [1, 0]] := by
  intro op h t l e
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> cases e <;> decide +kernel

/-- lib.motion.tween.set-target: a program of `Quiet` with a further `set`. -/
example : Quiet exW [.set (exN 11) (.num (exN 5)) [], .assign .target (exN 12) (.num (exN 6)), .read .target] := by
  refine ⟨rfl, fun o h => by cases h; decide +kernel, fun r h => ⟨rfl, fun o h' => ?_, fun r' h' => ⟨rfl, fun o h => (by cases h), fun _ _ => trivial⟩⟩⟩
  cases h; cases h'; decide +kernel

/-- lib.motion.tween.options-merge: `undefined` in the options of `set` hides the constructor's value, and the default is taken. -/
example : chosen [("duration", .num (exN 100))] [("duration", .undef)] "duration" = .undef ∧
    chosen [("duration", .num (exN 100))] [] "duration" = .num (exN 100) := ⟨rfl, rfl⟩

/-- lib.motion.tween.defaults: the frame at 200 of a movement without options, half of its duration, and the one at 401. -/
example : (run (construct (.num (exN 0)) []) [.set (exN 0) (.num (exN 100)) [], .frame (exN 200) [0]]).isSome = true ∧
    (exN 200).lt ((exN 0).add (litD 0 0)) = false ∧ (litD 400 0).lt ((exN 401).sub ((exN 0).add (litD 0 0))) = true ∧
    ((exN 200).sub ((exN 0).add (litD 0 0))).div (litD 400 0) = litD 5 1 := by decide +kernel

/-- lib.motion.frame.next-frame, lib.motion.frame.abort: a host whose only callback counts its calls and stops at the third; a task that is aborted
    after one call has no other. -/
def exCb : Callback Nat Nat := fun _ _ s c => some ⟨s + 1, c + 1, [], decide (c < 2)⟩

example : LogOk (⟨0, [], []⟩ : Host Nat Nat) := fun _ h => by cases h

example :
    (hrun exCb ⟨0, [], []⟩ [.create 0, .frame (exN 1) [0], .abort 0, .frame (exN 2) [0]]).map (fun h => (h.obj, h.calls, h.tasks.map (·.promise))) =
      some (1, [(0, exN 1)], [.pending]) ∧
    (hrun exCb ⟨0, [], []⟩ [.create 0, .frame (exN 1) [0], .frame (exN 2) [0], .frame (exN 3) [0], .frame (exN 4) [0]]).map
      (fun h => (h.obj, h.tasks.map (·.promise))) = some (3, [.fulfilled]) := by decide +kernel

end Pkg21StdlibMotion09
end SvelteStdlib
