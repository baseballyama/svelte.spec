/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the hypotheses of the theorems can be satisfied (sec-legacy-spring, sec-legacy-tweened).
-/
import SvelteStdlib.Pkg21StdlibMotion11Class
import SvelteStdlib.Pkg21StdlibMotion11Command
import SvelteStdlib.Pkg21StdlibMotion09Examples

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js)
open Pkg21StdlibMotion09 (exN)

/-- An options object with one property. (sec-legacy-spring) -/
def exOpt (name : String) (v : Val) : Props := fun k => if k = name then v else .undef

/-- No options. (sec-legacy-spring) -/
def exNone : Props := fun _ => .undef

/-- The state after a program that does not throw. (sec-legacy-spring) -/
def after (w : St) (ops : List Op) : St := (run Pkg21StdlibMotion07.tableJs w ops).getD w

theorem run_after {w : St} {ops : List Op} (h : (run Pkg21StdlibMotion07.tableJs w ops).isSome = true) :
    run Pkg21StdlibMotion07.tableJs w ops = some (after w ops) := by
  unfold after; cases e : run _ w ops with
  | none => rw [e] at h; cases h
  | some x => rfl

/-- `spring(0)`. (sec-legacy-spring) -/
def exSpring : St := construct (.num (exN 0)) exNone

/-- A subscriber, a `set(10)` and one frame: the store is moving. (sec-legacy-spring) -/
def exMoving : St := after exSpring [.subscribe, .set (exN 0) (.num (exN 10)) exNone, .frame (exN 16)]

theorem exMoving_reach : Reach Pkg21StdlibMotion07.tableJs exMoving := ⟨_, _, _, run_after (by decide +kernel)⟩

/-- lib.motion.legacy.spring.step, .params, .store: a store that moves, that nothing is stopping, whose next frame does not throw, with a subscriber that got
    two values. -/
example : exMoving.moving = true ∧ exMoving.cancel = false ∧ (step Pkg21StdlibMotion07.tableJs exMoving (.frame (exN 32))).isSome = true ∧
    (exMoving.out.got 0).length = 2 := by decide +kernel

/-- lib.motion.legacy.spring.set-options: a value that is not nullish, and the default `stiffness`. -/
example : exSpring.val.nullish = false ∧ atLeastOne (Pkg21StdlibMotion07.tableJs.num exSpring.k) = false ∧ exOpt "instant" (.bool true) "hard" = .undef ∧
    exOpt "instant" (.bool true) "soft" = .undef := ⟨by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- lib.motion.legacy.spring.immediate: each of the three conditions, and a movement that is stopped. -/
example : (construct .null exNone).val.nullish = true ∧ (exOpt "hard" (.bool true) "hard").truthy = true ∧
    (let w := construct (.num (exN 0)) fun k => if k = "stiffness" ∨ k = "damping" then .num (exN 1) else .undef
     atLeastOne (Pkg21StdlibMotion07.tableJs.num w.k) = true ∧ atLeastOne (Pkg21StdlibMotion07.tableJs.num w.c) = true) ∧
    (set Pkg21StdlibMotion07.tableJs exMoving (exN 20) (.num (exN 1)) (exOpt "hard" (.bool true))).stopping = true := by decide +kernel

/-- lib.motion.legacy.spring.soft: a moving store, a `set` with `soft`, and two frames, after which the store still moves. -/
example : immediate Pkg21StdlibMotion07.tableJs exMoving (exOpt "soft" (.bool true)) = false ∧ (exOpt "soft" (.bool true) "soft").truthy = true ∧
    (let w := set Pkg21StdlibMotion07.tableJs exMoving (exN 20) (.num (exN 50)) (exOpt "soft" (.bool true))
     let ops := [Op.frame (exN 32), .frame (exN 48)]
     (run Pkg21StdlibMotion07.tableJs w ops).isSome = true ∧ (after w ops).moving = true ∧ (after w ops).cancel = false ∧
      movingFrames Pkg21StdlibMotion07.tableJs w ops = 2) := by decide +kernel

/-- lib.motion.legacy.spring.promise and .update: a `set` on a moving store, whose promise is pending while it moves; with a large `precision` it settles in
    the next frame. -/
example : immediate Pkg21StdlibMotion07.tableJs exMoving exNone = false ∧ exMoving.stopping = false ∧
    (let w := set Pkg21StdlibMotion07.tableJs exMoving (exN 20) (.num (exN 50)) exNone
     let ops := [Op.assign .precision (.num (exN 1000)), .frame (exN 32)]
     (∀ op ∈ ops, op.other = true) ∧ (run Pkg21StdlibMotion07.tableJs w ops).isSome = true ∧ (after w ops).moving = false ∧
      (after w (ops ++ [.micro])).proms = [.pending, .fulfilled]) := by decide +kernel

/-- `spring_like_class`: the default `stiffness` and `damping`, and a program that does not throw. -/
example : Pkg21StdlibMotion07.clamp (litD 15 2) (litD 0 0) (litD 1 0) = litD 15 2 ∧ Pkg21StdlibMotion07.clamp (litD 8 1) (litD 0 0) (litD 1 0) = litD 8 1 ∧
    (atLeastOne (litD 15 2) && atLeastOne (litD 8 1)) = false ∧
    (run Pkg21StdlibMotion07.tableJs (construct (.num (exN 0)) (numbers (litD 15 2) (litD 8 1) (litD 1 2)))
      ([Common.set (exN 0) (.num (exN 10)), .frame (exN 16), .micro].map Common.store)).isSome = true := by decide +kernel

end Pkg21StdlibMotion11

namespace Pkg21StdlibMotion11Tweened

open Pkg21StdlibMotion01
open Pkg21StdlibMotion09 (Val exN exOpts callsOf)

/-- `tweened(0, { duration: 100 })`. (sec-legacy-tweened) -/
def exTweened : St := construct (.num (exN 0)) [("duration", .num (exN 100))]

/-- The state after a program that does not throw. (sec-legacy-tweened) -/
def after (w : St) (ops : List Op) : St := (run w ops).getD w

theorem run_after {w : St} {ops : List Op} (h : (run w ops).isSome = true) : run w ops = some (after w ops) := by
  unfold after; cases e : run w ops with
  | none => rw [e] at h; cases h
  | some x => rfl

/-- A subscriber, and a movement from 0 to 100 that has run for 10 ms. (sec-legacy-tweened) -/
def exW : St := after exTweened [.subscribe, .set (exN 0) (.num (exN 100)) [], .frame (exN 10) [0]]

theorem exW_reach : Reach exW := ⟨_, _, _, run_after (by decide +kernel)⟩

/-- The state before the first frame of a second movement, with a delay, and the one after it. (sec-legacy-tweened) -/
def exH : St := after (set exW (exN 10) (.num (exN 200)) exOpts) [.frame (exN 20) [0, 1]]
/-- The state after that frame. (sec-legacy-tweened) -/
def exH' : St := after exH [.frame (exN 40) [0, 1]]

/-- lib.motion.legacy.tweened.frames and .promise: a `FirstFrame` with an earlier movement that runs, a frame during the delay, a duration function and an
    `interpolate` function. -/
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
    intro j u hu _ hj
    have hl : exH.tasks.length = 2 := by decide +kernel
    have hk : exW.tasks.length = 1 := by decide +kernel
    have := (List.getElem?_eq_some_iff.1 (show exH.tasks[j]? = some u from hu)).1
    omega
  frame := by
    have : run exH [.frame (exN 40) [0, 1]] = some exH' := run_after (by decide +kernel)
    obtain ⟨w1, x, h1, h2⟩ := run_cons this
    cases h2
    simp only [step, Option.map_eq_some_iff] at h1
    obtain ⟨w2, h1, q⟩ := h1
    cases q; exact h1

/-- lib.motion.legacy.tweened.promise: in that frame the earlier movement stops, and its promise is pending. -/
example : (exH.tasks[0]?).map (·.promise) = some .pending ∧ (exH'.tasks[0]?).map (fun t => (t.active, t.promise)) = some (false, .pending) ∧
    exH'.obj.mine = [1] := by decide +kernel

/-- lib.motion.legacy.tweened.immediate: both conditions; and with a duration of 0, a running movement, whose promise is pending, is stopped. -/
example : immediate (construct .null []) [] = true ∧ immediate exW [("duration", .num (exN 0))] = true ∧ exW.obj.val.nullish = false ∧
    promise exW 0 = some .pending ∧ exW.obj.mine = [0] := by decide +kernel

/-- lib.motion.legacy.tweened.promise: a movement that ends, whose promise is then fulfilled. -/
example : immediate exTweened [] = false ∧
    (let w := set exTweened (exN 0) (.num (exN 100)) []
     let h := after w [.frame (exN 10) [0], .frame (exN 101) [0]]
     (run w [.frame (exN 10) [0], .frame (exN 101) [0]]).isSome = true ∧ promise h 0 = some .fulfilled) := by decide +kernel

/-- lib.motion.legacy.tweened.store and .update: the subscriber has got two values, and a program without `set` after a `set`. -/
example : (exW.obj.out.got 0).length = 2 ∧ (∀ op ∈ [Op.frame (exN 20) [0, 1]], op.other = true) := by decide +kernel

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
