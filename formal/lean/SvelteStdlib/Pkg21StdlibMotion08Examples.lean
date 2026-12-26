/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: the hypotheses of the theorems can be satisfied, and the examples of the notes
  of sec-spring-requirements about Date objects.
-/
import SvelteStdlib.Pkg21StdlibMotion08Proofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Motion
open Pkg21StdlibMotion01 (Dbl litD)
open Pkg21StdlibMotion07 (Val Js Arg Fail Ctx St Task Slot settles stepD timeClip Inv)

/-- A host for the examples. -/
def exJ : Js := ⟨fun _ => .nan⟩

/-- `{ precision }`. -/
def exPrecision (precision : Nat) : Arg := .obj fun k => if k = "precision" then .num (litD precision 0) else .undef

/-- The state of `new Spring(v, options)` after `set(v')` at 0 and frames every 16 ms. -/
def exRun (v : Ref) (o : Arg) (v' : Ref) (n : Nat) : Option W :=
  (construct v o).map fun w => runW exJ w (.set (.zero false) v' .undef :: (List.range n).map fun i => .frame (.num ((16 * (i + 1) : Nat) : Rat)))

/-- A Date object of the program, `new Date(t)`. -/
def exDate (n : Nat) (t : Rat) : Ref := .date (.user n) (.num t)

/-- An Array with a Number and a Date object, and an object with a Number. -/
def exValue (n : Nat) (a b c : Rat) : Ref := .obj (.user n) [("x", .num (.num a)), ("y", .arr (.user (n + 1)) [.num (.num b), exDate (n + 2) c])]

/-- The values of the examples exist before the first frame and are well-formed, as `Reach` asks. -/
theorem ok_exValue (n : Nat) (a b c : Rat) : (exValue n a b c).old 0 ∧ (exValue n a b c).wf := by
  refine ⟨fun i hi => ?_, by simp [exValue, exDate, Ref.wf, wfO, wfL]⟩
  simp only [exValue, exDate, Ref.ids, idsO, idsL, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, false_or] at hi
  rcases hi with rfl | rfl | rfl <;> trivial

/-- lib.motion.spring.compound, .settle, .date: a state with a moving `Spring` over an object with an Array and a Date object is reachable, and its next
    frame, which has five components on the walk, does not throw and does not settle. -/
example : ∃ w, Reach exJ w ∧ w.moving = true ∧ (stepW exJ w (.frame (.num 16))).1.moving = true ∧
    (walk w.last w.cur w.tgt [.key "y", .idx 1]).isSome = true ∧ w.cur.container := by
  obtain ⟨w0, h0⟩ : ∃ w, construct (exValue 0 1 2 1000) .undef = some w := ⟨_, rfl⟩
  have hr : Reach exJ w0 := .new h0 (ok_exValue 0 1 2 1000)
  injection h0 with h0; subst h0
  refine ⟨_, hr.step (.set (.zero false) (exValue 3 5 90 2000) .undef) ⟨?_, (ok_exValue ..).2⟩, by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩
  exact (ok_exValue ..).1

/-- lib.motion.spring.settle: with a large precision the first frame settles; the Date object of the new `current` is the target's (number 5), and
    the Array and the object are new. -/
example : (exRun (exValue 0 1 2 1000) (exPrecision 100000) (exValue 3 5 90 2000) 1).map (fun w => (w.moving, w.cur.ids)) =
    some (false, [.made 0 [], .made 0 [.key "y"], .user 5]) := by decide +kernel

/-- lib.motion.spring.compound: with the precision 6 the property `x` settles in the first frame while the others move on. -/
example : (exRun (exValue 0 1 2 1000) (exPrecision 6) (exValue 3 5 90 2000) 1).map
      (fun w => (w.moving, (w.cur.at? [.key "x"]).bind Ref.number?, (w.cur.at? [.key "y", .idx 0]).bind Ref.number? == some (.num 90))) =
    some (true, some (.num 5), false) := by decide +kernel

/-- lib.motion.spring.date: from 1003 towards 1000 a Date object stops at 998, past the target, and does not settle (the example of the note). -/
example : (exRun (exDate 0 1003) .undef (exDate 1 1000) 40).map (fun w => (w.moving, w.cur.number?)) = some (true, some (.num 998)) := by
  decide +kernel

/-- lib.motion.spring.date: TimeClip truncates towards zero, so a step between 0 and 1 leaves a positive time value and one between -1 and 0 decreases it. -/
example : timeClip ((Dbl.num 1000).add (.num (1 / 2))) = .num 1000 ∧ timeClip ((Dbl.num 1000).add (.num (-1 / 2))) = .num 999 ∧
    timeClip (.num (-3 / 2)) = .num (-1) := by decide +kernel

/-- lib.motion.spring.undefined-current: `new Spring(undefined)`. -/
example : ∃ w, Reach exJ w ∧ w.cur = .undef := by
  obtain ⟨w0, h0⟩ : ∃ w, construct .undef .undef = some w := ⟨_, rfl⟩
  have hr : Reach exJ w0 := .new h0 ⟨fun i hi => (by cases hi), trivial⟩
  injection h0 with h0; subst h0
  exact ⟨_, hr, rfl⟩

/-- lib.motion.spring.invalid-type: a spring with a String moves, and its frame throws; a component that the target does not have is not on the walk and
    does not make it throw. -/
example : ((construct (.str "a") .undef).map fun w =>
      let w := (stepW exJ w (.set (.zero false) (.num (.num 1)) .undef)).1
      (w.moving, match (stepW exJ w (.frame (.num 16))).2 with | .plain (.failed .throws) => true | _ => false)) = some (true, true) ∧
    (walk .undef (.arr (.user 0) [.num (.num 1), .str "a"]) (.arr (.user 1) [.num (.num 2)]) [.idx 1]).isNone = true := by decide +kernel

/-- lib.motion.spring.invalid-type and .shape: the frame of a spring from `[1, "a"]` to `[2]` does not throw, and drops the String; from `[1, "a"]` to `[2, 3]` it
    throws an Error, and `current` stays. -/
example : (((construct (.arr (.user 0) [.num (.num 1), .str "a"]) .undef).map fun w =>
      let f := fun (t : List Ref) =>
        let r := stepW exJ (stepW exJ w (.set (.zero false) (.arr (.user 1) t) .undef)).1 (.frame (.num 16))
        (match r.2 with | .plain (.failed .throws) => true | _ => false, match r.1.cur with | .arr _ xs => xs.length | _ => 0)
      (f [.num (.num 2)], f [.num (.num 2), .num (.num 3)])) == some ((false, 1), (true, 2))) = true := by decide +kernel

/-- lib.motion.spring.invalid-type: the hypothesis that no component has a target of another kind is needed for the Error: an Array whose target is a
    Number fails in another way, whatever its other components are. -/
example : ((stepR exJ ⟨litD 1 0, litD 15 2, litD 8 1, .num (litD 1 2), litD 1 0⟩ 0 [] .undef (.arr (.user 0) [.arr (.user 1) [], .str "a"])
    (.arr (.user 2) [.num (.num 2), .str "b"])) matches .error .shape) = true := by decide +kernel

end Pkg21StdlibMotion08
end SvelteStdlib
