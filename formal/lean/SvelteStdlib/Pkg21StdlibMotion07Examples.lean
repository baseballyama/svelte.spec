/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the hypotheses of the theorems can be satisfied, and what
  fails without the steps that the requirements are about (sec-spring-requirements).
-/
import SvelteStdlib.Pkg21StdlibMotion07Zero
import SvelteStdlib.Pkg21StdlibMotion07Reads

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-- A host for the examples. -/
def exJ : Js := ⟨fun _ => .nan⟩

/-- `new Spring(0, { precision })`. -/
def exSpring (precision : Nat) : Arg := .obj fun k => if k = "precision" then .num (litD precision 0) else .undef

/-- An options object with one property. -/
def exOpt (k : String) (v : Val) : Arg := .obj fun x => if x = k then v else .undef

/-- `set(100)` at 0. -/
def exSet : Op := .set (.zero false) (.num (.num 100)) .undef

/-- Whether an operation had no result. (sec-spring) -/
def Out.isNone : Out → Bool
  | .none => true
  | _ => false

theorem of_isNone {o : Out} (h : o.isNone = true) : o = .none := by cases o <;> first | rfl | cases h

/-- lib.motion.spring.step, .continue, .live-params: a spring that moves after two frames, with a previous frame at 16 (`Since`). -/
example : ∃ w0, construct (.num (.zero false)) .undef = some w0 ∧
    ∃ l, Since exJ w0 [exSet, .frame (.num 10), .frame (.num 16)] (.num 16) l :=
  ⟨_, rfl, _, .frame [exSet, .frame (.num 10)] (.num 16) (by decide +kernel) (of_isNone (by decide +kernel)) (by decide +kernel)⟩

/-- lib.motion.spring.dt-clamp: a pause above 1000 / 30 ms, and one below. -/
example : maxElapsed.lt ((Dbl.num 100).sub (.num 16)) = true ∧ maxElapsed.lt ((Dbl.num 32).sub (.num 16)) = false := by decide +kernel

/-- lib.motion.spring.promise: a spring that settles in its first frame, before which it moves. -/
example : ∃ w0, construct (.num (.zero false)) (exSpring 1000) = some w0 ∧
    (run exJ (step exJ w0 exSet).1 []).moving = true ∧ (run exJ (step exJ w0 exSet).1 ([] ++ [.frame (.num 16)])).moving = false ∧
    (run exJ (step exJ w0 exSet).1 ([] ++ .frame (.num 16) :: [.micro])).proms[0]? = some .fulfilled :=
  ⟨_, rfl, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- lib.motion.spring.promise-reject: a `set` between the frame in which the spring settles and the microtasks still rejects the promise. -/
example : ∃ w0, construct (.num (.zero false)) (exSpring 1000) = some w0 ∧
    (run exJ w0 [exSet, .frame (.num 16)]).proms[0]? = some .pending ∧
    (run exJ w0 [exSet, .frame (.num 16), exSet, .micro]).proms = [.rejected, .pending] :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

/-- lib.motion.spring.instant, .momentum, .set-options: options objects as in the hypotheses. -/
example : ((exOpt "instant" (.bool true)).get "instant").truthy = true ∧
    ((exOpt "preserveMomentum" (.num (.num 100))).get "instant").truthy = false ∧
    ((exOpt "preserveMomentum" (.num (.num 100))).get "preserveMomentum").truthy = true ∧
    ((exOpt "hard" (.bool true)).get "instant").truthy = false := by decide +kernel

/-- lib.motion.spring.dt-zero: momenta that are not negative, a finite time and parameters that are not NaN; and the frame at the time of the
    previous one does not move the value. -/
example : ∃ w0, construct (.num (.zero false)) .undef = some w0 ∧ MomentaOk exJ [exSet, .frame (.num 16)] ∧
    (run exJ w0 [exSet, .frame (.num 16)]).k ≠ .nan ∧ (run exJ w0 [exSet, .frame (.num 16)]).c ≠ .nan := by
  refine ⟨_, rfl, ?_, by decide +kernel, by decide +kernel⟩
  intro op hop now v o h ht
  rcases List.mem_cons.mp hop with rfl | hop
  · injection h with _ _ h; subst h; cases ht
  · rcases List.mem_cons.mp hop with rfl | hop
    · cases h
    · cases hop

/-- lib.motion.spring.dt-zero: without step 1.b of SpringStep the velocity of a spring at rest would be NaN, and that of a moving one infinite; both
    make the step *d* NaN. -/
example : ((Dbl.num 5).sub (.num 5)).div (.zero false) = .nan ∧ ((Dbl.num 5).sub (.num 4)).div (.zero false) = .inf false ∧
    (Dbl.inf false).mul (.zero false) = .nan := by decide +kernel

/-- lib.motion.spring.dt-zero: the bound of the magnitudes is needed, since the velocity can overflow: from 0 to `2 ** 1022` in the previous frame, the
    step *d* of a frame with the time step 0 is NaN. -/
example : stepD ⟨litD 1 0, litD 15 2, litD 8 1, .num (litD 1 2), .zero false⟩ (.zero false) (.num (two 1022)) (.zero false) = .nan := by
  decide +kernel

/-- lib.motion.spring.dt-zero: that the velocity and the acceleration are finite is not enough, since their sum can overflow. -/
example : let x : Ctx := ⟨litD 1 0, litD 1 0, litD 0 0, .num (litD 1 2), .zero false⟩
    let l := (Dbl.num (two 1017)).neg
    let t := Dbl.num (two 1023)
    (velocity x.dt l (.zero false)).fin = true ∧ ((x.k.mul (t.sub (.zero false))).mul x.im).fin = true ∧ stepD x l (.zero false) t = .zero false ∧
    (velocity x.dt (Dbl.num (two 1018)).neg (.zero false)).fin = true ∧ stepD x (Dbl.num (two 1018)).neg (.zero false) t = .nan := by
  decide +kernel

/-- lib.motion.spring.set-options: the properties that are read, for `{ hard: true }` and `{ instant: true }`. -/
example : ∃ w0, construct (.num (.zero false)) .undef = some w0 ∧
    (setReads w0 (.zero false) (.num (.num 1)) (exOpt "hard" (.bool true))).2 = ["instant", "preserveMomentum"] ∧
    (setReads w0 (.zero false) (.num (.num 1)) (exOpt "instant" (.bool true))).2 = ["instant"] :=
  ⟨_, rfl, by decide +kernel, by decide +kernel⟩

/-- lib.motion.spring.momentum: with `preserveMomentum: 100` the inverse mass is 1/6 in the first frame (as a double) and 1 from the sixth or seventh on. -/
example : recovered (rate (.num 100)) (.zero false) 1 = (litD 1000 0).div (litD 6000 0) ∧
    recovered (rate (.num 100)) (.zero false) 7 = .num 1 := by decide +kernel

end Pkg21StdlibMotion07
end SvelteStdlib
