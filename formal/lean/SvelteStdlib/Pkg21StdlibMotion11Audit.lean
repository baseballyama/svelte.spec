/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the cases that the hypotheses of `spring_soft`, `spring_step`, `spring_update` and
  `tweened_update` leave out (sec-legacy-spring, sec-legacy-tweened): the option `soft` of an immediate `set`, the inverse mass without the option,
  and `update` on a store on which `set` was not called.
-/
import SvelteStdlib.Pkg21StdlibMotion11Examples

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js recover recovered timeStep elapsed)
open Pkg21StdlibMotion09 (exN)

/-- lib.motion.legacy.spring.soft, an immediate `set`: step 3 returns before the option `soft` is read, so that such a `set` changes neither the
    inverse mass nor its recovery rate, whatever its options are; nor does any program that follows without a truthy `soft`, but for the
    recovery in the frames in which the store moves. -/
theorem spring_soft_immediate {J : Js} {w : St} (R : Reach J w) (now : Dbl) (v : Val) {o : Props} (hi : immediate J w o = true) :
    ∃ w1, step J w (.set now v o) = some (w1, .promise w.proms.length) ∧ w1.im = w.im ∧ w1.r = w.r ∧
      ∀ ops w2, (∀ op ∈ ops, op.soft = false) → run J w1 ops = some w2 →
        w2.r = w.r ∧ w2.im = recovered w.r w.im (movingFrames J w1 ops) := by
  have E := set_immediate_eq hi now v
  refine ⟨_, rfl, by rw [E], by rw [E], fun ops w2 ho e => ?_⟩
  have := im_run (inv_set R.inv now v o) ho e
  rw [E] at this ⊢
  exact this

theorem recovered_one (n : Nat) : recovered (litD 0 0) (litD 1 0) n = litD 1 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [recovered, ih]; decide +kernel

/-- lib.motion.legacy.spring.step, the inverse mass: after every program on a new store in which no `set` has a truthy option `soft`, the inverse mass
    is 1, and a frame of the moving store is SpringStep with it. With `spring_soft` for the other programs, nothing in the Record of
    SpringStep is left open. -/
theorem spring_step_plain {J : Js} {v0 : Val} {o0 : Props} {ops : List Op} {w : St} (hs : ∀ op ∈ ops, op.soft = false)
    (e : run J (construct v0 o0) ops = some w) :
    w.im = litD 1 0 ∧ (w.moving = true → w.cancel = false → ∀ now,
      let h := history J (construct v0 o0) (.nan, v0) ops
      FrameIs J w now ⟨litD 1 0, J.num (w.get .stiffness), J.num (w.get .damping), w.get .precision, timeStep (elapsed now h.1)⟩ h.2) := by
  obtain ⟨a, b⟩ := im_run (inv_construct v0 o0) hs e
  have a : w.r = litD 0 0 := a
  have b : w.im = litD 1 0 := b.trans (recovered_one _)
  refine ⟨b, fun hm hc now => ?_⟩
  have := spring_step e hm hc now
  rw [a, b, show recover (litD 0 0) (litD 1 0) = litD 1 0 from recovered_one 1] at this
  exact this

/-- lib.motion.legacy.spring.update on a store on which no `set` was called: the target value is the first argument of `spring`, and so is the current
    value, so that `update(fn, o)` calls `fn` with it twice and does what `set` does with the result. -/
theorem spring_update_new {J : Js} {v0 : Val} {o0 : Props} {ops : List Op} {w : St} (ho : ∀ op ∈ ops, op.other = true)
    (e : run J (construct v0 o0) ops = some w) (now : Dbl) (fn : Val → Val → Option Val) (o : Props) :
    w.tgt = v0 ∧ w.val = v0 ∧
    (∀ r, fn v0 v0 = some r → step J w (.update now fn o) = some ({ set J w now r o with asked := w.asked ++ [(v0, v0)] }, .promise w.proms.length)) ∧
    (fn v0 v0 = none → step J w (.update now fn o) = some ({ w with asked := w.asked ++ [(v0, v0)] }, .threw)) := by
  have gen : ∀ (ops : List Op) (x y : St), Inv x → Resting x → (∀ op ∈ ops, op.other = true) → run J x ops = some y →
      y.val = x.val ∧ y.tgt = x.tgt := by
    intro ops
    induction ops with
    | nil => intro x y _ _ _ e; cases e; exact ⟨rfl, rfl⟩
    | cons op ops ih =>
      intro x y I r h e
      obtain ⟨x1, z, e1, e2⟩ := run_cons e
      obtain ⟨a, b, c, _⟩ := resting_step I r (h op (by simp)) e1
      obtain ⟨p, q⟩ := ih x1 y (inv_step I e1) a (fun op hop => h op (by simp [hop])) e2
      exact ⟨p.trans b, q.trans c⟩
  obtain ⟨V, T⟩ := gen ops _ w (inv_construct v0 o0) (fun h => by cases h) ho e
  have V : w.val = v0 := V
  have T : w.tgt = v0 := T
  refine ⟨T, V, fun r hr => ?_, fun hr => ?_⟩
  · have hr' : fn w.tgt w.val = some r := by rw [T, V]; exact hr
    simp only [step, update, hr', set_asked]; rw [T, V]
  · simp only [step, update, T, V, hr]

/-- `spring_soft_immediate` has a case with a truthy `soft`: `set(7, { hard: true, soft: true })`. The inverse mass stays 1, and a following `set` starts a
    movement with it. -/
example :
    let o : Props := fun k => if k = "hard" ∨ k = "soft" then .bool true else .undef
    let w := after exSpring [.set (exN 0) (.num (exN 7)) o, .set (exN 0) (.num (exN 10)) exNone]
    immediate Pkg21StdlibMotion07.tableJs exSpring o = true ∧ (o "soft").truthy = true ∧ w.moving = true ∧ w.cancel = false ∧ w.im = litD 1 0 := by
  decide +kernel

/-- `spring_step_plain`: a store that moves after a program without `soft`. -/
example : let ops := [Op.subscribe, .set (exN 0) (.num (exN 10)) exNone, .frame (exN 16)]
    (∀ op ∈ ops, op.soft = false) ∧ exMoving.moving = true ∧ exMoving.cancel = false := by decide +kernel

end Pkg21StdlibMotion11

namespace Pkg21StdlibMotion11Tweened

open Pkg21StdlibMotion01
open Pkg21StdlibMotion09 (Val Props OVal exN userFn)

/-- lib.motion.legacy.tweened.update on a store on which no `set` was called: the target value and the current value are the first argument of `tweened`,
    so that `update(fn, o)` calls `fn` with it twice and does what `set` does with the result. -/
theorem tweened_update_new {v0 : Val} {o0 : Props} {ops : List Op} {w : St} (ho : ∀ op ∈ ops, op.other = true)
    (e : run (construct v0 o0) ops = some w) (now : Dbl) (fn : Val → Val → Option Val) (o : Props) :
    let logged := fun x : St => { x with obj := { x.obj with asked := w.obj.asked ++ [(v0, v0)] } }
    w.obj.tgt = v0 ∧ w.obj.val = v0 ∧
    (∀ r, fn v0 v0 = some r → step w (.update now fn o) = some (logged (set w now r o), .promise w.obj.proms.length)) ∧
    (fn v0 v0 = none → step w (.update now fn o) = some (logged w, .threw)) := by
  intro logged
  have I : Pkg21StdlibMotion09.Inv (tween (construct v0 o0)) := Pkg21StdlibMotion09.inv_construct v0 o0
  have T : w.obj.tgt = v0 := other_run I ho e
  have V : w.obj.val = v0 := (idle_run I rfl ho e).1
  refine ⟨T, V, fun r hr => ?_, fun hr => ?_⟩
  · have hr' : fn w.obj.tgt w.obj.val = some r := by rw [T, V]; exact hr
    simp only [step, update, hr', set_asked]; rw [T, V]
  · simp only [step, update, T, V, hr, logged]

/-- lib.motion.legacy.tweened.immediate, the condition of the stop: a movement that runs while the value is `null` (here from an `interpolate` function)
    is not stopped by a `set` with the duration 0, and changes the value again in the next frame. -/
example :
    let w := after (construct (.num (exN 0)) [("duration", .num (exN 100)), ("interpolate", ((userFn "half").map OVal.fn).getD .undef)])
      [.set (exN 0) .null [], .frame (exN 60) [0], .set (exN 60) (.num (exN 5)) [("duration", .num (exN 0))]]
    w.obj.val.nullish = false ∧ w.obj.mine = [0] ∧ promise w 0 = some .pending ∧ (after w [.frame (exN 80) [0]]).obj.val.nullish = true := by
  decide +kernel

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
