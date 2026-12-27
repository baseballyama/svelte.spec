/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: what the hypotheses of the theorems about `tweened` leave open (sec-legacy-tweened): when a
  movement stops, that a movement which has started has stopped every earlier one, and that frames have a result.
-/
import SvelteStdlib.Pkg21StdlibMotion09Audit
import SvelteStdlib.Pkg21StdlibMotion11TweenedReqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion11Tweened

open Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (PState)
open Pkg21StdlibMotion09 (Val Props Move merge runFrame callsOf LaterStarted Superseded Fits IsNum Plain)

/-- The state after an operation that calls `set`, but for the store and the logged arguments. (sec-legacy-tweened) -/
theorem step_sets {w w1 : St} {op : Op} {x : Res} (e : step w op = some (w1, x)) {now : Dbl} {v : Val} {o : Props}
    (h : op.sets w = some (now, v, o)) : tween w1 = tween (set w now v o) := by
  cases op with
  | set now' v' o' => cases h; cases e; rfl
  | update now' fn o' =>
    simp only [step, update] at e
    cases hf : fn w.obj.tgt w.obj.val with
    | none => simp [Op.sets, hf] at h
    | some r =>
      simp only [Op.sets, hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [hf] at e
      cases e
      rw [set_asked]; rfl
  | _ => cases h

/-- An operation that calls `set` with a merged duration of 0, while the value is neither `undefined` nor `null`. (sec-legacy-tweened step 5) -/
def Stops (w : St) (op : Op) : Prop :=
  ∃ now v o, op.sets w = some (now, v, o) ∧ w.obj.val.nullish = false ∧ (merge w.obj.defaults o).duration.isZero = true

/-- lib.motion.legacy.tweened.frames and .promise: a movement that is active stays so in every program (with other calls of `set` and `update`, of any
    options) until it ends and its promise is resolved, or a `set` with the duration 0 stops it, or a later movement starts. Nothing else
    stops it, in particular neither a `set` whose movement is in its delay nor one while the value is `undefined` or `null`. -/
theorem tweened_continues {w w' : St} (I : Pkg21StdlibMotion09.Inv (tween w)) {ops : List Op} (e : run w ops = some w') {k : Nat}
    {t : Pkg21StdlibMotion09.Task Move} (ht : w.tasks[k]? = some t) (ha : t.active = true) :
    k ∈ w'.obj.mine ∨ (∃ u, w'.tasks[k]? = some u ∧ u.promise = .fulfilled) ∨
      (∃ ops1 op ops2 x, ops = ops1 ++ op :: ops2 ∧ run w ops1 = some x ∧ Stops x op) ∨ LaterStarted (tween w') k := by
  induction ops generalizing w t with
  | nil => cases e; exact .inl ((I.mine k).2 ⟨t, ht, ha⟩)
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    have I1 := inv_step I h1
    have key : Stops w op ∨ ∃ u, w1.tasks[k]? = some u ∧ (u.active = true ∨ u.promise = .fulfilled ∨ LaterStarted (tween w1) k) := by
      cases hs : op.sets w with
      | some s =>
        obtain ⟨now, v, o⟩ := s
        have q := step_sets h1 hs
        cases hn : w.obj.val.nullish with
        | true =>
          rw [(set_nullish hn now v o).2] at q
          have : w1.tasks = w.tasks := congrArg (fun x : Pkg21StdlibMotion09.St => x.tasks) q
          exact .inr ⟨t, by rw [this]; exact ht, .inl ha⟩
        | false =>
          cases hz : (merge w.obj.defaults o).duration.isZero with
          | true => exact .inl ⟨now, v, o, hs, hn, hz⟩
          | false =>
            have S := (set_movement (w := w) (o := o) (by simp [immediate, hn, hz]) now v).tasks k
            rw [← q] at S
            have : k < w.tasks.length := (List.getElem?_eq_some_iff.1 ht).1
            exact .inr ⟨t, S.trans ((ite_eq_right (by show k ≠ w.tasks.length; omega)).trans ht), .inl ha⟩
      | none =>
        rcases step_tween I h1 with ⟨y, h⟩ | ⟨_, _, _, h, _⟩
        · have hset : (op.tween w).setOptions = none := by cases op <;> simp only [Op.tween, hs] <;> rfl
          rcases Pkg21StdlibMotion09.tween_continues I (run_one h) (show (tween w).tasks[k]? = some t from ht) ha with c | ⟨u, a, b⟩ | c | c
          · obtain ⟨u, a, b⟩ := (I1.mine k).1 c
            exact .inr ⟨u, a, .inl b⟩
          · exact .inr ⟨u, a, .inr (.inl b)⟩
          · obtain ⟨l1, p, l2, _, _, a, _, b, _⟩ := c
            have : p ∈ [op.tween w] := by rw [a]; simp
            rw [List.mem_singleton] at this; subst this
            rw [hset] at b; cases b
          · obtain ⟨u, a, _⟩ := later_run (ops := [op]) (w' := w1) I (by simp [run, h1]) ht
            exact .inr ⟨u, a, .inr (.inr c)⟩
        · rw [hs] at h; cases h
    have LS : LaterStarted (tween w1) k → LaterStarted (tween w') k := fun h => h.later fun j t ht => by
      obtain ⟨t', a, b, _⟩ := later_run I1 h2 (show w1.tasks[j]? = some t from ht); exact ⟨t', a, b⟩
    rcases key with h | ⟨u, hu, h | h | h⟩
    · exact .inr (.inr (.inl ⟨[], op, ops, w, rfl, rfl, h⟩))
    · refine (ih I1 h2 hu h).imp id (Or.imp id (Or.imp (fun ⟨ops1, op', ops2, y, a, b, c⟩ => ?_) id))
      exact ⟨op :: ops1, op', ops2, y, by rw [a]; rfl, by simp [run, h1, b], c⟩
    · cases hb : u.active with
      | true => rw [I1.prom k u hu hb] at h; cases h
      | false =>
        obtain ⟨u', hu', L, _⟩ := later_run I1 h2 hu
        have := L.2.2 hb; subst this
        exact .inr (.inl ⟨_, hu', h⟩)
    · exact .inr (.inr (.inr (LS h)))

/-- lib.motion.legacy.tweened.promise, without a hypothesis about the frame: in every reachable state, if a movement has started (whether it still runs or
    not, and whatever ran in the same frame), every movement of an earlier `set` is stopped; it is not called in any program that follows,
    and its promise, if it is pending, is never settled. -/
theorem tweened_started_supersedes {w : St} (R : Reach w) {i j : Nat} {t u : Pkg21StdlibMotion09.Task Move} (ht : w.tasks[i]? = some t)
    (hu : w.tasks[j]? = some u) (hij : i < j) (hg : u.cb.go.isSome = true) :
    t.active = false ∧ ∀ {ops w'}, run w ops = some w' → callsOf w' i = callsOf w i ∧
      (t.promise = .pending → ∀ d : Nat, w.obj.proms[d]? = some (.task i) → promise w' d = some .pending) := by
  have S : Superseded (tween w) := by
    obtain ⟨v, o, ops, e⟩ := R
    have gen : ∀ (ops : List Op) (x y : St), Pkg21StdlibMotion09.Inv (tween x) → Superseded (tween x) → run x ops = some y → Superseded (tween y) := by
      intro ops
      induction ops with
      | nil => intro x y _ S e; cases e; exact S
      | cons op ops ih =>
        intro x y I S e
        obtain ⟨x1, r, h1, h2⟩ := run_cons e
        refine ih x1 y (inv_step I h1) ?_ h2
        rcases step_tween I h1 with ⟨z, h⟩ | ⟨_, v, _, _, _, h⟩
        · exact Pkg21StdlibMotion09.superseded_run I S (run_one h)
        · rw [h]; exact S
    exact gen ops (construct v o) w (Pkg21StdlibMotion09.inv_construct v o) (fun a b t u h => by simp [construct, tween] at h) e
  have ha := S i j t u ht hu hij hg
  exact ⟨ha, fun e => stopped_run R.inv e ht ha⟩

/-- A program that sets Numbers with `Plain` options (no easing and no function for `interpolate` or `duration`); the function given to `update` may
    throw. (sec-legacy-tweened) -/
def NumOp : Op → Prop
  | .set _ v o => IsNum v ∧ Plain o
  | .update _ fn o => (∀ a b v, IsNum a → IsNum b → fn a b = some v → IsNum v) ∧ Plain o
  | .defaults o => Plain o
  | _ => True

/-- lib.motion.legacy.tweened.frames: a store of Numbers with the default easing and interpolator never throws in a frame: every program of `NumOp`s, with any
    delays, durations and orders of the callbacks, has a result, and the value is a Number throughout. So the theorems about the state after a
    program are not empty. -/
theorem tweened_numbers {v : Val} {o : Props} (hv : IsNum v) (ho : Plain o) {ops : List Op} (hn : ∀ op ∈ ops, NumOp op) :
    ∃ w, run (construct v o) ops = some w ∧ IsNum w.obj.val := by
  have key : ∀ (ops : List Op) (w : St), Pkg21StdlibMotion09.Inv (tween w) → Fits IsNum (tween w) → Plain w.obj.defaults → IsNum w.obj.tgt →
      (∀ op ∈ ops, NumOp op) → ∃ w', run w ops = some w' ∧ IsNum w'.obj.val := by
    intro ops
    induction ops with
    | nil => intro w _ T _ _ _; exact ⟨w, rfl, T.1⟩
    | cons op ops ih =>
      intro w I T D G hn
      have h := hn op (by simp)
      have next : ∀ {w1 x}, step w op = some (w1, x) → Fits IsNum (tween w1) → Plain w1.obj.defaults → IsNum w1.obj.tgt →
          ∃ w', run w (op :: ops) = some w' ∧ IsNum w'.obj.val := fun e T1 D1 G1 => by
        obtain ⟨w', e', q⟩ := ih _ (inv_step I e) T1 D1 G1 (fun o ho => hn o (by simp [ho]))
        exact ⟨w', by simp [run, e, e'], q⟩
      have nn : w.obj.val.nullish = false := by obtain ⟨x, hx⟩ := T.1; rw [show w.obj.val = .num x from hx]; rfl
      have fs : ∀ now v o, IsNum v → Plain o → Fits IsNum (tween (set w now v o)) := fun now v o hv ho => by
        rw [set_tween nn]; exact Pkg21StdlibMotion09.fits_set I T now (Pkg21StdlibMotion09.plain_total D ho now hv)
      cases op with
      | set now v o => exact next rfl (fs now v o h.1 h.2) (by rw [(set_eqs ..).2.2.2.2]; exact D) (by rw [(set_eqs ..).2.2.2.1]; exact h.1)
      | update now fn o =>
        let w0 : St := { w with obj := { w.obj with asked := w.obj.asked ++ [(w.obj.tgt, w.obj.val)] } }
        cases hf : fn w.obj.tgt w.obj.val with
        | none => exact next (w1 := w0) (x := .threw) (by simp only [step, update, hf, w0]) T D G
        | some r =>
          have hr := h.1 _ _ r G T.1 hf
          refine next (w1 := set w0 now r o) (x := .promise w.obj.proms.length) (by simp only [step, update, hf, w0]) ?_
            (by rw [(set_eqs ..).2.2.2.2]; exact D) (by rw [(set_eqs ..).2.2.2.1]; exact hr)
          simp only [w0]
          rw [set_asked]; exact fs now r o hr h.2
      | defaults o => exact next rfl T h G
      | subscribe => exact next rfl T D G
      | unsubscribe k => exact next rfl T D G
      | frame now l =>
        obtain ⟨y, e1, T1⟩ := Pkg21StdlibMotion09.fits_frame I T now l
        rw [← runFrame_tween l I] at e1
        obtain ⟨w1, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
        have f := Pkg21StdlibMotion09.frame_slots I (frame_tween I e2)
        exact next (x := .none) (by simp [step, e2]) T1 (by rw [show w1.obj.defaults = w.obj.defaults from f.2.1]; exact D)
          (by rw [show w1.obj.tgt = w.obj.tgt from f.1]; exact G)
  exact key ops _ (Pkg21StdlibMotion09.inv_construct v o) ⟨hv, fun i t h => by simp [construct, tween] at h⟩ ho hv hn

/-- A program of `NumOp`s with an `update`. -/
example : ∀ op ∈ [Op.set (.zero false) (.num (.zero false)) [("duration", .num (litD 100 0))], .update (.zero false) (fun a _ => some a) [], .subscribe],
    NumOp op := by
  intro op h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨⟨_, rfl⟩, rfl, rfl, fun f h => by cases h⟩
  · exact ⟨fun a b v ha _ h => by cases h; exact ha, rfl, rfl, fun f h => by cases h⟩
  · trivial

/-- lib.motion.legacy.tweened.promise: two movements that start in the same frame; the first one is stopped. -/
example : (run (construct (.num (.zero false)) []) [.set (.zero false) (.num (litD 8 0)) [], .set (.zero false) (.num (litD 4 0)) [],
    .frame (litD 100 0) [0, 1]]).map (fun w => w.tasks.map fun t => (t.active, t.cb.go.isSome)) = some [(false, true), (true, true)] := by
  decide +kernel

end Pkg21StdlibMotion11Tweened
end SvelteStdlib
