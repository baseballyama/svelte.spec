/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the store of `spring` and the class `Spring` go through the same values
  (sec-legacy-spring, sec-spring).
-/
import SvelteStdlib.Pkg21StdlibMotion11Frames

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js Arg PState Task Ctx Fail stepV leaf stepArr stepObj recover rate clamp timeStep elapsed)

/-- From values that are neither `undefined` nor `null`, SpringStep gives no `undefined` or `null`. (sec-springstep) -/
theorem stepV_not_nullish {J : Js} {x : Ctx} {l cur tgt v : Val} {s : Bool} (hc : cur.nullish = false) (ht : tgt.nullish = false)
    (h : stepV J x l cur tgt = .ok (v, s)) : v.nullish = false := by
  have hl : ∀ t : Val, t.nullish = false → leaf J x l cur t = .ok (v, s) → v.nullish = false := by
    intro t ht h
    unfold leaf at h
    repeat' split at h
    all_goals first | (cases h; done) | (cases h; first | exact ht | rfl)
  have hm : ∀ {α} (r : Except Fail (α × Bool)) (f : α → Val), (∀ a, (f a).nullish = false) →
      r.map (fun r => (f r.1, r.2)) = .ok (v, s) → v.nullish = false := by
    intro α r f hf h
    cases r with
    | error e => cases h
    | ok r => cases h; exact hf _
  cases tgt <;> simp only [stepV] at h
  case arr ts => split at h <;> first | exact hm _ _ (fun _ => rfl) h | exact hl _ rfl h
  case obj kvs => split at h <;> first | exact hm _ _ (fun _ => rfl) h | exact hl _ rfl h
  all_goals exact hl _ ht h

/-- What the programs of both do: `set` without options, frames, and the microtasks. (sec-legacy-spring, sec-spring) -/
inductive Common where
  | set (now : Dbl) (v : Val)
  | frame (now : Dbl)
  | micro

/-- The operation on the store. (sec-legacy-spring) -/
def Common.store : Common → Op
  | .set now v => .set now v (fun _ => .undef)
  | .frame now => .frame now
  | .micro => .micro

/-- The operation on the object of the class. (sec-spring) -/
def Common.object : Common → Pkg21StdlibMotion07.Op
  | .set now v => .set now v .undef
  | .frame now => .frame now
  | .micro => .micro

/-- The values that the operation sets are neither `undefined` nor `null`. -/
def Common.ok : Common → Prop
  | .set _ v => v.nullish = false
  | _ => True

/-- The store `w` and the object `c` have the same values and move together. (sec-legacy-spring) -/
structure Same (J : Js) (c : Pkg21StdlibMotion07.St) (w : St) : Prop where
  val : w.val = c.cur
  tgt : w.tgt = c.tgt
  moving : w.moving = c.moving
  pk : w.k = .num c.k
  pc : w.c = .num c.c
  pp : w.p = c.p
  cancel : w.cancel = false
  mass : w.im = litD 1 0 ∧ c.im = litD 1 0 ∧ w.r = litD 0 0 ∧ c.mom = .num (litD 0 0)
  notBoth : (atLeastOne c.k && atLeastOne c.c) = false
  full : w.val.nullish = false ∧ w.tgt.nullish = false
  last : w.last = if c.last.nullish then c.cur else c.last
  since : c.moving = true → c.last.nullish = false ∧ w.lastTime = c.lastTime

theorem same_step {J : Js} {c : Pkg21StdlibMotion07.St} {w w' : St} (S : Same J c w) (Ic : Pkg21StdlibMotion07.Inv c) (Iw : Inv w)
    {op : Common} (ho : op.ok) {x : Res} (e : step J w op.store = some (w', x)) : Same J (Pkg21StdlibMotion07.step J c op.object).1 w' := by
  have hv : c.cur.nullish = false := by rw [← S.val]; exact S.full.1
  cases op with
  | set now v =>
    have hi : immediate J w (fun _ => .undef) = false := by
      simp only [immediate, S.full.1, S.pk, S.pc, Js.num, S.notBoth, Val.truthy]; rfl
    have hc : Pkg21StdlibMotion07.isInstant c .undef = false := by
      have : c.cur.isUndef = false := by cases h : c.cur <;> simp [h, Val.nullish, Val.isUndef] at hv ⊢
      simp [Pkg21StdlibMotion07.isInstant, Arg.get, Val.truthy, this]
    have K := set_keeps hi now v
    cases e
    show Same J (Pkg21StdlibMotion07.set c now v .undef) (set J w now v fun _ => .undef)
    have sm : soften J w (fun _ => .undef) = w := by simp [soften, Val.truthy]
    rw [sm] at K
    have hm : w.stopping = false := by simp [St.stopping, S.cancel]
    have P := K.2.2.2.2.2.2.2.2.2.2.2
    rw [Pkg21StdlibMotion07.set_eq hc]
    refine ⟨K.1.trans S.val, K.2.1, K.2.2.2.2.1, (P .stiffness).trans S.pk, (P .damping).trans S.pc, (P .precision).trans S.pp, K.2.2.2.2.2.2.2.2.2.2.1.trans hm,
      ⟨K.2.2.2.2.2.2.2.1.trans S.mass.1, S.mass.2.1, K.2.2.2.2.2.2.2.2.1.trans S.mass.2.2.1, S.mass.2.2.2⟩, S.notBoth,
      ⟨by rw [K.1]; exact S.full.1, by rw [K.2.1]; exact ho⟩, ?_, fun _ => ⟨?_, ?_⟩⟩
    · rw [K.2.2.1, S.last]
      simp only
      cases h : c.last.nullish <;> simp [h, hv]
    · simp only
      cases h : c.last.nullish <;> simp [h, hv]
    · rw [K.2.2.2.2.2.2.2.2.2.1, S.moving]
      simp only [Pkg21StdlibMotion07.St.moving]
      rcases Bool.eq_false_or_eq_true c.task.isSome with h | h
      · simp only [h, ite_true]; exact (S.since h).2
      · simp only [h]; rfl
  | micro =>
    cases e
    simp only [Common.object, Pkg21StdlibMotion07.step, Pkg21StdlibMotion07.microtasks_eq, microtasks_eq]
    exact ⟨S.val, S.tgt, S.moving, S.pk, S.pc, S.pp, S.cancel, S.mass, S.notBoth, S.full, S.last, S.since⟩
  | frame now =>
    cases hm : w.moving with
    | false =>
      have ht : w.task = none := by simpa [St.moving] using hm
      have hc : c.task = none := by have := S.moving; rw [hm] at this; simpa [Pkg21StdlibMotion07.St.moving] using this.symm
      simp only [Common.store, step, frame_idle Iw ht, Option.map_some] at e
      cases e
      rw [show Common.object (.frame now) = .frame now from rfl, Pkg21StdlibMotion07.step_frame_state, Pkg21StdlibMotion07.frame_idle Ic hc]
      exact S
    | true =>
      have hc : c.moving = true := S.moving ▸ hm
      obtain ⟨s1, s2⟩ := S.since hc
      have F := frame_is (J := J) Iw hm S.cancel now
      have G := (Pkg21StdlibMotion07.frame_full (J := J) Ic hc now).1
      have KP := Pkg21StdlibMotion07.frame_keeps (J := J) Ic now
      have one : recover (litD 0 0) (litD 1 0) = litD 1 0 ∧ recover (rate (litD 0 0)) (litD 1 0) = litD 1 0 := by decide +kernel
      have hl : w.last = c.last := by rw [S.last]; simp [s1]
      have cx : ctxOf J w (recover w.r w.im) w.lastTime now = Pkg21StdlibMotion07.ctxAt J c c.lastTime now := by
        simp only [ctxOf, Pkg21StdlibMotion07.ctxAt, S.mass.1, S.mass.2.1, S.mass.2.2.1, S.mass.2.2.2, S.pk, S.pc, S.pp, s2, Js.num, one.1, one.2]
      unfold FrameIs at F
      rw [cx, hl, S.val, S.tgt] at F
      cases hr : stepV J (Pkg21StdlibMotion07.ctxAt J c c.lastTime now) c.last c.cur c.tgt with
      | error e' => rw [hr] at F; simp only at F; rw [show Common.store (.frame now) = .frame now from rfl, F] at e; cases e
      | ok r =>
        obtain ⟨v, s⟩ := r
        rw [hr] at F
        obtain ⟨w2, e2, f1, f2, f3, _⟩ := F
        rw [show Common.store (.frame now) = .frame now from rfl, e2] at e
        cases e
        obtain ⟨g1, g2, _, g4, g5⟩ := G v s hr
        have B := before_step Iw e2
        have him := im_step Iw (op := .frame now) rfl e2
        have hg := get_step Iw e2
        have hcan : w'.cancel = false := (other_step Iw (op := .frame now) rfl e2).2.2 S.cancel
        simp only [before, hm, S.cancel] at B
        have B1 : w'.lastTime = now := congrArg Prod.fst B
        have B2 : w'.last = w.val := congrArg Prod.snd B
        have M : w'.im = litD 1 0 := by
          rw [him.2]; simp [moves, hm, S.cancel, Pkg21StdlibMotion07.recovered, S.mass.1, S.mass.2.2.1, one.1]
        rw [← Pkg21StdlibMotion07.step_frame_state] at KP
        show Same J (Pkg21StdlibMotion07.step J c (.frame now)).1 w'
        have vn : v.nullish = false := stepV_not_nullish hv (by rw [← S.tgt]; exact S.full.2) hr
        refine ⟨f1.trans g1.symm, f3.trans KP.1.symm, f2.trans g2.symm, (hg .stiffness).trans (S.pk.trans (by rw [KP.2.1])),
          (hg .damping).trans (S.pc.trans (by rw [KP.2.2.1])), (hg .precision).trans (S.pp.trans (by rw [KP.2.2.2.1])), hcan,
          ⟨M, by rw [KP.2.2.2.2.2.2.2, hc, S.mass.2.2.2, S.mass.2.1]; exact one.2, him.1.trans S.mass.2.2.1, KP.2.2.2.2.1.trans S.mass.2.2.2⟩,
          by rw [KP.2.1, KP.2.2.1]; exact S.notBoth, ⟨by rw [f1]; exact vn, by rw [f3, ← S.tgt]; exact S.full.2⟩, ?_, fun _ => ⟨by rw [g4]; exact hv, by rw [B1, g5]⟩⟩
        rw [B2, g4, hv]; exact S.val

/-- The options of both, with the Numbers `k`, `c` and `p`. (sec-legacy-spring, sec-spring-constructor) -/
def numbers (k c p : Dbl) : Props := fun key =>
  if key = "stiffness" then .num k else if key = "damping" then .num c else if key = "precision" then .num p else .undef

/-- lib.motion.legacy.spring.step, "as for a `Spring`": for Numbers `stiffness` and `damping` from 0 to 1, not both 1, any `precision`, and
    values that are neither `undefined` nor `null`, a program of calls of `set` without options, frames at any times and microtasks takes the store of `spring` and
    an object of the class `Spring` through the same values and targets, and they move and settle in the same frames. (A frame that throws has no
    state in the model of the store.) -/
theorem spring_like_class {J : Js} {v : Val} (hv : v.nullish = false) {k c p : Dbl} (hk : clamp k (litD 0 0) (litD 1 0) = k)
    (hc : clamp c (litD 0 0) (litD 1 0) = c) (hb : (atLeastOne k && atLeastOne c) = false) {ops : List Common} (ho : ∀ op ∈ ops, op.ok) {w : St}
    (e : run J (construct v (numbers k c p)) (ops.map Common.store) = some w) :
    ∃ c0, Pkg21StdlibMotion07.construct v (.obj (numbers k c p)) = some c0 ∧
      let s := Pkg21StdlibMotion07.run J c0 (ops.map Common.object)
      s.read .current = w.val ∧ s.read .target = w.tgt ∧ s.moving = w.moving := by
  refine ⟨_, rfl, ?_⟩
  have gen : ∀ (ops : List Common) (c : Pkg21StdlibMotion07.St) (w w' : St), Same J c w → Pkg21StdlibMotion07.Inv c → Inv w → (∀ op ∈ ops, op.ok) →
      run J w (ops.map Common.store) = some w' → Same J (Pkg21StdlibMotion07.run J c (ops.map Common.object)) w' := by
    intro ops
    induction ops with
    | nil => intro c w w' S _ _ _ e; cases e; exact S
    | cons op ops ih =>
      intro c w w' S Ic Iw ho e
      obtain ⟨w1, x, e1, e2⟩ := run_cons e
      exact ih _ w1 w' (same_step S Ic Iw (ho op (by simp)) e1) (Pkg21StdlibMotion07.inv_step Ic _) (inv_step Iw e1)
        (fun op h => ho op (by simp [h])) e2
  have S := gen ops _ _ w ⟨rfl, rfl, rfl, congrArg Val.num hk.symm, congrArg Val.num hc.symm, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩,
    by rw [← hk, ← hc] at hb; exact hb,
    ⟨hv, hv⟩, rfl, fun h => by cases h⟩ (Pkg21StdlibMotion07.inv_construct (v := v) (o := .obj (numbers k c p)) rfl) (inv_construct v (numbers k c p)) ho e
  exact ⟨S.val.symm, S.tgt.symm, S.moving.symm⟩

end Pkg21StdlibMotion11
end SvelteStdlib
