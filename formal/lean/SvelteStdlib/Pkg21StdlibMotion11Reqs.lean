/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the requirements of sec-legacy-spring, for every state that a program reaches
  and every program that follows.
-/
import SvelteStdlib.Pkg21StdlibMotion11Inv

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js PState Task Ctx stepV recover recovered recovered_add timeStep elapsed)

/-! ### The operations by what they do -/

/-- The call of `set` that an operation makes: that of `set`, or that of `update` with the result of its function, if this does not
    throw. (sec-legacy-spring) -/
def Op.sets (w : St) : Op → Option (Dbl × Val × Props)
  | .set now v o => some (now, v, o)
  | .update now fn o => (fn w.tgt w.val).map fun v => (now, v, o)
  | _ => none

/-- An operation that is neither a call of `set` nor one of `update`. (sec-legacy-spring) -/
def Op.other : Op → Bool
  | .set _ _ _ => false
  | .update _ _ _ => false
  | _ => true

theorem other_sets {op : Op} (h : op.other = true) (w : St) : op.sets w = none := by cases op <;> first | rfl | cases h

/-- The state with other properties, subscribers and calls of functions. -/
def dressed (w : St) (k c p : Val) (out : Out Val) (a : List (Val × Val)) : St := { w with k := k, c := c, p := p, out := out, asked := a }

/-- Every operation is a call of `set`, a frame, the microtasks, or changes nothing but the properties, the subscribers and the log of the
    functions. (sec-legacy-spring) -/
theorem step_cases {J : Js} {w w' : St} {op : Op} {x : Res} (e : step J w op = some (w', x)) :
    (∃ now v o a, op.sets w = some (now, v, o) ∧ w' = set J { w with asked := a } now v o ∧ x = .promise w.proms.length) ∨
    op.sets w = none ∧ ((∃ now, op = .frame now ∧ frame J w now = some w') ∨ (op = .micro ∧ w' = microtasks w) ∨
      ((∀ now, op ≠ .frame now) ∧ op ≠ .micro ∧ ∃ k c p out a, w' = dressed w k c p out a)) := by
  cases op with
  | set now v o => cases e; exact .inl ⟨now, v, o, w.asked, rfl, rfl, rfl⟩
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.tgt w.val with
    | none => simp only [hf] at e; cases e; exact .inr ⟨by simp [Op.sets, hf], .inr (.inr ⟨by simp, by simp, _, _, _, _, _, rfl⟩)⟩
    | some v => simp only [hf] at e; cases e; exact .inl ⟨now, v, o, _, by simp [Op.sets, hf], rfl, rfl⟩
  | read a => cases e; exact .inr ⟨rfl, .inr (.inr ⟨by simp, by simp, _, _, _, _, _, rfl⟩)⟩
  | assign a v => cases e; exact .inr ⟨rfl, .inr (.inr ⟨by simp, by simp, by cases a <;> exact ⟨_, _, _, _, _, rfl⟩⟩)⟩
  | subscribe => cases e; exact .inr ⟨rfl, .inr (.inr ⟨by simp, by simp, _, _, _, _, _, rfl⟩)⟩
  | unsubscribe k => cases e; exact .inr ⟨rfl, .inr (.inr ⟨by simp, by simp, _, _, _, _, _, rfl⟩)⟩
  | frame now =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q; exact .inr ⟨rfl, .inl ⟨now, rfl, e⟩⟩
  | micro => cases e; exact .inr ⟨rfl, .inr (.inl ⟨rfl, rfl⟩)⟩

/-- What a `set` that is not immediate leaves: only the target, the token, the promises, the frame task, the times and the inverse mass change.
    (sec-legacy-spring steps 4 to 6) -/
theorem set_keeps {J : Js} {w : St} {o : Props} (h : immediate J w o = false) (now : Dbl) (v : Val) :
    let w' := set J w now v o
    w'.val = w.val ∧ w'.tgt = v ∧ w'.last = w.last ∧ w'.out = w.out ∧ w'.moving = true ∧ w'.token = some w.proms.length ∧
      w'.proms = w.proms ++ [.pending] ∧ w'.im = (soften J w o).im ∧ w'.r = (soften J w o).r ∧
      w'.lastTime = (if w.moving then w.lastTime else now) ∧ w'.cancel = w.stopping ∧ (∀ a, w'.get a = w.get a) := by
  cases ht : w.task with
  | some i => rw [set_moving_eq h ht]; simp [St.moving, St.stopping, ht]; intro a; cases a <;> rfl
  | none => rw [set_start_eq h ht]; simp [St.moving, St.stopping, ht]; intro a; cases a <;> rfl

theorem soften_params {J : Js} {w : St} {a : List (Val × Val)} {o : Props} : soften J { w with asked := a } o = { soften J w o with asked := a } := by
  simp only [soften]; split <;> rfl

/-! ### lib.motion.legacy.spring.set-options -/

/-- lib.motion.legacy.spring.set-options: `set` is a function of the options `hard` and `soft` alone, so `instant`, `preserveMomentum` and every
    other option change nothing, in every state; and with a value that is not `undefined` or `null`, and a `stiffness` or `damping` that is
    not at least 1, a `set` with only other options leaves the value and calls no subscriber, also in every program that follows without a
    frame or a further `set`. -/
theorem spring_set_options (J : Js) (w : St) (now : Dbl) (v : Val) (o : Props) :
    (∀ o' : Props, o' "hard" = o "hard" → o' "soft" = o "soft" → set J w now v o' = set J w now v o) ∧
    (w.val.nullish = false → (atLeastOne (J.num w.k) = false ∨ atLeastOne (J.num w.c) = false) → o "hard" = .undef → o "soft" = .undef →
      ∃ w1, step J w (.set now v o) = some (w1, .promise w.proms.length) ∧ w1.val = w.val ∧ w1.out = w.out ∧ w1.im = w.im ∧
        ∀ ops w', (∀ op ∈ ops, op.other = true ∧ ∀ t, op ≠ .frame t) → run J w1 ops = some w' → w'.val = w.val) := by
  refine ⟨fun o' h s => ?_, fun hv hk hh hs => ?_⟩
  · simp only [set, immediate, soften, h, s]
  · have hi : immediate J w o = false := by rcases hk with h | h <;> simp [immediate, hv, hh, h, Val.truthy]
    have k := set_keeps hi now v
    refine ⟨_, rfl, k.1, k.2.2.2.1, by rw [k.2.2.2.2.2.2.2.1]; simp [soften, hs, Val.truthy], ?_⟩
    have gen : ∀ (ops : List Op) (x w' : St), (∀ op ∈ ops, op.other = true ∧ ∀ t, op ≠ .frame t) → run J x ops = some w' → w'.val = x.val := by
      intro ops
      induction ops with
      | nil => intro x w' _ e; cases e; rfl
      | cons op ops ih =>
        intro x w' h e
        obtain ⟨x1, r, e1, e2⟩ := run_cons e
        rw [ih x1 w' (fun op hop => h op (by simp [hop])) e2]
        have ho := h op (by simp)
        rcases step_cases e1 with ⟨_, _, _, _, s, _⟩ | ⟨_, ⟨t, rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩
        · rw [other_sets ho.1] at s; cases s
        · exact absurd rfl (ho.2 t)
        · rw [microtasks_eq]
        · rfl
    exact fun ops w' h e => (gen ops _ w' h e).trans k.1

/-! ### lib.motion.legacy.spring.store -/

/-- Whether an operation writes the value (sec-legacy-spring steps 3.c and 5.b.vi): an immediate `set`, or a frame in which the store moves. -/
def writes (J : Js) (w : St) (op : Op) : Bool :=
  match op with
  | .frame _ => w.moving && !w.cancel
  | op => match op.sets w with
    | some (_, _, o) => immediate J w o
    | none => false

/-- The values that a program writes, in order. (sec-legacy-spring) -/
def written (J : Js) (w : St) : List Op → List Val
  | [] => []
  | op :: ops => match step J w op with
    | some (w', _) => (if writes J w op then [w'.val] else []) ++ written J w' ops
    | none => []

/-- When SafeNotEqual is false, the values are the same, or Numbers that are strictly equal (the two zeros). (sec-safenotequal) -/
theorem not_safeNotEqual {a b : Val} (h : safeNotEqual a b = false) : a = b ∨ ∃ x y, a = .num x ∧ b = .num y ∧ x.seq y = true := by
  unfold safeNotEqual at h
  split at h
  · rename_i ha
    left
    have nan : ∀ x : Val, isNaN x = true → x = .num .nan := fun x hx => by
      cases x <;> simp [isNaN] at hx
      split at hx <;> simp_all
    rw [nan a ha, nan b (by simpa using h)]
  · cases a <;> cases b <;> simp [isObject, strictEq] at h <;> first | (left; simp [h]; done) | (right; exact ⟨_, _, rfl, rfl, by simpa using h⟩)

/-- One operation, for a subscriber `h`: if the operation writes the value, the subscriber is called once with the new value if this is SafeNotEqual
    to the value of the store, and not otherwise; if it does not write it, the value stays and nobody is called. (lib.motion.legacy.spring.store) -/
theorem step_fed {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) {h : Nat} (l : w.out.live h)
    (hu : op ≠ .unsubscribe h) : Fed h w.out w'.out (if writes J w op then [w'.val] else []) ∧ (writes J w op = false → w'.val = w.val) := by
  have sets : ∀ now v o a, Fed h w.out (set J { w with asked := a } now v o).out (if immediate J w o then [(set J { w with asked := a } now v o).val] else []) ∧
      (immediate J w o = false → (set J { w with asked := a } now v o).val = w.val) := fun now v o a => by
    have hi : immediate J { w with asked := a } o = immediate J w o := rfl
    cases h1 : immediate J w o with
    | true => rw [set_immediate_eq (hi.trans h1)]; exact ⟨Fed.write I.good l v, by simp⟩
    | false =>
      have k := set_keeps (hi.trans h1) now v
      rw [k.2.2.2.1]; exact ⟨Fed.refl I.good l, fun _ => k.1⟩
  cases op with
  | set now v o => cases e; exact sets now v o w.asked
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.tgt w.val with
    | none => simp only [hf] at e; cases e; simp only [writes, Op.sets, hf]; exact ⟨Fed.refl I.good l, fun _ => trivial⟩
    | some v => simp only [hf] at e; cases e; simp only [writes, Op.sets, hf, Option.map_some]; exact sets now v o _
  | read a => cases e; exact ⟨Fed.refl I.good l, fun _ => rfl⟩
  | assign a v => cases e; cases a <;> exact ⟨Fed.refl I.good l, fun _ => rfl⟩
  | subscribe => cases e; exact ⟨Fed.subscribe I.good l, fun _ => rfl⟩
  | unsubscribe k => cases e; exact ⟨Fed.unsubscribe I.good l (fun q => hu (by rw [q])), fun _ => rfl⟩
  | micro => cases e; rw [microtasks_eq]; exact ⟨Fed.refl I.good l, fun _ => rfl⟩
  | frame now =>
    simp only [step, Option.map_eq_some_iff] at e
    obtain ⟨w1, e, q⟩ := e
    cases q
    simp only [writes]
    cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; simp only [St.moving, ht]; exact ⟨Fed.refl I.good l, fun _ => trivial⟩
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨a, b⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [a hc] at e; cases e; simp only [St.moving, ht, hc]; exact ⟨Fed.refl I.good l, fun _ => rfl⟩
      · rw [b hc] at e
        split at e
        · cases e
        · rename_i next s _
          simp only [St.moving, ht, hc]
          cases s <;> cases e <;> exact ⟨Fed.write I.good l next, by simp⟩

/-- lib.motion.legacy.spring.store: in every state that a program reaches, `subscribe` calls the subscriber once, before it returns, with the value of the
    store, which is the current value (or the other zero, which subscribers do not see replace the first). In every program that
    follows, until its unsubscriber is called, the subscriber is called with exactly those of the written values that are SafeNotEqual to the value before
    them, in order; an operation that writes nothing leaves the value. -/
theorem spring_store {J : Js} {w : St} (R : Reach J w) :
    let h := w.out.count
    ∃ w1, step J w .subscribe = some (w1, .subscriber h) ∧ w1.val = w.val ∧ w1.out.got h = [w.out.value] ∧
      (w.out.value = w.val ∨ safeNotEqual w.out.value w.val = false) ∧
      (∀ ops w2, (∀ op ∈ ops, op ≠ .unsubscribe h) → run J w1 ops = some w2 →
        w2.out.got h = w.out.value :: changes safeNotEqual w.out.value (written J w1 ops) ∧
        ∀ op w3 x, op ≠ .unsubscribe h → step J w2 op = some (w3, x) →
          (writes J w2 op = true → w3.out.got h = w2.out.got h ++ if safeNotEqual w2.out.value w3.val then [w3.val] else []) ∧
          (writes J w2 op = false → w3.val = w2.val ∧ w3.out.got h = w2.out.got h)) := by
  intro h
  have I := R.inv
  have s := subscribe_spec I.good
  have I1 : Inv { w with out := w.out.subscribe } := inv_step (J := J) (op := .subscribe) I rfl
  refine ⟨_, rfl, rfl, s.2.2.2.2.1, I.value, ?_⟩
  have gen : ∀ (ops : List Op) (x y : St), Inv x → x.out.live h → (∀ op ∈ ops, op ≠ .unsubscribe h) → run J x ops = some y →
      Inv y ∧ Fed h x.out y.out (written J x ops) := by
    intro ops
    induction ops with
    | nil => intro x y Ix l _ e; cases e; exact ⟨Ix, Fed.refl Ix.good l⟩
    | cons op ops ih =>
      intro x y Ix l hu e
      obtain ⟨x1, r, e1, e2⟩ := run_cons e
      have F := (step_fed Ix e1 l (hu op (by simp))).1
      obtain ⟨Iy, G⟩ := ih x1 y (inv_step Ix e1) F.live (fun op hop => hu op (by simp [hop])) e2
      refine ⟨Iy, ?_⟩
      simp only [written, e1]
      exact F.trans G
  intro ops w2 hu e
  obtain ⟨I2, F⟩ := gen ops _ w2 I1 s.2.2.2.1 hu e
  refine ⟨?_, fun op w3 x hop e3 => ?_⟩
  · have g0 : w.out.subscribe.got h = [w.out.value] := s.2.2.2.2.1
    rw [F.got]
    show w.out.subscribe.got h ++ changes w.out.sn w.out.subscribe.value _ = _
    rw [g0, s.2.1, I.sn]; rfl
  · have G := step_fed I2 e3 F.live hop
    constructor <;> intro hw
    · have := G.1.got
      rw [this, I2.sn]; simp [hw, changes]
    · refine ⟨G.2 hw, ?_⟩
      have := G.1.got
      rw [this]; simp [hw, changes]

end Pkg21StdlibMotion11
end SvelteStdlib
