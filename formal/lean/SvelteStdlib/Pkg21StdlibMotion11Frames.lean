/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-11: the requirements of sec-legacy-spring about the frames of a moving store, its
  properties, an immediate `set`, the option `soft`, `update`, and the promises.
-/
import SvelteStdlib.Pkg21StdlibMotion11Reqs

namespace SvelteStdlib
namespace Pkg21StdlibMotion11

open Motion Pkg21StdlibMotion01
open Pkg21StdlibMotion07 (Val Js PState Task Ctx stepV recover recovered recovered_add timeStep elapsed)

/-! ### lib.motion.legacy.spring.step -/

/-- The time `t` and the value `l` from which the next frame computes the elapsed time and the velocity, after an operation in the state `w`: those of
    the last frame in which the store moved (its time, and the value before it); an immediate `set` gives its time and its value, and a `set` that
    starts a movement its time. (sec-legacy-spring steps 3.b, 5.a and 5.b.vi) -/
def before (J : Js) (w : St) (h : Dbl × Val) (op : Op) : Dbl × Val :=
  match op with
  | .frame now => if w.moving && !w.cancel then (now, w.val) else h
  | op => match op.sets w with
    | some (now, v, o) => if immediate J w o then (now, v) else if w.moving then h else (now, h.2)
    | none => h

/-- `before` after a program. (sec-legacy-spring) -/
def history (J : Js) (w : St) (h : Dbl × Val) : List Op → Dbl × Val
  | [] => h
  | op :: ops => match step J w op with
    | some (w', _) => history J w' (before J w h op) ops
    | none => h

theorem before_step {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) :
    (w'.lastTime, w'.last) = before J w (w.lastTime, w.last) op := by
  have C := step_cases e; clear e
  rcases C with ⟨now, v, o, a, s, rfl, _⟩ | ⟨s, ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨nf, _, _, _, _, _, _, rfl⟩⟩
  · have hb : before J w (w.lastTime, w.last) op = if immediate J w o then (now, v) else if w.moving then (w.lastTime, w.last) else (now, w.last) := by
      cases op <;> first | (cases s; done) | (simp only [before, s])
    rw [hb]
    have hi : immediate J { w with asked := a } o = immediate J w o := rfl
    cases h1 : immediate J w o with
    | true => rw [set_immediate_eq (hi.trans h1)]; rfl
    | false =>
      have k := set_keeps (hi.trans h1) now v
      rw [k.2.2.1, k.2.2.2.2.2.2.2.2.2.1]
      have : St.moving { w with asked := a } = w.moving := rfl
      rw [this]
      cases w.moving <;> rfl
  · simp only [before]
    cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; simp [St.moving, ht]
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨a, b⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [a hc] at e; cases e; simp [St.moving, ht, hc, stopped]
      · rw [b hc] at e
        split at e
        · cases e
        · rename_i next s _
          simp only [St.moving, ht, hc]
          cases s <;> cases e <;> rfl
  · rw [microtasks_eq]; rfl
  · cases op <;> first | rfl | skip
    · cases s
    · simp only [before, s]; rfl
    · exact absurd rfl (nf _)

theorem history_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (e : run J w ops = some w') :
    (w'.lastTime, w'.last) = history J w (w.lastTime, w.last) ops := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    rw [ih (inv_step I h1) h2, before_step I h1]
    simp only [history, h1]

/-- What a frame at `now` does with a store when SpringStep gets the Record `x`, the last value `l`, the value and the target: its result is
    the new value, the subscribers get it if it is SafeNotEqual to the one before, and the store moves on unless every component has settled.
    If SpringStep throws, or its result is implementation-defined, the frame has no result. (sec-legacy-spring step 5.b) -/
def FrameIs (J : Js) (w : St) (now : Dbl) (x : Ctx) (l : Val) : Prop :=
  match stepV J x l w.val w.tgt with
  | .ok (v, settled) => ∃ w', step J w (.frame now) = some (w', .none) ∧ w'.val = v ∧ w'.moving = !settled ∧ w'.tgt = w.tgt ∧
      ∀ h, w.out.live h → w'.out.got h = w.out.got h ++ if safeNotEqual w.out.value v then [v] else []
  | .error _ => step J w (.frame now) = none

theorem frame_is {J : Js} {w : St} (I : Inv w) (hm : w.moving = true) (hc : w.cancel = false) (now : Dbl) :
    FrameIs J w now (ctxOf J w (recover w.r w.im) w.lastTime now) w.last := by
  obtain ⟨i, ht⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨t, d, h1, _⟩ := I.mov i ht
  have b := (frame_eq (J := J) I ht h1 now).2 hc
  unfold FrameIs
  generalize hr : stepV J (ctxOf J w (recover w.r w.im) w.lastTime now) w.last w.val w.tgt = r at b
  match r with
  | .error e => simp only [step, b]; rfl
  | .ok (v, s) =>
    have e : step J w (.frame now) = some (advanced w now v s t.waits i, .none) := by simp only [step, b]; rfl
    refine ⟨_, e, ?_, ?_, ?_, fun h l => ?_⟩
    · cases s <;> rfl
    · cases s <;> simp [advanced, St.moving, ht]
    · cases s <;> rfl
    · have := ((write_spec I.good v).2.2.2.2 h).1 l
      rw [I.sn] at this
      cases s <;> exact this

/-- lib.motion.legacy.spring.step: after every program on a new store, while the store is moving, a frame at any time `now` makes the value the result of
    SpringStep, the operation of `Spring` (`stepV`, lib.motion.spring.step), for the last value, the value and the target, with the current
    `stiffness`, `damping` and `precision`, the recovered inverse mass, and the time step `min(now - t, 1000 / 30) * 60 / 1000`, where the
    time `t` and the last value come from the program alone (`history`): the time of the previous frame and the value before it. The
    hypothesis `cancel = false` excludes only a store that an immediate `set` is stopping (lib.motion.legacy.spring.immediate). -/
theorem spring_step {J : Js} {v0 : Val} {o0 : Props} {ops : List Op} {w : St} (e : run J (construct v0 o0) ops = some w)
    (hm : w.moving = true) (hc : w.cancel = false) (now : Dbl) :
    let h := history J (construct v0 o0) (.nan, v0) ops
    FrameIs J w now ⟨recover w.r w.im, J.num (w.get .stiffness), J.num (w.get .damping), w.get .precision, timeStep (elapsed now h.1)⟩ h.2 := by
  intro h
  have q : (w.lastTime, w.last) = h := history_run (inv_construct v0 o0) e
  have := frame_is (J := J) (Reach.inv ⟨v0, o0, ops, e⟩) hm hc now
  rw [← q]; exact this

/-! ### lib.motion.legacy.spring.params -/

/-- The value of the last assignment of the property `a` in a program. (sec-legacy-spring) -/
def lastAssigned (a : Slot) : List Op → Option Val
  | [] => none
  | op :: ops => match lastAssigned a ops with
    | some v => some v
    | none => match op with
      | .assign b v => if b = a then some v else none
      | _ => none

theorem get_step {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) (a : Slot) :
    w'.get a = (lastAssigned a [op]).getD (w.get a) := by
  have sets : ∀ now v o l, (set J { w with asked := l } now v o).get a = w.get a := fun now v o l => by
    cases h1 : immediate J { w with asked := l } o with
    | true => rw [set_immediate_eq h1]; cases a <;> rfl
    | false => rw [(set_keeps h1 now v).2.2.2.2.2.2.2.2.2.2.2]; cases a <;> rfl
  cases op with
  | set now v o => cases e; exact sets now v o w.asked
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.tgt w.val with
    | none => simp only [hf] at e; cases e; cases a <;> rfl
    | some v => simp only [hf] at e; cases e; exact sets now v o _
  | read b => cases e; rfl
  | assign b v => cases e; cases a <;> cases b <;> rfl
  | subscribe => cases e; cases a <;> rfl
  | unsubscribe k => cases e; cases a <;> rfl
  | micro => cases e; rw [microtasks_eq]; cases a <;> rfl
  | frame now =>
    simp only [step, Option.map_eq_some_iff] at e
    replace ⟨w1, e, q⟩ := e
    cases q
    cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; rfl
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨x, y⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [x hc] at e; cases e; cases a <;> rfl
      · rw [y hc] at e
        split at e
        · cases e
        · rename_i next s _
          cases s <;> cases e <;> cases a <;> rfl

theorem get_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (e : run J w ops = some w') (a : Slot) :
    w'.get a = (lastAssigned a ops).getD (w.get a) := by
  induction ops generalizing w with
  | nil => cases e; rfl
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    rw [ih (inv_step I h1) h2, get_step I h1 a]
    simp only [lastAssigned]
    cases lastAssigned a ops <;> rfl

/-- Assignments change nothing but the properties. (sec-legacy-spring) -/
theorem assigns_run {J : Js} {w w' : St} {as : List Op} (ha : ∀ op ∈ as, ∃ a v, op = .assign a v) (e : run J w as = some w') :
    ∃ k c p, w' = { w with k := k, c := c, p := p } := by
  induction as generalizing w with
  | nil => cases e; exact ⟨_, _, _, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨a, v, rfl⟩ := ha op (by simp)
    obtain ⟨k, c, p, rfl⟩ := ih (fun op h => ha op (by simp [h])) h2
    cases h1; cases a <;> exact ⟨_, _, _, rfl⟩

/-- The default of a property. (sec-legacy-spring) -/
def dflt : Slot → Dbl
  | .stiffness => litD 15 2
  | .damping => litD 8 1
  | .precision => litD 1 2

/-- The name of a property. (sec-legacy-spring) -/
def Slot.name : Slot → String
  | .stiffness => "stiffness"
  | .damping => "damping"
  | .precision => "precision"

/-- lib.motion.legacy.spring.params: after every program on a new store, a property reads as the last value that was assigned to it, without clamping;
    before an assignment as the option, not clamped, or 0.15, 0.8 and 0.01 if the option is `undefined` or missing. Assignments, in any number,
    call no subscriber and leave the value; if the store is moving, its next frame is SpringStep with the properties as they are after
    them, and everything else as before them. -/
theorem spring_params {J : Js} {v0 : Val} {o0 : Props} {ops : List Op} {w : St} (e : run J (construct v0 o0) ops = some w) :
    (∀ a, step J w (.read a) = some (w, .value ((lastAssigned a ops).getD
      (if (o0 a.name).isUndef then .num (dflt a) else o0 a.name)))) ∧
    ∀ as, (∀ op ∈ as, ∃ a v, op = .assign a v) → ∃ w1, run J w as = some w1 ∧ w1.val = w.val ∧ w1.out = w.out ∧
      (w.moving = true → w.cancel = false → ∀ now,
        let prop := fun a => (lastAssigned a as).getD (w.get a)
        FrameIs J w1 now ⟨recover w.r w.im, J.num (prop .stiffness), J.num (prop .damping), prop .precision, timeStep (elapsed now w.lastTime)⟩ w.last) := by
  have I := Reach.inv ⟨v0, o0, ops, e⟩
  refine ⟨fun a => ?_, fun as ha => ?_⟩
  · have := get_run (inv_construct v0 o0) e a
    simp only [step, this]
    congr 5
    cases a <;> rfl
  · have ex : ∀ (as : List Op) (w : St), (∀ op ∈ as, ∃ a v, op = .assign a v) → ∃ w1, run J w as = some w1 := by
      intro as
      induction as with
      | nil => exact fun w _ => ⟨w, rfl⟩
      | cons op as ih =>
        intro w ha
        obtain ⟨a, v, rfl⟩ := ha op (by simp)
        exact ih (w.assign a v) (fun op h => ha op (by simp [h]))
    obtain ⟨w1, e1⟩ := ex as w ha
    have g := get_run (J := J) I e1
    have I1 := inv_run I e1
    obtain ⟨k, c, p, rfl⟩ := assigns_run ha e1
    refine ⟨_, e1, rfl, rfl, fun hm hc now => ?_⟩
    intro prop
    have := frame_is (J := J) I1 hm hc now
    rw [show prop .stiffness = k from (g .stiffness).symm, show prop .damping = c from (g .damping).symm,
      show prop .precision = p from (g .precision).symm]
    exact this

/-! ### lib.motion.legacy.spring.immediate -/

/-- A store whose value nothing but a `set` changes: it does not move, or an immediate `set` is stopping it. (sec-legacy-spring step 5.b.i) -/
def Resting (w : St) : Prop := w.moving = true → w.cancel = true

/-- An operation that is not a `set` on a resting store. -/
theorem resting_step {J : Js} {w w' : St} (I : Inv w) (hr : Resting w) {op : Op} {x : Res} (ho : op.other = true)
    (e : step J w op = some (w', x)) : Resting w' ∧ w'.val = w.val ∧ w'.tgt = w.tgt ∧ w'.token = w.token := by
  have C := step_cases e; clear e
  rcases C with ⟨_, _, _, _, s, _⟩ | ⟨_, ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · rw [other_sets ho] at s; cases s
  · cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; exact ⟨hr, rfl, rfl, rfl⟩
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      rw [(frame_eq (J := J) I ht h1 now).1 (hr (by simp [St.moving, ht]))] at e
      cases e
      exact ⟨fun h => by simp [stopped, St.moving] at h, rfl, rfl, rfl⟩
  · rw [microtasks_eq]; exact ⟨hr, rfl, rfl, rfl⟩
  · exact ⟨hr, rfl, rfl, rfl⟩

/-- Promises that are fulfilled stay fulfilled, and no operation removes one. (sec-legacy-spring step 6) -/
theorem fulfilled_step {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) {d : Nat}
    (hd : w.proms[d]? = some .fulfilled) : w'.proms[d]? = some .fulfilled := by
  have app : ∀ q : PState, (w.proms ++ [q])[d]? = some .fulfilled := fun q => by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hd).1, hd]
  have C := step_cases e; clear e
  rcases C with ⟨now, v, o, a, s, rfl, _⟩ | ⟨_, ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · cases h1 : immediate J { w with asked := a } o with
    | true => rw [set_immediate_eq h1]; exact app _
    | false => rw [(set_keeps h1 now v).2.2.2.2.2.2.1]; exact app _
  · cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; exact hd
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨a, b⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [a hc] at e; cases e; exact hd
      · rw [b hc] at e
        split at e
        · cases e
        · rename_i next s _
          cases s <;> cases e <;> exact hd
  · rw [(micro_proms w d).2, hd]; simp
  · exact hd

theorem fulfilled_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (e : run J w ops = some w') {d : Nat}
    (hd : w.proms[d]? = some .fulfilled) : w'.proms[d]? = some .fulfilled := by
  induction ops generalizing w with
  | nil => cases e; exact hd
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    exact ih (inv_step I h1) h2 (fulfilled_step I h1 hd)

/-- lib.motion.legacy.spring.immediate: in every state that a program reaches, if the value is `undefined` or `null`, or the option `hard` is truthy, or
    `stiffness` and `damping` are both at least 1, `set(v)` makes `v` the value before it returns, calls the subscribers with it if it is SafeNotEqual to the
    value before, and returns a promise that is resolved already. In every program that follows without another `set`, frames included, the
    value stays `v`: a movement that was running is stopped. -/
theorem spring_immediate {J : Js} {w : St} (R : Reach J w) (now : Dbl) (v : Val) {o : Props}
    (hi : w.val.nullish = true ∨ (o "hard").truthy = true ∨ atLeastOne (J.num w.k) = true ∧ atLeastOne (J.num w.c) = true) :
    let d := w.proms.length
    ∃ w1, step J w (.set now v o) = some (w1, .promise d) ∧ w1.val = v ∧ w1.tgt = v ∧ w1.proms[d]? = some .fulfilled ∧
      (∀ h, w.out.live h → w1.out.got h = w.out.got h ++ if safeNotEqual w.out.value v then [v] else []) ∧
      ∀ ops w2, run J w1 ops = some w2 → w2.proms[d]? = some .fulfilled ∧
        ((∀ op ∈ ops, op.other = true) → w2.val = v ∧ w2.tgt = v ∧ ∀ t w3, step J w2 (.frame t) = some (w3, .none) → w3.moving = false) := by
  intro d
  have hi : immediate J w o = true := by
    rcases hi with h | h | ⟨h1, h2⟩ <;> simp [immediate, *]
  have I := R.inv
  have I1 : Inv (set J w now v o) := inv_set I now v o
  have E := set_immediate_eq hi now v
  have hp : (set J w now v o).proms[d]? = some .fulfilled := by rw [E]; simp [d]
  refine ⟨_, rfl, by rw [E], by rw [E], hp, fun h l => ?_, fun ops w2 e => ⟨fulfilled_run I1 e hp, fun ho => ?_⟩⟩
  · rw [E]; have := ((write_spec I.good v).2.2.2.2 h).1 l; rw [I.sn] at this; exact this
  · have gen : ∀ (ops : List Op) (x y : St), Inv x → Resting x → (∀ op ∈ ops, op.other = true) → run J x ops = some y →
        Inv y ∧ Resting y ∧ y.val = x.val ∧ y.tgt = x.tgt := by
      intro ops
      induction ops with
      | nil => intro x y I r _ e; cases e; exact ⟨I, r, rfl, rfl⟩
      | cons op ops ih =>
        intro x y I r h e
        obtain ⟨x1, z, e1, e2⟩ := run_cons e
        obtain ⟨a, b, c, _⟩ := resting_step I r (h op (by simp)) e1
        obtain ⟨p, q, s, t⟩ := ih x1 y (inv_step I e1) a (fun op hop => h op (by simp [hop])) e2
        exact ⟨p, q, s.trans b, t.trans c⟩
    obtain ⟨I2, r, a, b⟩ := gen ops _ w2 I1 (fun _ => by rw [E]) ho e
    refine ⟨a.trans (by rw [E]), b.trans (by rw [E]), fun t w3 e3 => ?_⟩
    simp only [step, Option.map_eq_some_iff] at e3
    obtain ⟨w4, e3, q⟩ := e3
    cases q
    cases ht : w2.task with
    | none => rw [frame_idle I2 ht] at e3; cases e3; simp [St.moving, ht]
    | some i =>
      obtain ⟨u, d, h1, _⟩ := I2.mov i ht
      rw [(frame_eq (J := J) I2 ht h1 t).1 (r (by simp [St.moving, ht]))] at e3
      cases e3; rfl

/-! ### lib.motion.legacy.spring.soft -/

/-- An operation that calls `set` with a truthy option `soft`. (sec-legacy-spring step 4) -/
def Op.soft : Op → Bool
  | .set _ _ o => (o "soft").truthy
  | .update _ _ o => (o "soft").truthy
  | _ => false

/-- 1 for a frame in which the store moves, 0 for every other operation. (sec-legacy-spring step 5.b.ii) -/
def moves (w : St) : Op → Nat
  | .frame _ => if w.moving && !w.cancel then 1 else 0
  | _ => 0

/-- The number of frames of a program in which the store moves. (sec-legacy-spring) -/
def movingFrames (J : Js) (w : St) : List Op → Nat
  | [] => 0
  | op :: ops => match step J w op with
    | some (w', _) => moves w op + movingFrames J w' ops
    | none => 0

theorem im_step {J : Js} {w w' : St} (I : Inv w) {op : Op} (hs : op.soft = false) {x : Res} (e : step J w op = some (w', x)) :
    w'.r = w.r ∧ w'.im = recovered w.r w.im (moves w op) := by
  have sets : ∀ now v (o : Props) a, (o "soft").truthy = false →
      (set J { w with asked := a } now v o).r = w.r ∧ (set J { w with asked := a } now v o).im = w.im := fun now v o a h => by
    cases h1 : immediate J { w with asked := a } o with
    | true => rw [set_immediate_eq h1]; exact ⟨rfl, rfl⟩
    | false =>
      have k := set_keeps h1 now v
      rw [k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.1]; simp [soften, h]
  cases op with
  | set now v o => cases e; exact sets now v o w.asked hs
  | update now fn o =>
    simp only [step, update] at e
    cases hf : fn w.tgt w.val with
    | none => simp only [hf] at e; cases e; exact ⟨rfl, rfl⟩
    | some v => simp only [hf] at e; cases e; exact sets now v o _ hs
  | read a => cases e; exact ⟨rfl, rfl⟩
  | assign a v => cases e; cases a <;> exact ⟨rfl, rfl⟩
  | subscribe => cases e; exact ⟨rfl, rfl⟩
  | unsubscribe k => cases e; exact ⟨rfl, rfl⟩
  | micro => cases e; rw [microtasks_eq]; exact ⟨rfl, rfl⟩
  | frame now =>
    simp only [step, Option.map_eq_some_iff] at e
    replace ⟨w1, e, q⟩ := e
    cases q
    cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; simp [moves, St.moving, ht, recovered]
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨a, b⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [a hc] at e; cases e; simp [moves, St.moving, ht, hc, recovered, stopped]
      · rw [b hc] at e
        split at e
        · cases e
        · rename_i next s _
          cases s <;> cases e <;> simp [moves, St.moving, ht, hc, recovered, advanced]

theorem im_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (hs : ∀ op ∈ ops, op.soft = false) (e : run J w ops = some w') :
    w'.r = w.r ∧ w'.im = recovered w.r w.im (movingFrames J w ops) := by
  induction ops generalizing w with
  | nil => cases e; exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨a, b⟩ := im_step I (hs op (by simp)) h1
    obtain ⟨c, d⟩ := ih (inv_step I h1) (fun op h => hs op (by simp [h])) h2
    refine ⟨c.trans a, ?_⟩
    rw [d, a, b, recovered_add]
    simp only [movingFrames, h1]

/-- lib.motion.legacy.spring.soft: in every state that a program reaches, a `set` that is not immediate with a truthy option `soft` makes the inverse mass 0. In every
    program that follows without another such option, the inverse mass is that of as many recoveries `Math.min(im + 1 / (rate * 60), 1)` from 0
    as there were frames in which the store moved (`recovered`, with `recover_spec` of Pkg21StdlibMotion07Frames.lean), the rate being 0.5 for
    `soft: true` and ToNumber of the option else; and the next frame of the moving store is SpringStep with one recovery more. -/
theorem spring_soft {J : Js} {w : St} (R : Reach J w) (now : Dbl) (v : Val) {o : Props} (hi : immediate J w o = false) (hs : (o "soft").truthy = true) :
    let r := fun rate : Dbl => (litD 1 0).div (rate.mul (litD 60 0))
    ∃ w1 rate, step J w (.set now v o) = some (w1, .promise w.proms.length) ∧ w1.im = .zero false ∧
      (o "soft" = .bool true → rate = litD 5 1) ∧ (o "soft" ≠ .bool true → rate = J.num (o "soft")) ∧
      ∀ ops w2, (∀ op ∈ ops, op.soft = false) → run J w1 ops = some w2 →
        w2.im = recovered (r rate) (.zero false) (movingFrames J w1 ops) ∧
        (w2.moving = true → w2.cancel = false → ∀ t,
          FrameIs J w2 t (ctxOf J w2 (recovered (r rate) (.zero false) (movingFrames J w1 ops + 1)) w2.lastTime t) w2.last) := by
  intro r
  have k := set_keeps hi now v
  have him : (set J w now v o).im = .zero false := by rw [k.2.2.2.2.2.2.2.1]; simp only [soften, hs, ite_true]; decide +kernel
  have hr : (set J w now v o).r = r (softRate J (o "soft")) := by rw [k.2.2.2.2.2.2.2.2.1]; simp only [soften, hs, ite_true]; rfl
  refine ⟨_, softRate J (o "soft"), rfl, him, fun h => by rw [h]; rfl, fun h => ?_, fun ops w2 ho e => ?_⟩
  · unfold softRate; split
    · rename_i h'; exact absurd h' h
    · rfl
  · have I1 : Inv (set J w now v o) := inv_set R.inv now v o
    obtain ⟨a, b⟩ := im_run I1 ho e
    rw [him, hr] at b; rw [hr] at a
    refine ⟨b, fun hm hc t => ?_⟩
    have := frame_is (J := J) (inv_run I1 e) hm hc t
    rw [a, b] at this
    exact this

/-! ### lib.motion.legacy.spring.update -/

theorem set_asked (J : Js) (w : St) (a : List (Val × Val)) (now : Dbl) (v : Val) (o : Props) :
    set J { w with asked := a } now v o = { set J w now v o with asked := a } := by
  have hi : immediate J { w with asked := a } o = immediate J w o := rfl
  cases h : immediate J w o with
  | true => rw [set_immediate_eq h, set_immediate_eq (hi.trans h)]
  | false =>
    rcases Option.eq_none_or_eq_some w.task with ht | ⟨i, ht⟩
    · rw [set_start_eq h ht, set_start_eq (hi.trans h) ht, soften_params]
    · rw [set_moving_eq h ht, set_moving_eq (hi.trans h) ht, soften_params]

/-- Operations other than `set` and `update` keep the target value and the current token, and set no cancel flag. (sec-legacy-spring) -/
theorem other_step {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (ho : op.other = true) (e : step J w op = some (w', x)) :
    w'.tgt = w.tgt ∧ w'.token = w.token ∧ (w.cancel = false → w'.cancel = false) := by
  have C := step_cases e; clear e
  rcases C with ⟨_, _, _, _, s, _⟩ | ⟨_, ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · rw [other_sets ho] at s; cases s
  · cases ht : w.task with
    | none => rw [frame_idle I ht] at e; cases e; exact ⟨rfl, rfl, id⟩
    | some i =>
      obtain ⟨t, d, h1, _⟩ := I.mov i ht
      obtain ⟨a, b⟩ := frame_eq (J := J) I ht h1 now
      rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
      · rw [a hc] at e; cases e; exact ⟨rfl, rfl, fun _ => rfl⟩
      · rw [b hc] at e
        split at e
        · cases e
        · rename_i next s _
          cases s <;> cases e <;> exact ⟨rfl, rfl, id⟩
  · rw [microtasks_eq]; exact ⟨rfl, rfl, id⟩
  · exact ⟨rfl, rfl, id⟩

theorem other_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (ho : ∀ op ∈ ops, op.other = true) (e : run J w ops = some w') :
    w'.tgt = w.tgt ∧ w'.token = w.token ∧ (w.cancel = false → w'.cancel = false) := by
  induction ops generalizing w with
  | nil => cases e; exact ⟨rfl, rfl, id⟩
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨a, b, c⟩ := other_step I (ho op (by simp)) h1
    obtain ⟨a', b', c'⟩ := ih (inv_step I h1) (fun op h => ho op (by simp [h])) h2
    exact ⟨a'.trans a, b'.trans b, fun h => c' (c h)⟩

theorem set_tgt (J : Js) (w : St) (now : Dbl) (v : Val) (o : Props) : (set J w now v o).tgt = v := by
  cases h : immediate J w o with
  | true => rw [set_immediate_eq h]
  | false => exact (set_keeps h now v).2.1

/-- lib.motion.legacy.spring.update: after a `set(v)` in any reachable state and any program `ops` without another one, `update(fn, o)` calls `fn` once, with
    `v` (the target value) and the current value, also while the store is moving. If `fn` returns `r`, the state and the returned
    promise are those of `set(r, o)`, but for the log of the call; if it throws, `set` is not performed. -/
theorem spring_update {J : Js} {w0 : St} (R : Reach J w0) {t : Dbl} {v : Val} {o0 : Props} {ops : List Op} {w : St}
    (ho : ∀ op ∈ ops, op.other = true) (e : run J (set J w0 t v o0) ops = some w) (now : Dbl) (fn : Val → Val → Option Val) (o : Props) :
    w.tgt = v ∧
    (∀ r, fn v w.val = some r → ∃ w1, step J w (.set now r o) = some (w1, .promise w.proms.length) ∧ w1.tgt = r ∧ w1.asked = w.asked ∧
      step J w (.update now fn o) = some ({ w1 with asked := w.asked ++ [(v, w.val)] }, .promise w.proms.length)) ∧
    (fn v w.val = none → step J w (.update now fn o) = some ({ w with asked := w.asked ++ [(v, w.val)] }, .threw)) := by
  have T : w.tgt = v := (other_run (inv_set R.inv t v o0) ho e).1.trans (set_tgt J w0 t v o0)
  refine ⟨T, fun r hr => ⟨_, rfl, set_tgt .., ?_, ?_⟩, fun hr => ?_⟩
  · have := congrArg St.asked (set_asked J w w.asked now r o)
    exact this
  · have hr' : fn w.tgt w.val = some r := by rw [T]; exact hr
    simp only [step, update, hr', set_asked]
    rw [T]
  · simp only [step, update, T, hr]

/-! ### lib.motion.legacy.spring.promise -/

/-- A pending promise that is not that of the last `set` stays pending. (sec-legacy-spring step 6) -/
theorem stale_step {J : Js} {w w' : St} (I : Inv w) {op : Op} {x : Res} (e : step J w op = some (w', x)) {d : Nat}
    (hd : w.proms[d]? = some .pending) (ht : w.token ≠ some d) : w'.proms[d]? = some .pending ∧ w'.token ≠ some d := by
  have lt := (List.getElem?_eq_some_iff.1 hd).1
  have app : ∀ q : PState, (w.proms ++ [q])[d]? = some .pending := fun q => by rw [List.getElem?_append_left lt, hd]
  have ne : some w.proms.length ≠ some d := fun h => by have := Option.some.inj h; omega
  have C := step_cases e
  rcases C with ⟨now, v, o, a, s, rfl, _⟩ | ⟨s, C⟩
  · cases h1 : immediate J { w with asked := a } o with
    | true => rw [set_immediate_eq h1]; exact ⟨app _, ne⟩
    | false => rw [(set_keeps h1 now v).2.2.2.2.2.2.1, (set_keeps h1 now v).2.2.2.2.2.1]; exact ⟨app _, ne⟩
  · have tok : w'.token = w.token := by
      rcases C with ⟨now, rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
      · exact (other_step I rfl e).2.1
      · exact (other_step I rfl e).2.1
      · rfl
    rw [tok]
    refine ⟨?_, ht⟩
    clear e
    rcases C with ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩
    · cases hk : w.task with
      | none => rw [frame_idle I hk] at e; cases e; exact hd
      | some i =>
        obtain ⟨t, d, h1, _⟩ := I.mov i hk
        obtain ⟨a, b⟩ := frame_eq (J := J) I hk h1 now
        rcases Bool.eq_false_or_eq_true w.cancel with hc | hc
        · rw [a hc] at e; cases e; exact hd
        · rw [b hc] at e
          split at e
          · cases e
          · rename_i next s _
            cases s <;> cases e <;> exact hd
    · rw [(micro_proms w d).2, hd]; simp [ht]
    · exact hd

theorem stale_run {J : Js} {w w' : St} (I : Inv w) {ops : List Op} (e : run J w ops = some w') {d : Nat}
    (hd : w.proms[d]? = some .pending) (ht : w.token ≠ some d) : w'.proms[d]? = some .pending := by
  induction ops generalizing w with
  | nil => cases e; exact hd
  | cons op ops ih =>
    obtain ⟨w1, x, h1, h2⟩ := run_cons e
    obtain ⟨a, b⟩ := stale_step I h1 hd ht
    exact ih (inv_step I h1) h2 a b

/-- A moving store that no immediate `set` is stopping stops only in a frame in which SpringStep settles, and then its value is the
    result. (sec-legacy-spring step 5.b.vii) -/
theorem stops_by_settling {J : Js} {w w' : St} (I : Inv w) (hm : w.moving = true) (hc : w.cancel = false) {op : Op} (ho : op.other = true) {x : Res}
    (e : step J w op = some (w', x)) (hs : w'.moving = false) :
    ∃ t v, op = .frame t ∧ w'.val = v ∧ stepV J (ctxOf J w (recover w.r w.im) w.lastTime t) w.last w.val w.tgt = .ok (v, true) := by
  have C := step_cases e; clear e
  rcases C with ⟨_, _, _, _, s, _⟩ | ⟨_, ⟨now, rfl, e⟩ | ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩⟩
  · rw [other_sets ho] at s; cases s
  · obtain ⟨i, ht⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨t, d, h1, _⟩ := I.mov i ht
    rw [(frame_eq (J := J) I ht h1 now).2 hc] at e
    split at e
    · cases e
    · rename_i next s hr
      cases s <;> cases e
      · simp [advanced, St.moving, ht] at hs
      · exact ⟨now, _, rfl, rfl, hr⟩
  · rw [microtasks_eq] at hs; exact absurd (hm.symm.trans hs) (by simp)
  · exact absurd (hm.symm.trans hs) (by simp)

/-- lib.motion.legacy.spring.promise: in every state that a program reaches, a `set` that is not immediate returns a pending promise (the hypothesis
    `stopping = false` excludes the case that Annex E leaves to the implementation: a `set` after an immediate one that is stopping a movement).
    In every program that follows, as long as there is no other `set` or `update`, the promise is pending while the store moves; the store stops
    only in a frame in which it settles; and once it has stopped and the microtasks have run, the promise is resolved, and stays
    so in every further program. If instead another `set` is called (immediate or not, by `update` too) while the promise is
    pending, then it is pending in every program that follows. -/
theorem spring_promise {J : Js} {w : St} (R : Reach J w) (now : Dbl) (v : Val) {o : Props} (hi : immediate J w o = false) (hs : w.stopping = false) :
    let d := w.proms.length
    ∃ w1, step J w (.set now v o) = some (w1, .promise d) ∧ w1.moving = true ∧ w1.proms[d]? = some .pending ∧
      ∀ ops h, run J w1 ops = some h →
        ((∀ op ∈ ops, op.other = true) →
          (h.moving = true → h.proms[d]? = some .pending ∧ ∀ op h1 x, op.other = true → step J h op = some (h1, x) → h1.moving = false →
            ∃ t v, op = .frame t ∧ h1.val = v ∧ stepV J (ctxOf J h (recover h.r h.im) h.lastTime t) h.last h.val h.tgt = .ok (v, true)) ∧
          (h.moving = false → ∀ ops' h', run J h (.micro :: ops') = some h' → h'.proms[d]? = some .fulfilled)) ∧
        (h.proms[d]? = some .pending → ∀ op h1 x, (op.sets h).isSome = true → step J h op = some (h1, x) →
          ∀ ops' h', run J h1 ops' = some h' → h'.proms[d]? = some .pending) := by
  intro d
  have k := set_keeps hi now v
  have I1 : Inv (set J w now v o) := inv_set R.inv now v o
  refine ⟨_, rfl, k.2.2.2.2.1, by rw [k.2.2.2.2.2.2.1]; simp [d], fun ops h e => ⟨fun ho => ?_, fun hp op h1 x hset e1 ops' h' e2 => ?_⟩⟩
  · have I2 := inv_run I1 e
    obtain ⟨_, b, c⟩ := other_run I1 ho e
    have hc : h.cancel = false := c (by rw [k.2.2.2.2.2.2.2.2.2.2.1]; exact hs)
    have ht : h.token = some d := b.trans k.2.2.2.2.2.1
    refine ⟨fun hm => ⟨?_, fun op h1 x ho e1 hs => stops_by_settling I2 hm hc ho e1 hs⟩, fun hm ops' h' e2 => ?_⟩
    · obtain ⟨i, hk⟩ := Option.isSome_iff_exists.1 hm
      obtain ⟨t, d', h1, h2, h3⟩ := I2.mov i hk
      rw [ht] at h2; cases h2
      exact (h3.resolve_left (by simp [hc])).1
    · obtain ⟨h1, x, e1, e2⟩ := run_cons e2
      have hk : h.task = none := by simpa [St.moving] using hm
      refine fulfilled_run (inv_step I2 e1) e2 ?_
      cases e1
      rw [(micro_proms h d).2]
      rcases I2.idle hk d ht with q | q
      · simp [q]
      · simp [q.1, q.2, ht]
  · have I2 := inv_run I1 e
    have lt := (List.getElem?_eq_some_iff.1 hp).1
    refine stale_run (inv_step I2 e1) e2 ?_ ?_ <;> (have C := step_cases e1; rcases C with ⟨t, u, p, a, s, rfl, _⟩ | ⟨s, _⟩)
    · cases h1 : immediate J { h with asked := a } p with
      | true => rw [set_immediate_eq h1]; show (h.proms ++ _)[d]? = _; rw [List.getElem?_append_left lt, hp]
      | false => rw [(set_keeps h1 t u).2.2.2.2.2.2.1]; show (h.proms ++ _)[d]? = _; rw [List.getElem?_append_left lt, hp]
    · rw [s] at hset; cases hset
    · have ne : some h.proms.length ≠ some d := fun q => by have := Option.some.inj q; omega
      cases h1 : immediate J { h with asked := a } p with
      | true => rw [set_immediate_eq h1]; exact ne
      | false => rw [(set_keeps h1 t u).2.2.2.2.2.1]; exact ne
    · rw [s] at hset; cases hset

end Pkg21StdlibMotion11
end SvelteStdlib
