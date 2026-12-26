/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-08: the requirements of sec-spring-requirements about the values that a
  `Spring` animates: lib.motion.spring.undefined-current, .settle, .compound, .date and .invalid-type, for every state that a
  program reaches (`Reach`), every time of the frame and every shape of the values.
-/
import SvelteStdlib.Pkg21StdlibMotion08Walk

namespace SvelteStdlib
namespace Pkg21StdlibMotion08

open Motion
open Pkg21StdlibMotion01 (Dbl litD)
open Pkg21StdlibMotion07 (Val Js Arg Fail Ctx St Task Slot settles stepD timeClip Inv)

/-! ### What holds in every state -/

theorem Id.old_mono {i : Id} {n m : Nat} (h : i.old n) (hm : n ≤ m) : i.old m := by
  cases i with
  | user => trivial
  | made f p => exact Nat.lt_of_lt_of_le h hm

theorem Ref.old_mono {v : Ref} {n m : Nat} (h : v.old n) (hm : n ≤ m) : v.old m := fun i hi => Id.old_mono (h i hi) hm

/-- The objects of the three values exist, and the target is well-formed. (sec-spring) -/
structure Keep (w : W) : Prop where
  cur : w.cur.old w.frames
  tgt : w.tgt.old w.frames
  last : w.last.old w.frames
  wf : w.tgt.wf

/-- A `set` leaves `current` or sets it, and sets the target. (sec-spring-set) -/
theorem set_values (w : W) (now : Dbl) (v : Ref) (o : Arg) :
    (set w now v o).tgt = v ∧ (set w now v o).frames = w.frames ∧
      ((set w now v o).cur = v ∧ (set w now v o).last = v ∨
        (set w now v o).cur = w.cur ∧ ((set w now v o).last = w.cur ∨ (set w now v o).last = w.last)) := by
  simp only [set]
  split
  · exact ⟨rfl, rfl, .inl ⟨rfl, rfl⟩⟩
  · refine ⟨rfl, rfl, .inr ⟨rfl, ?_⟩⟩
    simp only [W.of]; split <;> simp

theorem keep_set {w : W} (h : Keep w) (now : Dbl) {v : Ref} (hv : v.old w.frames ∧ v.wf) (o : Arg) : Keep (set w now v o) := by
  obtain ⟨a, b, c⟩ := set_values w now v o
  refine ⟨?_, by rw [a, b]; exact hv.1, ?_, by rw [a]; exact hv.2⟩ <;> rw [b]
  · rcases c with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [c]
    · exact hv.1
    · exact h.cur
  · rcases c with ⟨_, c⟩ | ⟨_, c | c⟩ <;> rw [c]
    · exact hv.1
    · exact h.cur
    · exact h.last

theorem Reach.keep {J : Js} {w : W} (h : Reach J w) : Keep w := by
  induction h with
  | @new v o w h hv =>
    cases o <;> simp only [construct, Pkg21StdlibMotion07.construct, Option.map_some, Option.map_none] at h <;> first | (cases h; done) | skip
    all_goals
      injection h with h; subst h
      exact ⟨hv.1, hv.1, fun i hi => (by cases hi), hv.2⟩
  | @step w op h ho ih =>
    cases op with
    | set now v o => exact keep_set ih now ho o
    | assign a now v =>
      cases a
      case target => exact keep_set ih now ho _
      all_goals exact ⟨ih.cur, ih.tgt, ih.last, ih.wf⟩
    | read a => cases a <;> exact ih
    | micro => exact ⟨ih.cur, ih.tgt, ih.last, ih.wf⟩
    | frame now =>
      cases hm : w.moving
      · rw [frameW_idle h.inv hm]; exact ih
      · have hf := frameW_moving (J := J) h.inv hm now
        cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
        | error e =>
          simp only [hr] at hf
          obtain ⟨_, a, b, c, _, d⟩ := hf
          constructor <;> simp only [a, b, c, d]
          · exact Ref.old_mono ih.cur (by omega)
          · exact Ref.old_mono ih.tgt (by omega)
          · exact Ref.old_mono ih.last (by omega)
          · exact ih.wf
        | ok r =>
          simp only [hr] at hf
          obtain ⟨_, a, b, c, _, d⟩ := hf
          constructor <;> simp only [a, b, c, d]
          · intro i hi
            rcases stepR_ids J _ _ _ _ _ _ _ _ hr i hi with hi | ⟨p, rfl⟩
            · exact Id.old_mono (ih.tgt i hi) (by omega)
            · exact Nat.lt_succ_self _
          · exact Ref.old_mono ih.tgt (by omega)
          · exact Ref.old_mono ih.cur (by omega)
          · exact ih.wf

/-- An object that the frame creates is none of those that existed before. (lib.motion.spring.settle, lib.motion.spring.date) -/
theorem made_new {v : Ref} {n : Nat} (h : v.old n) (p : List Key) : Id.made n p ∉ v.ids := fun hi => Nat.lt_irrefl _ (h _ hi)

/-! ### A spring at rest -/

/-- `set`, or an assignment of `target`. (lib.motion.spring.target-setter) -/
def Op.isSet (op : Op) : Bool := op.erase.isSet

theorem rest_step {J : Js} {w : W} (h : Inv w.st) (hm : w.moving = false) {op : Op} (hs : op.isSet = false) :
    (stepW J w op).1.cur = w.cur ∧ (stepW J w op).1.tgt = w.tgt ∧ (stepW J w op).1.moving = false ∧ Inv (stepW J w op).1.st := by
  have hi : Inv (stepW J w op).1.st := by
    have := Pkg21StdlibMotion07.inv_step (J := J) h op.erase
    rwa [stepW_st] at this
  cases op with
  | set now v o => cases hs
  | assign a now v => cases a <;> first | (cases hs; done) | exact ⟨rfl, rfl, hm, hi⟩
  | read a => cases a <;> exact ⟨rfl, rfl, hm, hi⟩
  | frame now => rw [frameW_idle h hm] at hi ⊢; exact ⟨rfl, rfl, hm, hi⟩
  | micro =>
    refine ⟨rfl, rfl, ?_, hi⟩
    simp only [stepW, W.moving, W.of, Pkg21StdlibMotion07.microtasks_eq]; exact hm

/-- A spring at rest has no active frame task, and stays as it is, the same objects included, until the next `set`: later frames do not
    change it. (lib.motion.spring.settle) -/
theorem rest_run {J : Js} {w : W} (h : Inv w.st) (hm : w.moving = false) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) :
    (runW J w ops).cur = w.cur ∧ (runW J w ops).tgt = w.tgt ∧ (runW J w ops).moving = false ∧
      ∀ t ∈ (runW J w ops).tasks, t.active = false := by
  induction ops generalizing w with
  | nil =>
    refine ⟨rfl, rfl, hm, fun t ht => ?_⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
    have := h.active i t hi
    rw [show w.st.task = none from (by simpa [W.moving] using hm : w.task = none)] at this
    simpa using this
  | cons o os ih =>
    obtain ⟨a, b, c, d⟩ := rest_step (J := J) h hm (hs o (by simp))
    obtain ⟨a', b', c', d'⟩ := ih d c fun x hx => hs x (by simp [hx])
    exact ⟨a'.trans a, b'.trans b, c', d'⟩

/-! ### lib.motion.spring.undefined-current -/

theorem set_undefined {w : W} (hc : w.cur = .undef) (now : Dbl) (v : Ref) (o : Arg) :
    set w now v o = W.of { w.st with
      tasks := Pkg21StdlibMotion07.abortTask w.st, task := none, tgt := v.erase, cur := v.erase, last := v.erase
      proms := Pkg21StdlibMotion07.rejectPrev w.st ++ [.fulfilled] } v v v w.frames := by
  have hi : Pkg21StdlibMotion07.isInstant w.st o = true := by rw [← instant_iff]; simp [hc, Ref.isUndef]
  simp only [set, instant_iff, hi, ite_true, Pkg21StdlibMotion07.set_instant_eq hi]

/-- lib.motion.spring.undefined-current: in every state in which `current` is `undefined`, a `set` with any options (none, or a falsy
    `instant`, or `preserveMomentum`) behaves as one with a truthy option `instant`: the state after it is the same, its result is the
    same, and so are the state and the results of every further program. That is, `target` and `current` are the value when it returns
    (the same object), the spring does not move, no frame task is active, the promise is already fulfilled, the
    momentum is not changed, and later frames leave the value. -/
theorem spring_undefined_current {J : Js} {w : W} (h : Reach J w) (hc : w.cur = .undef) (now : Dbl) (v : Ref) (o : Arg) :
    (∀ i : Arg, (i.get "instant").truthy = true → ∀ ops,
      runW J w (.set now v o :: ops) = runW J w (.set now v i :: ops) ∧ outsW J w (.set now v o :: ops) = outsW J w (.set now v i :: ops)) ∧
    (let w' := (stepW J w (.set now v o)).1
    w'.tgt = v ∧ w'.cur = v ∧ w'.moving = false ∧ w'.im = w.im ∧ w'.mom = w.mom ∧
      (stepW J w (.set now v o)).2 = .plain (.promise w.proms.length) ∧ w'.proms[w.proms.length]? = some .fulfilled ∧
      ∀ ops, (∀ op ∈ ops, op.isSet = false) →
        (runW J w' ops).cur = v ∧ (runW J w' ops).tgt = v ∧ (runW J w' ops).moving = false ∧ ∀ t ∈ (runW J w' ops).tasks, t.active = false) := by
  refine ⟨fun i _ ops => ?_, ?_⟩
  · have e : set w now v o = set w now v i := by rw [set_undefined hc, set_undefined hc]
    have e' : stepW J w (.set now v o) = stepW J w (.set now v i) := by simp only [stepW, e]
    exact ⟨by simp only [runW, List.foldl_cons, e'], by simp only [outsW, e']⟩
  · have hl : (Pkg21StdlibMotion07.rejectPrev w.st).length = w.proms.length := Pkg21StdlibMotion07.rejectPrev_length w.st
    have hinv : Inv (set w now v o).st := by rw [set_st]; exact Pkg21StdlibMotion07.inv_set h.inv _ _ _
    have hs := set_undefined hc now v o
    have hr := fun ops => rest_run (J := J) hinv (by rw [hs]; rfl) (ops := ops)
    simp only [stepW]
    rw [hs] at hr ⊢
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, hr⟩
    · simp [W.of, hl]
    · simp only [W.of]; rw [← hl]; simp

/-- lib.motion.spring.undefined-current, for an assignment of `target`, which is a `set` without options (lib.motion.spring.target-setter): when `current` is
    `undefined`, the state after it and the results of every further program are those of a `set` with a truthy option `instant`. -/
theorem spring_undefined_current_target {J : Js} {w : W} (h : Reach J w) (hc : w.cur = .undef) (now : Dbl) (v : Ref) (i : Arg)
    (hi : (i.get "instant").truthy = true) (ops : List Op) :
    runW J w (.assign .target now v :: ops) = runW J w (.set now v i :: ops) ∧
      outsW J (stepW J w (.assign .target now v)).1 ops = outsW J (stepW J w (.set now v i)).1 ops := by
  refine ⟨((spring_undefined_current h hc now v .undef).1 i hi ops).1, ?_⟩
  have e : (stepW J w (.assign .target now v)).1 = (stepW J w (.set now v i)).1 := ((spring_undefined_current h hc now v .undef).1 i hi []).1
  rw [e]

/-! ### lib.motion.spring.compound -/

theorem frame_result {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) (hok : (stepW J w (.frame now)).2 = .plain .none) :
    ∃ s, stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt = .ok ((stepW J w (.frame now)).1.cur, s) ∧
      (stepW J w (.frame now)).1.moving = !s ∧ (stepW J w (.frame now)).1.tgt = w.tgt := by
  have hf := frameW_moving (J := J) h.inv hm now
  cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
  | error e => simp only [hr] at hf; rw [hf.1] at hok; cases hok
  | ok r =>
    obtain ⟨v, s⟩ := r
    simp only [hr] at hf
    obtain ⟨_, a, b, _, c, _⟩ := hf
    exact ⟨s, by rw [a], c, b⟩

/-- What a frame makes of a component whose last value, current value and target are `l`, `c` and `t`, at the path `p` in the frame `f`:
    the target itself if a Number or a Date object has settled, and otherwise the current value plus the step *d*, as a Number or as a new
    Date object; for an Array and an object a new one with the shape of the target, whose components without a current value are those
    of the target. (lib.motion.spring.compound, sec-springstep) -/
structure Component (J : Js) (x : Ctx) (f : Nat) (p : List Key) (l c t n : Ref) : Prop where
  num : ∀ a, c = .num a → n = if settles J x (J.num l.erase) a (J.num t.erase) then t else .num (a.add (stepD x (J.num l.erase) a (J.num t.erase)))
  date : ∀ i a, c = .date i a → n = if settles J x (J.num l.erase) a (J.num t.erase) then t
    else .date (.made f p) (timeClip (a.add (stepD x (J.num l.erase) a (J.num t.erase))))
  arr : ∀ i cs, c = .arr i cs → ∃ j ts ns, t = .arr j ts ∧ n = .arr (.made f p) ns ∧ ns.length = ts.length
  obj : (c = .null ∨ ∃ i cs, c = .obj i cs) → ∃ j ts ns, t = .obj j ts ∧ n = .obj (.made f p) ns ∧ ns.map (·.1) = ts.map (·.1)
  added : ∀ k t', c.container → c.sub? k = none → t.sub? k = some t' → n.sub? k = some t'

theorem component_of {J : Js} {x : Ctx} {f : Nat} {p : List Key} {l c t n : Ref} {s : Bool} (h : stepR J x f p l c t = .ok (n, s)) :
    Component J x f p l c t n := by
  refine ⟨?_, ?_, ?_, ?_, fun k t' h1 h2 h3 => (stepR_sub h k t' h3).2 h1 h2⟩
  · rintro a rfl
    have : leafR J x f p l (.num a) t = .ok (n, s) := by cases t <;> exact h
    simp only [leafR] at this
    split at this <;> (rename_i hs; injection this with this; injection this with this _; simp [hs, ← this])
  · rintro i a rfl
    have : leafR J x f p l (.date i a) t = .ok (n, s) := by cases t <;> exact h
    simp only [leafR] at this
    split at this <;> (rename_i hs; injection this with this; injection this with this _; simp [hs, ← this])
  · rintro i cs rfl
    obtain ⟨j, ts, ns, a, b, d⟩ := stepR_arr h
    exact ⟨j, ts, ns, a, b, (stepRA_get ts 0 ns s d).1⟩
  · intro hc
    obtain ⟨j, ts, ns, a, b, d⟩ := stepR_obj hc h
    exact ⟨j, ts, ns, a, b, (stepRO_get ts ns s d).1⟩

/-- lib.motion.spring.compound: in every state in which the spring moves, a frame at any time that does not throw animates every
    component of the value at any depth (`walk`): the component of the new `current` at the same path is what one step makes of
    the last value, the current value and the target of that component alone (`Component`), with the one context `w.ctx J now`, so
    the same time step and parameters for all; a component that has settled is the target's component even while others
    move; and the spring stops exactly when every Number and Date object in it has settled. -/
theorem spring_compound {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) (hok : (stepW J w (.frame now)).2 = .plain .none) :
    let w' := (stepW J w (.frame now)).1
    (∀ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) → ∃ n, w'.cur.at? p = some n ∧ Component J (w.ctx J now) w.frames p l c t n) ∧
    (w'.moving = false ↔ ∀ p l c t a, walk w.last w.cur w.tgt p = some (l, c, t) → c.number? = some a →
      settles J (w.ctx J now) (J.num l.erase) a (J.num t.erase) = true) := by
  obtain ⟨s, hr, hs, _⟩ := frame_result h hm now hok
  refine ⟨fun p l c t hw => ?_, ?_⟩
  · obtain ⟨n, s', a, b, _⟩ := stepR_walk p hr hw
    exact ⟨n, a, component_of (by simpa using b)⟩
  · rw [hs]
    constructor
    · intro hs' p l c t a hw ha
      have : s = true := by simpa using hs'
      subst this
      exact ((stepR_settles_iff h.keep.wf).mp ⟨_, hr⟩ p l c t hw).2.2 a ha
    · intro hall
      have : ∃ n, stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt = .ok (n, true) := by
        refine (stepR_settles_iff h.keep.wf).mpr fun p l c t hw => ⟨fun hi => ?_, fun hi => ?_, fun a ha => hall p l c t a hw ha⟩
        · obtain ⟨n, s', _, b, _⟩ := stepR_walk p hr hw
          rw [stepR_invalid hi] at b; cases b
        · obtain ⟨n, s', _, b, _⟩ := stepR_walk p hr hw
          rw [stepR_mismatch hi] at b; cases b
      obtain ⟨n, hn⟩ := this
      rw [hr] at hn; injection hn with hn; injection hn with _ hn; simp [hn]

/-! ### lib.motion.spring.settle -/

/-- The identity of a value, if it is an object. (lib.motion.spring.settle) -/
def Ref.id? : Ref → Option Id
  | .date i _ => some i
  | .arr i _ => some i
  | .obj i _ => some i
  | _ => none

/-- lib.motion.spring.settle, when: in every state in which the spring moves, the frame at `now` stops it if and only if every component that the
    walk comes to can be animated and has a target of its kind, and, for every Number and Date object, both the movement *d* of this frame and
    the distance to the target are smaller than `precision`. For a Number and a Date object this is the condition on the value itself. -/
theorem spring_settle_iff {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) :
    (stepW J w (.frame now)).1.moving = false ↔ ∀ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) →
      ¬ c.invalid ∧ ¬ mismatch c t ∧ ∀ a, c.number? = some a →
        (stepD (w.ctx J now) (J.num l.erase) a (J.num t.erase)).abs.lt (J.num w.p) = true ∧ ((J.num t.erase).sub a).abs.lt (J.num w.p) = true := by
  have hiff := stepR_settles_iff (J := J) (x := w.ctx J now) (f := w.frames) (q := []) (l := w.last) (c := w.cur) h.keep.wf
  have e : ∀ l a t, settles J (w.ctx J now) l a t = true ↔
      (stepD (w.ctx J now) l a t).abs.lt (J.num w.p) = true ∧ (t.sub a).abs.lt (J.num w.p) = true := by
    intro l a t; unfold Pkg21StdlibMotion07.settles; rw [Bool.and_eq_true]; rfl
  simp only [e] at hiff
  rw [← hiff]
  have hf := frameW_moving (J := J) h.inv hm now
  cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
  | error e => simp only [hr] at hf; simp [hf.2.2.2.2.1]
  | ok r =>
    obtain ⟨v, s⟩ := r
    simp only [hr] at hf
    rw [hf.2.2.2.2.1]
    cases s <;> simp

/-- lib.motion.spring.settle, the value: when a frame stops the spring, `current` has the value of the target, and
    - for a Number or a Date object it is the target itself, the same object;
    - for an Array or an object it is a new one, which is not the target and none of the objects that existed before the frame, at every depth, while
      each Number and Date object in it is the one of the target, the same object;
    - the animation has stopped: no frame task is active, and until the next `set` no frame, microtask or assignment of a parameter changes
      `current`. -/
theorem spring_settle {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) (hs : (stepW J w (.frame now)).1.moving = false) :
    let w' := (stepW J w (.frame now)).1
    w'.tgt = w.tgt ∧ w'.cur.erase = w.tgt.erase ∧
    (w.cur.number?.isSome = true → w'.cur = w.tgt) ∧
    (w.cur.container → w'.cur ≠ w.tgt ∧ ∃ i, w'.cur.id? = some i ∧ ∀ v : Ref, v.old w.frames → i ∉ v.ids) ∧
    (∀ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) →
      (c.number?.isSome = true → w'.cur.at? p = some t) ∧
      (c.container → ∃ n, w'.cur.at? p = some n ∧ n ≠ t ∧ n.id? = some (.made w.frames p) ∧ ∀ v : Ref, v.old w.frames → Id.made w.frames p ∉ v.ids)) ∧
    ∀ ops, (∀ op ∈ ops, op.isSet = false) →
      (runW J w' ops).cur = w'.cur ∧ (runW J w' ops).tgt = w.tgt ∧ (runW J w' ops).moving = false ∧ ∀ t ∈ (runW J w' ops).tasks, t.active = false := by
  have hf := frameW_moving (J := J) h.inv hm now
  have hinv : Inv (stepW J w (.frame now)).1.st := (h.step (.frame now) trivial).inv
  have hrun := fun ops => rest_run (J := J) hinv hs (ops := ops)
  cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
  | error e => simp only [hr] at hf; rw [hf.2.2.2.2.1] at hs; cases hs
  | ok r =>
    obtain ⟨v, s⟩ := r
    simp only [hr] at hf
    obtain ⟨_, hc, ht, _, hs', _⟩ := hf
    rw [hs] at hs'
    have : s = true := by simpa using hs'.symm
    subst this
    have comp : ∀ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) →
        (c.number?.isSome = true → v.at? p = some t) ∧
        (c.container → ∃ n, v.at? p = some n ∧ n ≠ t ∧ n.id? = some (.made w.frames p) ∧ ∀ v : Ref, v.old w.frames → Id.made w.frames p ∉ v.ids) := by
      intro p l c t hw
      obtain ⟨n, s', a, b, d⟩ := stepR_walk p hr hw
      rw [d rfl] at b
      have settled := ((stepR_settles_iff h.keep.wf).mp ⟨_, hr⟩ p l c t hw).2.2
      have hcomp := component_of (by simpa using b)
      refine ⟨fun hn => ?_, fun hn => ?_⟩
      · rw [a]
        cases c <;> first | (cases hn; done) | skip
        · rename_i y; rw [hcomp.num y rfl, settled y rfl]; rfl
        · rename_i i y; rw [hcomp.date i y rfl, settled y rfl]; rfl
      · -- the target's component is one of the target, which exists before the frame
        have hold : ∀ i, t.id? = some i → i ≠ .made w.frames p := by
          have hsub : ∀ (p : List Key) (l c t l' c' t' : Ref), t.old w.frames → walk l c t p = some (l', c', t') → t'.old w.frames := by
            intro p
            induction p with
            | nil => intro l c t l' c' t' ho hw; simp only [walk] at hw; injection hw with hw; injection hw with _ hw; injection hw with _ hw; rwa [← hw]
            | cons k p ih =>
              intro l c t l' c' t' ho hw
              simp only [walk] at hw
              split at hw
              · rename_i c1 t1 _ ht1
                exact ih _ _ _ _ _ _ (sub_old ho ht1) hw
              · cases hw
          rintro i hi rfl
          refine made_new (hsub p _ _ _ _ _ _ h.keep.tgt hw) p ?_
          cases t <;> first | (cases hi; done) | (simp only [Ref.id?] at hi; injection hi with hi; subst hi; simp [Ref.ids])
        have hid : n.id? = some (.made w.frames p) := by
          cases c <;> first | exact hn.elim | skip
          · obtain ⟨_, _, _, _, rfl, _⟩ := hcomp.obj (.inl rfl); rfl
          · obtain ⟨_, _, _, _, rfl, _⟩ := hcomp.arr _ _ rfl; rfl
          · obtain ⟨_, _, _, _, rfl, _⟩ := hcomp.obj (.inr ⟨_, _, rfl⟩); rfl
        exact ⟨n, a, fun e => hold _ (e ▸ hid) rfl, hid, fun v hv => made_new hv p⟩
    simp only
    rw [hc, ht]
    rw [hc, ht] at hrun
    refine ⟨rfl, stepR_settled J _ _ _ _ _ _ _ hr, fun hn => ?_, fun hn => ?_, comp, hrun⟩
    · exact Option.some.inj ((comp [] _ _ _ rfl).1 hn)
    · obtain ⟨n, a, b, c, d⟩ := (comp [] _ _ _ rfl).2 hn
      injection a with a; subst a
      exact ⟨b, _, c, d⟩
where
  sub_old {t t' : Ref} {n : Nat} {k : Key} (ho : t.old n) (h : t.sub? k = some t') : t'.old n := by
    have hL : ∀ (xs : List Ref) (i : Nat), xs[i]? = some t' → ∀ a ∈ t'.ids, a ∈ idsL xs := by
      intro xs
      induction xs with
      | nil => intro i h; simp at h
      | cons x xs ih =>
        intro i h a ha
        cases i with
        | zero => simp at h; subst h; simp [idsL, ha]
        | succ i => simp only [idsL, List.mem_append]; exact .inr (ih i (by simpa using h) a ha)
    have hO : ∀ (xs : List (String × Ref)) (i : String), lookup xs i = some t' → ∀ a ∈ t'.ids, a ∈ idsO xs := by
      intro xs
      induction xs with
      | nil => intro i h; cases h
      | cons x xs ih =>
        obtain ⟨k, x⟩ := x
        intro i h a ha
        rw [lookup_cons] at h
        simp only [idsO, List.mem_append]
        split at h
        · injection h with h; subst h; exact .inl ha
        · exact .inr (ih i h a ha)
    intro a ha
    cases k with
    | idx i => cases t <;> first | (cases h; done) | exact ho a (List.mem_cons_of_mem _ (hL _ i h a ha))
    | key i => cases t <;> first | (cases h; done) | exact ho a (List.mem_cons_of_mem _ (hO _ i h a ha))

/-! ### lib.motion.spring.date -/

/-- lib.motion.spring.date: in every state in which the spring moves, and for a Date object at any depth of the value, with the time value `a`, that
    does not settle in a frame which does not throw: the component of the new `current` is a Date object whose time value is TimeClip of `a` plus the
    step *d* of its time value, computed as for a Number (`J.num` of a Date object is its time value), and it is a new object: none of those that
    existed before the frame, among them the ones in the previous `current` and in the target. For a `Spring` whose value is a
    Date object, every frame after which it still moves gives a new Date object, and none throws. -/
theorem spring_date {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) :
    let w' := (stepW J w (.frame now)).1
    let x := w.ctx J now
    (∀ p l i a t, (stepW J w (.frame now)).2 = .plain .none → walk w.last w.cur w.tgt p = some (l, .date i a, t) →
      settles J x (J.num l.erase) a (J.num t.erase) = false →
      ∃ j, w'.cur.at? p = some (.date j (timeClip (a.add (stepD x (J.num l.erase) a (J.num t.erase))))) ∧
        (∀ v : Ref, v.old w.frames → j ∉ v.ids) ∧ j ∉ w.cur.ids ∧ j ∉ w.tgt.ids) ∧
    (∀ i a, w.cur = .date i a → (stepW J w (.frame now)).2 = .plain .none ∧
      (w'.moving = true → ∃ j, w'.cur = .date j (timeClip (a.add (stepD x (J.num w.last.erase) a (J.num w.tgt.erase)))) ∧ j ≠ i ∧ j ∉ w.tgt.ids)) ∧
    ∀ i t, J.num (Ref.erase (.date i t)) = t := by
  have main : ∀ p l i a t, (stepW J w (.frame now)).2 = .plain .none → walk w.last w.cur w.tgt p = some (l, .date i a, t) →
      settles J (w.ctx J now) (J.num l.erase) a (J.num t.erase) = false →
      ∃ j, (stepW J w (.frame now)).1.cur.at? p = some (.date j (timeClip (a.add (stepD (w.ctx J now) (J.num l.erase) a (J.num t.erase))))) ∧
        (∀ v : Ref, v.old w.frames → j ∉ v.ids) ∧ j ∉ w.cur.ids ∧ j ∉ w.tgt.ids := by
    intro p l i a t hok hw hs
    obtain ⟨n, hn, hc⟩ := (spring_compound h hm now hok).1 p l _ t hw
    refine ⟨.made w.frames p, ?_, fun v hv => made_new hv p, made_new h.keep.cur p, made_new h.keep.tgt p⟩
    rw [hn, hc.date i a rfl, hs]; rfl
  refine ⟨main, fun i a hc => ?_, fun i t => rfl⟩
  have hok : (stepW J w (.frame now)).2 = .plain .none := by
    have hf := frameW_moving (J := J) h.inv hm now
    have hl : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt = leafR J (w.ctx J now) w.frames [] w.last w.cur w.tgt := by
      rw [hc]; cases w.tgt <;> rfl
    rw [hl, hc] at hf
    simp only [leafR] at hf
    cases hs : settles J (w.ctx J now) (J.num w.last.erase) a (J.num w.tgt.erase) <;>
      simp only [hs, ite_true, Bool.false_eq_true, ite_false] at hf <;> exact hf.1
  refine ⟨hok, fun hm' => ?_⟩
  have hs : settles J (w.ctx J now) (J.num w.last.erase) a (J.num w.tgt.erase) = false := by
    cases hs : settles J (w.ctx J now) (J.num w.last.erase) a (J.num w.tgt.erase)
    · rfl
    · have := (spring_compound h hm now hok).2.mpr fun p l c t b hw hb => by
        cases p with
        | nil =>
          simp only [walk, hc] at hw; injection hw with hw; injection hw with h1 hw; injection hw with h2 h3
          subst h1; subst h2; subst h3; injection hb with hb; subst hb; exact hs
        | cons k p => simp only [walk, hc] at hw; cases k <;> cases hw
      rw [this] at hm'; cases hm'
  obtain ⟨j, h1, _, h2, h3⟩ := main [] w.last i a w.tgt hok (by rw [walk, hc]) hs
  injection h1 with h1
  exact ⟨j, h1, fun e => h2 (by simp [hc, Ref.ids, e]), h3⟩

/-! ### lib.motion.spring.invalid-type -/

/-- lib.motion.spring.invalid-type: in every state in which the spring moves, for a frame at any time:
    - if the current value is not a Number, a Date object, an Array or an object, the frame throws an Error, whatever the target is;
    - if this holds for a component of it, at any depth, that SpringStep comes to, the frame fails; it throws an Error unless the target of some
      component has another kind (an Array and no Array, an object and no object), which Annex E leaves to the implementation;
    - conversely, a frame throws an Error only if there is such a component;
    - a frame that fails leaves `current` and `target`, and the spring goes on, so that the next frame throws again. -/
theorem spring_invalid_type {J : Js} {w : W} (h : Reach J w) (hm : w.moving = true) (now : Dbl) :
    let w' := (stepW J w (.frame now)).1
    let out := (stepW J w (.frame now)).2
    let Reached := fun (P : Ref → Ref → Prop) => ∃ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) ∧ P c t
    (w.cur.invalid → out = .plain (.failed .throws)) ∧
    (Reached (fun c _ => c.invalid) → ∃ e, out = .plain (.failed e)) ∧
    (¬ Reached mismatch → (out = .plain (.failed .throws) ↔ Reached (fun c _ => c.invalid))) ∧
    (out = .plain (.failed .throws) → Reached (fun c _ => c.invalid)) ∧
    (∀ e, out = .plain (.failed e) → w'.cur = w.cur ∧ w'.tgt = w.tgt ∧ w'.last = w.last ∧ w'.moving = true) := by
  have hf := frameW_moving (J := J) h.inv hm now
  have hcause := stepR_cause J (w.ctx J now) w.frames w.tgt [] w.last w.cur h.keep.wf
  have hinv : (∃ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) ∧ c.invalid) → ∃ e, (stepW J w (.frame now)).2 = .plain (.failed e) := by
    rintro ⟨p, l, c, t, hw, hc⟩
    cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
    | error e => simp only [hr] at hf; exact ⟨e, hf.1⟩
    | ok r =>
      obtain ⟨n, s, _, b, _⟩ := stepR_walk p hr hw
      rw [stepR_invalid hc] at b; cases b
  have hthrows : (stepW J w (.frame now)).2 = .plain (.failed .throws) → ∃ p l c t, walk w.last w.cur w.tgt p = some (l, c, t) ∧ c.invalid := by
    intro ho
    cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
    | ok r => simp only [hr] at hf; rw [hf.1] at ho; cases ho
    | error e =>
      simp only [hr] at hf; rw [hf.1] at ho; cases ho
      rw [hr] at hcause
      exact hcause (by simp [Except.map])
  refine ⟨fun hc => ?_, hinv, fun hn => ⟨hthrows, fun hr => ?_⟩, hthrows, fun e he => ?_⟩
  · rw [stepR_invalid hc] at hf; exact hf.1
  · obtain ⟨e, he⟩ := hinv hr
    cases e with
    | throws => exact he
    | shape =>
      refine absurd ?_ hn
      cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
      | ok r => simp only [hr] at hf; rw [hf.1] at he; cases he
      | error e =>
        simp only [hr] at hf; rw [hf.1] at he; cases he
        rw [hr] at hcause
        exact hcause (by simp [Except.map])
  · cases hr : stepR J (w.ctx J now) w.frames [] w.last w.cur w.tgt with
    | ok r => simp only [hr] at hf; rw [hf.1] at he; cases he
    | error e' => simp only [hr] at hf; exact ⟨hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1⟩

end Pkg21StdlibMotion08
end SvelteStdlib
