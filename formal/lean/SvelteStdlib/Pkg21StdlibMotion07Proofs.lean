/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the requirements of sec-spring about the
  constructor, the accessors, `set`, the frames and the promises, for every state that a program
  reaches (`Reach`) and every continuation of the program.
-/
import SvelteStdlib.Pkg21StdlibMotion07Inv

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-! ### Kinds of operations -/

/-- `set`, or an assignment of `target`. (lib.motion.spring.target-setter) -/
def Op.isSet : Op → Bool
  | .set _ _ _ => true
  | .assign .target _ _ => true
  | _ => false

/-- A `set` whose option `instant` is truthy. (lib.motion.spring.instant) -/
def Op.isInstantSet : Op → Bool
  | .set _ _ o => (o.get "instant").truthy
  | _ => false

/-- An animation frame. (sec-runframetasks) -/
def Op.isFrame : Op → Bool
  | .frame _ => true
  | _ => false

/-- An assignment of the accessor `a`. (sec-spring-accessors) -/
def Op.assigns (a : Slot) : Op → Bool
  | .assign b _ _ => b == a
  | _ => false

/-- A `set` that is not instant, with a truthy option `preserveMomentum`. (lib.motion.spring.momentum) -/
def Op.givesMomentum : Op → Bool
  | .set _ _ o => (o.get "preserveMomentum").truthy && !(o.get "instant").truthy
  | _ => false

/-- An assignment of `stiffness`, `damping` or `precision`. (lib.motion.spring.live-params) -/
def Op.isParam (op : Op) : Bool := op.assigns .stiffness || op.assigns .damping || op.assigns .precision

/-! ### The result of `set` -/

/-- The fields after an instant `set`. (sec-spring-set step 3) -/
theorem set_instant_eq {w : St} {now : Dbl} {v : Val} {o : Arg} (h : isInstant w o = true) :
    set w now v o = { w with
      tasks := abortTask w, task := none, tgt := v, cur := v, last := v, proms := rejectPrev w ++ [.fulfilled] } := by
  simp [set, h]

/-- The inverse mass and the momentum after a `set` that is not instant. (sec-spring-set step 4) -/
def momentumOf (w : St) (o : Arg) : Dbl × Val :=
  if (o.get "preserveMomentum").truthy then (litD 0 0, o.get "preserveMomentum") else (w.im, w.mom)

/-- The fields after a `set` that is not instant. (sec-spring-set steps 4 to 7, sec-springupdate) -/
theorem set_eq {w : St} {now : Dbl} {v : Val} {o : Arg} (h : isInstant w o = false) :
    set w now v o = { w with
      tgt := v, last := if w.last.nullish then w.cur else w.last
      im := (momentumOf w o).1, mom := (momentumOf w o).2
      proms := rejectPrev w ++ [.pending], deferred := some w.proms.length
      lastTime := if w.task.isSome then w.lastTime else now
      task := some (w.task.getD w.tasks.length)
      tasks := match w.task with
        | some i => w.tasks.modify i (fun t => { t with waits := t.waits ++ [w.proms.length] })
        | none => w.tasks ++ [⟨true, [w.proms.length]⟩] } := by
  simp only [set, h, Bool.false_eq_true, ite_false, withMomentum, momentumOf, update, rejectPrev_length]
  cases w with
  | mk cur tgt k c p last lastTime im mom task deferred tasks proms jobs =>
    cases task <;> by_cases hm : (o.get "preserveMomentum").truthy = true <;> simp [hm]

theorem set_target_field (w : St) (now : Dbl) (v : Val) (o : Arg) : (set w now v o).tgt = v := by
  cases h : isInstant w o
  · rw [set_eq h]
  · rw [set_instant_eq h]

theorem set_proms_length (w : St) (now : Dbl) (v : Val) (o : Arg) :
    (set w now v o).proms.length = w.proms.length + 1 := by
  cases h : isInstant w o
  · rw [set_eq h]; simp [rejectPrev_length]
  · rw [set_instant_eq h]; simp [rejectPrev_length]

/-- The promise that `set` returns is the new one, at the index `w.proms.length`. (sec-spring-set step 9) -/
theorem set_returns (J : Js) (w : St) (now : Dbl) (v : Val) (o : Arg) :
    (step J w (.set now v o)).2 = .promise w.proms.length := by
  simp [step, set_proms_length]

theorem set_params (w : St) (now : Dbl) (v : Val) (o : Arg) :
    (set w now v o).k = w.k ∧ (set w now v o).c = w.c ∧ (set w now v o).p = w.p := by
  cases h : isInstant w o
  · rw [set_eq h]; exact ⟨rfl, rfl, rfl⟩
  · rw [set_instant_eq h]; exact ⟨rfl, rfl, rfl⟩

/-- What the callback of a frame leaves as it is. (sec-springframe) -/
theorem frame_keeps {J : Js} {w : St} (h : Inv w) (now : Dbl) :
    (frame J w now).1.tgt = w.tgt ∧ (frame J w now).1.k = w.k ∧ (frame J w now).1.c = w.c ∧ (frame J w now).1.p = w.p ∧
      (frame J w now).1.mom = w.mom ∧ (frame J w now).1.deferred = w.deferred ∧ (frame J w now).1.proms = w.proms ∧
      (frame J w now).1.im = (if w.moving then recover (rate (J.num w.mom)) w.im else w.im) := by
  cases hi : w.task with
  | none => simp [frame_idle h hi, St.moving, hi]
  | some i =>
    obtain ⟨t, d, ht, _⟩ := h.mov i hi
    rw [frame_moving h hi ht]
    split <;> simp [moved, arrived, St.moving, hi]

theorem step_frame_state (J : Js) (w : St) (now : Dbl) : (step J w (.frame now)).1 = (frame J w now).1 := by
  simp only [step]; split <;> simp_all

/-! ### Constructor and accessors -/

/-- lib.motion.spring.defaults: `new Spring(v)`, for every value `v`, and `new Spring(v, options)` when no option is a
    Number, create a spring that does not move and whose accessors give `v`, `v` and the Numbers 0.15, 0.8
    and 0.01 (`litD m p` is the Number of the literal m * 10 ** -p). -/
theorem spring_defaults (v : Val) (o : Arg) (hn : o ≠ .null)
    (ho : ∀ k ∈ ["stiffness", "damping", "precision"], ∀ x, o.get k ≠ .num x) :
    ∃ w, construct v o = some w ∧ w.moving = false ∧ w.read .current = v ∧ w.read .target = v ∧
      w.read .stiffness = .num (litD 15 2) ∧ w.read .damping = .num (litD 8 1) ∧ w.read .precision = .num (litD 1 2) := by
  have key : ∀ k ∈ ["stiffness", "damping", "precision"], ∀ d f, numberOr (o.get k) d f = d := by
    intro k hk d f
    have := ho k hk
    simp only [numberOr]
  have k1 := key "stiffness" (by simp)
  have k2 := key "damping" (by simp)
  have k3 := key "precision" (by simp)
  cases o with
  | null => exact absurd rfl hn
  | undef => exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | obj g => exact ⟨_, rfl, rfl, rfl, rfl, congrArg Val.num (k1 _ _), congrArg Val.num (k2 _ _), congrArg Val.num (k3 _ _)⟩

/-- Clamp(x, 0, 1): NaN for NaN, 0 for the Numbers up to 0, 1 from 1 on, and `x` between them.
    (sec-spring-clamp, lib.motion.spring.options) -/
theorem clamp_spec (x : Dbl) :
    (x = .nan → clamp x (litD 0 0) (litD 1 0) = .nan) ∧
    (x.lt (litD 0 0) = true ∨ x.seq (litD 0 0) = true → clamp x (litD 0 0) (litD 1 0) = litD 0 0) ∧
    ((litD 1 0).lt x = true → clamp x (litD 0 0) (litD 1 0) = litD 1 0) ∧
    ((litD 0 0).lt x = true → (litD 1 0).lt x = false → clamp x (litD 0 0) (litD 1 0) = x) := by
  rw [lit_zero, lit_one]
  cases x with
  | nan => simp [clamp, dmin, dmax, Dbl.lt, Dbl.seq]
  | inf s => cases s <;> simp [clamp, dmin, dmax, Dbl.lt, Dbl.seq, Dbl.isNeg, Dbl.val] <;> grind
  | zero s => cases s <;> simp [clamp, dmin, dmax, Dbl.lt, Dbl.seq, Dbl.isNeg, Dbl.val] <;> grind
  | num q =>
    simp only [clamp, dmin, dmax, Dbl.lt, Dbl.seq, Dbl.isNeg, Dbl.val]
    refine ⟨by simp, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- lib.motion.spring.options: for every value and every options object, `stiffness` and `damping` are the option clamped
    (`clamp_spec`) and `precision` is the option itself when it is a Number; an option that is no Number
    is ignored, that is, the accessor gives the default. -/
theorem spring_options (v : Val) (g : String → Val) : ∃ w, construct v (.obj g) = some w ∧
    (∀ x, g "stiffness" = .num x → w.read .stiffness = .num (clamp x (litD 0 0) (litD 1 0))) ∧
    ((∀ x, g "stiffness" ≠ .num x) → w.read .stiffness = .num (litD 15 2)) ∧
    (∀ x, g "damping" = .num x → w.read .damping = .num (clamp x (litD 0 0) (litD 1 0))) ∧
    ((∀ x, g "damping" ≠ .num x) → w.read .damping = .num (litD 8 1)) ∧
    (∀ x, g "precision" = .num x → w.read .precision = .num x) ∧
    ((∀ x, g "precision" ≠ .num x) → w.read .precision = .num (litD 1 2)) := by
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [St.read, accessor, Arg.get, numberOr] <;> intro h
  case refine_1 | refine_3 | refine_5 => intro hx; rw [hx]; try rfl
  all_goals
    split
    · rename_i x hx; exact absurd hx (h x)
    · rfl

/-- The parameters after one operation: only the assignment of a parameter changes it. (sec-spring-accessors) -/
theorem step_params {J : Js} {w : St} (h : Inv w) (op : Op) :
    (op.assigns .stiffness = false → (step J w op).1.k = w.k) ∧ (op.assigns .damping = false → (step J w op).1.c = w.c) ∧
      (op.assigns .precision = false → (step J w op).1.p = w.p) := by
  cases op with
  | set now v o => have := set_params w now v o; simp [step, this]
  | assign a now v => cases a <;> simp [step, accessor, Op.assigns, set_params w now v .undef] <;> decide
  | read a => simp [step]
  | frame now => have := frame_keeps (J := J) h now; simp [step_frame_state, this]
  | micro => simp [step, microtasks_eq]

theorem run_params {J : Js} {w : St} (h : Inv w) (ops : List Op) :
    ((∀ op ∈ ops, op.assigns .stiffness = false) → (run J w ops).k = w.k) ∧
      ((∀ op ∈ ops, op.assigns .damping = false) → (run J w ops).c = w.c) ∧
      ((∀ op ∈ ops, op.assigns .precision = false) → (run J w ops).p = w.p) := by
  induction ops generalizing w with
  | nil => simp [run]
  | cons o os ih =>
    have a := ih (inv_step (J := J) h o)
    have b := step_params (J := J) h o
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
    · exact (a.1 fun x hx => q x (by simp [hx])).trans (b.1 (q o (by simp)))
    · exact (a.2.1 fun x hx => q x (by simp [hx])).trans (b.2.1 (q o (by simp)))
    · exact (a.2.2 fun x hx => q x (by simp [hx])).trans (b.2.2 (q o (by simp)))

/-- lib.motion.spring.accessors: in every state, after an assignment of `v` and any further program that does not assign the
    same property, `stiffness` and `damping` are ToNumber(v) clamped to the interval from 0 to 1 (`clamp_spec`),
    and `precision` is `v` as given, of any type. -/
theorem spring_accessors {J : Js} {w : St} (h : Reach J w) (now : Dbl) (v : Val) (ops : List Op) :
    ((∀ op ∈ ops, op.assigns .stiffness = false) →
      (run J w (.assign .stiffness now v :: ops)).read .stiffness = .num (clamp (J.num v) (litD 0 0) (litD 1 0))) ∧
    ((∀ op ∈ ops, op.assigns .damping = false) →
      (run J w (.assign .damping now v :: ops)).read .damping = .num (clamp (J.num v) (litD 0 0) (litD 1 0))) ∧
    ((∀ op ∈ ops, op.assigns .precision = false) → (run J w (.assign .precision now v :: ops)).read .precision = v) := by
  refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
  · exact congrArg Val.num ((run_params (J := J) (inv_step h.inv (.assign .stiffness now v)) ops).1 q)
  · exact congrArg Val.num ((run_params (J := J) (inv_step h.inv (.assign .damping now v)) ops).2.1 q)
  · exact (run_params (J := J) (inv_step h.inv (.assign .precision now v)) ops).2.2 q

/-- lib.motion.spring.current-readonly: among the accessors exactly `current` has no setter; an assignment of it throws a
    TypeError, and the only one that does; it leaves `current` as it was, and the rest of every program has the
    same results as without it. -/
theorem spring_current_readonly (J : Js) (w : St) (now : Dbl) (v : Val) :
    (∀ a, (accessor a).set = none ↔ a = .current) ∧
    (∀ a, (step J w (.assign a now v)).2 = .typeError ↔ a = .current) ∧
    (step J w (.assign .current now v)).1.read .current = w.read .current ∧
    ∀ ops, run J w (.assign .current now v :: ops) = run J w ops ∧
      outs J w (.assign .current now v :: ops) = .typeError :: outs J w ops := by
  refine ⟨fun a => ?_, fun a => ?_, rfl, fun ops => ⟨rfl, rfl⟩⟩ <;> cases a <;> simp [accessor, step]

/-- lib.motion.spring.target-setter: in every state, an assignment of `target` and a call `set(v)` without options leave the
    same state, promises included, and every further program has the same results. -/
theorem spring_target_setter (J : Js) (w : St) (now : Dbl) (v : Val) (ops : List Op) :
    run J w (.assign .target now v :: ops) = run J w (.set now v .undef :: ops) ∧
    (outs J w (.assign .target now v :: ops)).tail = (outs J w (.set now v .undef :: ops)).tail := ⟨rfl, rfl⟩

/-! ### `set` and the synchronous values -/

/-- lib.motion.spring.set-options: `set` depends on its options argument only through the properties `instant` and
    `preserveMomentum`: with `hard`, `soft` or any other property changed, or with `null` for no options, the state is
    the same. In every state in which `current` is not `undefined`, whatever `stiffness` and `damping` are (1
    included), a `set` whose option `instant` is falsy leaves `current` and starts or continues the animation. -/
theorem spring_set_options (w : St) (now : Dbl) (v : Val) :
    (∀ o o' : Arg, o.get "instant" = o'.get "instant" → o.get "preserveMomentum" = o'.get "preserveMomentum" →
      set w now v o = set w now v o') ∧
    set w now v .null = set w now v .undef ∧
    (∀ o : Arg, (o.get "instant").truthy = false → w.read .current ≠ .undef →
      (set w now v o).read .current = w.read .current ∧ (set w now v o).moving = true) := by
  refine ⟨fun o o' h1 h2 => (by simp only [set, isInstant, h1, h2]; rfl), rfl, fun o h1 h2 => ?_⟩
  have : isInstant w o = false := by
    simp only [St.read, accessor] at h2
    simp only [isInstant, h1, Bool.false_or]
    cases hc : w.cur <;> first | rfl | exact absurd hc h2
  rw [set_eq this]
  exact ⟨rfl, rfl⟩

theorem not_undef {v : Val} (h : v ≠ .undef) : v.isUndef = false := by
  cases v <;> first | rfl | exact absurd rfl h

/-- An operation that is neither a frame nor an instant `set` leaves `current`, if it is not `undefined`. -/
theorem step_current {J : Js} {w : St} (hc : w.cur ≠ .undef) {op : Op} (h1 : op.isFrame = false)
    (h2 : op.isInstantSet = false) : (step J w op).1.cur = w.cur := by
  have key : ∀ now v o, (Arg.get o "instant").truthy = false → (set w now v o).cur = w.cur := fun now v o h =>
    ((spring_set_options w now v).2.2 o h hc).1
  cases op with
  | set now v o => exact key now v o h2
  | assign a now v => cases a <;> first | rfl | exact key now v .undef rfl
  | read a => rfl
  | frame now => cases h1
  | micro => simp [step, microtasks_eq]

theorem run_current {J : Js} {w : St} (hc : w.cur ≠ .undef) {ops : List Op}
    (h : ∀ op ∈ ops, op.isFrame = false ∧ op.isInstantSet = false) : (run J w ops).cur = w.cur := by
  induction ops generalizing w with
  | nil => rfl
  | cons o os ih =>
    have a := step_current (J := J) hc (h o (by simp)).1 (h o (by simp)).2
    exact (ih (w := (step J w o).1) (a ▸ hc) fun x hx => h x (by simp [hx])).trans a

/-- lib.motion.spring.set-target: `target` is `v` as soon as `set(v, options)` returns, in every state and with all options. If
    `current` is not `undefined` and the `set` is not instant, `current` is unchanged when it returns, and it stays
    so in every further program (further sets that are not instant, assignments, microtasks) up to the next animation frame. -/
theorem spring_set_target (J : Js) (w : St) (now : Dbl) (v : Val) (o : Arg) :
    (step J w (.set now v o)).1.read .target = v ∧
    ((o.get "instant").truthy = false → w.read .current ≠ .undef →
      ∀ ops, (∀ op ∈ ops, op.isFrame = false ∧ op.isInstantSet = false) →
        (run J w (.set now v o :: ops)).read .current = w.read .current) := by
  refine ⟨set_target_field w now v o, fun h1 h2 ops h => ?_⟩
  refine run_current (J := J) (w := w) h2 (ops := .set now v o :: ops) fun op hop => ?_
  rcases List.mem_cons.mp hop with rfl | hop
  · exact ⟨rfl, h1⟩
  · exact h op hop

/-- Without a further `set`, a spring that does not move keeps its values and does not start to move. -/
theorem idle_step {J : Js} {w : St} (h : Inv w) (hm : w.task = none) {op : Op} (hs : op.isSet = false) :
    (step J w op).1.task = none ∧ (step J w op).1.cur = w.cur ∧ (step J w op).1.tgt = w.tgt ∧ (step J w op).1.last = w.last := by
  cases op with
  | set now v o => cases hs
  | assign a now v => cases a <;> first | (cases hs; done) | exact ⟨hm, rfl, rfl, rfl⟩
  | read a => exact ⟨hm, rfl, rfl, rfl⟩
  | frame now => rw [step_frame_state, frame_idle h hm]; exact ⟨hm, rfl, rfl, rfl⟩
  | micro => simp [step, microtasks_eq, hm]

theorem idle_run {J : Js} {w : St} (h : Inv w) (hm : w.task = none) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) :
    (run J w ops).task = none ∧ (run J w ops).cur = w.cur ∧ (run J w ops).tgt = w.tgt := by
  induction ops generalizing w with
  | nil => exact ⟨hm, rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨a, b, c, _⟩ := idle_step (J := J) h hm (hs o (by simp))
    obtain ⟨a', b', c'⟩ := ih (inv_step h o) a fun x hx => hs x (by simp [hx])
    exact ⟨a', b'.trans b, c'.trans c⟩

/-! ### Promises -/

/-- A settled promise keeps its state. (ECMA-262 27.2.1.3, sec-spring-set) -/
theorem settled_step {J : Js} {w : St} (h : Inv w) {d : Nat} {s : PState} (hd : w.proms[d]? = some s) (hs : s ≠ .pending)
    (op : Op) : (step J w op).1.proms[d]? = some s := by
  have hlt : d < w.proms.length := (List.getElem?_eq_some_iff.mp hd).1
  have key : ∀ now v o, (set w now v o).proms[d]? = some s := by
    intro now v o
    have h1 : (rejectPrev w)[d]? = some s := by rw [rejectPrev_get h, hd]; simp [hs]
    cases hi : isInstant w o
    · rw [set_eq hi]; simp only; rw [List.getElem?_append_left (by rw [rejectPrev_length]; exact hlt)]; exact h1
    · rw [set_instant_eq hi]; simp only; rw [List.getElem?_append_left (by rw [rejectPrev_length]; exact hlt)]; exact h1
  cases op with
  | set now v o => exact key now v o
  | assign a now v => cases a <;> first | exact hd | exact key now v .undef
  | read a => exact hd
  | frame now => rw [step_frame_state, (frame_keeps h now).2.2.2.2.2.2.1]; exact hd
  | micro =>
    simp only [step, microtasks_eq]
    split
    · split
      · rw [settleP_get, hd]; simp [hs]
      · exact hd
    · exact hd

theorem settled_run {J : Js} {w : St} (h : Inv w) {d : Nat} {s : PState} (hd : w.proms[d]? = some s) (hs : s ≠ .pending)
    (ops : List Op) : (run J w ops).proms[d]? = some s := by
  induction ops generalizing w with
  | nil => exact hd
  | cons o os ih => exact ih (inv_step h o) (settled_step h hd hs o)

/-- lib.motion.spring.instant: in every state, moving or not, a `set` with a truthy option `instant` sets `target` and `current` to the
    value before it returns; the spring stops: no frame task is active, and in every further program without another
    `set`, frames included, `target` and `current` keep the value and the spring does not move; and the promise that it returns is fulfilled
    already, and stays so. -/
theorem spring_instant {J : Js} {w : St} (h : Reach J w) (now : Dbl) (v : Val) (o : Arg) (hi : (o.get "instant").truthy = true) :
    let w' := (step J w (.set now v o)).1
    w'.read .target = v ∧ w'.read .current = v ∧ w'.moving = false ∧ (∀ t ∈ w'.tasks, t.active = false) ∧
    (step J w (.set now v o)).2 = .promise w.proms.length ∧ w'.proms[w.proms.length]? = some .fulfilled ∧
    ∀ ops, (∀ op ∈ ops, op.isSet = false) →
      (run J w' ops).read .target = v ∧ (run J w' ops).read .current = v ∧ (run J w' ops).moving = false ∧
        (run J w' ops).proms[w.proms.length]? = some .fulfilled := by
  have hinst : isInstant w o = true := by simp [isInstant, hi]
  have he : (step J w (.set now v o)).1 = _ := set_instant_eq (now := now) (v := v) hinst
  have inv : Inv (step J w (.set now v o)).1 := inv_step h.inv _
  have hf : (step J w (.set now v o)).1.proms[w.proms.length]? = some .fulfilled := by
    rw [he]; simp [← rejectPrev_length w]
  have ht : (step J w (.set now v o)).1.task = none := by rw [he]
  have hv : (step J w (.set now v o)).1.cur = v ∧ (step J w (.set now v o)).1.tgt = v := by rw [he]; exact ⟨rfl, rfl⟩
  refine ⟨hv.2, hv.1, by simp only [St.moving, ht]; rfl, ?_, set_returns J w now v o, hf, fun ops hops => ?_⟩
  · intro t hm
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
    have := inv.active i t hi
    rw [ht] at this
    cases hb : t.active
    · rfl
    · simp [hb] at this
  · obtain ⟨a, b, c⟩ := idle_run (J := J) inv ht hops
    exact ⟨c.trans hv.2, b.trans hv.1, by simp only [St.moving, a]; rfl, settled_run inv hf (by simp) ops⟩

/-- lib.motion.spring.promise-reject: in every state, a promise of an earlier `set` that is not settled is rejected (with a new Error
    object) by the next `set`, whatever its options, or by an assignment of `target`, and stays rejected in every
    further program, even when the spring arrives; a settled one is not changed. -/
theorem spring_promise_reject {J : Js} {w : St} (h : Reach J w) {op : Op} (hop : op.isSet = true) (d : Nat) (ops : List Op) :
    (w.proms[d]? = some .pending → (run J w (op :: ops)).proms[d]? = some .rejected) ∧
    (∀ s, w.proms[d]? = some s → s ≠ .pending → (run J w (op :: ops)).proms[d]? = some s) := by
  refine ⟨fun hd => ?_, fun s hd hs => settled_run h.inv hd hs _⟩
  have hlt : d < w.proms.length := (List.getElem?_eq_some_iff.mp hd).1
  have h1 : (rejectPrev w)[d]? = some .rejected := by rw [rejectPrev_get h.inv, hd]; simp
  have key : ∀ now v o, (set w now v o).proms[d]? = some .rejected := by
    intro now v o
    cases hi : isInstant w o
    · rw [set_eq hi]; simp only; rw [List.getElem?_append_left (by rw [rejectPrev_length]; exact hlt)]; exact h1
    · rw [set_instant_eq hi]; simp only; rw [List.getElem?_append_left (by rw [rejectPrev_length]; exact hlt)]; exact h1
  refine settled_run (J := J) (inv_step h.inv op) ?_ (by simp) ops
  cases op with
  | set now v o => exact key now v o
  | assign a now v => cases a <;> first | exact key now v .undef | cases hop
  | _ => cases hop

theorem noset_deferred {J : Js} {w : St} (h : Inv w) {op : Op} (hs : op.isSet = false) :
    (step J w op).1.deferred = w.deferred := by
  cases op with
  | set now v o => cases hs
  | assign a now v => cases a <;> first | (cases hs; done) | rfl
  | read a => rfl
  | frame now => rw [step_frame_state, (frame_keeps h now).2.2.2.2.2.1]
  | micro => simp [step, microtasks_eq]

theorem noset_deferred_run {J : Js} {w : St} (h : Inv w) {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) :
    (run J w ops).deferred = w.deferred := by
  induction ops generalizing w with
  | nil => rfl
  | cons o os ih => exact (ih (inv_step h o) fun x hx => hs x (by simp [hx])).trans (noset_deferred h (hs o (by simp)))

/-- Once the spring has arrived, the microtasks resolve a promise that is pending. (sec-spring-set step 8) -/
theorem arrived_run {J : Js} {w : St} (h : Inv w) (hm : w.task = none) {d : Nat} (hd : w.proms[d]? = some .pending)
    {ops : List Op} (hs : ∀ op ∈ ops, op.isSet = false) (hmi : Op.micro ∈ ops) : (run J w ops).proms[d]? = some .fulfilled := by
  induction ops generalizing w with
  | nil => cases hmi
  | cons o os ih =>
    have hs' : ∀ op ∈ os, op.isSet = false := fun x hx => hs x (by simp [hx])
    cases o with
    | micro =>
      refine settled_run (J := J) (inv_step h .micro) ?_ (by simp) os
      simp [step, microtasks_eq, h.pend d hd, h.idle hm d hd, settleP_get, hd]
    | set now v o => have := hs _ (List.mem_cons_self ..); cases this
    | assign a now v =>
      have hmi' : Op.micro ∈ os := by simpa using hmi
      have := hs _ (List.mem_cons_self ..)
      cases a <;> first | (cases this; done) | exact ih (inv_step h _) hm hd hs' hmi'
    | read a => exact ih h hm hd hs' (by simpa using hmi)
    | frame now =>
      have : (step J w (.frame now)).1 = w := by rw [step_frame_state, frame_idle h hm]
      show (run J (step J w (.frame now)).1 os).proms[d]? = _
      rw [this]; exact ih h hm hd hs' (by simpa using hmi)

/-- lib.motion.spring.promise: in every state, consider the promise returned by a `set` that is not instant (it starts or continues an
    animation), and any further program without another `set`. As long as the spring moves the promise is pending. When it stops
    moving, which it does only in an animation frame, that is, in the frame in which it settles, the promise is
    fulfilled once the microtasks have run after that frame, and stays so. -/
theorem spring_promise {J : Js} {w : St} (h : Reach J w) (now : Dbl) (v : Val) (o : Arg)
    (h1 : (o.get "instant").truthy = false) (h2 : w.read .current ≠ .undef) :
    let w' := (step J w (.set now v o)).1
    (step J w (.set now v o)).2 = .promise w.proms.length ∧ w'.moving = true ∧
    (∀ ops, (∀ op ∈ ops, op.isSet = false) → (run J w' ops).moving = true →
      (run J w' ops).proms[w.proms.length]? = some .pending) ∧
    (∀ pre op post, (∀ x ∈ pre ++ op :: post, x.isSet = false) → (run J w' pre).moving = true →
      (run J w' (pre ++ [op])).moving = false →
      op.isFrame = true ∧ (Op.micro ∈ post → (run J w' (pre ++ op :: post)).proms[w.proms.length]? = some .fulfilled)) := by
  have hinst : isInstant w o = false := by simp only [isInstant, h1, Bool.false_or]; exact not_undef h2
  have he : (step J w (.set now v o)).1 = _ := set_eq (now := now) (v := v) hinst
  have inv : Inv (step J w (.set now v o)).1 := inv_step h.inv _
  have hd : (step J w (.set now v o)).1.deferred = some w.proms.length := by rw [he]
  have pend : ∀ ops, (∀ op ∈ ops, op.isSet = false) → (run J (step J w (.set now v o)).1 ops).moving = true →
      (run J (step J w (.set now v o)).1 ops).proms[w.proms.length]? = some .pending := by
    intro ops hops hm
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
    obtain ⟨_, d, _, hd', _, hp, _⟩ := (inv_run (J := J) inv ops).mov i hi
    rw [noset_deferred_run inv hops, hd] at hd'
    injection hd' with e; rw [e]; exact hp
  refine ⟨set_returns J w now v o, by rw [he]; rfl, pend, fun pre op post hops hm hn => ?_⟩
  have hpre : ∀ x ∈ pre, x.isSet = false := fun x hx => hops x (by simp [hx])
  have inv1 := inv_run (J := J) inv pre
  have hp := pend pre hpre hm
  rw [run_append] at hn
  generalize hw1 : run J (step J w (.set now v o)).1 pre = w1 at *
  have hfr : op.isFrame = true := by
    have hns := hops op (by simp)
    have hn' : (step J w1 op).1.task.isSome = false := hn
    have hm' : w1.task.isSome = true := hm
    cases op with
    | frame t => rfl
    | set _ _ _ => cases hns
    | assign a _ _ => cases a <;> first | (cases hns; done) | (exact absurd (hm'.symm.trans hn') (by simp))
    | read a => exact absurd (hm'.symm.trans hn') (by simp)
    | micro => simp only [step, microtasks_eq] at hn'; exact absurd (hm'.symm.trans hn') (by simp)
  refine ⟨hfr, fun hmi => ?_⟩
  rw [run_append, hw1]
  show (run J (step J w1 op).1 post).proms[_]? = _
  refine arrived_run (inv_step inv1 op) ?_ ?_ (fun x hx => hops x (by simp [hx])) hmi
  · have : (step J w1 op).1.task.isSome = false := hn
    simpa using this
  · cases op with
    | frame t => rw [step_frame_state, (frame_keeps inv1 t).2.2.2.2.2.2.1]; exact hp
    | _ => cases hfr

end Pkg21StdlibMotion07
end SvelteStdlib
