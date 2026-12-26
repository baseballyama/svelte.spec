/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-07: the requirements of sec-spring-requirements about
  the animation frames of a moving spring: the time step and its limit, a further `set`, changes of the parameters,
  and the inverse mass with `preserveMomentum`.

  `Since` gives, from the history of a program alone, the time of the previous frame (or of the `set` that started the animation)
  and the value before that frame; the theorems say what the next frame computes from them.
-/
import SvelteStdlib.Pkg21StdlibMotion07Proofs
import SvelteStdlib.FullSpringProofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion07

open Motion Pkg21StdlibMotion01

/-! ### One frame -/

/-- What an animation frame at `now` leaves when SpringStep is called with `x`, `last`, the current value and `tgt`: its result is
    the new current value, and the spring moves on unless it settled; if SpringStep has no result, the current value stays.
    (sec-springframe) -/
def FrameIs (J : Js) (w : St) (now : Dbl) (x : Ctx) (last tgt : Val) : Prop :=
  let f := step J w (.frame now)
  (∀ v s, stepV J x last (w.read .current) tgt = .ok (v, s) → f.1.read .current = v ∧ f.1.moving = !s ∧ f.2 = .none) ∧
  (∀ e, stepV J x last (w.read .current) tgt = .error e →
    f.1.read .current = w.read .current ∧ f.1.moving = true ∧ f.2 = .failed e)

theorem frame_full {J : Js} {w : St} (h : Inv w) (hm : w.moving = true) (now : Dbl) :
    (∀ v s, stepV J (ctxAt J w w.lastTime now) w.last w.cur w.tgt = .ok (v, s) →
      (step J w (.frame now)).1.cur = v ∧ (step J w (.frame now)).1.moving = !s ∧ (step J w (.frame now)).2 = .none ∧
        (step J w (.frame now)).1.last = w.cur ∧ (step J w (.frame now)).1.lastTime = now) ∧
    (∀ e, stepV J (ctxAt J w w.lastTime now) w.last w.cur w.tgt = .error e →
      (step J w (.frame now)).1.cur = w.cur ∧ (step J w (.frame now)).1.moving = true ∧ (step J w (.frame now)).2 = .failed e ∧
        (step J w (.frame now)).1.last = w.last ∧ (step J w (.frame now)).1.lastTime = w.lastTime) := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨t, d, ht, _⟩ := h.mov i hi
  have hf := frame_moving (J := J) h hi ht now
  constructor
  · intro v s hs
    rw [hs] at hf
    cases s <;> simp [step, hf, moved, arrived, St.moving, hi]
  · intro e he
    rw [he] at hf
    simp [step, hf, St.moving, hi]

theorem frame_is {J : Js} {w : St} (h : Inv w) (hm : w.moving = true) (now : Dbl) :
    FrameIs J w now (ctxAt J w w.lastTime now) w.last w.tgt := by
  obtain ⟨a, b⟩ := frame_full (J := J) h hm now
  exact ⟨fun v s hs => ⟨(a v s hs).1, (a v s hs).2.1, (a v s hs).2.2.1⟩,
    fun e he => ⟨(b e he).1, (b e he).2.1, (b e he).2.2.1⟩⟩

/-! ### [[LastValue]] -/

theorem stepObj_null (J : Js) (x : Ctx) (last : Val) (kvs : List (String × Val)) :
    stepObj J x last .null kvs = .ok (kvs, true) := by
  induction kvs with
  | nil => rfl
  | cons p ps ih => obtain ⟨k, t⟩ := p; simp [stepObj, key?, ih, Except.map]

/-- From `undefined` or `null` there is no movement: SpringStep throws, has no result, or settles. (sec-springstep) -/
theorem stepV_nullish {J : Js} {x : Ctx} {last cur tgt v : Val} (hc : cur.nullish = true) :
    stepV J x last cur tgt ≠ .ok (v, false) := by
  cases cur <;> first | (cases hc; done) | skip
  all_goals cases tgt <;> simp [stepV, leaf, stepObj_null, Except.map]

/-- While the spring moves, [[LastValue]] is `undefined` or `null` only if the current value is it too. (sec-springupdate step 2) -/
def LastOk (w : St) : Prop := w.moving = true → w.last.nullish = true → w.last = w.cur

theorem lastOk_set {w : St} (now : Dbl) (v : Val) (o : Arg) : LastOk (set w now v o) := by
  cases h : isInstant w o
  · rw [set_eq h]
    intro _ hn
    simp only at hn ⊢
    split at hn <;> simp_all
  · rw [set_instant_eq h]; intro hm; cases hm

theorem lastOk_step {J : Js} {w : St} (h : Inv w) (hl : LastOk w) (op : Op) : LastOk (step J w op).1 := by
  cases op with
  | set now v o => exact lastOk_set now v o
  | assign a now v => cases a <;> first | exact hl | exact lastOk_set now v .undef
  | read a => exact hl
  | micro => simp only [step, microtasks_eq]; exact hl
  | frame now =>
    by_cases hm : w.moving = true
    · obtain ⟨a, b⟩ := frame_full (J := J) h hm now
      intro hm' hn
      cases hs : stepV J (ctxAt J w w.lastTime now) w.last w.cur w.tgt with
      | error e => obtain ⟨c1, _, _, c4, _⟩ := b e hs; rw [c4] at hn ⊢; rw [c1]; exact hl hm hn
      | ok r =>
        obtain ⟨x, s⟩ := r
        obtain ⟨_, c2, _, c4, _⟩ := a x s hs
        rw [hm'] at c2
        have : s = false := by simpa using c2.symm
        subst this
        rw [c4] at hn
        exact absurd hs (stepV_nullish hn)
    · have : w.task = none := by simpa [St.moving] using hm
      rw [step_frame_state, frame_idle h this]; exact hl

theorem lastOk_run {J : Js} {w : St} (h : Inv w) (hl : LastOk w) (ops : List Op) : LastOk (run J w ops) := by
  induction ops generalizing w with
  | nil => exact hl
  | cons o os ih => exact ih (inv_step h o) (lastOk_step h hl o)

theorem Reach.lastOk {J : Js} {w : St} (h : Reach J w) : LastOk w := by
  obtain ⟨v, o, w0, ops, h0, rfl⟩ := h
  refine lastOk_run (inv_construct h0) (fun hm => ?_) ops
  cases o <;> simp only [construct] at h0 <;> first | (cases h0; done) | (injection h0 with h0; subst h0; cases hm)

/-- A `set` that is not instant keeps [[LastValue]] and [[LastTime]] of a moving spring. (sec-springupdate) -/
theorem set_moving {w : St} (hl : LastOk w) (hm : w.moving = true) {o : Arg} (hi : isInstant w o = false) (now : Dbl) (v : Val) :
    let w' := set w now v o
    w'.moving = true ∧ w'.task = w.task ∧ w'.tasks.length = w.tasks.length ∧ w'.last = w.last ∧ w'.lastTime = w.lastTime ∧ w'.cur = w.cur ∧
      w'.tgt = v ∧ (w'.im, w'.mom) = momentumOf w o := by
  obtain ⟨i, ht⟩ := Option.isSome_iff_exists.mp hm
  simp only [set_eq hi, ht, St.moving]
  refine ⟨by simp, by simp, by simp, ?_, by simp, by simp, by simp, by simp⟩
  split
  · rename_i hn; exact (hl hm hn).symm
  · rfl

/-! ### The previous frame -/

/-- `Since J w0 ops t l`: after the program `ops`, the spring moves; `t` is the time of the previous animation frame, in which it moved,
    and `l` the current value before that frame. If there has been no frame since the `set` (or the assignment of `target`) that
    started the animation, `t` is the time of that `set` and `l` the value of [[LastValue]] (the current value if it was `undefined`
    or `null`). A frame whose callback failed does not count. (lib.motion.spring.step) -/
inductive Since (J : Js) (w0 : St) : List Op → Dbl → Val → Prop where
  | start (pre : List Op) (op : Op) (t : Dbl) (h : (run J w0 pre).moving = false)
      (hop : (∃ v o, op = .set t v o) ∨ ∃ v, op = .assign .target t v) (hm : (run J w0 (pre ++ [op])).moving = true) :
      Since J w0 (pre ++ [op]) t (if (run J w0 pre).last.nullish then (run J w0 pre).read .current else (run J w0 pre).last)
  | frame (pre : List Op) (t : Dbl) (h : (run J w0 pre).moving = true) (hok : (step J (run J w0 pre) (.frame t)).2 = .none)
      (hm : (run J w0 (pre ++ [.frame t])).moving = true) : Since J w0 (pre ++ [.frame t]) t ((run J w0 pre).read .current)
  | other (pre : List Op) (op : Op) (t : Dbl) (l : Val) (h : Since J w0 pre t l)
      (hop : op.isFrame = true → (step J (run J w0 pre) op).2 ≠ .none) (hm : (run J w0 (pre ++ [op])).moving = true) :
      Since J w0 (pre ++ [op]) t l

theorem run_snoc (J : Js) (w : St) (pre : List Op) (op : Op) : run J w (pre ++ [op]) = (step J (run J w pre) op).1 := by
  rw [run_append]; rfl

theorem instant_stops {w : St} {o : Arg} {now : Dbl} {v : Val} (hm : (set w now v o).moving = true) : isInstant w o = false := by
  cases h : isInstant w o
  · rfl
  · rw [set_instant_eq h] at hm; cases hm

theorem since_fields {J : Js} {w0 : St} (h0 : Reach J w0) {ops : List Op} {t : Dbl} {l : Val} (h : Since J w0 ops t l) :
    (run J w0 ops).moving = true ∧ (run J w0 ops).lastTime = t ∧ (run J w0 ops).last = l := by
  have key : ∀ (w : St) (v : Val) (o : Arg), w.moving = false → (set w t v o).moving = true → (set w t v o).lastTime = t ∧
      (set w t v o).last = if w.last.nullish then w.cur else w.last := by
    intro w v o h1 h2
    rw [set_eq (instant_stops h2)]
    simp only [St.moving] at h1
    simp [h1]
  induction h with
  | start pre op t h hop hm =>
    refine ⟨hm, ?_⟩
    rw [run_snoc] at hm ⊢
    rcases hop with ⟨v, o, rfl⟩ | ⟨v, rfl⟩
    · exact key _ v o h hm
    · exact key _ v .undef h hm
  | frame pre t h hok hm =>
    refine ⟨hm, ?_⟩
    rw [run_snoc]
    obtain ⟨a, b⟩ := frame_full (J := J) (h0.run pre).inv h t
    cases hs : stepV J (ctxAt J (run J w0 pre) (run J w0 pre).lastTime t) (run J w0 pre).last (run J w0 pre).cur (run J w0 pre).tgt with
    | error e => rw [(b e hs).2.2.1] at hok; cases hok
    | ok r => obtain ⟨_, _, _, c4, c5⟩ := a r.1 r.2 hs; exact ⟨c5, c4⟩
  | other pre op t l h hop hm ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by assumption)
    refine ⟨hm, ?_⟩
    rw [run_snoc] at hm ⊢
    have st : ∀ now v o, (set (run J w0 pre) now v o).moving = true →
        (set (run J w0 pre) now v o).lastTime = t ∧ (set (run J w0 pre) now v o).last = l := by
      intro now v o hm
      obtain ⟨_, _, _, c4, c5, _⟩ := set_moving (h0.run pre).lastOk i1 (instant_stops hm) now v
      exact ⟨c5.trans i2, c4.trans i3⟩
    cases op with
    | set now v o => exact st now v o hm
    | assign a now v => cases a <;> first | exact ⟨i2, i3⟩ | exact st now v .undef hm
    | read a => exact ⟨i2, i3⟩
    | micro => simp only [step, microtasks_eq]; exact ⟨i2, i3⟩
    | frame now =>
      obtain ⟨a, b⟩ := frame_full (J := J) (h0.run pre).inv i1 now
      cases hs : stepV J (ctxAt J (run J w0 pre) (run J w0 pre).lastTime now) (run J w0 pre).last (run J w0 pre).cur (run J w0 pre).tgt with
      | error e => obtain ⟨_, _, _, c4, c5⟩ := b e hs; exact ⟨c5.trans i2, c4.trans i3⟩
      | ok r => exact absurd (a r.1 r.2 hs).2.2.1 (hop rfl)

/-- While the spring moves, there is a previous frame, or a `set` that started the animation. (lib.motion.spring.step) -/
theorem since_exists {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) (ops : List Op)
    (hm : (run J w0 ops).moving = true) : ∃ t l, Since J w0 ops t l := by
  have hr : Reach J w0 := ⟨v, o, w0, [], h0, rfl⟩
  have h00 : w0.moving = false := by
    cases o <;> simp only [construct] at h0 <;> first | (cases h0; done) | (injection h0 with h0; subst h0; rfl)
  suffices ∀ n (ops : List Op), ops.length = n → (run J w0 ops).moving = true → ∃ t l, Since J w0 ops t l from this _ ops rfl hm
  intro n
  induction n with
  | zero =>
    intro ops hl hm
    have : ops = [] := List.length_eq_zero_iff.mp hl
    subst this; exact absurd (h00.symm.trans hm) (by simp)
  | succ n ih =>
    intro ops hl hm
    have hne : ops ≠ [] := by rintro rfl; cases hl
    obtain ⟨pre, op, rfl⟩ : ∃ pre op, ops = pre ++ [op] := ⟨ops.dropLast, ops.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
    have hlen : pre.length = n := by simpa using hl
    by_cases hp : (run J w0 pre).moving = true
    · obtain ⟨t, l, hs⟩ := ih pre hlen hp
      by_cases hf : op.isFrame = true ∧ (step J (run J w0 pre) op).2 = .none
      · cases op with
        | frame now => exact ⟨now, _, .frame pre now hp hf.2 hm⟩
        | _ => cases hf.1
      · exact ⟨t, l, .other pre op t l hs (fun a b => hf ⟨a, b⟩) hm⟩
    · have hp : (run J w0 pre).moving = false := by simpa using hp
      have hset : op.isSet = true := by
        cases hs : op.isSet
        · have := (idle_step (J := J) (hr.run pre).inv (by simpa [St.moving] using hp) hs).1
          rw [run_snoc] at hm
          simp [St.moving, this] at hm
        · rfl
      cases op with
      | set now v o => exact ⟨now, _, .start pre _ now hp (.inl ⟨v, o, rfl⟩) hm⟩
      | assign a now v => cases a <;> first | exact ⟨now, _, .start pre _ now hp (.inr ⟨v, rfl⟩) hm⟩ | cases hset
      | _ => cases hset

/-! ### The requirements -/

/-- The Record ctx (sec-springframe step 3) of a frame at `now`, from what user code can read, with the inverse mass `im` and the
    time `t` of the previous frame: the time step is `min(now - t, 1000 / 30) * 60 / 1000`. -/
def ctxOf (w : St) (im t now : Dbl) : Ctx := ⟨im, w.k, w.c, w.p, timeStep (dmin (now.sub t) maxElapsed)⟩

/-- lib.motion.spring.step: after every program on a new spring, while the spring moves, there are a time `t` and a value `l` as in `Since`, and
    for every such `t` and `l` an animation frame at any time `now` makes `current` the result of SpringStep for the last value `l`, the
    current value and the target, with the time step computed from `now` and `t`. -/
theorem spring_step {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) (ops : List Op) :
    ((run J w0 ops).moving = true → ∃ t l, Since J w0 ops t l) ∧
    ∀ t l, Since J w0 ops t l → ∀ now,
      let w := run J w0 ops
      FrameIs J w now (ctxOf w (recover (rate (J.num w.mom)) w.im) t now) l (w.read .target) := by
  refine ⟨since_exists h0 ops, fun t l hs now => ?_⟩
  have hr : Reach J w0 := ⟨v, o, w0, [], h0, rfl⟩
  obtain ⟨a, b, c⟩ := since_fields hr hs
  have := frame_is (J := J) (hr.run ops).inv a now
  rw [b, c] at this
  exact this

theorem maxElapsed_num : ∃ q, maxElapsed = .num q ∧ 0 < q := ⟨maxElapsed.val, by decide +kernel, by decide +kernel⟩

/-- lib.motion.spring.dt-clamp: a frame of a moving spring uses an elapsed time that is never above `1000 / 30`: the time since the
    previous frame (`Since`) if that is not above it, and otherwise `1000 / 30`. So after longer pauses the values do not
    depend on their length. -/
theorem spring_dt_clamp {J : Js} {v : Val} {o : Arg} {w0 : St} (h0 : construct v o = some w0) (ops : List Op) {t : Dbl} {l : Val}
    (hs : Since J w0 ops t l) (now : Dbl) :
    let w := run J w0 ops
    (∃ el, FrameIs J w now ⟨recover (rate (J.num w.mom)) w.im, w.k, w.c, w.p, timeStep el⟩ l (w.read .target) ∧
      maxElapsed.lt el = false ∧ (maxElapsed.lt (now.sub t) = true → el = (litD 1000 0).div (litD 30 0)) ∧
      (maxElapsed.lt (now.sub t) = false → el = now.sub t)) ∧
    (∀ now', maxElapsed.lt (now.sub t) = true → maxElapsed.lt (now'.sub t) = true →
      (step J w (.frame now)).1.read .current = (step J w (.frame now')).1.read .current ∧
        (step J w (.frame now)).1.moving = (step J w (.frame now')).1.moving) := by
  have cl : ∀ x : Dbl, maxElapsed.lt (dmin x maxElapsed) = false ∧ (maxElapsed.lt x = true → dmin x maxElapsed = maxElapsed) ∧
      (maxElapsed.lt x = false → dmin x maxElapsed = x) := by
    obtain ⟨q, hq, q0⟩ := maxElapsed_num
    rw [hq]
    intro x
    cases x with
    | nan => simp [dmin, Dbl.lt]
    | inf s => cases s <;> simp [dmin, Dbl.lt]
    | zero s => simp only [dmin, Dbl.lt, Dbl.val, Dbl.isNeg]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> grind [Dbl.lt, Dbl.val]
    | num r => simp only [dmin, Dbl.lt, Dbl.val, Dbl.isNeg]; refine ⟨?_, ?_, ?_⟩ <;> simp <;> grind [Dbl.lt, Dbl.val]
  have st := (spring_step (J := J) h0 ops).2 t l hs
  refine ⟨⟨_, st now, (cl _).1, (cl _).2.1, (cl _).2.2⟩, fun now' h1 h2 => ?_⟩
  have a := st now
  have b := st now'
  simp only [ctxOf, (cl _).2.1 h1, (cl _).2.1 h2] at a b
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  generalize stepV J _ l _ _ = r at a1 a2 b1 b2
  cases r with
  | error e => exact ⟨(a2 e rfl).1.trans (b2 e rfl).1.symm, (a2 e rfl).2.1.trans (b2 e rfl).2.1.symm⟩
  | ok r => exact ⟨(a1 _ _ rfl).1.trans (b1 _ _ rfl).1.symm, (a1 _ _ rfl).2.1.trans (b1 _ _ rfl).2.1.symm⟩

/-- lib.motion.spring.continue: a `set` that is not instant, called while the spring moves, creates no frame task and leaves the
    current value; the next frame, at any time, is SpringStep with the time step from the same previous frame (`t`) and the same value before it
    (`l`, so the velocity is the current one), from the current value towards the new target. The option `preserveMomentum`
    acts on the inverse mass alone (`momentumOf`). -/
theorem spring_continue {J : Js} {v0 : Val} {o0 : Arg} {w0 : St} (h0 : construct v0 o0 = some w0) (ops : List Op) {t : Dbl} {l : Val}
    (hs : Since J w0 ops t l) (now : Dbl) (v : Val) (o : Arg) (hi : (o.get "instant").truthy = false) :
    let w := run J w0 ops
    let w' := run J w0 (ops ++ [.set now v o])
    w'.moving = true ∧ w'.tasks.length = w.tasks.length ∧ w'.read .current = w.read .current ∧
    ∀ now', FrameIs J w' now' (ctxOf w (recover (rate (J.num (momentumOf w o).2)) (momentumOf w o).1) t now') l v := by
  have hr : Reach J w0 := ⟨v0, o0, w0, [], h0, rfl⟩
  obtain ⟨a, b, c⟩ := since_fields hr hs
  have hinst : isInstant (run J w0 ops) o = false := by
    obtain ⟨i, ht⟩ := Option.isSome_iff_exists.mp a
    obtain ⟨_, _, _, _, _, _, _, hu⟩ := (hr.run ops).inv.mov i ht
    simp [isInstant, hi, hu]
  obtain ⟨c1, _, c3, c4, c5, c6, c7, c8⟩ := set_moving (hr.run ops).lastOk a hinst now v
  obtain ⟨p1, p2, p3⟩ := set_params (run J w0 ops) now v o
  refine ⟨by rw [run_snoc]; exact c1, by rw [run_snoc]; exact c3, by rw [run_snoc]; exact c6, fun now' => ?_⟩
  have hf := frame_is (J := J) (hr.run (ops ++ [.set now v o])).inv (by rw [run_snoc]; exact c1) now'
  have hst : run J w0 (ops ++ [.set now v o]) = set (run J w0 ops) now v o := run_snoc ..
  rw [hst] at hf ⊢
  have him : (set (run J w0 ops) now v o).im = (momentumOf (run J w0 ops) o).1 := by rw [← c8]
  have hmo : (set (run J w0 ops) now v o).mom = (momentumOf (run J w0 ops) o).2 := by rw [← c8]
  simp only [ctxAt, elapsed, him, hmo, p1, p2, p3, c4, c5, c7, b, c] at hf
  exact hf

/-- The value of the last assignment of the accessor `a` in a program. (lib.motion.spring.live-params) -/
def lastAssigned (a : Slot) : List Op → Option Val
  | [] => none
  | op :: ops => match lastAssigned a ops with
    | some v => some v
    | none => match op with
      | .assign b _ v => if b = a then some v else none
      | _ => none

theorem params_run {J : Js} (w : St) {ops : List Op} (h : ∀ op ∈ ops, op.isParam = true) :
    run J w ops = { w with
      k := match lastAssigned .stiffness ops with | some v => clamp (J.num v) (litD 0 0) (litD 1 0) | none => w.k
      c := match lastAssigned .damping ops with | some v => clamp (J.num v) (litD 0 0) (litD 1 0) | none => w.c
      p := match lastAssigned .precision ops with | some v => v | none => w.p } := by
  induction ops generalizing w with
  | nil => rfl
  | cons op ops ih =>
    have := ih (step J w op).1 fun x hx => h x (by simp [hx])
    show run J (step J w op).1 ops = _
    rw [this]
    have hop := h op (by simp)
    cases op with
    | assign a now v =>
      cases a <;> first
        | (simp only [step, accessor, lastAssigned]
           cases lastAssigned .stiffness ops <;> cases lastAssigned .damping ops <;> cases lastAssigned .precision ops <;> rfl)
        | (simp [Op.isParam, Op.assigns] at hop; done)
    | _ => cases hop

/-- lib.motion.spring.live-params: any assignments of `stiffness`, `damping` and `precision` while the spring moves leave the current value and
    the animation, and the next frame, at any time, is SpringStep with the values assigned last (`stiffness` and `damping` clamped), with the
    old ones for parameters that were not assigned, and with everything else as before. -/
theorem spring_live_params {J : Js} {v0 : Val} {o0 : Arg} {w0 : St} (h0 : construct v0 o0 = some w0) (ops : List Op) {t : Dbl} {l : Val}
    (hs : Since J w0 ops t l) (ps : List Op) (hp : ∀ op ∈ ps, op.isParam = true) (now : Dbl) :
    let w := run J w0 ops
    let w' := run J w0 (ops ++ ps)
    w'.moving = true ∧ w'.read .current = w.read .current ∧
    FrameIs J w' now
      ⟨recover (rate (J.num w.mom)) w.im,
        match lastAssigned .stiffness ps with | some v => clamp (J.num v) (litD 0 0) (litD 1 0) | none => w.k,
        match lastAssigned .damping ps with | some v => clamp (J.num v) (litD 0 0) (litD 1 0) | none => w.c,
        match lastAssigned .precision ps with | some v => v | none => w.p, timeStep (dmin (now.sub t) maxElapsed)⟩
      l (w.read .target) := by
  have hr : Reach J w0 := ⟨v0, o0, w0, [], h0, rfl⟩
  obtain ⟨a, b, c⟩ := since_fields hr hs
  have inv := (hr.run (ops ++ ps)).inv
  rw [run_append, params_run _ hp] at inv ⊢
  have hf := frame_is (J := J) inv a now
  refine ⟨a, rfl, ?_⟩
  rw [← b, ← c]
  exact hf

/-! ### Momentum -/

/-- The number of animation frames of a program in which the spring moves. (lib.motion.spring.momentum) -/
def movingFrames (J : Js) : St → List Op → Nat
  | _, [] => 0
  | w, op :: ops => (if op.isFrame && w.moving then 1 else 0) + movingFrames J (step J w op).1 ops

/-- The inverse mass after `n` recoveries `Math.min(im + r, 1)` from `im`. (lib.motion.spring.momentum) -/
def recovered (r im : Dbl) : Nat → Dbl
  | 0 => im
  | n + 1 => recover r (recovered r im n)

theorem recovered_add (r im : Dbl) (a b : Nat) : recovered r (recovered r im a) b = recovered r im (a + b) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [recovered, ih]

theorem step_im {J : Js} {w : St} (h : Inv w) {op : Op} (hg : op.givesMomentum = false) :
    (step J w op).1.mom = w.mom ∧
      (step J w op).1.im = recovered (rate (J.num w.mom)) w.im (if op.isFrame && w.moving then 1 else 0) := by
  have key : ∀ now v o, ((o.get "preserveMomentum").truthy && !(o.get "instant").truthy) = false →
      (set w now v o).mom = w.mom ∧ (set w now v o).im = w.im := by
    intro now v o hg
    cases hi : isInstant w o
    · have h1 : (o.get "instant").truthy = false := by simp [isInstant] at hi; exact hi.1
      have h2 : (o.get "preserveMomentum").truthy = false := by simpa [h1] using hg
      rw [set_eq hi]; simp [momentumOf, h2]
    · rw [set_instant_eq hi]; exact ⟨rfl, rfl⟩
  cases op with
  | set now v o => exact key now v o hg
  | assign a now v => cases a <;> first | exact ⟨rfl, rfl⟩ | exact key now v .undef rfl
  | read a => exact ⟨rfl, rfl⟩
  | micro => simp [step, microtasks_eq, Op.isFrame, recovered]
  | frame now =>
    obtain ⟨_, _, _, _, a, _, _, b⟩ := frame_keeps (J := J) h now
    rw [step_frame_state, a, b]
    refine ⟨rfl, ?_⟩
    cases hm : w.moving <;> simp [Op.isFrame, recovered]

/-- The momentum and the inverse mass after a program without a further `preserveMomentum`. -/
theorem run_im {J : Js} {w : St} (h : Inv w) {ops : List Op} (hg : ∀ op ∈ ops, op.givesMomentum = false) :
    (run J w ops).mom = w.mom ∧ (run J w ops).im = recovered (rate (J.num w.mom)) w.im (movingFrames J w ops) := by
  induction ops generalizing w with
  | nil => exact ⟨rfl, rfl⟩
  | cons o os ih =>
    obtain ⟨a, b⟩ := step_im (J := J) h (hg o (by simp))
    obtain ⟨a', b'⟩ := ih (inv_step h o) fun x hx => hg x (by simp [hx])
    refine ⟨a'.trans a, ?_⟩
    show (run J (step J w o).1 os).im = _
    rw [b', a, b, recovered_add, movingFrames]

/-- One recovery adds the rate, up to 1. (lib.motion.spring.momentum) -/
theorem recover_spec (r im : Dbl) :
    ((im.add r).lt (litD 1 0) = true → recover r im = im.add r) ∧
    ((im.add r).lt (litD 1 0) = false → im.add r ≠ .nan → recover r im = litD 1 0) := by
  simp only [recover]
  generalize im.add r = x
  rw [lit_one]
  cases x with
  | nan => simp [Dbl.lt]
  | inf s => cases s <;> simp [dmin, Dbl.lt]
  | zero s => cases s <;> simp [dmin, Dbl.lt, Dbl.val, Dbl.isNeg] <;> grind
  | num q => simp only [dmin, Dbl.lt, Dbl.val, Dbl.isNeg]; refine ⟨?_, ?_⟩ <;> simp <;> grind

/-- What a frame computes when `n` frames have moved the spring since a state with the inverse mass `im` and the momentum `m`, without a
    further `preserveMomentum`: SpringStep has the inverse mass after `n + 1` recoveries at the rate `1000 / (m * 60)`. -/
theorem momentum_frames {J : Js} {w : St} (h : Reach J w) {ops : List Op} (hg : ∀ op ∈ ops, op.givesMomentum = false) :
    let w' := run J w ops
    let r := (litD 1000 0).div ((J.num w.mom).mul (litD 60 0))
    w'.mom = w.mom ∧ w'.im = recovered r w.im (movingFrames J w ops) ∧
    (w'.moving = true → ∀ now,
      FrameIs J w' now (ctxOf w' (recovered r w.im (movingFrames J w ops + 1)) w'.lastTime now) w'.last (w'.read .target)) := by
  obtain ⟨a, b⟩ := run_im (J := J) h.inv hg
  refine ⟨a, b, fun hm now => ?_⟩
  have := frame_is (J := J) (h.run ops).inv hm now
  simp only [ctxAt, a, b] at this
  exact this

/-- lib.motion.spring.momentum: in every state in which `current` is not `undefined`, moving or not, a `set` that is not instant with
    a truthy option `preserveMomentum`, `m`, makes the inverse mass 0. In every further program without another such option, the
    inverse mass is `Math.min(im + 1000 / (m * 60), 1)` (`recover_spec`), applied once for each frame that moved the spring, and the next
    frame is SpringStep with one more recovery: the first frame has `Math.min(1000 / (m * 60), 1)`. -/
theorem spring_momentum {J : Js} {w : St} (h : Reach J w) (now : Dbl) (v : Val) (o : Arg) (hi : (o.get "instant").truthy = false)
    (hc : w.read .current ≠ .undef) (hmo : (o.get "preserveMomentum").truthy = true) :
    let m := J.num (o.get "preserveMomentum")
    let w1 := (step J w (.set now v o)).1
    let r := (litD 1000 0).div (m.mul (litD 60 0))
    w1.moving = true ∧ w1.im = .zero false ∧
    ∀ ops, (∀ op ∈ ops, op.givesMomentum = false) →
      let w' := run J w1 ops
      w'.im = recovered r (.zero false) (movingFrames J w1 ops) ∧
      (w'.moving = true → ∀ now,
        FrameIs J w' now (ctxOf w' (recovered r (.zero false) (movingFrames J w1 ops + 1)) w'.lastTime now) w'.last (w'.read .target)) := by
  have hinst : isInstant w o = false := by simp only [isInstant, hi, Bool.false_or]; exact not_undef hc
  have e : (step J w (.set now v o)).1 = _ := set_eq (now := now) (v := v) hinst
  have e1 : (step J w (.set now v o)).1.im = .zero false := by rw [e]; simp only [momentumOf, hmo, ite_true]; exact lit_zero
  have e2 : (step J w (.set now v o)).1.mom = o.get "preserveMomentum" := by rw [e]; simp [momentumOf, hmo]
  refine ⟨by rw [e]; rfl, e1, fun ops hg => ?_⟩
  obtain ⟨_, a, b⟩ := momentum_frames (J := J) (h.run [.set now v o]) hg
  have hw : run J w [.set now v o] = (step J w (.set now v o)).1 := rfl
  simp only [hw, e1, e2] at a b
  exact ⟨a, b⟩

/-- lib.motion.spring.momentum (why the first frames keep the velocity), in exact arithmetic: the step *d* of SpringStep differs from the movement of the previous
    frame by the acceleration towards the target times the time step, multiplied by the inverse mass. -/
theorem step_deviation {F : Type} [Lean.Grind.Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
    [Lean.Grind.OrderedRing F] [DecidableEq F] [DecidableLT F] (im k c p dt last cur tgt : F) (hdt : dt ≠ 0) :
    springD ⟨im, k, c, p, dt⟩ last cur tgt = (cur - last) + im * ((k * (tgt - cur) - c * ((cur - last) / dt)) * dt) := by
  simp only [springD, hdt, ite_false]
  have : (cur - last) / dt * dt = cur - last := by grind
  grind

/-- lib.motion.spring.momentum-persist: in every state, an instant `set`, with or without a `preserveMomentum` option, keeps the
    momentum and the inverse mass. After any further program without a `set` that gives a new momentum (instant sets, frames, arrivals and new
    animations included) the spring has the same momentum `m`, and its inverse mass is the old one recovered once for each frame that moved the
    spring. In particular, a `set` without `preserveMomentum` that starts an animation then keeps both, and each frame that
    follows it recovers the inverse mass by `1000 / (m * 60)` from the value reached. -/
theorem spring_momentum_persist {J : Js} {w : St} (h : Reach J w) :
    (∀ now v o, (o.get "instant").truthy = true → (set w now v o).im = w.im ∧ (set w now v o).mom = w.mom) ∧
    ∀ ops, (∀ op ∈ ops, op.givesMomentum = false) →
      let w' := run J w ops
      let r := (litD 1000 0).div ((J.num w.mom).mul (litD 60 0))
      w'.mom = w.mom ∧ w'.im = recovered r w.im (movingFrames J w ops) ∧
      (w'.moving = false → ∀ now v o, (o.get "instant").truthy = false → (o.get "preserveMomentum").truthy = false →
        w'.read .current ≠ .undef → ∀ now',
        let s := (step J w' (.set now v o)).1
        s.moving = true ∧
        FrameIs J s now' (ctxOf s (recover r w'.im) now now') (if w'.last.nullish then w'.read .current else w'.last) v) := by
  refine ⟨fun now v o hi => ?_, fun ops hg => ?_⟩
  · have : isInstant w o = true := by simp [isInstant, hi]
    rw [set_instant_eq this]; exact ⟨rfl, rfl⟩
  · obtain ⟨a, b, _⟩ := momentum_frames (J := J) h hg
    refine ⟨a, b, fun hm now v o h1 h2 h3 now' => ?_⟩
    have hinst : isInstant (run J w ops) o = false := by simp only [isInstant, h1, Bool.false_or]; exact not_undef h3
    have e : (step J (run J w ops) (.set now v o)).1 = _ := set_eq (now := now) (v := v) hinst
    have mv : (step J (run J w ops) (.set now v o)).1.moving = true := by rw [e]; rfl
    refine ⟨mv, ?_⟩
    have hf := frame_is (J := J) (inv_step (J := J) (h.run ops).inv (.set now v o)) mv now'
    have e1 : (step J (run J w ops) (.set now v o)).1.im = (run J w ops).im ∧ (step J (run J w ops) (.set now v o)).1.mom = w.mom ∧
        (step J (run J w ops) (.set now v o)).1.lastTime = now ∧ (step J (run J w ops) (.set now v o)).1.tgt = v ∧
        (step J (run J w ops) (.set now v o)).1.last = if (run J w ops).last.nullish then (run J w ops).cur else (run J w ops).last := by
      rw [e]
      simp only [St.moving] at hm
      simp [momentumOf, h2, hm, a]
    obtain ⟨e1, e2, e3, e4, e5⟩ := e1
    simp only [ctxAt, e1, e2, e3, e4, e5] at hf
    exact hf

end Pkg21StdlibMotion07
end SvelteStdlib
