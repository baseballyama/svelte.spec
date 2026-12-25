/-
  Annex D.6 (SvelteRender), bindings on the reactivity machine (chapter 11: sec-bind-runtime,
  sec-bindvalue, sec-bindchecked, sec-bindproperty, sec-bind-media-two-way).

  `BindEventsIntMachine.lean` put one binding effect on the machine of Annex D.1 but applied its
  write of the element after the flush (`elAfter`). Here the binding effect is an effect of the
  machine (its kind is not constrained; the binding effect of the specification is a `render`
  effect) whose function performs step 5 of BindValue (sec-bindvalue) as steps of the machine:

  * it reads the bound value with Get (tracked, step 5.b: [[Get]] of an assignment binding is Get of
    the bound state; for a function binding, `get` is the getter applied to it);
  * it reads, inside `untrack` (`readU`: a read of the host is not a dependency), whether the input
    is focused while the batch is one in which the binding's listener assigned the bound value (the
    cell `fc`, bind.value.focused-deferred); if so it returns without writing;
  * it reads the element property inside `untrack`; the property is a cell `el` of the machine that
    only the binding effect writes, and that nothing reads with tracking;
  * when the property is not already what the binding effect of the binding name `B` gives
    (step 5.e, `TwoWay.effect`: the strict inequality, the number-like branch of step 5.c, the
    date branch of step 5.d and the conversions of each binding name), it writes the property with
    Set, a step of the machine, inside the run of the effect. Setting the property of an `input`
    runs the value sanitization algorithm of HTML (`san`, an oracle of the host: a text input drops
    line breaks, a number input turns a String that is not a valid floating-point number into the
    empty String), so the cell holds the sanitized value.

  Around the machine, the steps of the host and of the program are:

  * `prog i v`: an assignment by the program (Set, sec-set), not of the element;
  * `user e foc`: the user changes the element (to a sanitized value), and the listener of the
    binding performs [[Set]] with the value read (step 2 of sec-bindvalue, step 1 of
    sec-bindchecked, bind.runtime.update); for `bind:value` it also schedules Resync after the next
    tick (step 2.d, bind.value.resync), and when the input is focused (`foc`) the batch of that
    flush is one in which the listener assigned the bound value (bind.value.focused-deferred);
  * `host e`: the host changes the property and queues the event that reports it (the media
    events of HTML are queued as tasks); `dispatch`: a task dispatches such an event, whose
    listener reads the property at that time;
  * `resync`: the oldest pending Resync runs (step 1 of sec-bindvalue), after the flush of the
    batch of its input (a tick passes after that flush, sec-tick);
  * `flush n`: a flush of the machine (sec-flush), which ends the batch;
  * `op o`: the other operations of the machine (sec-createeffect, sec-destroyeffect,
    sec-pauseeffect, sec-resumeeffect, sec-suspendownedeffects, sec-resumeownedeffects, and a Get
    outside any reaction, sec-get): the lifecycle of the effects of `if` and `each` blocks, of
    transitions and of async work.

  The accessors are `get` (the getter) and `put` (what [[Set]] assigns to the bound state, or
  nothing for a setter that rejects the value): assignment bindings (`get = id`, `put` the value)
  and function bindings with a getter and a setter over one state (bind.runtime.function).

  Main theorems: `binv_reach` (the invariant holds in every reachable state of the composed
  system); `bind_shows_after_flush` (in every reachable state with no event queued and no Resync
  pending, after a completed flush, the element shows the current bound value: it is a fixed point
  of the binding effect for the bound value, `Shows`); `focused_flush_keeps_el`
  (bind.value.focused-deferred: in a reachable state in which the input is focused in the batch of
  its listener, a flush, whatever its outcome, leaves the value property as it is).

  Clause references: sec-bind-runtime-two-way, sec-bindvalue, sec-bindchecked, sec-bindproperty,
  sec-bind-media-two-way, sec-set, sec-flush, sec-runeffect, sec-updatereaction,
  sec-commitdependencies, sec-untrack, sec-tick; requirements bind.runtime.update,
  bind.value.initial, bind.value.input-event, bind.value.resync, bind.value.number-same,
  bind.value.date-partial, bind.value.focused-deferred, bind.checked.initial,
  bind.checked.change-event, bind.property.bidirectional, bind.media.volume,
  bind.media.playback-rate, bind.runtime.function.
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-rows-1112-bind.
-/
import SvelteReactivity
import SvelteRender.BindEventsBindings
import SvelteRender.BindEventsIntMedia
import SvelteRender.Rows1112Frame

namespace SvelteRender.Rows1112

open SvelteRender.BindEvents
open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Inhabited V] [DecidableEq V] {E : Type}

/-! ## A two-way binding on the machine -/

/-- A two-way binding on the machine (sec-bind-runtime-two-way): the graph of the program, the
    source `src` of the bound state, the cell `el` of the element property, the binding effect
    `eff`, the cell `fc` that holds `fOn` while the input is focused in a batch in which the
    binding's listener assigned the bound value (bind.value.focused-deferred) and `fOff` otherwise,
    the binding of the binding name (`TwoWay`, `SvelteRender/BindEventsBindings.lean`), the value
    sanitization of the host (`san`, HTML "value sanitization algorithm"; the identity for
    properties without one), the encoding of element values as values of the machine, the
    accessors (`get`, and `put cur x`: the value that [[Set]] of `x` assigns to the bound state
    whose value is `cur`, or none when it assigns nothing), whether an input schedules Resync
    (step 2.d of sec-bindvalue), and the strict equality of step 1.b of sec-bindvalue. -/
structure MB (V E : Type) where
  g : Graph V
  src : Nat
  el : Nat
  eff : Nat
  fc : Nat
  fOn : V
  fOff : V
  B : TwoWay V E
  san : E → E
  enc : E → V
  dec : V → E
  get : V → V
  put : V → V → Option V
  resync : Bool
  rel : V → V → Bool

/-- The value that the binding effect leaves in the element cell when it writes the property `x`
    for the bound value `v`: what the binding effect sets (steps 5.b to 5.e of sec-bindvalue, step
    4 of sec-bindchecked, step 3.a of sec-bindproperty), sanitized by the host. -/
def MB.write (M : MB V E) (v x : V) : V := M.enc (M.san (M.B.effect (M.get v) (M.dec x)))

/-- The function of the binding effect (step 5 of sec-bindvalue): Get of the bound state (tracked),
    the focus test of bind.value.focused-deferred inside `untrack`, a read of the element property
    inside `untrack`, and a write of the property, a Set of the machine, unless it already holds
    what the binding effect gives. -/
def bindEff (M : MB V E) : Eff V :=
  .read (.src M.src) (fun v => .readU (.src M.fc) (fun f =>
    if f = M.fOn then .done else .readU (.src M.el) (fun x =>
      if M.write v x = x then .done else .write M.el (M.write v x) .done)))

/-- The element property `x` shows the bound value `v`: setting the property to what the binding
    effect gives for `v` leaves it as it is (bind.value.initial, bind.checked.initial,
    bind.property.bidirectional, bind.media.volume). -/
def Shows (M : MB V E) (v x : V) : Prop := M.san (M.B.effect (M.get v) (M.dec x)) = M.dec x

/-- The element cell holds the encoding of a sanitized element value (HTML: the value of an input
    is always the result of the value sanitization algorithm). -/
def Saned (M : MB V E) (x : V) : Prop := ∃ e, M.san e = e ∧ x = M.enc e

/-- The hypotheses on the program (sec-bind-runtime-two-way): the binding effect has the function
    `bindEff`; the bound state, the element and the focus cell are distinct cells; no effect has a
    teardown; no other effect writes the element, the bound state or the focus cell; the [[Equals]]
    of the element cell and of the focus cell is identity; `fOn` and `fOff` differ; the encoding of
    element values is injective; sanitization is idempotent (HTML: a sanitized value is unchanged by
    the algorithm); setting the property twice for the same bound value is setting it once
    (`idem`); and the algorithms are those of the specification. -/
structure MB.WF (M : MB V E) : Prop where
  shape : M.g.eff M.eff = bindEff M
  ne : M.src ≠ M.el
  neF : M.fc ≠ M.src
  neFE : M.fc ≠ M.el
  td : ∀ e deps, M.g.teardown e deps = none
  noWriteEl : ∀ e, e ≠ M.eff → NoWriteAt M.el (M.g.eff e)
  noWriteSrc : ∀ e, e ≠ M.eff → NoWriteAt M.src (M.g.eff e)
  noWriteFc : ∀ e, e ≠ M.eff → NoWriteAt M.fc (M.g.eff e)
  elEq : ∀ a b, M.g.srcEquals M.el a b = true → a = b
  fcEq : ∀ a b, M.g.srcEquals M.fc a b = true → a = b
  onOff : M.fOff ≠ M.fOn
  dec_enc : ∀ e, M.dec (M.enc e) = e
  san_idem : ∀ e, M.san (M.san e) = M.san e
  idem : ∀ c e, M.san e = e →
    M.san (M.B.effect c (M.san (M.B.effect c e))) = M.san (M.B.effect c e)
  spec : M.g.variant = .spec

/-- The laws of the listener (hypotheses, discharged for every instance below): with Resync, the
    binding effect leaves a sanitized element value whose read value is strictly equal to the
    getter value as it is (the strict inequality of steps 1.b and 5.e of sec-bindvalue); without
    Resync, a sanitized element value whose read value [[Set]] does not change (it is equal to the
    bound value for its [[Equals]], or the setter assigns nothing) already shows the bound value. -/
structure MB.Laws (M : MB V E) : Prop where
  readFix : M.resync = true → ∀ c e, M.san e = e → M.rel c (M.B.read e) = true →
    M.san (M.B.effect c e) = e
  accept : M.resync = false → ∀ cur e, M.san e = e →
    (match M.put cur (M.B.read e) with
      | some w => M.g.srcEquals M.src w cur = true
      | none => True) → M.san (M.B.effect (M.get cur) e) = e

/-- A binding effect that either leaves the element value or replaces it by a value that depends
    on the bound value only satisfies `MB.WF.idem` for every idempotent sanitization. -/
theorem idem_of_two (B : TwoWay V E) (san : E → E) (w : V → E) (hs : ∀ e, san (san e) = san e)
    (h2 : ∀ c e, B.effect c e = e ∨ B.effect c e = w c) :
    ∀ c e, san e = e → san (B.effect c (san (B.effect c e))) = san (B.effect c e) := by
  intro c e he
  rcases h2 c e with h | h
  · simp [h, he]
  · rw [h]
    rcases h2 c (san (w c)) with h' | h'
    · rw [h', hs]
    · rw [h']

/-- The element shows what the binding effect last read, as long as that read is current: for the
    recorded dependency of the binding effect on the bound state, if the bound state still has the
    version it was read with, the element shows the value read (sec-commitdependencies,
    sec-newversion). -/
def K (M : MB V E) (σ : Src V) (deps : List (Dep V)) : Prop :=
  ∀ d ∈ deps, d.sig = .src M.src → σ.ver M.src = d.ver → Shows M d.val (σ.val M.el)

/-- `K`, or a property `R` of the element property alone. -/
def KR (M : MB V E) (R : V → Prop) (σ : Src V) (deps : List (Dep V)) : Prop :=
  K M σ deps ∨ R (σ.val M.el)

/-- The element cell holds a sanitized value, `KR`, and while the focus cell is on, the binding has
    Resync and `R` holds of the element. -/
def PB (M : MB V E) (R : V → Prop) (σ : Src V) (deps : List (Dep V)) : Prop :=
  Saned M (σ.val M.el) ∧ KR M R σ deps ∧ (σ.val M.fc = M.fOn → M.resync = true ∧ R (σ.val M.el))

/-! ### Lemmas on Set -/

theorem set_wv_le (g : Graph V) (st : St V) (i : Nat) (v : V) :
    st.ds.wv ≤ (SvelteReactivity.set g st i v).ds.wv := by
  unfold SvelteReactivity.set; split
  · exact Nat.le_refl _
  · simp [mark]

theorem set_ver_new (g : Graph V) (st : St V) (i : Nat) (v : V)
    (h : ¬ g.srcEquals i v (st.src.val i) = true) :
    (SvelteReactivity.set g st i v).src.ver i = st.ds.wv + 1 := by
  unfold SvelteReactivity.set; simp [h, mark]

theorem set_val_self (g : Graph V) (st : St V) (i : Nat) (v : V)
    (h : ¬ g.srcEquals i v (st.src.val i) = true) :
    (SvelteReactivity.set g st i v).src.val i = v := by
  unfold SvelteReactivity.set; simp [h, mark]

theorem set_exc (g : Graph V) (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set g st i v).exc = st.exc := by
  unfold SvelteReactivity.set; split
  · rfl
  · simp [mark]

theorem set_td (g : Graph V) (st : St V) (i : Nat) (v : V) :
    (SvelteReactivity.set g st i v).td = st.td := by
  unfold SvelteReactivity.set; split
  · rfl
  · simp [mark]

/-- A Set of a cell whose [[Equals]] is identity leaves the value written. -/
theorem set_id_val (g : Graph V) (i : Nat) (hi : ∀ a b, g.srcEquals i a b = true → a = b)
    (st : St V) (w : V) : (SvelteReactivity.set g st i w).src.val i = w := by
  by_cases h : g.srcEquals i w (st.src.val i) = true
  · rw [set_eq_self g st i w h]; exact (hi _ _ h).symm
  · exact set_val_self g st i w h

/-- The element cell after a Set of it with an identity [[Equals]]: the value written. -/
theorem set_el_val (M : MB V E) (hw : M.WF) (st : St V) (w : V) :
    (SvelteReactivity.set M.g st M.el w).src.val M.el = w := set_id_val M.g M.el hw.elEq st w

/-! ### A run of the binding effect -/

/-- A run of an effect (sec-runeffect, sec-updatereaction): the sources are those its function
    leaves, and its [[Deps]] are those that its reads recorded (sec-commitdependencies), whether
    the function completed normally or threw. -/
theorem runEff_out (g : Graph V) (e : Nat) (st : St V) :
    (runEff g e st).src = (execEff g e (g.eff e) [] [] (runStart e st)).1.src ∧
    (runEff g e st).effDeps e = commitVers g (execEff g e (g.eff e) [] [] (runStart e st)).2.1
      (execEff g e (g.eff e) [] [] (runStart e st)).1 := by
  unfold runEff
  generalize execEff g e (g.eff e) [] [] (runStart e st) = r
  dsimp only
  split
  · simp [commitAbrupt]
  · refine ⟨?_, ?_⟩
    · show (recheck e (selfInvalIf e _ _ (commitEff g e _ r.1))).src = _
      rw [StateExt.recheck_src, StateExt.selfInvalIf_src]; rfl
    · show (recheck e (selfInvalIf e _ _ (commitEff g e _ r.1))).effDeps e = _
      rw [recheck_effDeps, selfInvalIf_effDeps]; simp [commitEff]

/-- **A run of the binding effect** (step 5 of sec-bindvalue, sec-updatereaction,
    sec-commitdependencies, bind.value.focused-deferred): it records one dependency, on the bound
    state, with its version and value at the start of the run, keeps the bound state and the focus
    cell; while the focus cell is on, it leaves the element as it is; otherwise it leaves the
    element showing the value read, either as it was or as the value it wrote. -/
theorem runEff_bind (M : MB V E) (hw : M.WF) (st : St V) (hx : Saned M (st.src.val M.el)) :
    (runEff M.g M.eff st).effDeps M.eff = [⟨.src M.src, st.src.ver M.src, st.src.val M.src⟩] ∧
    (runEff M.g M.eff st).src.ver M.src = st.src.ver M.src ∧
    (runEff M.g M.eff st).src.val M.src = st.src.val M.src ∧
    (runEff M.g M.eff st).src.val M.fc = st.src.val M.fc ∧
    (st.src.val M.fc = M.fOn → (runEff M.g M.eff st).src.val M.el = st.src.val M.el) ∧
    (st.src.val M.fc ≠ M.fOn →
      Shows M (st.src.val M.src) ((runEff M.g M.eff st).src.val M.el) ∧
      ((runEff M.g M.eff st).src.val M.el = st.src.val M.el ∨
        (runEff M.g M.eff st).src.val M.el = M.write (st.src.val M.src) (st.src.val M.el))) := by
  have hne : M.el ≠ M.src := fun h => hw.ne h.symm
  have hfe : M.el ≠ M.fc := fun h => hw.neFE h.symm
  obtain ⟨hsrc, hdeps⟩ := runEff_out M.g M.eff st
  rw [hsrc, hdeps, hw.shape]
  by_cases hf : st.src.val M.fc = M.fOn
  · simp only [bindEff, execEff, getEff, getU, runStart, record, lookup, curVer, commitVers, hw.spec,
      hf, ite_true]
    refine ⟨by simp, trivial, trivial, trivial, fun _ => trivial, by intro h; first | exact (h rfl).elim | exact h.elim | exact absurd hf h⟩
  · simp only [bindEff, execEff, getEff, getU, runStart, record, lookup, curVer, commitVers, hw.spec,
      hf, ite_false]
    by_cases hwx : M.write (st.src.val M.src) (st.src.val M.el) = st.src.val M.el
    · simp only [hwx, ite_true, execEff]
      refine ⟨by simp, trivial, trivial, trivial, by intro h; first | exact h.elim | exact absurd h hf, fun _ => ⟨?_, by simp⟩⟩
      show Shows M _ (st.src.val M.el)
      have := congrArg M.dec hwx
      unfold MB.write at this; rw [hw.dec_enc] at this
      exact this
    · simp only [hwx, ite_false, execEff]
      refine ⟨by simp, (set_src_other M.g _ M.el M.src _ hw.ne).2,
        (set_src_other M.g _ M.el M.src _ hw.ne).1, (set_src_other M.g _ M.el M.fc _ hw.neFE).1,
        by intro h; first | exact h.elim | exact absurd h hf, fun _ => ⟨?_, ?_⟩⟩
      · refine (congrArg (Shows M (st.src.val M.src)) (set_el_val M hw _ _)).mpr ?_
        obtain ⟨e0, he0, hx0⟩ := hx
        unfold Shows MB.write; rw [hw.dec_enc, hx0, hw.dec_enc, hw.idem _ _ he0]
      · exact .inr (set_el_val M hw _ _)

/-- A run of the binding effect while the focus cell is on (bind.value.focused-deferred): it keeps
    the focus cell and the element. -/
theorem runEff_bind_focused (M : MB V E) (hw : M.WF) (st : St V) (hf : st.src.val M.fc = M.fOn) :
    (runEff M.g M.eff st).src.val M.fc = st.src.val M.fc ∧
    (runEff M.g M.eff st).src.val M.el = st.src.val M.el := by
  obtain ⟨hsrc, _⟩ := runEff_out M.g M.eff st
  rw [hsrc, hw.shape]
  simp only [bindEff, execEff, getEff, getU, runStart, hf, ite_true]
  constructor <;> first | rfl | trivial

/-- **Every run of an effect keeps `PB`** (sec-runeffect): a run of the binding effect establishes
    `K` and writes a sanitized element value, or, while the focus cell is on, leaves the element
    and keeps `R`; the run of another effect keeps the element, the focus cell, the version of the
    bound state and the dependencies of the binding effect. -/
theorem runEff_PB (M : MB V E) (hw : M.WF) (R : V → Prop) (e : Nat) (st : St V)
    (h : DOk (PB M R) M.eff st) :
    PB M R (runEff M.g e st).src ((runEff M.g e st).effDeps M.eff) := by
  obtain ⟨hsan, hkr, hfo⟩ := h.p
  by_cases he : e = M.eff
  · subst he
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := runEff_bind M hw st hsan
    by_cases hf : st.src.val M.fc = M.fOn
    · have hel := h5 hf
      refine ⟨by rw [hel]; exact hsan, .inr ?_, fun _ => ?_⟩
      · rw [hel]; exact (hfo hf).2
      · rw [hel]; exact hfo hf
    · obtain ⟨hs, hor⟩ := h6 hf
      refine ⟨?_, .inl ?_, fun h' => absurd (h4 ▸ h') hf⟩
      · rcases hor with h7 | h7
        · rw [h7]; exact hsan
        · rw [h7]; exact ⟨_, hw.san_idem _, rfl⟩
      · intro d hd _ _
        rw [h1] at hd
        simp only [List.mem_singleton] at hd
        subst hd
        exact hs
  · have hdeps := runEff_effDeps_other M.g e M.eff (fun h => he h.symm) st
    obtain ⟨hel, _⟩ := runEff_src_other M.g e M.el (hw.noWriteEl e he) st
    obtain ⟨_, hver⟩ := runEff_src_other M.g e M.src (hw.noWriteSrc e he) st
    obtain ⟨hfc, _⟩ := runEff_src_other M.g e M.fc (hw.noWriteFc e he) st
    rw [hdeps]
    refine ⟨by rw [hel]; exact hsan, ?_, by rw [hfc, hel]; exact hfo⟩
    rcases hkr with hk | hr
    · left
      intro d hd hs hv
      rw [hel]
      exact hk d hd hs (by rw [← hver]; exact hv)
    · right; rw [hel]; exact hr

theorem PB_nil (M : MB V E) (R : V → Prop) (σ : Src V) (deps : List (Dep V)) (hp : PB M R σ deps) :
    PB M R σ [] := ⟨hp.1, .inl (fun d hd => by cases hd), hp.2.2⟩

/-- `PB` is kept by every operation of a flush (sec-flush). -/
theorem flush_PB (M : MB V E) (hw : M.WF) (R : V → Prop) (n : Nat) {st st' : St V}
    (h : DOk (PB M R) M.eff st) (hf : flush M.g n st = .ok st' ∨ flush M.g n st = .depthExceeded st' ∨
      flush M.g n st = .error st') : DOk (PB M R) M.eff st' := by
  rcases hf with hf | hf | hf
  · exact dok_flushOk M.g hw.td (PB_nil M R) (runEff_PB M hw R) n st st' h hf
  · exact dok_flushDepth M.g hw.td (PB_nil M R) (runEff_PB M hw R) n st st' h hf
  · exact dok_flushError M.g hw.td (PB_nil M R) (runEff_PB M hw R) n st st' h hf

/-! ## The composed system -/

/-- The state of the composed system: the machine, the number of events that the host has queued
    for changes of the property and that are not dispatched yet, and the values written by inputs
    whose Resync has not run yet, oldest first (step 2.d of sec-bindvalue). -/
structure BSt (V : Type) where
  st : St V
  hq : Nat
  rs : List V

/-- A step of the composed system (see the header). -/
inductive BStep (V E : Type) where
  | prog (i : Nat) (v : V)
  | user (e : E) (foc : Bool)
  | host (e : E)
  | dispatch
  | resync
  | flush (n : Nat)
  | op (o : MOp)

/-- The listener of the binding (step 2 of sec-bindvalue, step 1 of sec-bindchecked, step 1 of
    sec-bindproperty): [[Set]] of the value read from the element `e`. -/
def listen (M : MB V E) (st : St V) (e : E) : St V :=
  match M.put (st.src.val M.src) (M.B.read e) with
  | some w => SvelteReactivity.set M.g st M.src w
  | none => st

/-- The machine after a flush, whatever its outcome (sec-flush). -/
def flushSt (M : MB V E) (n : Nat) (st : St V) : St V :=
  match flush M.g n st with
  | .ok st' => st'
  | .depthExceeded st' => st'
  | .error st' => st'

/-- The machine after the user's change of the element to the sanitized value `san e` and the
    listener's [[Set]]; when the input is focused and the binding has Resync (`bind:value`), the
    batch of the next flush is one in which the listener assigned the bound value
    (bind.value.focused-deferred). -/
def userSt (M : MB V E) (st : St V) (e : E) (foc : Bool) : St V :=
  let st2 := listen M (SvelteReactivity.set M.g st M.el (M.enc (M.san e))) (M.san e)
  if foc && M.resync then SvelteReactivity.set M.g st2 M.fc M.fOn else st2

/-- One step of the composed system. An assignment of the element cell or of the focus cell by the
    program is not a step (the program does not write the element). An assignment of the bound state
    by the program turns the focus cell off: the bound value was written by other code after the
    listener's assignment, so the binding effect writes the element as usual
    (bind.value.focused-deferred, bind.value.focused-programmatic). A dispatch needs a queued
    event, and Resync runs after the flush of the batch of its input (not while the focus cell is
    on). A flush ends the batch: the focus cell is off after it. -/
def bStep (M : MB V E) (s : BSt V) : BStep V E → BSt V
  | .prog i v => if i = M.el ∨ i = M.fc then s else
    { s with st := if i = M.src then
        SvelteReactivity.set M.g (SvelteReactivity.set M.g s.st i v) M.fc M.fOff
      else SvelteReactivity.set M.g s.st i v }
  | .user e foc =>
    ⟨userSt M s.st e foc, s.hq, if M.resync then s.rs ++ [M.B.read (M.san e)] else s.rs⟩
  | .host e => ⟨SvelteReactivity.set M.g s.st M.el (M.enc (M.san e)), s.hq + 1, s.rs⟩
  | .dispatch =>
    if s.hq = 0 then s else
    ⟨listen M s.st (M.dec (s.st.src.val M.el)), s.hq - 1,
      if M.resync then s.rs ++ [M.B.read (M.dec (s.st.src.val M.el))] else s.rs⟩
  | .resync =>
    if s.st.src.val M.fc = M.fOn then s else
    match s.rs with
    | [] => s
    | w :: rest =>
      let c := M.get (s.st.src.val M.src)
      ⟨if M.rel c w then s.st
       else SvelteReactivity.set M.g s.st M.el
         (M.enc (M.san (M.B.effect c (M.dec (s.st.src.val M.el))))),
       s.hq, rest⟩
  | .flush n => { s with st := SvelteReactivity.set M.g (flushSt M n s.st) M.fc M.fOff }
  | .op o => { s with st := mOp M.g s.st o }

/-- The reachable states: the initial state of the machine (the binding effect is created by the
    mount and scheduled, sec-createeffect), with any sanitized element value and the focus cell
    off, then any steps. -/
inductive BReach (M : MB V E) : BSt V → Prop
  | init (vals : Nat → V) (e0 : E) (he : vals M.el = M.enc e0) (hs : M.san e0 = e0)
      (hf : vals M.fc ≠ M.fOn) :
      BReach M ⟨SvelteReactivity.init M.g vals, 0, []⟩
  | step {s : BSt V} (x : BStep V E) : BReach M s → BReach M (bStep M s x)

theorem listen_reach (M : MB V E) {st : St V} (h : Reachable M.g st) (e : E) :
    Reachable M.g (listen M st e) := by
  unfold listen; split
  · exact .set _ _ h
  · exact h

theorem flushSt_reach (M : MB V E) {st : St V} (h : Reachable M.g st) (n : Nat) :
    Reachable M.g (flushSt M n st) := by
  unfold flushSt
  cases hf : flush M.g n st with
  | ok st' => exact .flushOk n h hf
  | depthExceeded st' => exact .flushDepth n h hf
  | error st' => exact .flushError n h hf

theorem userSt_reach (M : MB V E) {st : St V} (h : Reachable M.g st) (e : E) (foc : Bool) :
    Reachable M.g (userSt M st e foc) := by
  unfold userSt
  dsimp only
  split
  · exact .set _ _ (listen_reach M (.set _ _ h) _)
  · exact listen_reach M (.set _ _ h) _

/-- **The composed system runs on the machine**: the machine part of every reachable state is a
    reachable state of Annex D.1, so all its theorems hold for it. -/
theorem breach_reachable (M : MB V E) {s : BSt V} (h : BReach M s) : Reachable M.g s.st := by
  induction h with
  | init vals _ _ _ _ => exact .init vals
  | step x _ ih =>
    rename_i s _
    cases x with
    | prog i v => simp only [bStep]; split
                  · exact ih
                  · split
                    · exact .set _ _ (.set _ _ ih)
                    · exact .set _ _ ih
    | user e foc => exact userSt_reach M ih e foc
    | host e => exact .set _ _ ih
    | dispatch =>
      simp only [bStep]; split
      · exact ih
      · exact listen_reach M ih _
    | resync =>
      simp only [bStep]; split
      · exact ih
      · split
        · exact ih
        · dsimp only; split
          · exact ih
          · exact .set _ _ ih
    | flush n => exact .set _ _ (flushSt_reach M ih n)
    | op o => exact mOp_reach ih o

/-! ## The invariant -/

/-- The property of the element that holds while the last input's Resync is pending: the element
    shows every bound value whose getter value is strictly equal to the value that input wrote. -/
def RPend (M : MB V E) (rs : List V) (x : V) : Prop :=
  ∃ w, rs.getLast? = some w ∧ ∀ v, M.rel (M.get v) w = true → Shows M v x

/-- The invariant of the composed system: no teardown, the element holds a sanitized value, and it
    shows what the binding effect last read while that read is current (`K`), unless the last
    input's Resync is pending (`RPend`) or the host has queued an event; while the focus cell is
    on, the binding has Resync and one of the latter holds. -/
def BInv (M : MB V E) (s : BSt V) : Prop :=
  DOk (PB M (fun x => RPend M s.rs x ∨ 0 < s.hq)) M.eff s.st

theorem K_of_ghost (M : MB V E) (hw : M.WF) (hg : M.g.Acyclic) (hrm : M.g.Std) {st : St V}
    (hr : Reachable M.g st) (x : V) (hx : Shows M (st.src.val M.src) x) :
    ∀ d ∈ st.effDeps M.eff, d.sig = .src M.src → st.src.ver M.src = d.ver → Shows M d.val x := by
  intro d hd hs hv
  obtain ⟨_, _, _, hef, _⟩ := SvelteReactivity.reachable_inv M.g hg hrm hr
  have := hef.ghost M.eff d hd (by rw [hs]; exact hv)
  rw [hs] at this
  simp only [curVal] at this
  rw [← this]; exact hx

/-- After a Set that changes the bound state, `K` holds: the binding effect's recorded read is no
    longer current (sec-newversion). -/
theorem K_after_new (M : MB V E) (hw : M.WF) (hg : M.g.Acyclic) (hrm : M.g.Std) {st : St V}
    (hr : Reachable M.g st) (w : V) (hne : ¬ M.g.srcEquals M.src w (st.src.val M.src) = true) :
    K M (SvelteReactivity.set M.g st M.src w).src ((SvelteReactivity.set M.g st M.src w).effDeps M.eff) := by
  intro d hd _ hv
  obtain ⟨_, _, _, hef, _⟩ := SvelteReactivity.reachable_inv M.g hg hrm hr
  rw [set_effDeps] at hd
  have hle := hef.ver M.eff d hd
  rw [set_ver_new M.g st M.src w hne] at hv
  omega

/-- The listener after an element change to a sanitized value: `K` holds when [[Set]] changed the
    bound state, and the element shows the bound value otherwise when the binding has no
    Resync. -/
theorem listen_K (M : MB V E) (hw : M.WF) (hL : M.Laws) (hg : M.g.Acyclic) (hrm : M.g.Std)
    {st : St V} (hr : Reachable M.g st) (e : E) (hse : M.san e = e) (hx : M.enc e = st.src.val M.el) :
    K M (listen M st e).src ((listen M st e).effDeps M.eff) ∨
      (listen M st e = st ∧ (M.resync = false → Shows M (st.src.val M.src) (st.src.val M.el))) := by
  unfold listen
  cases hp : M.put (st.src.val M.src) (M.B.read e) with
  | some w =>
    simp only
    by_cases hc : M.g.srcEquals M.src w (st.src.val M.src) = true
    · right
      refine ⟨set_eq_self M.g st M.src w hc, fun hrs => ?_⟩
      have := hL.accept hrs (st.src.val M.src) e hse (by rw [hp]; exact hc)
      unfold Shows; rw [← hx, hw.dec_enc]; exact this
    · left; exact K_after_new M hw hg hrm hr w hc
  | none =>
    simp only
    right
    refine ⟨by first | rfl | trivial, fun hrs => ?_⟩
    have := hL.accept hrs (st.src.val M.src) e hse (by rw [hp]; trivial)
    unfold Shows; rw [← hx, hw.dec_enc]; exact this

theorem listen_td (M : MB V E) (st : St V) (e : E) : (listen M st e).td = st.td := by
  unfold listen; split
  · exact set_td _ _ _ _
  · rfl

theorem listen_el (M : MB V E) (hw : M.WF) (st : St V) (e : E) :
    (listen M st e).src.val M.el = st.src.val M.el := by
  unfold listen; split
  · exact (set_src_other M.g st M.src M.el _ (fun h => hw.ne h.symm)).1
  · rfl

theorem listen_fc (M : MB V E) (hw : M.WF) (st : St V) (e : E) :
    (listen M st e).src.val M.fc = st.src.val M.fc := by
  unfold listen; split
  · exact (set_src_other M.g st M.src M.fc _ hw.neF).1
  · rfl

/-- The element after a change to the sanitized value `e` shows every bound value whose getter
    value is strictly equal to what the change assigns (bind.value.resync). -/
theorem rpend_user (M : MB V E) (hw : M.WF) (hL : M.Laws) (hrs : M.resync = true) (rs : List V)
    (e : E) (hse : M.san e = e) : RPend M (rs ++ [M.B.read e]) (M.enc e) := by
  refine ⟨M.B.read e, by simp, fun v hv => ?_⟩
  unfold Shows; rw [hw.dec_enc]
  exact hL.readFix hrs _ e hse hv

/-- The state after a change by the user and the listener: the element cell, `KR` with the pending
    Resync, and the focus cell. -/
theorem user_PB (M : MB V E) (hw : M.WF) (hL : M.Laws) (hg : M.g.Acyclic) (hrm : M.g.Std)
    {s : BSt V} (hr : Reachable M.g s.st) (hinv : BInv M s) (e : E) (foc : Bool) :
    BInv M (bStep M s (.user e foc)) := by
  obtain ⟨⟨hsan, hkr, hfo⟩, htd⟩ := hinv
  simp only [bStep, BInv]
  have hse : M.san (M.san e) = M.san e := hw.san_idem e
  have hr1 : Reachable M.g (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) := .set _ _ hr
  have hx : M.enc (M.san e) = (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))).src.val M.el :=
    (set_el_val M hw _ _).symm
  have hel2 : (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e)).src.val M.el
      = M.enc (M.san e) := by rw [listen_el M hw, set_el_val M hw]
  have hfc2 : (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e)).src.val M.fc
      = s.st.src.val M.fc := by
    rw [listen_fc M hw]; exact (set_src_other M.g s.st M.el M.fc _ hw.neFE).1
  -- the state after the listener, before the focus cell
  have hmain : PB M (fun x => RPend M (if M.resync = true then s.rs ++ [M.B.read (M.san e)] else s.rs) x ∨ 0 < s.hq)
      (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e)).src
      ((listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e)).effDeps M.eff) := by
    refine ⟨by rw [hel2]; exact ⟨_, hse, rfl⟩, ?_, ?_⟩
    · rcases listen_K M hw hL hg hrm hr1 (M.san e) hse hx with hk | ⟨heq, hshow⟩
      · exact .inl hk
      · rw [heq]
        cases hrs : M.resync with
        | true =>
          right; left
          rw [← hx]; simpa using rpend_user M hw hL hrs s.rs (M.san e) hse
        | false =>
          left
          exact K_of_ghost M hw hg hrm hr1 _ (hshow hrs)
    · intro hf
      rw [hfc2] at hf
      have hres := (hfo hf).1
      refine ⟨hres, .inl ?_⟩
      rw [hel2]; simpa [hres] using rpend_user M hw hL hres s.rs (M.san e) hse
  have htd2 : ∀ y, (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e)).td y = none :=
    fun y => by rw [listen_td, set_td]; exact htd y
  by_cases hfoc : (foc && M.resync) = true
  · have hres : M.resync = true := by simp at hfoc; exact hfoc.2
    simp only [userSt, hfoc, ite_true]
    refine ⟨?_, fun y => by rw [set_td]; exact htd2 y⟩
    obtain ⟨h1, h2, _⟩ := hmain
    have hel3 := (set_src_other M.g (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e))
      M.fc M.el M.fOn hw.neFE.symm).1
    have hver3 := (set_src_other M.g (listen M (SvelteReactivity.set M.g s.st M.el (M.enc (M.san e))) (M.san e))
      M.fc M.src M.fOn hw.neF.symm).2
    refine ⟨by rw [hel3]; exact h1, ?_, fun _ => ⟨hres, .inl ?_⟩⟩
    · rw [set_effDeps]
      rcases h2 with hk | hk
      · left; intro d hd hs hv; rw [hel3]; exact hk d hd hs (by rw [← hver3]; exact hv)
      · right; rw [hel3]; exact hk
    · rw [hel3, hel2]; simpa [hres] using rpend_user M hw hL hres s.rs (M.san e) hse
  · simp only [userSt, hfoc]
    exact ⟨hmain, htd2⟩

/-- **The invariant holds in every reachable state** (bind.runtime.update, bind.value.resync,
    bind.value.focused-deferred, sec-bind-runtime-two-way). -/
theorem binv_reach (M : MB V E) (hw : M.WF) (hL : M.Laws) (hg : M.g.Acyclic) (hrm : M.g.Std)
    {s : BSt V} (h : BReach M s) : BInv M s := by
  induction h with
  | init vals e0 he hs hf =>
    refine ⟨⟨⟨e0, hs, he⟩, .inl (fun d hd => ?_), fun h => absurd h hf⟩, fun e => rfl⟩
    simp [SvelteReactivity.init] at hd
  | step x hreach ih =>
    rename_i s
    have hr := breach_reachable M hreach
    have htd := ih.td
    obtain ⟨hsan, hkr, hfo⟩ := ih.p
    cases x with
    | prog i v =>
      simp only [bStep]
      split
      · exact ih
      · rename_i hi
        have hie : i ≠ M.el := fun h => hi (.inl h)
        have hif : i ≠ M.fc := fun h => hi (.inr h)
        have hmain : BInv M { s with st := SvelteReactivity.set M.g s.st i v } := by
          refine ⟨?_, fun e => by rw [set_td]; exact htd e⟩
          show PB M _ (SvelteReactivity.set M.g s.st i v).src ((SvelteReactivity.set M.g s.st i v).effDeps M.eff)
          rw [set_effDeps]
          have hel := (set_src_other M.g s.st i M.el v (Ne.symm hie)).1
          have hfc := (set_src_other M.g s.st i M.fc v (Ne.symm hif)).1
          refine ⟨by rw [hel]; exact hsan, ?_, by rw [hfc, hel]; exact hfo⟩
          by_cases his : i = M.src
          · subst his
            by_cases hc : M.g.srcEquals M.src v (s.st.src.val M.src) = true
            · rw [set_eq_self M.g s.st M.src v hc]; exact hkr
            · have := K_after_new M hw hg hrm hr v hc
              rw [set_effDeps] at this
              exact .inl this
          · have hver := (set_src_other M.g s.st i M.src v (Ne.symm his)).2
            rcases hkr with hk | hk
            · left; intro d hd hs hv; rw [hel]; exact hk d hd hs (by rw [← hver]; exact hv)
            · right; rw [hel]; exact hk
        split
        · -- the focus cell is turned off after the write
          obtain ⟨⟨a, b, _⟩, t⟩ := hmain
          have hel := (set_src_other M.g (SvelteReactivity.set M.g s.st i v) M.fc M.el M.fOff hw.neFE.symm).1
          have hver := (set_src_other M.g (SvelteReactivity.set M.g s.st i v) M.fc M.src M.fOff hw.neF.symm).2
          refine ⟨⟨by rw [hel]; exact a, ?_, fun h => ?_⟩, fun y => by rw [set_td]; exact t y⟩
          · rw [set_effDeps]
            rcases b with hk | hk
            · left; intro d hd hs hv; rw [hel]; exact hk d hd hs (by rw [← hver]; exact hv)
            · right; rw [hel]; exact hk
          · rw [set_id_val M.g M.fc hw.fcEq] at h; exact absurd h hw.onOff
        · exact hmain
    | user e foc => exact user_PB M hw hL hg hrm hr ih e foc
    | host e =>
      simp only [bStep]
      have hfc := (set_src_other M.g s.st M.el M.fc (M.enc (M.san e)) hw.neFE).1
      refine ⟨⟨⟨_, hw.san_idem e, set_el_val M hw _ _⟩, .inr (.inr (Nat.succ_pos _)), ?_⟩,
        fun y => by rw [set_td]; exact htd y⟩
      intro hf; rw [hfc] at hf
      exact ⟨(hfo hf).1, .inr (Nat.succ_pos _)⟩
    | dispatch =>
      simp only [bStep]
      split
      · exact ih
      · obtain ⟨e1, hs1, he1⟩ := hsan
        have hxx : M.enc (M.dec (s.st.src.val M.el)) = s.st.src.val M.el := by
          rw [he1, hw.dec_enc]
        have hse : M.san (M.dec (s.st.src.val M.el)) = M.dec (s.st.src.val M.el) := by
          rw [he1, hw.dec_enc]; exact hs1
        generalize hxe : M.dec (s.st.src.val M.el) = xe at hxx hse
        refine ⟨⟨⟨e1, hs1, by rw [listen_el M hw]; exact he1⟩, ?_, ?_⟩,
          fun y => by rw [listen_td]; exact htd y⟩
        · rcases listen_K M hw hL hg hrm hr xe hse hxx with hk | ⟨heq, hshow⟩
          · exact .inl hk
          · rw [heq]
            cases hrs : M.resync with
            | true =>
              right; left
              rw [← hxx]; simpa using rpend_user M hw hL hrs s.rs xe hse
            | false =>
              left
              exact K_of_ghost M hw hg hrm hr _ (hshow hrs)
        · intro hf
          rw [listen_fc M hw] at hf
          have hres := (hfo hf).1
          refine ⟨hres, .inl ?_⟩
          rw [listen_el M hw, ← hxx]; simpa [hres] using rpend_user M hw hL hres s.rs xe hse
    | resync =>
      simp only [bStep]
      split
      · exact ih
      · rename_i hnf
        split
        · exact ih
        · rename_i w rest hrs
          try dsimp only
          split
          · rename_i hrel
            refine ⟨⟨hsan, ?_, fun h => absurd h hnf⟩, htd⟩
            rcases hkr with hk | ⟨w', hw1, hw2⟩ | hq
            · exact .inl hk
            · rw [hrs] at hw1
              cases rest with
              | nil =>
                simp at hw1; subst hw1
                exact .inl (K_of_ghost M hw hg hrm hr _ (hw2 _ hrel))
              | cons r rs' =>
                right; left
                refine ⟨w', ?_, hw2⟩
                simpa [List.getLast?_cons] using hw1
            · exact .inr (.inr hq)
          · obtain ⟨e1, hs1, he1⟩ := hsan
            have hfc := (set_src_other M.g s.st M.el M.fc
              (M.enc (M.san (M.B.effect (M.get (s.st.src.val M.src)) (M.dec (s.st.src.val M.el)))))
              hw.neFE).1
            refine ⟨⟨⟨_, hw.san_idem _, set_el_val M hw _ _⟩, .inl ?_, fun h => absurd (hfc ▸ h) hnf⟩,
              fun y => by rw [set_td]; exact htd y⟩
            intro d hd hs hv
            rw [set_effDeps] at hd
            have hver := (set_src_other M.g s.st M.el M.src
              (M.enc (M.san (M.B.effect (M.get (s.st.src.val M.src)) (M.dec (s.st.src.val M.el))))) hw.ne).2
            rw [set_el_val M hw]
            apply K_of_ghost M hw hg hrm hr _ _ d hd hs (by rw [← hver]; exact hv)
            unfold Shows; rw [hw.dec_enc, he1, hw.dec_enc, hw.idem _ _ hs1]
    | flush n =>
      simp only [bStep]
      have h1 : DOk (PB M (fun x => RPend M s.rs x ∨ 0 < s.hq)) M.eff (flushSt M n s.st) := by
        refine flush_PB M hw _ n ih ?_
        unfold flushSt
        cases hf : flush M.g n s.st with
        | ok st' => exact .inl rfl
        | depthExceeded st' => exact .inr (.inl rfl)
        | error st' => exact .inr (.inr rfl)
      obtain ⟨⟨a, b, _⟩, t⟩ := h1
      have hel := (set_src_other M.g (flushSt M n s.st) M.fc M.el M.fOff hw.neFE.symm).1
      have hver := (set_src_other M.g (flushSt M n s.st) M.fc M.src M.fOff hw.neF.symm).2
      refine ⟨⟨by rw [hel]; exact a, ?_, fun h => ?_⟩, fun y => by rw [set_td]; exact t y⟩
      · rw [set_effDeps]
        rcases b with hk | hk
        · left; intro d hd hs hv; rw [hel]; exact hk d hd hs (by rw [← hver]; exact hv)
        · right; rw [hel]; exact hk
      · rw [set_id_val M.g M.fc hw.fcEq] at h; exact absurd h hw.onOff
    | op o =>
      exact dok_mOp M.g hw.td (PB_nil M _) (runEff_PB M hw _) s.st ih o

/-- The read of the binding effect before its first write: the bound state (sec-updatereaction). -/
theorem pre_bindEff (M : MB V E) (o : Sig → V) : (bindEff M).pre o = [.src M.src] := rfl

/-- **After a completed flush, the element shows the bound value** (bind.runtime.update,
    bind.value.initial, bind.value.resync, bind.checked.initial, bind.property.bidirectional,
    bind.media.volume, sec-reactivity-invariant-no-lost-updates): in every reachable state with no
    event queued by the host and no Resync pending, after a completed flush in which the binding
    effect exists, is not inert, was not dropped and did not throw, the element is a fixed point of
    the binding effect for the current bound value. The binding effect's write of the element is a
    Set in its run on the machine. -/
theorem bind_shows_after_flush (M : MB V E) (hw : M.WF) (hL : M.Laws) (hg : M.g.Acyclic)
    (hrm : M.g.Std) (he : M.eff < M.g.nEff) {s : BSt V} (h : BReach M s) (hq : s.hq = 0)
    (hrs : s.rs = []) (n : Nat) {st' : St V} (hf : flush M.g n s.st = .ok st')
    (hl : st'.live M.eff = true) (hh : M.eff ∉ st'.held) (hsu : st'.susp M.eff = false)
    (hfl : M.eff ∉ st'.failed) :
    Shows M (st'.src.val M.src) (st'.src.val M.el) := by
  have hr := breach_reachable M h
  have hinv := binv_reach M hw hL hg hrm h
  have h' := flush_PB M hw _ n hinv (.inl hf)
  obtain ⟨_, _, hdeps, hpre, _⟩ := SvelteReactivity.no_lost_updates hg hrm hr n hf M.eff he hl hh
    (.inl hsu) hfl
  have hmem : Sig.src M.src ∈ (M.g.eff M.eff).pre (trueVal M.g st'.src) := by
    rw [hw.shape, pre_bindEff]; exact List.mem_singleton_self _
  obtain ⟨hlk, _⟩ := hpre _ hmem
  obtain ⟨d, hd, hds, hdv⟩ := lookup_mem hlk
  have hcur := (hdeps d hd).1
  rw [hds] at hcur
  rcases h'.p.2.1 with hk | hk
  · have := hk d hd hds hcur
    rw [hdv] at this
    exact this
  · rcases hk with ⟨w, hw1, _⟩ | hk
    · rw [hrs] at hw1; cases hw1
    · rw [hq] at hk; cases hk

/-- **The binding effect does not write a focused input in the batch of its listener**
    (bind.value.focused-deferred): in a reachable state in which the input is focused and the batch
    is one in which the binding's listener assigned the bound value (the focus cell is on), a
    flush, whatever its outcome, leaves the value property as it is; the element is brought to the
    bound value by the pending Resync (`binv_reach`). -/
theorem focused_flush_keeps_el (M : MB V E) (hw : M.WF) (hL : M.Laws) (hg : M.g.Acyclic)
    (hrm : M.g.Std) {s : BSt V} (h : BReach M s) (hf : s.st.src.val M.fc = M.fOn) (n : Nat)
    {st' : St V} (hr : flush M.g n s.st = .ok st' ∨ flush M.g n s.st = .depthExceeded st' ∨
      flush M.g n s.st = .error st') :
    st'.src.val M.el = s.st.src.val M.el := by
  have hinv := binv_reach M hw hL hg hrm h
  let P : Src V → List (Dep V) → Prop := fun σ _ => σ.val M.fc = M.fOn ∧ σ.val M.el = s.st.src.val M.el
  have hP0 : ∀ σ deps, P σ deps → P σ [] := fun _ _ h => h
  have hR : ∀ e st, DOk P M.eff st → P (runEff M.g e st).src ((runEff M.g e st).effDeps M.eff) := by
    intro e st hd
    obtain ⟨h1, h2⟩ := hd.p
    by_cases he : e = M.eff
    · subst he
      obtain ⟨h4, h5⟩ := runEff_bind_focused M hw st h1
      exact ⟨h4 ▸ h1, h5.trans h2⟩
    · exact ⟨(runEff_src_other M.g e M.fc (hw.noWriteFc e he) st).1 ▸ h1,
        (runEff_src_other M.g e M.el (hw.noWriteEl e he) st).1 ▸ h2⟩
  have h0 : DOk P M.eff s.st := ⟨⟨hf, rfl⟩, hinv.td⟩
  rcases hr with hr | hr | hr
  · exact (dok_flushOk M.g hw.td hP0 hR n _ _ h0 hr).p.2
  · exact (dok_flushDepth M.g hw.td hP0 hR n _ _ h0 hr).p.2
  · exact (dok_flushError M.g hw.td hP0 hR n _ _ h0 hr).p.2

end SvelteRender.Rows1112

namespace SvelteRender.Rows1112

open SvelteRender.BindEvents SvelteRender.BindEventsExt
open SvelteReactivity

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ## Instances: the binding names -/

/-- The cells of a binding on the machine: the graph, the bound state, the element property, the
    binding effect, and the focus cell with its two values (bind.value.focused-deferred). -/
structure Cells (V : Type) where
  g : Graph V
  src : Nat
  el : Nat
  eff : Nat
  fc : Nat
  fOn : V
  fOff : V

/-- The binding on the cells `c`. -/
def Cells.mb {E : Type} (c : Cells V) (B : TwoWay V E) (san : E → E) (enc : E → V) (dec : V → E)
    (get : V → V) (put : V → V → Option V) (resync : Bool) (rel : V → V → Bool) : MB V E :=
  ⟨c.g, c.src, c.el, c.eff, c.fc, c.fOn, c.fOff, B, san, enc, dec, get, put, resync, rel⟩

/-- `bind:value` on an `input` of type `date` (sec-bindvalue, step 5.d, bind.value.date-partial):
    the binding effect does not write the value property when the bound value is falsy and the
    property is the empty String; otherwise it is that of a text input. -/
def dateValue (O : BOracle V) : TwoWay V String :=
  ⟨O.str, fun v e => if O.toBool v = false ∧ e = "" then e else (textValue O).effect v e⟩

theorem dateValue_idem (O : BOracle V) (L : BLaws O) : (dateValue O).Idem := by
  intro v e
  have hI := (textValue_laws O L).2.1
  simp only [dateValue]
  by_cases h : O.toBool v = false ∧ e = ""
  · simp [h]
  · simp only [h, ite_false]
    split
    · rfl
    · exact hI v e

/-- The strict equality of the bound value with a Boolean (ECMA-262 IsStrictlyEqual): a value
    strictly equal to a Boolean is that Boolean, so its ToBoolean is it (a hypothesis on the oracle,
    not an axiom). -/
def BoolStrict (O : BOracle V) : Prop := ∀ c v, O.strictEq (O.bool c) v = true → O.toBool v = c

/-- What the binding effect of a text input writes for the bound value `v` (step 5.e of
    sec-bindvalue): the empty String for `undefined` or `null`, its String otherwise. -/
def textOut (O : BOracle V) (v : V) : String := if O.nullish v then "" else O.domString v

/-- A text input, a number-like input and a date input write either nothing or `textOut`. -/
theorem textValue_two (O : BOracle V) (c : V) (e : String) :
    (textValue O).effect c e = e ∨ (textValue O).effect c e = textOut O c := by
  simp only [textValue, textOut]; split
  · exact .inl rfl
  · exact .inr rfl

theorem numberValue_two (O : BOracle V) (c : V) (e : String) :
    (numberValue O).effect c e = e ∨ (numberValue O).effect c e = textOut O c := by
  simp only [numberValue, textOut]; split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · exact .inr rfl

theorem dateValue_two (O : BOracle V) (c : V) (e : String) :
    (dateValue O).effect c e = e ∨ (dateValue O).effect c e = textOut O c := by
  simp only [dateValue]; split
  · exact .inl rfl
  · exact textValue_two O c e

/-- An assignment binding of a text input or a textarea on the machine (sec-bindvalue,
    bind.value.textarea): [[Get]] is Get of the bound state, [[Set]] assigns the value, an input
    schedules Resync, and the host sanitizes the value (`san`: for a text input, HTML strips line
    breaks; for a textarea, the identity). -/
def textMB (O : BOracle V) (san : String → String) (c : Cells V) : MB V String :=
  c.mb (textValue O) san O.str O.domString id (fun _ w => some w) true O.strictEq

/-- A number-like input (sec-bindvalue steps 2.b and 5.c, bind.value.number); `san` is the value
    sanitization of a number input (HTML: a String that is not a valid floating-point number
    becomes the empty String). -/
def numberMB (O : BOracle V) (san : String → String) (c : Cells V) : MB V String :=
  c.mb (numberValue O) san O.str O.domString id (fun _ w => some w) true O.strictEq

/-- A date input (sec-bindvalue step 5.d, bind.value.date-partial). -/
def dateMB (O : BOracle V) (san : String → String) (c : Cells V) : MB V String :=
  c.mb (dateValue O) san O.str O.domString id (fun _ w => some w) true O.strictEq

/-- A function binding of a text input (bind.runtime.function): the getter `get` and the setter
    `set` over one state; a setter that assigns nothing is `none`. -/
def textFnMB (O : BOracle V) (san : String → String) (c : Cells V) (get : V → V)
    (set : V → V → Option V) : MB V String :=
  c.mb (textValue O) san O.str O.domString get set true O.strictEq

/-- `bind:checked` (sec-bindchecked), and `bind:open` and `bind:indeterminate` (sec-bindproperty):
    no Resync, no sanitization. -/
def checkedMB (O : BOracle V) (c : Cells V) : MB V Bool :=
  c.mb (checked O) id O.bool O.toBool id (fun _ w => some w) false O.strictEq

/-- The `idem` field of `MB.WF` for the String bindings: setting a sanitized value twice for the
    same bound value is setting it once. -/
theorem text_idem (O : BOracle V) (san : String → String) (hs : ∀ e, san (san e) = san e)
    (B : TwoWay V String) (h2 : ∀ c e, B.effect c e = e ∨ B.effect c e = textOut O c) :
    ∀ c e, san e = e → san (B.effect c (san (B.effect c e))) = san (B.effect c e) :=
  idem_of_two B san (textOut O) hs h2

/-- The read-back law of a String binding with Resync (steps 1.b and 5.e of sec-bindvalue): a
    sanitized value whose String is strictly equal to the getter value is left as it is. -/
theorem textMB_laws (O : BOracle V) (san : String → String) (c : Cells V) :
    (textMB O san c).Laws := by
  refine ⟨fun _ c e hs h => ?_, fun h => by simp [textMB, Cells.mb] at h⟩
  simp only [textMB, Cells.mb, textValue] at h hs ⊢
  simp [h, hs]

theorem textFnMB_laws (O : BOracle V) (san : String → String) (c : Cells V) (get : V → V)
    (set : V → V → Option V) : (textFnMB O san c get set).Laws := by
  refine ⟨fun _ c e hs h => ?_, fun h => by simp [textFnMB, Cells.mb] at h⟩
  simp only [textFnMB, Cells.mb, textValue] at h hs ⊢
  simp [h, hs]

theorem numberMB_laws (O : BOracle V) (san : String → String) (c : Cells V) :
    (numberMB O san c).Laws := by
  refine ⟨fun _ c e hs h => ?_, fun h => by simp [numberMB, Cells.mb] at h⟩
  simp only [numberMB, Cells.mb, numberValue] at h hs ⊢
  simp [h, hs]

theorem dateMB_laws (O : BOracle V) (san : String → String) (c : Cells V) :
    (dateMB O san c).Laws := by
  refine ⟨fun _ c e hs h => ?_, fun h => by simp [dateMB, Cells.mb] at h⟩
  simp only [dateMB, Cells.mb, dateValue, textValue] at h hs ⊢
  simp [h, hs]

/-- `bind:checked` satisfies the law of the listener when the [[Equals]] of the bound state is
    IsStrictlyEqual (state.equality.strict). -/
theorem checkedMB_laws (O : BOracle V) (hB : BoolStrict O) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (checkedMB O c).Laws := by
  refine ⟨fun h => by simp [checkedMB, Cells.mb] at h, fun _ cur e _ h => ?_⟩
  simp only [checkedMB, Cells.mb, checked, id] at h ⊢
  rw [heq] at h
  exact hB e cur h

/-- **A text input shows the bound value after a flush** (bind.value.initial,
    bind.value.input-event, bind.value.resync, bind.value.textarea): in every reachable state with
    no Resync pending, after a completed flush, the value property is the sanitized String of the
    bound value, or the empty String when it is `undefined` or `null`. -/
theorem text_shows_after_flush (O : BOracle V) (L : BLaws O) (san : String → String) (c : Cells V)
    (hw : (textMB O san c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff)
    {s : BSt V} (h : BReach (textMB O san c) s) (hq : s.hq = 0) (hrs : s.rs = []) (n : Nat)
    {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    O.domString (st'.src.val c.el) = san (textOut O (st'.src.val c.src)) := by
  have hs := bind_shows_after_flush (textMB O san c) hw (textMB_laws O san c) hg hrm
    he h hq hrs n hf hl hh hsu hfl
  simp only [Shows, textMB, Cells.mb, textValue, id] at hs
  unfold textOut
  generalize O.domString (st'.src.val c.el) = x at hs ⊢
  generalize st'.src.val c.src = v at hs ⊢
  by_cases h1 : O.strictEq v (O.str x) = true
  · have hn : O.nullish v = false := by
      cases hn : O.nullish v
      · rfl
      · rw [L.nullish_not_str v x hn] at h1; cases h1
    simp only [h1, ite_true] at hs
    simp [hn, L.domString_of_strictEq v x h1, hs]
  · simp only [h1, Bool.false_eq_true, ite_false] at hs
    exact hs.symm

/-- **A number-like input shows the bound value after a flush** (bind.value.initial,
    bind.value.number, bind.value.number-same, bind.value.resync): in every reachable state with no
    Resync pending, after a completed flush, the bound value is ToBoundNumber of the value property,
    or is strictly equal to it as a String, or the value property is the sanitized String of the
    bound value (the empty String when it is `undefined` or `null`). -/
theorem number_shows_after_flush (O : BOracle V) (san : String → String) (c : Cells V)
    (hw : (numberMB O san c).WF) (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff)
    {s : BSt V} (h : BReach (numberMB O san c) s) (hq : s.hq = 0) (hrs : s.rs = []) (n : Nat)
    {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    O.strictEq (st'.src.val c.src) (O.toBoundNumber (O.domString (st'.src.val c.el))) = true ∨
      O.strictEq (st'.src.val c.src) (O.str (O.domString (st'.src.val c.el))) = true ∨
      O.domString (st'.src.val c.el) = san (textOut O (st'.src.val c.src)) := by
  have hs := bind_shows_after_flush (numberMB O san c) hw (numberMB_laws O san c) hg hrm
    he h hq hrs n hf hl hh hsu hfl
  simp only [Shows, numberMB, Cells.mb, numberValue, id] at hs
  unfold textOut
  generalize O.domString (st'.src.val c.el) = x at hs ⊢
  generalize st'.src.val c.src = v at hs ⊢
  by_cases h1 : O.strictEq v (O.toBoundNumber x) = true
  · exact .inl h1
  · by_cases h2 : O.strictEq v (O.str x) = true
    · exact .inr (.inl h2)
    · simp only [h1, h2, Bool.false_eq_true, ite_false] at hs
      exact .inr (.inr hs.symm)

/-- **A checkbox shows the bound value after a flush** (bind.checked.initial,
    bind.checked.change-event, bind.property.bidirectional): in every reachable state, after a
    completed flush, the checked property is ToBoolean of the bound value, when the [[Equals]] of
    the bound state is IsStrictlyEqual. -/
theorem checked_shows_after_flush (O : BOracle V) (hB : BoolStrict O) (c : Cells V)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hw : (checkedMB O c).WF) (hg : c.g.Acyclic)
    (hrm : c.g.Std) (he : c.eff < c.g.nEff) {s : BSt V} (h : BReach (checkedMB O c) s)
    (hq : s.hq = 0) (hrs : s.rs = []) (n : Nat) {st' : St V} (hf : flush c.g n s.st = .ok st')
    (hl : st'.live c.eff = true) (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false)
    (hfl : c.eff ∉ st'.failed) :
    O.toBool (st'.src.val c.el) = O.toBool (st'.src.val c.src) := by
  have hs := bind_shows_after_flush (checkedMB O c) hw (checkedMB_laws O hB c heq) hg hrm he h hq
    hrs n hf hl hh hsu hfl
  simp only [Shows, checkedMB, Cells.mb, checked, id] at hs
  exact hs.symm

/-! ### `bind:volume` and `bind:playbackRate` on the machine -/

/-- The binding effect of `bind:volume` and `bind:playbackRate` (bind.media.volume,
    bind.media.playback-rate): when ToNumber of the bound value is not NaN and differs from the
    property, the property becomes it; the listener assigns the property as a Number. -/
def numTW {N : Type} (NO : NOracle V N) : TwoWay V N :=
  ⟨NO.ofNum, fun v p => match NO.toNum v with
    | some n => if NO.eqN n p then p else n
    | none => p⟩

theorem numTW_idem {N : Type} (O : BOracle V) (NO : NOracle V N)
    (L : BindEventsInt.NLaws O NO) : (numTW NO).Idem := by
  intro v p
  simp only [numTW]
  cases h : NO.toNum v with
  | none => rfl
  | some n =>
    simp only
    split
    · simp_all
    · simp [L.eqN_refl]

/-- `bind:volume` or `bind:playbackRate` on the machine: the host queues `volumechange` or
    `ratechange` for every change of the property (`host` and `dispatch` steps), no Resync, no
    sanitization. -/
def numMB {N : Type} (NO : NOracle V N) (O : BOracle V) (c : Cells V)
    (enc : N → V) (dec : V → N) : MB V N :=
  c.mb (numTW NO) id enc dec id (fun _ w => some w) false O.strictEq

theorem numMB_laws {N : Type} (O : BOracle V) (NO : NOracle V N)
    (L : BindEventsInt.NLaws O NO) (c : Cells V) (enc : N → V) (dec : V → N)
    (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b) : (numMB NO O c enc dec).Laws := by
  refine ⟨fun h => by simp [numMB, Cells.mb] at h, fun _ cur p _ h => ?_⟩
  simp only [numMB, Cells.mb, numTW, id] at h ⊢
  rw [heq] at h
  have h1 := L.strictEq_toNum _ _ h
  rw [L.toNum_ofNum] at h1
  rw [← h1]
  simp [L.eqN_refl]

/-- **The media property agrees with the bound value after a flush** (bind.media.volume,
    bind.media.playback-rate): in every reachable state with no change event queued by the host,
    after a completed flush, ToNumber of the bound value is NaN or IsStrictlyEqual to the property
    (`NAgree` of `SvelteRender/BindEventsIntMedia.lean`), on the machine. This is about `volume`
    and `playbackRate`, not about number-like inputs (`number_shows_after_flush`). -/
theorem num_shows_after_flush {N : Type} (O : BOracle V) (NO : NOracle V N)
    (L : BindEventsInt.NLaws O NO) (c : Cells V) (enc : N → V) (dec : V → N)
    (hw : (numMB NO O c enc dec).WF) (heq : ∀ a b, c.g.srcEquals c.src a b = O.strictEq a b)
    (hg : c.g.Acyclic) (hrm : c.g.Std) (he : c.eff < c.g.nEff) {s : BSt V}
    (h : BReach (numMB NO O c enc dec) s) (hq : s.hq = 0) (hrs : s.rs = []) (n : Nat)
    {st' : St V} (hf : flush c.g n s.st = .ok st') (hl : st'.live c.eff = true)
    (hh : c.eff ∉ st'.held) (hsu : st'.susp c.eff = false) (hfl : c.eff ∉ st'.failed) :
    NO.toNum (st'.src.val c.src) = none ∨
      ∃ m, NO.toNum (st'.src.val c.src) = some m ∧ NO.eqN m (dec (st'.src.val c.el)) = true := by
  have hs := bind_shows_after_flush (numMB NO O c enc dec) hw
    (numMB_laws O NO L c enc dec heq) hg hrm he h hq hrs n hf hl hh hsu hfl
  simp only [Shows, numMB, Cells.mb, numTW, id] at hs
  cases ht : NO.toNum (st'.src.val c.src) with
  | none => exact .inl rfl
  | some m =>
    right
    refine ⟨m, rfl, ?_⟩
    rw [ht] at hs
    simp only at hs
    split at hs
    · assumption
    · rw [← hs]; exact L.eqN_refl m

/-! ## The hypotheses can be met -/

/-- A graph with one effect, the binding effect `0` of a text input whose bound state is the
    source `0`, whose element is the source `1` and whose focus cell is the source `2`. -/
def textGraph (O : BOracle V) (san : String → String) : Graph V :=
  { fn := fun _ => .pure default,
    eff := fun e => if e = 0 then
      bindEff (textMB O san ⟨{ fn := fun _ => .pure default, eff := fun _ => .done, nEff := 1 },
        0, 1, 0, 2, O.bool true, O.bool false⟩) else .done,
    nEff := 1 }

/-- The cells of `textGraph`. -/
def textCells (O : BOracle V) (san : String → String) : Cells V :=
  ⟨textGraph O san, 0, 1, 0, 2, O.bool true, O.bool false⟩

/-- **`MB.WF` can be met** for a text input with any idempotent sanitization, on a graph that
    satisfies the hypotheses of the machine (`Acyclic`, `Std`); so `bind_shows_after_flush`,
    `text_shows_after_flush` and `focused_flush_keeps_el` are not vacuous. -/
theorem textCells_wf (O : BOracle V) (L : BLaws O) (san : String → String)
    (hs : ∀ e, san (san e) = san e) :
    (textMB O san (textCells O san)).WF ∧ (textCells O san).g.Acyclic ∧ (textCells O san).g.Std ∧
      (textCells O san).eff < (textCells O san).g.nEff := by
  have hne : O.bool false ≠ O.bool true := by
    intro h
    have := L.strictEq_bool false true
    rw [h, L.strictEq_bool] at this
    simp at this
  refine ⟨⟨?_, by simp [textMB, textCells, Cells.mb], by simp [textMB, textCells, Cells.mb],
    by simp [textMB, textCells, Cells.mb], fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, hne,
    fun e => by simp [textMB, textCells, Cells.mb, L.domString_str], hs,
    text_idem O san hs _ (textValue_two O), rfl⟩, fun d => ?_, ⟨rfl, ?_⟩, by
      simp [textCells, textGraph]⟩
  · simp only [textMB, textCells, textGraph, Cells.mb, ite_true]; rfl
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((textGraph O san).eff e); simp [textGraph, he]; exact .done
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((textGraph O san).eff e); simp [textGraph, he]; exact .done
  · intro e he; change e ≠ 0 at he; show NoWriteAt _ ((textGraph O san).eff e); simp [textGraph, he]; exact .done
  · intro a b h; simpa [Graph.srcEquals, textMB, textCells, textGraph, Cells.mb] using h
  · intro a b h; simpa [Graph.srcEquals, textMB, textCells, textGraph, Cells.mb] using h
  · simp [textCells, textGraph, Prog.Below]
  · intro k v w h; simp [Graph.derEquals, textCells, textGraph] at h; intros; exact h

/-- **The focus cell can be on** (bind.value.focused-deferred is not vacuous): after a focused
    input, the focus cell of a binding with Resync is on. -/
theorem user_focused_on {E : Type} (M : MB V E) (hw : M.WF) (hrs : M.resync = true) (s : BSt V)
    (e : E) : (bStep M s (.user e true)).st.src.val M.fc = M.fOn := by
  simp only [bStep, userSt, hrs, Bool.and_self, ite_true]
  exact set_id_val M.g M.fc hw.fcEq _ _

/-- **A write by other code ends the exemption of a focused input** (bind.value.focused-programmatic,
    bind.value.focused-deferred): after the program assigns the bound state, also in the batch in
    which the listener assigned it, the focus cell is off, so the binding effect writes the element
    in the next flush as it does for an input that is not focused. Svelte 5.59.2 keeps the typed text
    while that batch is pending (sec-annex-f-focused-merged). -/
theorem prog_focused_off {E : Type} (M : MB V E) (hw : M.WF) (s : BSt V) (v : V) :
    (bStep M s (.prog M.src v)).st.src.val M.fc = M.fOff ∧
      (bStep M s (.prog M.src v)).rs = s.rs := by
  have h : ¬(M.src = M.el ∨ M.src = M.fc) := fun h => h.elim (fun h => hw.ne h) (fun h => hw.neF h.symm)
  simp only [bStep, h, ite_false, ite_true]
  exact ⟨set_id_val M.g M.fc hw.fcEq _ _, trivial⟩

end SvelteRender.Rows1112
