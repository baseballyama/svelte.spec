/-
  Annex D.9 (SvelteAsync), the connected models of the extended machine (sec-annex-d-async-int):
  the `AbortSignal` objects that `getAbortSignal()` returns and the reason of their abort
  (sec-getabortsignal; async.abort.reason, async.abort.rerun).

  `ExtSignal.lean` gives the signal of an evaluation as a flag (`signalOf`). Here each signal is an
  object of the interface `AbortSignal` of the DOM Standard (https://dom.spec.whatwg.org/#interface-AbortSignal):
  its abort reason (undefined until the signal is aborted; `aborted` is "the reason is not
  undefined") and the number of times its abort steps have run (the abort algorithms, then the
  event `abort`). The DOM Standard is an external standard: its algorithm "signal abort" is
  transcribed (`DSig.signalAbort`), not proved. The runtime aborts the controller of a replaced
  evaluation with a reason `rsn` (`controller.abort(rsn)`, sec-getabortsignal). The reason is a
  parameter: that it is an `Error` object (async.abort.reason) is a requirement on the value the
  runtime chooses, which no model of the abort conditions can prove, so async.abort.reason is not
  formalized here.

  The machine with the signal objects (`ASt`, `astep`) runs the observations of the specification
  (`ostep`, sec-annex-d-async-ext-spec) unchanged and, after every input, calls "signal abort" with
  `rsn` on the signal of every evaluation that the specification has aborted (`signalOf`,
  ExtSignal.lean). Most of the theorems follow from that construction, from `ext_signal_sticky` and
  from the transcribed DOM algorithm: the `aborted` attribute is `signalOf` (async.abort.rerun is
  already proved of `signalOf`), the reason is `rsn` exactly when the signal is aborted and never
  changes afterwards, `throwIfAborted()` throws it, and the abort steps run once per aborted signal
  (DOM "signal abort", step 1). The one result about the specification's machine is
  `int_signal_listener_obsolete`, a corollary of `ext_spec_abort_dead`: when the abort listeners of
  an evaluation run, the evaluation is obsolete.
-/
import SvelteAsync.ExtSignal

namespace SvelteAsync.Full.Conn

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The state of an `AbortSignal` object (DOM Standard, interface `AbortSignal`): its abort reason
  (`none` stands for undefined) and the number of times its abort steps have run, each of which
  runs the abort algorithms and fires the event `abort` once (sec-getabortsignal). -/
structure DSig (R : Type) where
  reason : Option R
  fired : Nat
  deriving DecidableEq, Repr

namespace DSig

variable {R : Type}

/-- The getter `aborted`: whether the abort reason is not undefined (DOM Standard,
  `AbortSignal.aborted`; sec-getabortsignal). -/
def aborted (s : DSig R) : Bool := s.reason.isSome

/-- A new signal, as created by `new AbortController()` (DOM Standard; sec-getabortsignal, step 5). -/
def fresh : DSig R := ⟨none, 0⟩

/-- "Signal abort" with a reason (DOM Standard, `AbortController.abort(reason)`): 1. if the signal
  is aborted, return; 2. set its abort reason to `reason`; 3. run the abort steps: the abort
  algorithms, then fire the event `abort`. (sec-getabortsignal, async.abort.reason) -/
def signalAbort (s : DSig R) (r : R) : DSig R := if s.reason.isSome then s else ⟨some r, s.fired + 1⟩

/-- `throwIfAborted()` (DOM Standard): throws the abort reason if the signal is aborted.
  (sec-getabortsignal) -/
def throwIfAborted (s : DSig R) : Except R Unit :=
  match s.reason with
  | some r => .error r
  | none => .ok ()

end DSig

/-- The observed machine with the `AbortSignal` object of every evaluation (sec-getabortsignal,
  sec-annex-d-async-ext-signal). -/
structure ASt (V R : Type) where
  o : OSt V
  sigs : Rid → DSig R

/-- The signal objects after an input: the runtime calls `abort(rsn)` on the controller of every
  evaluation that the specification has aborted (async.abort.rerun, async.abort.reason); a call on
  a signal that is already aborted does nothing (DOM Standard, "signal abort", step 1). -/
def abortAll {R : Type} (o : OSt V) (rsn : R) (sigs : Rid → DSig R) : Rid → DSig R :=
  fun x => if (signalOf o x).aborted then (sigs x).signalAbort rsn else sigs x

/-- One input (sec-annex-d-async-ext-spec, sec-getabortsignal). -/
def astep {R : Type} (A : App V) (rsn : R) (a : ASt V R) (e : OEvent V) : ASt V R :=
  let o' := ostep A a.o e
  ⟨o', abortAll o' rsn a.sigs⟩

/-- Mounting: every signal is new, then aborted if the specification has aborted it
  (sec-async-initial, sec-getabortsignal). -/
def ainit {R : Type} (A : App V) (rsn : R) : ASt V R := ⟨oinit A, abortAll (oinit A) rsn (fun _ => DSig.fresh)⟩

/-- The reachable states (sec-getabortsignal). -/
inductive AReach {R : Type} (A : App V) (rsn : R) : ASt V R → Prop where
  | init : AReach A rsn (ainit A rsn)
  | step {a : ASt V R} (e : OEvent V) : AReach A rsn a → AReach A rsn (astep A rsn a e)

theorem areach_oreach {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) : OReach A a.o := by
  induction h with
  | init => exact .init
  | step e _ ih => exact .step e ih

/-- **The signal objects are those of the model** (sec-getabortsignal): in every reachable state,
  the signal of every evaluation is, as an `AbortSignal` object, aborted with the reason `rsn` and
  with its abort steps run once if the specification has aborted it, and is not aborted, with no
  abort steps run, otherwise. -/
theorem int_signal_state {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    a.sigs x = if (signalOf a.o x).aborted then ⟨some rsn, 1⟩ else ⟨none, 0⟩ := by
  induction h generalizing x with
  | init =>
    simp only [ainit, abortAll]
    split <;> simp_all [DSig.signalAbort, DSig.fresh]
  | step e _ ih =>
    rename_i a0 _
    simp only [astep, abortAll]
    have hx := ih x
    by_cases h1 : (signalOf (ostep A a0.o e) x).aborted = true
    · simp only [h1, ↓reduceIte]
      by_cases h0 : (signalOf a0.o x).aborted = true
      · rw [hx]; simp [h0, DSig.signalAbort]
      · have h0' : (signalOf a0.o x).aborted = false := by simpa using h0
        rw [hx]; simp [h0', DSig.signalAbort]
    · have h1' : (signalOf (ostep A a0.o e) x).aborted = false := by simpa using h1
      have h0' : (signalOf a0.o x).aborted = false := by
        cases h0 : (signalOf a0.o x).aborted
        · rfl
        · rw [ext_signal_sticky A a0.o e x h0] at h1'; cases h1'
      simp only [h1', Bool.false_eq_true, ↓reduceIte]
      rw [hx]; simp [h0']

/-- **The `aborted` attribute is the model's signal** (async.abort.rerun, sec-getabortsignal): in
  every reachable state, `signal.aborted` of every evaluation is true exactly when the specification
  has aborted the evaluation's signal (`signalOf`), as a replaced evaluation or a replaced committed
  evaluation. -/
theorem int_signal_aborted {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).aborted = (signalOf a.o x).aborted := by
  rw [int_signal_state h x]
  split <;> simp_all [DSig.aborted]

/-- **The abort reason is the reason the runtime aborts with** (sec-getabortsignal; DOM Standard
  `AbortController.abort(reason)`): in every reachable state, the abort reason of every aborted
  signal is `rsn`, the reason the runtime passes, and the reason of a signal that is not aborted is
  undefined. That `rsn` is an `Error` object (async.abort.reason) is not proved: it is a requirement
  on the value the runtime chooses, and only the generated tests check it. -/
theorem int_signal_reason {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    ((a.sigs x).aborted = true → (a.sigs x).reason = some rsn) ∧
      ((a.sigs x).aborted = false → (a.sigs x).reason = none) := by
  rw [int_signal_state h x]
  split <;> simp_all [DSig.aborted]

/-- **The event `abort` is dispatched exactly once per aborted signal** (sec-getabortsignal; DOM
  Standard, "signal abort", step 1): in every reachable state, the abort steps of the signal of
  every evaluation, and so its `abort` listeners, have run once if the signal is aborted and never
  otherwise. This is a property of the transcribed DOM algorithm (step 1 returns on an aborted
  signal) together with `ext_signal_sticky`; `abortAll` reads `signalOf`, not the log. -/
theorem int_signal_event_once {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).fired = if (a.sigs x).aborted then 1 else 0 := by
  rw [int_signal_state h x]
  split <;> simp_all [DSig.aborted]

/-- **The abort reason does not change** (sec-getabortsignal): in every reachable state, once the
  signal of an evaluation is aborted, every later input keeps it aborted with the same reason and
  does not run its abort steps again (DOM "signal abort", step 1, with `ext_signal_sticky`). -/
theorem int_signal_stable {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (e : OEvent V)
    (x : Rid) (hx : (a.sigs x).aborted = true) : (astep A rsn a e).sigs x = a.sigs x := by
  have h' : AReach A rsn (astep A rsn a e) := .step e h
  rw [int_signal_aborted h x] at hx
  rw [int_signal_state h' x, int_signal_state h x]
  have hx' := ext_signal_sticky A a.o e x hx
  simp only [astep] at hx' ⊢
  simp [hx, hx']

/-- **`throwIfAborted()` throws the reason exactly when the signal is aborted** (sec-getabortsignal,
  DOM Standard `throwIfAborted()`): in every reachable state. -/
theorem int_signal_throw {R : Type} {A : App V} {rsn : R} {a : ASt V R} (h : AReach A rsn a) (x : Rid) :
    (a.sigs x).throwIfAborted = if (signalOf a.o x).aborted then .error rsn else .ok () := by
  rw [int_signal_state h x]
  split <;> rfl

/-- **The `abort` listeners of a replaced run see an obsolete run** (async.abort.rerun,
  async.abort.discard-outcome): in every reachable state, when the event `abort` has been dispatched
  to the signal of an evaluation that is not a replaced committed evaluation (`cmt`), the
  evaluation is neither a run of an open batch nor a held run, its promise is not awaited, and its
  settlement, with any outcome (for example the rejection that `fetch` makes when its signal is
  aborted), changes nothing. -/
theorem int_signal_listener_obsolete {R : Type} {A : App V} (hA : A.WF) {rsn : R} {a : ASt V R}
    (h : AReach A rsn a) {x : Rid} (hf : (a.sigs x).fired = 1) (hc : x ∉ a.o.cmt) :
    NotLive a.o.st x ∧ pendingRid a.o.st x = false ∧ ∀ v, step A a.o.st (.resolve x v) = a.o.st := by
  have hs := int_signal_state h x
  have hab : (signalOf a.o x).aborted = true := by
    cases hb : (signalOf a.o x).aborted
    · rw [hb] at hs; rw [hs] at hf; cases hf
    · rfl
  simp only [signalOf, decide_eq_true_eq] at hab
  rcases hab with hx | hx
  · exact ext_spec_abort_dead hA (areach_oreach h) hx
  · exact absurd hx hc

end SvelteAsync.Full.Conn
