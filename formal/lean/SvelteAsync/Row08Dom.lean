/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-dom): the
  `AbortSignal` interface of the DOM Standard as an oracle parameter, connected to the observed
  machine of the specification (`ostep`, sec-annex-d-async-ext-spec), and the reason of an abort
  (async.abort.reason).

  `IntSignal.lean` transcribes the algorithm "signal abort" for the signals that the specification
  aborts. The DOM Standard is an external standard, like ECMAScript and CSS: here it is not
  transcribed but taken as a parameter (`Dom`), a world of signals with the operations that user
  code and the runtime perform on them (`controller.abort(reason)`, `AbortSignal.any`, a new
  `AbortController`), constrained only by the requirements of the DOM Standard that the theorems use
  (`Dom.Lawful`). `Dc` is a world that satisfies them (`Dc_lawful`, `wd0_fresh`), so the theorems are
  not vacuous; the executable uses it. Values of JavaScript are a parameter type `R`; that a value is
  an `Error` object is a predicate on it (`isErr`), an ECMAScript oracle. Every theorem holds for
  every world that satisfies the laws, every program, and every interleaving of the machine's inputs
  with the operations of user code on its own signals.

  The model (`DSt`, `dstep`): the machine's observations (`OSt`, unchanged) and a world `w`. The
  evaluations that request a signal are the runs of the machine and the evaluations with the current
  value that the specification starts (`EvalId`). After each input of the machine, the runtime calls
  `abort(rsn)` on the controller of every evaluation whose signal the specification has aborted
  (`abortedEvals`: `signalOf` for runs, `cab` for evaluations with the current value); `rsn` is the
  reason the runtime passes. User code can create controllers, abort them with any reason, and
  combine any signals, including those that `getAbortSignal()` returned, with `AbortSignal.any`,
  between inputs of the machine.

  The theorems are invariants of the reachable states (`DReach`): the signal of every evaluation is
  in the state the observed machine gives it, whatever user code does with other signals; a
  dependent signal made with `AbortSignal.any` from the signal of an evaluation is aborted as soon as
  that evaluation is aborted; and every reason observed through the signal of an evaluation,
  `throwIfAborted()`, or a dependent signal made only of such signals, is the runtime's reason, so it
  is an `Error` object when the runtime aborts with one (async.abort.reason). The last part is a
  propagation property: that the runtime passes an `Error` is a hypothesis (`isErr rsn`).

  Not modelled (sec-annex-d-async-row08-not-proved): the aborts of async.abort.destroy (the observed
  machine destroys nothing); the instant of an abort within an input (the runtime aborts after the
  whole input, and user code acts only between inputs, whereas async.abort.rerun aborts when the new
  run starts); and the machine of Row08Merge.lean (`stepM`): the world follows `ostep`, whose merges
  of step 3 for evaluations with the current value are only observed.
-/
import SvelteAsync.IntSignal

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full SvelteAsync.Full.Conn

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The DOM Standard as a parameter -/

/-- An evaluation that can request a signal (sec-getabortsignal): a run of the machine (`run x`), or
  the evaluation with the current value of the blocked run `x` with request `q`, which the
  specification starts and the machine only observes (sec-createasyncexpression,
  sec-annex-d-async-ext-spec). -/
inductive EvalId (V : Type) where
  | run (x : Rid)
  | cur (x : Rid) (q : V)
  deriving DecidableEq

/-- A signal of the world (sec-getabortsignal): the signal of the controller of evaluation `x` of
  type `E`, created by `getAbortSignal()` (step 5), or a signal created by user code (`n`). -/
inductive H (E : Type) where
  | spec (x : E)
  | user (n : Nat)
  deriving DecidableEq

/-- The `AbortSignal` interface of the DOM Standard (https://dom.spec.whatwg.org/#interface-AbortSignal)
  as an oracle over a world `W` of signals, with JavaScript values `R` (sec-getabortsignal,
  sec-annex-d-async-row08): the abort reason of a signal (`none` is undefined, so `aborted` is
  `reason.isSome`), the number of times its abort steps ran (each fires the event `abort` once), the
  source signals of a dependent signal (`AbortSignal.any`), whether a signal is dependent, "signal
  abort" on the signal of a controller (`controller.abort(r)`), and `AbortSignal.any(hs)`, which
  creates the dependent signal `user n`. -/
structure Dom (E W R : Type) where
  reason : W → H E → Option R
  fired : W → H E → Nat
  srcs : W → H E → List (H E)
  dependent : W → H E → Bool
  abort : W → H E → R → W
  any : W → List (H E) → Nat → W

namespace Dom

variable {E W R : Type}

/-- The getter `aborted` (DOM Standard: the abort reason is not undefined; sec-getabortsignal). -/
def aborted (D : Dom E W R) (w : W) (h : H E) : Bool := (D.reason w h).isSome

/-- `throwIfAborted()` (DOM Standard: throw the abort reason if the signal is aborted;
  sec-getabortsignal). -/
def throwIfAborted (D : Dom E W R) (w : W) (h : H E) : Except R Unit :=
  match D.reason w h with
  | some r => .error r
  | none => .ok ()

/-- The sources that `AbortSignal.any(hs)` records when no source is aborted (DOM Standard, "create
  a dependent abort signal", step 4.2): each source that is not dependent, and the sources of each
  dependent source. (sec-getabortsignal, sec-annex-d-async-row08) -/
def flatSrcs (D : Dom E W R) (w : W) (hs : List (H E)) : List (H E) :=
  hs.flatMap (fun h => if D.dependent w h then D.srcs w h else [h])

/-- The requirements of the DOM Standard that the model uses (sec-getabortsignal,
  sec-annex-d-async-row08), for the operations on a signal `h` that is not dependent (only those
  have a controller) and for `AbortSignal.any` creating a fresh signal:
  * "signal abort", step 1: on an aborted signal it does nothing (`abort_done`);
  * steps 2 and 3: otherwise the signal gets the reason and runs its abort steps once
    (`abort_self`);
  * steps 4 and 5: every dependent signal whose sources include it and that is not aborted gets the
    same reason and runs its abort steps once (`abort_dep_new`); an aborted one is unchanged
    (`abort_dep_old`); every other signal is unchanged (`abort_frame`); sources and dependence do
    not change (`abort_srcs`, `abort_dependent`);
  * "create a dependent abort signal": the new signal is dependent; if a source is aborted, it gets
    the reason of the first aborted source and no sources, without running abort steps; otherwise
    it has the sources of `flatSrcs` (`any_new`); every other signal is unchanged (`any_frame`). -/
structure Lawful (D : Dom E W R) : Prop where
  abort_done : ∀ w h r, D.reason w h ≠ none → D.abort w h r = w
  abort_self : ∀ w h r, D.dependent w h = false → D.reason w h = none →
    D.reason (D.abort w h r) h = some r ∧ D.fired (D.abort w h r) h = D.fired w h + 1
  abort_dep_new : ∀ w h r d, D.dependent w h = false → D.reason w h = none → d ≠ h → h ∈ D.srcs w d →
    D.reason w d = none → D.reason (D.abort w h r) d = some r ∧ D.fired (D.abort w h r) d = D.fired w d + 1
  abort_dep_old : ∀ w h r d, D.dependent w h = false → D.reason w h = none → d ≠ h → h ∈ D.srcs w d →
    D.reason w d ≠ none → D.reason (D.abort w h r) d = D.reason w d ∧ D.fired (D.abort w h r) d = D.fired w d
  abort_frame : ∀ w h r d, D.dependent w h = false → d ≠ h → h ∉ D.srcs w d →
    D.reason (D.abort w h r) d = D.reason w d ∧ D.fired (D.abort w h r) d = D.fired w d
  abort_srcs : ∀ w h r d, D.dependent w h = false → D.srcs (D.abort w h r) d = D.srcs w d
  abort_dependent : ∀ w h r d, D.dependent w h = false → D.dependent (D.abort w h r) d = D.dependent w d
  any_new : ∀ w hs n,
    D.reason (D.any w hs n) (.user n) = hs.findSome? (D.reason w) ∧
    D.fired (D.any w hs n) (.user n) = D.fired w (.user n) ∧
    D.dependent (D.any w hs n) (.user n) = true ∧
    D.srcs (D.any w hs n) (.user n) = (if (hs.findSome? (D.reason w)).isSome then [] else D.flatSrcs w hs)
  any_frame : ∀ w hs n d, d ≠ .user n →
    D.reason (D.any w hs n) d = D.reason w d ∧ D.fired (D.any w hs n) d = D.fired w d ∧
    D.srcs (D.any w hs n) d = D.srcs w d ∧ D.dependent (D.any w hs n) d = D.dependent w d

/-- A world in which no signal exists yet: every handle names a new, not aborted signal that is not
  dependent (sec-annex-d-async-row08). -/
def Fresh (D : Dom E W R) (w : W) : Prop :=
  ∀ h, D.reason w h = none ∧ D.fired w h = 0 ∧ D.srcs w h = [] ∧ D.dependent w h = false

end Dom

/-! ## The machine with the world -/

/-- The state (sec-annex-d-async-row08): the machine's observations, the world, the next handle of
  a user signal, and the calls of `AbortSignal.any` made by user code with their arguments (a ghost
  record, used only to state the theorems). -/
structure DSt (V W : Type) where
  o : OSt V
  w : W
  nxt : Nat
  anys : List (Nat × List (H (EvalId V)))

/-- An input (sec-annex-d-async-row08): an input of the machine (sec-annex-d-async-ext-spec), or an
  operation of user code: a new `AbortController` (`ctl`), `abort(r)` on the controller of user
  signal `n`, or `AbortSignal.any(hs)` with any signals, including those that `getAbortSignal()`
  returned (sec-getabortsignal). -/
inductive DIn (V R : Type) where
  | mach (e : OEvent V)
  | ctl
  | userAbort (n : Nat) (r : R)
  | userAny (hs : List (H (EvalId V)))

/-- The runtime aborts the controllers of the evaluations in `xs` with the reason `rsn`
  (sec-getabortsignal: "the controller of an evaluation is aborted, by calling its abort method with
  a reason"; async.abort.reason). -/
def abortList {E W R : Type} (D : Dom E W R) (rsn : R) (w : W) (xs : List E) : W :=
  xs.foldl (fun w x => D.abort w (.spec x) rsn) w

/-- The evaluations whose signal the specification has aborted (sec-getabortsignal,
  async.abort.rerun): the runs of `signalOf` (sec-annex-d-async-ext-signal), and the evaluations
  with the current value that are no longer current (`cab`, sec-annex-d-async-ext-spec). -/
def abortedEvals (o : OSt V) : List (EvalId V) :=
  (o.g.1 ++ o.cmt).map EvalId.run ++ o.cab.map (fun c => EvalId.cur c.1 c.2)

/-- The arguments of `AbortSignal.any` are existing signals: user signals already created
  (sec-annex-d-async-row08). -/
def argsOk {E : Type} (nxt : Nat) (hs : List (H E)) : Bool :=
  hs.all (fun h => match h with
    | .user n => decide (n < nxt)
    | .spec _ => true)

theorem argsOk_spec {E : Type} {nxt : Nat} {hs : List (H E)} (h : argsOk nxt hs = true) : ∀ n, H.user n ∈ hs → n < nxt := by
  intro n hn
  have := List.all_eq_true.1 h _ hn
  simpa using this

/-- One input (sec-annex-d-async-row08): the machine's input, after which the runtime aborts the
  controller of every evaluation that the specification has aborted (a call on an aborted signal
  does nothing, DOM "signal abort" step 1); or an operation of user code on its own signals. User
  code has no controller of the signal of an evaluation, and none of a dependent signal. -/
def dstep {W R : Type} (A : App V) (D : Dom (EvalId V) W R) (rsn : R) (s : DSt V W) : DIn V R → DSt V W
  | .mach e =>
    let o' := ostep A s.o e
    { s with o := o', w := abortList D rsn s.w (abortedEvals o') }
  | .ctl => { s with nxt := s.nxt + 1 }
  | .userAbort n r =>
    if n < s.nxt ∧ D.dependent s.w (.user n) = false then { s with w := D.abort s.w (.user n) r } else s
  | .userAny hs =>
    if argsOk s.nxt hs then
      { s with w := D.any s.w hs s.nxt, nxt := s.nxt + 1, anys := (s.nxt, hs) :: s.anys }
    else s

/-- Mounting, in a world without signals (sec-async-initial, sec-annex-d-async-row08). -/
def dinit {W R : Type} (A : App V) (D : Dom (EvalId V) W R) (rsn : R) (w0 : W) : DSt V W :=
  { o := oinit A, w := abortList D rsn w0 (abortedEvals (oinit A)), nxt := 0, anys := [] }

/-- The reachable states (sec-annex-d-async-row08). -/
inductive DReach {W R : Type} (A : App V) (D : Dom (EvalId V) W R) (rsn : R) (w0 : W) : DSt V W → Prop where
  | init : DReach A D rsn w0 (dinit A D rsn w0)
  | step {s : DSt V W} (i : DIn V R) : DReach A D rsn w0 s → DReach A D rsn w0 (dstep A D rsn s i)

/-! ## The invariant of the world -/

section World

variable {E W R : Type} [DecidableEq E] (D : Dom E W R) (rsn : R)

/-- The invariant of the world, for a set `S` of evaluations whose signal has been aborted
  (sec-annex-d-async-row08):
  * the signal of an evaluation is not dependent and has no sources; it is aborted with `rsn`, its
    abort steps run once, exactly for the evaluations of `S`;
  * user handles from `nxt` on are fresh;
  * a signal that is not dependent has no sources; sources are never dependent, and they and the
    arguments of every call of `AbortSignal.any` exist (are below `nxt`);
  * for every call of `AbortSignal.any(hs)` with sources that are not dependent: the dependent signal
    is not aborted only while no source is aborted, and then its sources are `hs`; once aborted, its
    reason is the reason of one of `hs`. -/
structure WI (S : E → Bool) (w : W) (nxt : Nat) (anys : List (Nat × List (H E))) : Prop where
  specDep : ∀ x, D.dependent w (.spec x) = false
  specSrcs : ∀ x, D.srcs w (.spec x) = []
  specReason : ∀ x, D.reason w (.spec x) = if S x then some rsn else none
  specFired : ∀ x, D.fired w (.spec x) = if S x then 1 else 0
  fresh : ∀ n, nxt ≤ n → D.reason w (.user n) = none ∧ D.fired w (.user n) = 0 ∧
    D.srcs w (.user n) = [] ∧ D.dependent w (.user n) = false
  ctlSrcs : ∀ h, D.dependent w h = false → D.srcs w h = []
  srcsCtl : ∀ d, ∀ h ∈ D.srcs w d, D.dependent w h = false
  srcsLt : ∀ d n, H.user n ∈ D.srcs w d → n < nxt
  anyLt : ∀ p ∈ anys, p.1 < nxt
  anyArgs : ∀ p ∈ anys, ∀ n, H.user n ∈ p.2 → n < nxt
  anyLive : ∀ p ∈ anys, (∀ h ∈ p.2, D.dependent w h = false) → D.reason w (.user p.1) = none →
    (∀ h ∈ p.2, D.reason w h = none) ∧ D.srcs w (.user p.1) = p.2
  anyReason : ∀ p ∈ anys, (∀ h ∈ p.2, D.dependent w h = false) → ∀ r, D.reason w (.user p.1) = some r →
    ∃ h ∈ p.2, D.reason w h = some r
  anyDep : ∀ p ∈ anys, D.dependent w (.user p.1) = true

variable {D rsn}

theorem findSome_reason_none {w : W} {hs : List (H E)} (h : hs.findSome? (D.reason w) = none) :
    ∀ x ∈ hs, D.reason w x = none := by
  intro x hx
  exact List.findSome?_eq_none_iff.1 h x hx

theorem findSome_reason_some {w : W} {hs : List (H E)} {r : R} (h : hs.findSome? (D.reason w) = some r) :
    ∃ x ∈ hs, D.reason w x = some r := by
  obtain ⟨x, hx, hr⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨x, hx, hr⟩

theorem flatSrcs_ctl {w : W} {hs : List (H E)} (hc : ∀ h ∈ hs, D.dependent w h = false) : D.flatSrcs w hs = hs := by
  unfold Dom.flatSrcs
  induction hs with
  | nil => rfl
  | cons h t ih =>
    simp only [List.flatMap_cons]
    rw [hc h (List.mem_cons_self ..)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append, List.cons.injEq, true_and]
    exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx))

theorem mem_flatSrcs {w : W} {hs : List (H E)} {h : H E} (hh : h ∈ D.flatSrcs w hs) :
    ∃ g ∈ hs, (D.dependent w g = true ∧ h ∈ D.srcs w g) ∨ (D.dependent w g = false ∧ h = g) := by
  unfold Dom.flatSrcs at hh
  obtain ⟨g, hg, hm⟩ := List.mem_flatMap.1 hh
  refine ⟨g, hg, ?_⟩
  cases hd : D.dependent w g
  · rw [hd] at hm; simp at hm; exact .inr ⟨rfl, hm⟩
  · rw [hd] at hm; exact .inl ⟨rfl, hm⟩

/-- Aborting the controller of a signal that is not dependent preserves the invariant, with `S`
  extended by the evaluation when the signal is that of an evaluation and the reason is `rsn`
  (sec-annex-d-async-row08). -/
theorem wi_abort (hL : D.Lawful) {S : E → Bool} {w : W} {nxt : Nat} {anys : List (Nat × List (H E))}
    (I : WI D rsn S w nxt anys) (h : H E) (r : R) (hd : D.dependent w h = false)
    (hfr : ∀ n, h = .user n → n < nxt) (hr : ∀ x, h = .spec x → r = rsn) :
    WI D rsn (fun y => S y || decide (h = .spec y)) (D.abort w h r) nxt anys := by
  by_cases hab : D.reason w h = none
  case neg =>
    -- the signal is aborted: nothing changes
    rw [hL.abort_done w h r hab]
    have hS : ∀ y, (S y || decide (h = .spec y)) = S y := by
      intro y
      cases hSy : S y
      · simp only [Bool.false_or, decide_eq_false_iff_not]
        rintro rfl
        have := I.specReason y; rw [hSy] at this; exact hab (by simpa using this)
      · rfl
    refine ⟨I.specDep, I.specSrcs, fun x => by rw [hS]; exact I.specReason x, fun x => by rw [hS]; exact I.specFired x,
      I.fresh, I.ctlSrcs, I.srcsCtl, I.srcsLt, I.anyLt, I.anyArgs, I.anyLive, I.anyReason, I.anyDep⟩
  case pos =>
  have hsrc := fun d => hL.abort_srcs w h r d hd
  have hdep := fun d => hL.abort_dependent w h r d hd
  have hsh : D.srcs w h = [] := I.ctlSrcs h hd
  -- no signal of an evaluation and no controller signal has `h` among its sources
  have hnotin : ∀ d, D.dependent w d = false → h ∉ D.srcs w d := by
    intro d hd' hm; rw [I.ctlSrcs d hd'] at hm; cases hm
  -- the reason and steps of every signal after the abort
  have hR : ∀ d, D.reason (D.abort w h r) d =
      if d = h then some r else if h ∈ D.srcs w d ∧ D.reason w d = none then some r else D.reason w d := by
    intro d
    by_cases hdh : d = h
    · subst hdh; simp [(hL.abort_self w d r hd hab).1]
    · simp only [hdh, ↓reduceIte]
      by_cases hm : h ∈ D.srcs w d
      · by_cases hn : D.reason w d = none
        · simp [hm, hn, (hL.abort_dep_new w h r d hd hab hdh hm hn).1]
        · simp [hm, hn, (hL.abort_dep_old w h r d hd hab hdh hm hn).1]
      · simp [hm, (hL.abort_frame w h r d hd hdh hm).1]
  have hF : ∀ d, D.fired (D.abort w h r) d =
      if d = h then D.fired w d + 1 else if h ∈ D.srcs w d ∧ D.reason w d = none then D.fired w d + 1 else D.fired w d := by
    intro d
    by_cases hdh : d = h
    · subst hdh; simp [(hL.abort_self w d r hd hab).2]
    · simp only [hdh, ↓reduceIte]
      by_cases hm : h ∈ D.srcs w d
      · by_cases hn : D.reason w d = none
        · simp [hm, hn, (hL.abort_dep_new w h r d hd hab hdh hm hn).2]
        · simp [hm, hn, (hL.abort_dep_old w h r d hd hab hdh hm hn).2]
      · simp [hm, (hL.abort_frame w h r d hd hdh hm).2]
  refine ⟨fun x => by rw [hdep]; exact I.specDep x, fun x => by rw [hsrc]; exact I.specSrcs x, ?_, ?_, ?_,
    fun d hd' => by rw [hsrc]; rw [hdep] at hd'; exact I.ctlSrcs d hd',
    fun d g hg => by rw [hsrc] at hg; rw [hdep]; exact I.srcsCtl d g hg,
    fun d n hm => by rw [hsrc] at hm; exact I.srcsLt d n hm, I.anyLt, I.anyArgs, ?_, ?_,
    fun p hp => by rw [hdep]; exact I.anyDep p hp⟩
  · intro x
    rw [hR]
    have hn := hnotin (.spec x) (I.specDep x)
    by_cases hx : H.spec x = h
    · subst hx
      have h0 := I.specReason x
      rw [hab] at h0
      have hSx : S x = false := by
        cases hS : S x
        · rfl
        · rw [hS] at h0; cases h0
      simp [hSx, hr x rfl]
    · have hx' : decide (h = .spec x) = false := by simp; exact fun e => hx e.symm
      simp only [hx, ↓reduceIte, hn, false_and, hx', Bool.or_false]
      exact I.specReason x
  · intro x
    rw [hF]
    have hn := hnotin (.spec x) (I.specDep x)
    by_cases hx : H.spec x = h
    · subst hx
      have h0 := I.specReason x
      rw [hab] at h0
      have hSx : S x = false := by
        cases hS : S x
        · rfl
        · rw [hS] at h0; cases h0
      have hf := I.specFired x
      rw [hSx] at hf
      simp [hSx, hf]
    · have hx' : decide (h = .spec x) = false := by simp; exact fun e => hx e.symm
      simp only [hx, ↓reduceIte, hn, false_and, hx', Bool.or_false]
      exact I.specFired x
  · intro n hn
    have hne : H.user n ≠ h := by
      intro e; subst e; exact absurd (hfr n rfl) (by omega)
    obtain ⟨f1, f2, f3, f4⟩ := I.fresh n hn
    refine ⟨?_, ?_, by rw [hsrc]; exact f3, by rw [hdep]; exact f4⟩
    · rw [hR]; simp [hne, f3, f1]
    · rw [hF]; simp [hne, f3, f2]
  · intro p hp hc hn
    replace hc : ∀ g ∈ p.2, D.dependent w g = false := fun g hg => by rw [← hdep g]; exact hc g hg
    have hne : H.user p.1 ≠ h := by
      intro e; rw [← e] at hd; rw [I.anyDep p hp] at hd; cases hd
    rw [hR] at hn
    simp only [hne, ↓reduceIte] at hn
    by_cases hm : h ∈ D.srcs w (.user p.1) ∧ D.reason w (.user p.1) = none
    · simp [hm] at hn
    · simp only [hm, ↓reduceIte] at hn
      obtain ⟨h1, h2⟩ := I.anyLive p hp hc hn
      refine ⟨?_, by rw [hsrc]; exact h2⟩
      intro g hg
      rw [hR]
      have hgh : g ≠ h := by
        intro e; subst e; exact hm ⟨by rw [h2]; exact hg, hn⟩
      simp only [hgh, ↓reduceIte, hnotin g (hc g hg), false_and]
      exact h1 g hg
  · intro p hp hc r' hr'
    replace hc : ∀ g ∈ p.2, D.dependent w g = false := fun g hg => by rw [← hdep g]; exact hc g hg
    have hne : H.user p.1 ≠ h := by
      intro e; rw [← e] at hd; rw [I.anyDep p hp] at hd; cases hd
    -- the reasons of the sources after the abort
    have hsrcR : ∀ g ∈ p.2, D.reason (D.abort w h r) g = if g = h then some r else D.reason w g := by
      intro g hg
      rw [hR]
      by_cases hgh : g = h
      · simp [hgh]
      · simp [hgh, hnotin g (hc g hg)]
    rw [hR] at hr'
    simp only [hne, ↓reduceIte] at hr'
    by_cases hm : h ∈ D.srcs w (.user p.1) ∧ D.reason w (.user p.1) = none
    · simp only [hm, and_self, ↓reduceIte, Option.some.injEq] at hr'
      subst hr'
      obtain ⟨_, h2⟩ := I.anyLive p hp hc hm.2
      refine ⟨h, by rw [← h2]; exact hm.1, ?_⟩
      rw [hsrcR h (by rw [← h2]; exact hm.1)]
      simp
    · simp only [hm, ↓reduceIte] at hr'
      obtain ⟨g, hg, hgr⟩ := I.anyReason p hp hc r' hr'
      refine ⟨g, hg, ?_⟩
      rw [hsrcR g hg]
      by_cases hgh : g = h
      · subst hgh; rw [hab] at hgr; cases hgr
      · simp [hgh, hgr]

theorem wi_abortList (hL : D.Lawful) : ∀ (xs : List E) {S : E → Bool} {w : W} {nxt : Nat}
    {anys : List (Nat × List (H E))}, WI D rsn S w nxt anys →
    WI D rsn (fun y => S y || decide (y ∈ xs)) (abortList D rsn w xs) nxt anys
  | [], S, w, nxt, anys, I => by
    have : (fun y => S y || decide (y ∈ ([] : List E))) = S := by funext y; simp
    rw [this]; exact I
  | x :: xs, S, w, nxt, anys, I => by
    have I1 := wi_abort hL I (.spec x) rsn (I.specDep x) (fun n e => by cases e) (fun _ _ => rfl)
    have I2 := wi_abortList hL xs I1
    have : (fun y => (S y || decide (H.spec x = .spec y)) || decide (y ∈ xs)) =
        (fun y => S y || decide (y ∈ x :: xs)) := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · have : ¬ (H.spec x = .spec y) := fun e => hy (by cases e; rfl)
        simp [hy, this]
    simp only [abortList, List.foldl_cons] at I2 ⊢
    rw [this] at I2
    exact I2

theorem wi_congr {S S' : E → Bool} (hS : ∀ y, S y = S' y) {w : W} {nxt : Nat} {anys : List (Nat × List (H E))}
    (I : WI D rsn S w nxt anys) : WI D rsn S' w nxt anys := by
  have : S = S' := funext hS
  rw [← this]; exact I

/-- `AbortSignal.any` with existing signals preserves the invariant (sec-annex-d-async-row08). -/
theorem wi_any (hL : D.Lawful) {S : E → Bool} {w : W} {nxt : Nat} {anys : List (Nat × List (H E))}
    (I : WI D rsn S w nxt anys) (hs : List (H E)) (hargs : ∀ n, H.user n ∈ hs → n < nxt) :
    WI D rsn S (D.any w hs nxt) (nxt + 1) ((nxt, hs) :: anys) := by
  obtain ⟨n1, n2, n3, n4⟩ := hL.any_new w hs nxt
  have hfr := hL.any_frame w hs nxt
  have hne : ∀ x : E, H.spec x ≠ .user nxt := fun x e => by cases e
  have hneL : ∀ g : H E, (∀ n, g = .user n → n < nxt) → g ≠ .user nxt := by
    intro g hg e; have := hg nxt e; omega
  -- the sources of the new signal: sources of the world before, or arguments
  have hsrcNew : ∀ g ∈ D.srcs (D.any w hs nxt) (.user nxt), (∃ g0 ∈ hs, g ∈ D.srcs w g0) ∨ (g ∈ hs ∧ D.dependent w g = false) := by
    intro g hg
    rw [n4] at hg
    split at hg
    · cases hg
    · obtain ⟨g0, hg0, hcase⟩ := mem_flatSrcs hg
      rcases hcase with ⟨_, hm⟩ | ⟨h0, rfl⟩
      · exact .inl ⟨g0, hg0, hm⟩
      · exact .inr ⟨hg0, h0⟩
  have hsrcOld : ∀ d g, d ≠ .user nxt → g ∈ D.srcs (D.any w hs nxt) d → g ∈ D.srcs w d := by
    intro d g hd hg; rwa [(hfr d hd).2.2.1] at hg
  have hdepArg : ∀ h ∈ hs, D.dependent (D.any w hs nxt) h = D.dependent w h := by
    intro h hh; exact (hfr h (hneL h (fun n e => hargs n (e ▸ hh)))).2.2.2
  refine ⟨fun x => by rw [(hfr _ (hne x)).2.2.2]; exact I.specDep x,
    fun x => by rw [(hfr _ (hne x)).2.2.1]; exact I.specSrcs x,
    fun x => by rw [(hfr _ (hne x)).1]; exact I.specReason x,
    fun x => by rw [(hfr _ (hne x)).2.1]; exact I.specFired x, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    have : (H.user n : H E) ≠ .user nxt := fun e => by injection e with e; omega
    obtain ⟨f1, f2, f3, f4⟩ := I.fresh n (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := hfr _ this
    exact ⟨g1 ▸ f1, g2 ▸ f2, g3 ▸ f3, g4 ▸ f4⟩
  · intro d hd
    by_cases hdn : d = .user nxt
    · subst hdn; rw [n3] at hd; cases hd
    · obtain ⟨_, _, g3, g4⟩ := hfr _ hdn
      rw [g4] at hd; rw [g3]; exact I.ctlSrcs d hd
  · intro d g hg
    by_cases hdn : d = .user nxt
    · subst hdn
      rcases hsrcNew g hg with ⟨g0, _, hm⟩ | ⟨hgh, hgd⟩
      · rw [(hfr g (hneL g (fun n e => I.srcsLt g0 n (e ▸ hm)))).2.2.2]; exact I.srcsCtl g0 g hm
      · rw [hdepArg g hgh]; exact hgd
    · have hm := hsrcOld d g hdn hg
      rw [(hfr g (hneL g (fun n e => I.srcsLt d n (e ▸ hm)))).2.2.2]; exact I.srcsCtl d g hm
  · intro d n hm
    by_cases hdn : d = .user nxt
    · subst hdn
      rcases hsrcNew _ hm with ⟨g0, _, hm'⟩ | ⟨hgh, _⟩
      · exact Nat.lt_succ_of_lt (I.srcsLt g0 n hm')
      · exact Nat.lt_succ_of_lt (hargs n hgh)
    · exact Nat.lt_succ_of_lt (I.srcsLt d n (hsrcOld d _ hdn hm))
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (I.anyLt p hp')
  · intro p hp n hn
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact Nat.lt_succ_of_lt (hargs n hn)
    · exact Nat.lt_succ_of_lt (I.anyArgs p hp' n hn)
  · intro p hp hc hn
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp only at hc hn ⊢
      have hc0 : ∀ h ∈ hs, D.dependent w h = false := fun h hh => by rw [← hdepArg h hh]; exact hc h hh
      rw [n1] at hn
      have hall := findSome_reason_none hn
      refine ⟨fun h hh => ?_, by rw [n4, hn]; simp [flatSrcs_ctl hc0]⟩
      rw [(hfr h (hneL h (fun n e => hargs n (e ▸ hh)))).1]; exact hall h hh
    · have hne' : (H.user p.1 : H E) ≠ .user nxt := fun e => by have := I.anyLt p hp'; injection e with e; omega
      rw [(hfr _ hne').1] at hn
      have hpa : ∀ h ∈ p.2, h ≠ .user nxt := fun h hh => hneL h (fun n e => I.anyArgs p hp' n (e ▸ hh))
      have hc0 : ∀ h ∈ p.2, D.dependent w h = false := by
        intro h hh; rw [← (hfr h (hpa h hh)).2.2.2]; exact hc h hh
      obtain ⟨h1, h2⟩ := I.anyLive p hp' hc0 hn
      refine ⟨fun h hh => ?_, by rw [(hfr _ hne').2.2.1]; exact h2⟩
      rw [(hfr h (hpa h hh)).1]; exact h1 h hh
  · intro p hp hc r hr
    rcases List.mem_cons.1 hp with rfl | hp'
    · simp only at hc hr ⊢
      rw [n1] at hr
      obtain ⟨g, hg, hgr⟩ := findSome_reason_some hr
      refine ⟨g, hg, ?_⟩
      rw [(hfr g (hneL g (fun n e => hargs n (e ▸ hg)))).1]; exact hgr
    · have hne' : (H.user p.1 : H E) ≠ .user nxt := fun e => by have := I.anyLt p hp'; injection e with e; omega
      rw [(hfr _ hne').1] at hr
      have hpa : ∀ h ∈ p.2, h ≠ .user nxt := fun h hh => hneL h (fun n e => I.anyArgs p hp' n (e ▸ hh))
      have hc0 : ∀ h ∈ p.2, D.dependent w h = false := by
        intro h hh; rw [← (hfr h (hpa h hh)).2.2.2]; exact hc h hh
      obtain ⟨g, hg, hgr⟩ := I.anyReason p hp' hc0 r hr
      refine ⟨g, hg, ?_⟩
      rw [(hfr g (hpa g hg)).1]; exact hgr
  · intro p hp
    rcases List.mem_cons.1 hp with rfl | hp'
    · exact n3
    · have hne' : (H.user p.1 : H E) ≠ .user nxt := fun e => by have := I.anyLt p hp'; injection e with e; omega
      rw [(hfr _ hne').2.2.2]; exact I.anyDep p hp'

end World


/-! ## The invariant of the reachable states -/

section Reach

variable {W R : Type} {A : App V} {D : Dom (EvalId V) W R} {rsn : R} {w0 : W}

/-- The aborted evaluations of an observed state, as a predicate (sec-getabortsignal). -/
def abS (o : OSt V) : EvalId V → Bool
  | .run x => (signalOf o x).aborted
  | .cur x q => decide ((x, q) ∈ o.cab)

theorem abS_abortedEvals (o : OSt V) (y : EvalId V) : decide (y ∈ abortedEvals o) = abS o y := by
  cases y <;> simp [abS, signalOf, abortedEvals]

/-- An aborted signal stays aborted (async.abort.rerun; sec-annex-d-async-row08-dom). -/
theorem abS_sticky (A : App V) (o : OSt V) (e : OEvent V) (y : EvalId V) (h : abS o y = true) :
    abS (ostep A o e) y = true := by
  cases y with
  | run x => exact ext_signal_sticky A o e x h
  | cur x q =>
    simp only [abS, decide_eq_true_eq] at h ⊢
    cases e with
    | input e => exact List.mem_append_left _ h
    | settleCur _ _ => exact h

theorem fresh_wi (hF : D.Fresh w0) : WI D rsn (fun _ => false) w0 0 [] where
  specDep x := (hF _).2.2.2
  specSrcs x := (hF _).2.2.1
  specReason x := by simp [(hF _).1]
  specFired x := by simp [(hF _).2.1]
  fresh n _ := hF _
  ctlSrcs h _ := (hF h).2.2.1
  srcsCtl d h hh := by rw [(hF d).2.2.1] at hh; cases hh
  srcsLt d n hh := by rw [(hF d).2.2.1] at hh; cases hh
  anyLt p hp := by cases hp
  anyArgs p hp := by cases hp
  anyLive p hp := by cases hp
  anyReason p hp := by cases hp
  anyDep p hp := by cases hp

/-- **The invariant of the reachable states** (sec-annex-d-async-row08): the world satisfies `WI`
  for the evaluations whose signal the specification has aborted. -/
theorem dreach_wi (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s) :
    WI D rsn (abS s.o) s.w s.nxt s.anys := by
  induction h with
  | init =>
    have := wi_abortList (rsn := rsn) hL (abortedEvals (oinit A)) (fresh_wi (rsn := rsn) hF)
    exact wi_congr (fun y => by simp only [Bool.false_or]; exact abS_abortedEvals _ y) this
  | step i _ ih =>
    rename_i s0 _
    cases i with
    | mach e =>
      have := wi_abortList (rsn := rsn) hL (abortedEvals (ostep A s0.o e)) ih
      show WI D rsn (abS (ostep A s0.o e)) (abortList D rsn s0.w (abortedEvals (ostep A s0.o e))) s0.nxt s0.anys
      refine wi_congr (fun y => ?_) this
      have h2 := abS_abortedEvals (ostep A s0.o e) y
      cases hy : abS s0.o y
      · simp [h2]
      · simp [abS_sticky A s0.o e y hy]
    | ctl =>
      simp only [dstep]
      exact { ih with
        fresh := fun n hn => ih.fresh n (by omega)
        srcsLt := fun d n hm => Nat.lt_succ_of_lt (ih.srcsLt d n hm)
        anyLt := fun p hp => Nat.lt_succ_of_lt (ih.anyLt p hp)
        anyArgs := fun p hp n hn => Nat.lt_succ_of_lt (ih.anyArgs p hp n hn) }
    | userAbort n r =>
      simp only [dstep]
      split
      · rename_i hc
        have := wi_abort hL ih (.user n) r hc.2 (fun m e => by cases e; exact hc.1) (fun x e => by cases e)
        exact wi_congr (fun y => by simp) this
      · exact ih
    | userAny hs =>
      simp only [dstep]
      split
      · rename_i hc
        exact wi_any hL ih hs (argsOk_spec hc)
      · exact ih

theorem dreach_oreach {s : DSt V W} (h : DReach A D rsn w0 s) : OReach A s.o := by
  induction h with
  | init => exact .init
  | step i _ ih =>
    cases i with
    | mach e => exact .step e ih
    | ctl => exact ih
    | userAbort n r => simp only [dstep]; split <;> exact ih
    | userAny hs => simp only [dstep]; split <;> exact ih

/-! ## Theorems -/

/-- **The signal of an evaluation is the specification's, whatever user code does**
  (async.abort.rerun, sec-getabortsignal; sec-annex-d-async-row08-dom): in every reachable state, for
  every world that satisfies the laws of the DOM Standard, the signal that `getAbortSignal()`
  returned for evaluation `x`, a run or an evaluation with the current value, is aborted exactly
  when the specification has aborted the evaluation (`abS`), its reason is then the runtime's
  reason, and its abort steps (its `abort` listeners) have run once if it is aborted and never
  otherwise. User code that creates, aborts and combines other signals changes none of this. -/
theorem row08_dom_spec_signal (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (x : EvalId V) :
    D.aborted s.w (.spec x) = abS s.o x ∧
    D.reason s.w (.spec x) = (if abS s.o x then some rsn else none) ∧
    D.fired s.w (.spec x) = (if abS s.o x then 1 else 0) := by
  have I := dreach_wi hL hF h
  refine ⟨?_, I.specReason x, I.specFired x⟩
  simp only [Dom.aborted, I.specReason x]
  by_cases hx : abS s.o x = true
  · simp [hx]
  · simp only [Bool.not_eq_true] at hx; simp [hx]

/-- **The signal of a run** (async.abort.rerun; sec-annex-d-async-row08-dom): the signal of run `x`
  is aborted exactly when `signalOf` of the observed machine says so. -/
theorem row08_dom_run_signal (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (x : Rid) : D.aborted s.w (.spec (.run x)) = (signalOf s.o x).aborted :=
  (row08_dom_spec_signal hL hF h (.run x)).1

/-- **The signal of an evaluation with the current value** (async.abort.rerun, sec-commitbatch step 3;
  sec-annex-d-async-row08-dom): the signal of the evaluation with the current value `(x, q)` is
  aborted exactly when the observed machine has replaced it (`cab`). -/
theorem row08_dom_cur_signal (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (x : Rid) (q : V) : D.aborted s.w (.spec (.cur x q)) = decide ((x, q) ∈ s.o.cab) :=
  (row08_dom_spec_signal hL hF h (.cur x q)).1

/-- **The reason of an abort is an `Error`** (async.abort.reason; sec-annex-d-async-row08-dom): for
  every value `rsn` that is an `Error` object (`isErr`, an ECMAScript oracle), in every reachable
  state, the reason of every aborted signal of an evaluation, and the value that its
  `throwIfAborted()` throws, is `rsn`, an `Error`. -/
theorem row08_dom_reason_error (hL : D.Lawful) (hF : D.Fresh w0) {isErr : R → Prop} (hE : isErr rsn)
    {s : DSt V W} (h : DReach A D rsn w0 s) (x : EvalId V) (hx : D.aborted s.w (.spec x) = true) :
    ∃ r, D.reason s.w (.spec x) = some r ∧ D.throwIfAborted s.w (.spec x) = .error r ∧ isErr r := by
  have I := dreach_wi hL hF h
  have hr := I.specReason x
  simp only [Dom.aborted] at hx
  cases hS : abS s.o x
  · rw [hS] at hr; rw [hr] at hx; cases hx
  · rw [hS] at hr
    simp only [↓reduceIte] at hr
    exact ⟨rsn, hr, by simp [Dom.throwIfAborted, hr], hE⟩

/-- **A dependent signal follows the signal of an evaluation** (async.abort.rerun, sec-getabortsignal;
  DOM Standard `AbortSignal.any`; sec-annex-d-async-row08-dom): in every reachable state, a signal
  that user code made with `AbortSignal.any(hs)` from signals that are not dependent, among them the
  signal of evaluation `x`, is aborted once the specification has aborted `x`, whether `x` was
  aborted before or after the call. -/
theorem row08_dom_any_follows (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    {n : Nat} {hs : List (H (EvalId V))} (hp : (n, hs) ∈ s.anys) (hc : ∀ g ∈ hs, D.dependent s.w g = false)
    {x : EvalId V} (hx : H.spec x ∈ hs) (hab : abS s.o x = true) :
    D.aborted s.w (.user n) = true := by
  have I := dreach_wi hL hF h
  simp only [Dom.aborted]
  cases hn : D.reason s.w (.user n) with
  | some _ => rfl
  | none =>
    have h1 := (I.anyLive _ hp hc hn).1 _ hx
    have h2 := I.specReason x
    rw [h1] at h2
    simp only [hab, ↓reduceIte] at h2
    cases h2

/-- **A dependent signal made of signals of evaluations is aborted with an `Error`**
  (async.abort.reason; sec-annex-d-async-row08-dom): in every reachable state, the reason of an
  aborted signal that user code made with `AbortSignal.any(hs)` from signals of evaluations only is
  the runtime's reason `rsn`, an `Error` when `isErr rsn`; and it is aborted exactly when one of the
  evaluations has been aborted by the specification. -/
theorem row08_dom_any_reason (hL : D.Lawful) (hF : D.Fresh w0) {isErr : R → Prop} (hE : isErr rsn)
    {s : DSt V W} (h : DReach A D rsn w0 s) {n : Nat} {hs : List (H (EvalId V))} (hp : (n, hs) ∈ s.anys)
    (hsp : ∀ g ∈ hs, ∃ x, g = .spec x) :
    (D.aborted s.w (.user n) = true ↔ ∃ x, H.spec x ∈ hs ∧ abS s.o x = true) ∧
    ∀ r, D.reason s.w (.user n) = some r → r = rsn ∧ isErr r := by
  have I := dreach_wi hL hF h
  have hc : ∀ g ∈ hs, D.dependent s.w g = false := by
    intro g hg; obtain ⟨x, rfl⟩ := hsp g hg; exact I.specDep x
  have hre : ∀ r, D.reason s.w (.user n) = some r → r = rsn ∧ isErr r := by
    intro r hr
    obtain ⟨g, hg, hgr⟩ := I.anyReason _ hp hc r hr
    obtain ⟨x, rfl⟩ := hsp g hg
    rw [I.specReason x] at hgr
    split at hgr
    · cases hgr; exact ⟨rfl, hE⟩
    · cases hgr
  refine ⟨⟨fun ha => ?_, fun ⟨x, hx, hab⟩ => row08_dom_any_follows hL hF h hp hc hx hab⟩, hre⟩
  simp only [Dom.aborted] at ha
  cases hn : D.reason s.w (.user n) with
  | none => rw [hn] at ha; cases ha
  | some r =>
    obtain ⟨g, hg, hgr⟩ := I.anyReason _ hp hc r hn
    obtain ⟨x, rfl⟩ := hsp g hg
    rw [I.specReason x] at hgr
    refine ⟨x, hg, ?_⟩
    cases hS : abS s.o x
    · rw [hS] at hgr; cases hgr
    · rfl

/-- **User code does not change the machine or the signals of evaluations**
  (sec-getabortsignal; sec-annex-d-async-row08-dom): an operation of user code on its own signals
  leaves the observed machine unchanged, and in every reachable state it leaves the reason and the
  abort steps of every signal of an evaluation unchanged. -/
theorem row08_dom_user_frame (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W} (h : DReach A D rsn w0 s)
    (i : DIn V R) (hi : ∀ e, i ≠ .mach e) (x : EvalId V) :
    (dstep A D rsn s i).o = s.o ∧ D.reason (dstep A D rsn s i).w (.spec x) = D.reason s.w (.spec x) ∧
      D.fired (dstep A D rsn s i).w (.spec x) = D.fired s.w (.spec x) := by
  have I := dreach_wi hL hF h
  have I' := dreach_wi hL hF (.step i h)
  have ho : (dstep A D rsn s i).o = s.o := by
    cases i with
    | mach e => exact absurd rfl (hi e)
    | ctl => rfl
    | userAbort n r => simp only [dstep]; split <;> rfl
    | userAny hs => simp only [dstep]; split <;> rfl
  refine ⟨ho, ?_, ?_⟩
  · rw [I'.specReason x, I.specReason x, ho]
  · rw [I'.specFired x, I.specFired x, ho]

/-- **The `abort` listeners of a dependent signal see an obsolete evaluation** (async.abort.rerun,
  async.abort.discard-outcome; sec-annex-d-async-row08-dom): in every reachable state, when a signal
  that user code made with `AbortSignal.any` from signals of evaluations only is aborted, one of
  those evaluations has been aborted by the specification; if it is a run that is not a replaced
  committed evaluation, it is no run of an open batch nor a held run, and its settlement, with any
  outcome, changes nothing. -/
theorem row08_dom_any_obsolete (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : DSt V W}
    (h : DReach A D rsn w0 s) {n : Nat} {hs : List (H (EvalId V))} (hp : (n, hs) ∈ s.anys)
    (hsp : ∀ g ∈ hs, ∃ x, g = .spec x) (ha : D.aborted s.w (.user n) = true) :
    ∃ x, H.spec x ∈ hs ∧ abS s.o x = true ∧
      ∀ y, x = .run y → y ∉ s.o.cmt →
        NotLive s.o.st y ∧ pendingRid s.o.st y = false ∧ ∀ v, step A s.o.st (.resolve y v) = s.o.st := by
  obtain ⟨x, hx, hab⟩ := (row08_dom_any_reason (isErr := fun _ => True) hL hF trivial h hp hsp).1.1 ha
  refine ⟨x, hx, hab, fun y hy hc => ?_⟩
  subst hy
  simp only [abS, signalOf, decide_eq_true_eq] at hab
  rcases hab with hx' | hx'
  · exact ext_spec_abort_dead hA (dreach_oreach h) hx'
  · exact absurd hx' hc

end Reach

/-! ## A world that satisfies the laws -/

/-- A concrete world of signals (sec-annex-d-async-row08-dom): the reason, the count of abort steps,
  the sources and the dependence of every signal, as functions. -/
structure Wd (E R : Type) where
  reason : H E → Option R
  fired : H E → Nat
  srcs : H E → List (H E)
  dep : H E → Bool

/-- "Signal abort" and "create a dependent abort signal" of the DOM Standard on `Wd`, for the cases
  that `Dom.Lawful` constrains (sec-annex-d-async-row08-dom); `abort` is called only on signals
  that are not dependent. -/
def Dc (E R : Type) [DecidableEq E] : Dom E (Wd E R) R where
  reason w h := w.reason h
  fired w h := w.fired h
  srcs w h := w.srcs h
  dependent w h := w.dep h
  abort w h r :=
    if (w.reason h).isSome then w else
    { w with
      reason := fun d => if d = h then some r else if h ∈ w.srcs d ∧ w.reason d = none then some r else w.reason d
      fired := fun d => if d = h then w.fired d + 1 else if h ∈ w.srcs d ∧ w.reason d = none then w.fired d + 1 else w.fired d }
  any w hs n :=
    let rr := hs.findSome? w.reason
    { reason := fun d => if d = .user n then rr else w.reason d
      fired := w.fired
      srcs := fun d => if d = .user n then (if rr.isSome then [] else hs.flatMap (fun h => if w.dep h then w.srcs h else [h])) else w.srcs d
      dep := fun d => if d = .user n then true else w.dep d }

/-- The world without signals (sec-annex-d-async-row08-dom). -/
def wd0 (E R : Type) : Wd E R := ⟨fun _ => none, fun _ => 0, fun _ => [], fun _ => false⟩

/-- **The laws are satisfiable** (sec-annex-d-async-row08-dom): `Dc` satisfies `Dom.Lawful`, so the
  theorems of this file do not hold vacuously. -/
theorem Dc_lawful (E R : Type) [DecidableEq E] : (Dc E R).Lawful where
  abort_done w h r hn := by
    have hn' : w.reason h ≠ none := hn
    have : (w.reason h).isSome = true := by cases e : w.reason h <;> simp_all
    simp [Dc, this]
  abort_self w h r _ hn := by
    have hn' : w.reason h = none := hn
    simp [Dc, hn']
  abort_dep_new w h r d _ hn hd hm hdn := by
    have hn' : w.reason h = none := hn
    have hm' : h ∈ w.srcs d := hm
    have hdn' : w.reason d = none := hdn
    simp [Dc, hn', hd, hm', hdn']
  abort_dep_old w h r d _ hn hd hm hdn := by
    have hn' : w.reason h = none := hn
    have hm' : h ∈ w.srcs d := hm
    have hdn' : w.reason d ≠ none := hdn
    simp [Dc, hn', hd, hm', hdn']
  abort_frame w h r d _ hd hm := by
    have hm' : h ∉ w.srcs d := hm
    simp only [Dc]; split <;> simp [hd, hm']
  abort_srcs w h r d _ := by simp only [Dc]; split <;> rfl
  abort_dependent w h r d _ := by simp only [Dc]; split <;> rfl
  any_new w hs n := by simp [Dc, Dom.flatSrcs]
  any_frame w hs n d hd := by simp [Dc, hd]

theorem wd0_fresh (E R : Type) [DecidableEq E] : (Dc E R).Fresh (wd0 E R) := fun h => by simp [Dc, wd0]

end SvelteAsync.Full.Row08
