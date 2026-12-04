/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-destroy): the
  signals of `getAbortSignal()` in the machine that destroys content (Row08Fail.lean), with the
  aborts of async.abort.destroy, and the reason of an abort created by ECMAScript's `Error`
  constructor (async.abort.reason).

  `Row08Dom.lean` connects the world of signals (`Dom`, a parameter constrained by the laws of the
  DOM Standard) to the observed machine, which destroys nothing. Here the same world follows the
  machine with failed boundaries (`zstep`): after each input, the runtime aborts the controller of
  every run that the extended machine has aborted (the events `abort` of its log), of every committed
  evaluation that a run started by the input replaces (`cmtNew` of the observed machine; both
  async.abort.rerun), and of the evaluations whose reaction the input destroys (`destroyedBy`,
  async.abort.destroy): when the input destroys an expression that calls `getAbortSignal()`, its
  evaluations of the state before and after the input (started runs, of batches and held, and the
  committed evaluation) and its withdrawn runs; and the new evaluations of an expression destroyed
  earlier, which the machine withdraws in the same input. That this covers, in every later state,
  every evaluation of every destroyed expression is a theorem (`row08_destroy_abort`), proved by
  induction over the reachable states. The reason is a value `rsn` that is the same for every abort:
  every reason that user code can observe through the signals of evaluations is `rsn`
  (`row08_destroy_reason`). That `rsn` is an `Error` is the runtime's choice, transcribed with the
  `Error` constructor of ECMAScript as an oracle (`ErrO`, whose only law is that what
  `new Error(message)` returns is an `Error` object; `row08_destroy_reason_error`). User code acts
  between inputs, as in `Row08Dom.lean`. Every theorem is an invariant of the reachable states, for
  every world that satisfies the laws of the DOM Standard.
-/
import SvelteAsync.Row08Dom
import SvelteAsync.Row08Fail
import SvelteAsync.Row08Nest

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## ECMAScript's `Error` as an oracle -/

/-- The `Error` constructor of ECMAScript as an oracle (async.abort.reason,
  sec-annex-d-core-javascript; sec-annex-d-async-row08-destroy): the value that `new Error(message)`
  returns, and the predicate "is an `Error` object" (has an [[ErrorData]] internal slot,
  ECMA-262 `Error ( message [ , options ] )`). JavaScript is never modelled: both are parameters. -/
structure ErrO (R : Type) where
  newError : String → R
  isError : R → Prop

/-- The law of ECMAScript that the model uses (async.abort.reason;
  sec-annex-d-async-row08-destroy): the value of `new Error(message)` is an `Error` object
  (ECMA-262, `Error ( message [ , options ] )`, step 2: it is created with an [[ErrorData]] slot). -/
def ErrO.Lawful {R : Type} (J : ErrO R) : Prop := ∀ m, J.isError (J.newError m)

/-! ## The machine with the world -/

/-- The runs that the extended machine has aborted: the events `abort` of its log
  (async.abort.rerun, sec-mergebatch step 2; sec-annex-d-async-row08-destroy). -/
def logAborts (st : St V) : List Rid :=
  st.log.filterMap (fun e => match e with
    | .abort r => some r
    | _ => none)

theorem mem_logAborts {st : St V} {x : Rid} : x ∈ logAborts st ↔ Ev.abort x ∈ st.log := by
  unfold logAborts
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hx⟩
    cases e <;> simp at hx
    subst hx; exact he
  · intro h; exact ⟨_, h, rfl⟩

/-- The evaluations of a state that requested their signal if their expression calls
  `getAbortSignal()` (sec-getabortsignal; sec-annex-d-async-row08-destroy): the started runs of the
  batches and of content that does not show yet, and the committed evaluation of each expression. -/
def liveEvals (A : App V) (st : St V) : List Rid :=
  (((st.bs.map (·.runs)).flatten ++ st.held).filter (fun r => !r.blk)).map (·.rid) ++
    (List.range A.nA).filterMap (fun j => (st.shown j).map (·.rid))

/-- The evaluations whose reaction an input from `f0` to `f` destroys (async.abort.destroy,
  sec-createasyncexpression step 3; sec-annex-d-async-row08-destroy): among the evaluations of
  `liveEvals` before and after the input and the withdrawn runs, those of expressions that call
  `getAbortSignal()` and are inside a failed boundary after the input, when the input destroys the
  expression (it was not inside a failed boundary before) or the evaluation is new (a run of an
  expression destroyed earlier, which the machine starts and withdraws in the same input). -/
def destroyedBy (A : App V) (P : FP V) (f0 f : ZSt V) : List Rid :=
  (liveEvals A f0.st ++ liveEvals A f.st ++ f.wd).filter (fun x =>
    A.sig x.expr && dz P.inB f.failed x.expr &&
      (!dz P.inB f0.failed x.expr || !decide (x ∈ liveEvals A f0.st ∨ x ∈ f0.wd)))

/-- The evaluations whose controller the runtime aborts after an input from `f0` to `f`
  (async.abort.rerun, async.abort.destroy; sec-annex-d-async-row08-destroy): the runs that the machine
  aborted, the committed evaluations that a run started by the input replaces, and the evaluations
  whose reaction the input destroys. -/
def yAborts (A : App V) (P : FP V) (f0 f : ZSt V) : List Rid :=
  logAborts f.st ++ cmtNew A f0.st f.st ++ destroyedBy A P f0 f

/-- The state (sec-annex-d-async-row08-destroy): the machine with failed boundaries, the world, the
  next handle of a user signal, the calls of `AbortSignal.any` (a ghost record, as in `DSt`), the
  evaluations whose controller the runtime has aborted, and the replaced committed evaluations
  (`cmtNew`) (ghost records). -/
structure YSt (V W : Type) where
  f : ZSt V
  w : W
  nxt : Nat
  anys : List (Nat × List (H Rid))
  ab : List Rid
  cm : List Rid

/-- An input (sec-annex-d-async-row08-destroy): an input of the machine with failed boundaries, or an
  operation of user code, as `DIn`. -/
inductive YIn (V R : Type) where
  | mach (e : Event V)
  | ctl
  | userAbort (n : Nat) (r : R)
  | userAny (hs : List (H Rid))

/-- One input (sec-annex-d-async-row08-destroy): the machine's input, after which the runtime aborts,
  with its reason, the controller of every evaluation of `yAborts` (a call on an aborted signal does
  nothing, DOM "signal abort" step 1); or an operation of user code on its own signals. -/
def ystep {W R : Type} (A : App V) (P : FP V) (D : Dom Rid W R) (rsn : R) (s : YSt V W) : YIn V R → YSt V W
  | .mach e =>
    let f := zstep A P s.f e
    let xs := yAborts A P s.f f
    { s with f := f, w := abortList D rsn s.w xs, ab := s.ab ++ xs, cm := s.cm ++ cmtNew A s.f.st f.st }
  | .ctl => { s with nxt := s.nxt + 1 }
  | .userAbort n r =>
    if n < s.nxt ∧ D.dependent s.w (.user n) = false then { s with w := D.abort s.w (.user n) r } else s
  | .userAny hs =>
    if argsOk s.nxt hs then
      { s with w := D.any s.w hs s.nxt, nxt := s.nxt + 1, anys := (s.nxt, hs) :: s.anys }
    else s

/-- Mounting, in a world without signals (sec-async-initial, sec-annex-d-async-row08-destroy). -/
def yinit {W R : Type} (A : App V) (P : FP V) (D : Dom Rid W R) (rsn : R) (w0 : W) : YSt V W :=
  let f := zinit A P
  let xs := logAborts f.st ++ destroyedBy A P ⟨init A, [], []⟩ f
  { f := f, w := abortList D rsn w0 xs, nxt := 0, anys := [], ab := xs, cm := [] }

/-- The reachable states (sec-annex-d-async-row08-destroy). -/
inductive YReach {W R : Type} (A : App V) (P : FP V) (D : Dom Rid W R) (rsn : R) (w0 : W) : YSt V W → Prop where
  | init : YReach A P D rsn w0 (yinit A P D rsn w0)
  | step {s : YSt V W} (i : YIn V R) : YReach A P D rsn w0 s → YReach A P D rsn w0 (ystep A P D rsn s i)

/-! ## Invariants -/

section Reach

variable {W R : Type} {A : App V} {P : FP V} {D : Dom Rid W R} {rsn : R} {w0 : W}

theorem fresh_wi_rid (hF : D.Fresh w0) : WI D rsn (fun _ => false) w0 0 [] where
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

/-- **The invariant of the world** (sec-annex-d-async-row08-destroy): the world satisfies `WI` for the
  evaluations of `ab`. -/
theorem yreach_wi (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s) :
    WI D rsn (fun x => decide (x ∈ s.ab)) s.w s.nxt s.anys := by
  induction h with
  | init =>
    have := wi_abortList (rsn := rsn) hL (logAborts (zinit A P).st ++ destroyedBy A P ⟨init A, [], []⟩ (zinit A P))
      (fresh_wi_rid (rsn := rsn) hF)
    exact wi_congr (fun y => by simp only [yinit, Bool.false_or]; exact decide_eq_decide.mpr Iff.rfl) this
  | step i _ ih =>
    rename_i s0 _
    cases i with
    | mach e =>
      have := wi_abortList (rsn := rsn) hL (yAborts A P s0.f (zstep A P s0.f e)) ih
      exact wi_congr (fun y => by simp [ystep]) this
    | ctl =>
      simp only [ystep]
      exact { ih with
        fresh := fun n hn => ih.fresh n (by omega)
        srcsLt := fun d n hm => Nat.lt_succ_of_lt (ih.srcsLt d n hm)
        anyLt := fun p hp => Nat.lt_succ_of_lt (ih.anyLt p hp)
        anyArgs := fun p hp n hn => Nat.lt_succ_of_lt (ih.anyArgs p hp n hn) }
    | userAbort n r =>
      simp only [ystep]
      split
      · rename_i hc
        have := wi_abort hL ih (.user n) r hc.2 (fun m e => by cases e; exact hc.1) (fun x e => by cases e)
        exact wi_congr (fun y => by simp) this
      · exact ih
    | userAny hs =>
      simp only [ystep]
      split
      · rename_i hc
        exact wi_any hL ih hs (argsOk_spec hc)
      · exact ih

theorem yreach_zreach {s : YSt V W} (h : YReach A P D rsn w0 s) : ZReach A P s.f := by
  induction h with
  | init => exact .init
  | step i _ ih =>
    cases i with
    | mach e => exact .step e ih
    | ctl => exact ih
    | userAbort n r => simp only [ystep]; split <;> exact ih
    | userAny hs => simp only [ystep]; split <;> exact ih

theorem zstep_log {A : App V} (hA : A.WF) {P : FP V} {f : ZSt V} (h : ZReach A P f) (e : Event V) :
    ∃ ext, (zstep A P f e).st.log = f.st.log ++ ext := by
  have hf := (follows_step A f.st e).trans (post_spec hA P f (.step e (zreach_reach hA h))).follows
  exact hf.1.imp (fun _ h => h.1)

/-- What the runtime has aborted (sec-annex-d-async-row08-destroy): every evaluation of `ab` is a run
  that the extended machine aborted, a replaced committed evaluation, or an evaluation of a destroyed
  expression that calls `getAbortSignal()`; every run that the machine aborted, every replaced
  committed evaluation, and every current evaluation and withdrawn run of a destroyed expression that
  calls `getAbortSignal()` is in `ab`. -/
structure AbInv (A : App V) (P : FP V) (s : YSt V W) : Prop where
  sound : ∀ x ∈ s.ab, Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm ∨ (A.sig x.expr = true ∧ dz P.inB s.f.failed x.expr = true)
  log : ∀ x, Ev.abort x ∈ s.f.st.log → x ∈ s.ab
  cmt : ∀ x ∈ s.cm, x ∈ s.ab
  destroyed : ∀ x, x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd → A.sig x.expr = true → dz P.inB s.f.failed x.expr = true →
    x ∈ s.ab

theorem mem_destroyedBy {f0 f : ZSt V} {x : Rid} :
    x ∈ destroyedBy A P f0 f ↔ (x ∈ liveEvals A f0.st ∨ x ∈ liveEvals A f.st ∨ x ∈ f.wd) ∧ A.sig x.expr = true ∧
      dz P.inB f.failed x.expr = true ∧
      (dz P.inB f0.failed x.expr = false ∨ ¬ (x ∈ liveEvals A f0.st ∨ x ∈ f0.wd)) := by
  unfold destroyedBy
  rw [List.mem_filter]
  simp only [List.mem_append, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, or_assoc]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, ⟨h2, h3⟩, h4⟩

/-- **The invariant of the aborts** (async.abort.rerun, async.abort.destroy;
  sec-annex-d-async-row08-destroy), by induction over the reachable states: an evaluation of an
  expression destroyed by an earlier input that is still current, or withdrawn, was aborted by that
  input or, if it is newer, by the input that created it; failed boundaries stay failed
  (`zstep_failed_mono`) and the log only grows (`zstep_log`). -/
theorem yreach_ab (hA : A.WF) {s : YSt V W} (h : YReach A P D rsn w0 s) : AbInv A P s := by
  induction h with
  | init =>
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => (by cases hx), fun x hx hs hd => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl (mem_logAborts.1 hx)
      · obtain ⟨_, h2, h3, _⟩ := mem_destroyedBy.1 hx
        exact .inr (.inr ⟨h2, h3⟩)
    · exact List.mem_append_left _ (mem_logAborts.2 hx)
    · refine List.mem_append_right _ (mem_destroyedBy.2 ⟨?_, hs, hd, .inl (by simp [dz])⟩)
      rcases hx with hx | hx
      · exact .inr (.inl hx)
      · exact .inr (.inr hx)
  | step i hr ih =>
    rename_i s0
    cases i with
    | mach e =>
      have hz := yreach_zreach hr
      obtain ⟨ext, hl⟩ := zstep_log hA hz e
      have hm := zstep_failed_mono hA hz e
      have hab : ∀ x ∈ yAborts A P s0.f (zstep A P s0.f e),
          x ∈ s0.ab ++ yAborts A P s0.f (zstep A P s0.f e) := fun x hx => List.mem_append_right _ hx
      dsimp only [ystep]
      refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hs hd => ?_⟩
      · rcases List.mem_append.1 hx with hx | hx
        · rcases ih.sound x hx with h1 | h1 | ⟨h1, h2⟩
          · exact .inl (by rw [hl]; exact List.mem_append_left _ h1)
          · exact .inr (.inl (List.mem_append_left _ h1))
          · exact .inr (.inr ⟨h1, dz_mono hm h2⟩)
        · rcases List.mem_append.1 hx with hx | hx
          · rcases List.mem_append.1 hx with hx | hx
            · exact .inl (mem_logAborts.1 hx)
            · exact .inr (.inl (List.mem_append_right _ hx))
          · obtain ⟨_, h2, h3, _⟩ := mem_destroyedBy.1 hx
            exact .inr (.inr ⟨h2, h3⟩)
      · exact hab x (List.mem_append_left _ (List.mem_append_left _ (mem_logAborts.2 hx)))
      · rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_left _ (ih.cmt x hx)
        · exact hab x (List.mem_append_left _ (List.mem_append_right _ hx))
      · by_cases hold : (x ∈ liveEvals A s0.f.st ∨ x ∈ s0.f.wd) ∧ dz P.inB s0.f.failed x.expr = true
        · exact List.mem_append_left _ (ih.destroyed x hold.1 hs hold.2)
        · refine hab x (List.mem_append_right _ (mem_destroyedBy.2 ⟨?_, hs, hd, ?_⟩))
          · rcases hx with hx | hx
            · exact .inr (.inl hx)
            · exact .inr (.inr hx)
          · cases h0 : dz P.inB s0.f.failed x.expr
            · exact .inl rfl
            · exact .inr (fun h' => hold ⟨h', h0⟩)
    | ctl => exact ⟨ih.sound, ih.log, ih.cmt, ih.destroyed⟩
    | userAbort n r => simp only [ystep]; split <;> exact ⟨ih.sound, ih.log, ih.cmt, ih.destroyed⟩
    | userAny hs => simp only [ystep]; split <;> exact ⟨ih.sound, ih.log, ih.cmt, ih.destroyed⟩

/-! ## Theorems -/

/-- **The signal of an evaluation** (async.abort.rerun, async.abort.destroy;
  sec-annex-d-async-row08-destroy): in every reachable state, for every world that satisfies the laws
  of the DOM Standard, the signal that `getAbortSignal()` returned for run `x` is aborted exactly when
  the runtime has aborted it, with the runtime's reason, and its abort steps have run once if it is
  aborted and never otherwise, whatever user code does with other signals. -/
theorem row08_destroy_signal (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (x : Rid) :
    D.aborted s.w (.spec x) = decide (x ∈ s.ab) ∧
    D.reason s.w (.spec x) = (if x ∈ s.ab then some rsn else none) ∧
    D.fired s.w (.spec x) = (if x ∈ s.ab then 1 else 0) := by
  have I := yreach_wi hL hF h
  have hr := I.specReason x
  have hf := I.specFired x
  simp only [decide_eq_true_eq] at hr hf
  refine ⟨?_, hr, hf⟩
  simp only [Dom.aborted, hr]
  by_cases hx : x ∈ s.ab <;> simp [hx]

/-- **Destroyed reactions have their signals aborted** (async.abort.destroy, async.error.boundary;
  sec-annex-d-async-row08-destroy): in every reachable state, every current evaluation of an
  expression that calls `getAbortSignal()` and is inside a failed boundary has an aborted signal with
  the runtime's reason: its started runs, of batches and of content that does not show yet, its
  committed evaluation, and every withdrawn run, although the runtime aborts only at the input that
  destroys the expression and at the input that creates a later run. -/
theorem row08_destroy_abort (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (x : Rid) (hx : x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd) (hs : A.sig x.expr = true)
    (hd : dz P.inB s.f.failed x.expr = true) :
    D.aborted s.w (.spec x) = true ∧ D.reason s.w (.spec x) = some rsn := by
  have hab := (yreach_ab hA h).destroyed x hx hs hd
  obtain ⟨h1, h2, _⟩ := row08_destroy_signal hL hF h x
  exact ⟨by rw [h1]; simp [hab], by rw [h2]; simp [hab]⟩

/-- **Every withdrawn run that requested a signal has it aborted** (async.abort.destroy,
  async.pending.destroyed-work; sec-annex-d-async-row08-destroy). -/
theorem row08_destroy_withdrawn (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W}
    (h : YReach A P D rsn w0 s) (x : Rid) (hx : x ∈ s.f.wd) (hs : A.sig x.expr = true) :
    D.aborted s.w (.spec x) = true ∧ D.reason s.w (.spec x) = some rsn :=
  row08_destroy_abort hA hL hF h x (.inr hx) hs ((zreach_inv hA (yreach_zreach h)).wd x hx)

/-- **Nothing else is aborted** (async.abort.rerun, async.abort.destroy;
  sec-annex-d-async-row08-destroy): in every reachable state, the signal of run `x` is aborted only if
  the extended machine aborted the run, a run started by an input replaced it as the committed
  evaluation, or the run's expression calls `getAbortSignal()` and is inside a failed boundary; for an
  expression that is not destroyed, the signal is aborted exactly in the first two cases. -/
theorem row08_destroy_only (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (x : Rid) :
    (D.aborted s.w (.spec x) = true →
      Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm ∨ (A.sig x.expr = true ∧ dz P.inB s.f.failed x.expr = true)) ∧
    (dz P.inB s.f.failed x.expr = false →
      (D.aborted s.w (.spec x) = true ↔ Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm)) := by
  have J := yreach_ab hA h
  have h1 := (row08_destroy_signal hL hF h x).1
  have so : D.aborted s.w (.spec x) = true →
      Ev.abort x ∈ s.f.st.log ∨ x ∈ s.cm ∨ (A.sig x.expr = true ∧ dz P.inB s.f.failed x.expr = true) := by
    intro ha; rw [h1] at ha; exact J.sound x (of_decide_eq_true ha)
  refine ⟨so, fun hd => ⟨fun ha => ?_, fun hl => ?_⟩⟩
  · rcases so ha with h2 | h2 | ⟨_, h2⟩
    · exact .inl h2
    · exact .inr h2
    · rw [hd] at h2; cases h2
  · rw [h1]
    rcases hl with hl | hl
    · simp [J.log x hl]
    · simp [J.cmt x hl]

/-- **User code observes only the runtime's reason** (async.abort.reason, sec-getabortsignal; DOM
  Standard `AbortSignal.any`, `throwIfAborted()`; sec-annex-d-async-row08-destroy): in every reachable
  state, for every world that satisfies the laws of the DOM Standard, whatever user code does with
  its own signals, every reason that user code observes through the signal of an evaluation, through
  its `throwIfAborted()`, or through a signal made with `AbortSignal.any` from signals of evaluations
  only, is the runtime's reason `rsn`. -/
theorem row08_destroy_reason (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s) :
    (∀ x r, D.reason s.w (.spec x) = some r → r = rsn ∧ D.throwIfAborted s.w (.spec x) = .error rsn) ∧
    (∀ n hs, (n, hs) ∈ s.anys → (∀ g ∈ hs, ∃ x, g = H.spec x) → ∀ r, D.reason s.w (.user n) = some r → r = rsn) := by
  have I := yreach_wi hL hF h
  refine ⟨fun x r hx => ?_, fun n hs hp hsp r hr => ?_⟩
  · have hr := I.specReason x
    rw [hx] at hr
    split at hr
    · cases hr; exact ⟨rfl, by simp [Dom.throwIfAborted, hx]⟩
    · cases hr
  · have hc : ∀ g ∈ hs, D.dependent s.w g = false := by
      intro g hg; obtain ⟨x, rfl⟩ := hsp g hg; exact I.specDep x
    obtain ⟨g, hg, hgr⟩ := I.anyReason _ hp hc r hr
    obtain ⟨x, rfl⟩ := hsp g hg
    rw [I.specReason x] at hgr
    split at hgr
    · cases hgr; rfl
    · cases hgr

/-- **The reason is an `Error` when the runtime creates it with `new Error`** (async.abort.reason;
  sec-annex-d-async-row08-destroy): `row08_destroy_reason` with the runtime's choice of reason
  transcribed: when `rsn` is the value of `new Error(msg)`, for every ECMAScript that satisfies the
  law of `Error`, every reason observed as in `row08_destroy_reason` is an `Error` object. That the
  runtime makes this choice is the requirement itself, not a consequence of the machine. -/
theorem row08_destroy_reason_error (hL : D.Lawful) (hF : D.Fresh w0) {J : ErrO R} (hJ : J.Lawful)
    {msg : String} {s : YSt V W} (h : YReach A P D (J.newError msg) w0 s) :
    (∀ x, D.aborted s.w (.spec x) = true →
      ∃ r, D.reason s.w (.spec x) = some r ∧ D.throwIfAborted s.w (.spec x) = .error r ∧ J.isError r) ∧
    (∀ n hs, (n, hs) ∈ s.anys → (∀ g ∈ hs, ∃ x, g = H.spec x) → ∀ r, D.reason s.w (.user n) = some r → J.isError r) := by
  obtain ⟨h1, h2⟩ := row08_destroy_reason hL hF h
  refine ⟨fun x hx => ?_, fun n hs hp hsp r hr => (h2 n hs hp hsp r hr) ▸ hJ msg⟩
  simp only [Dom.aborted] at hx
  cases hr : D.reason s.w (.spec x) with
  | none => rw [hr] at hx; cases hx
  | some r =>
    obtain ⟨rfl, ht⟩ := h1 x r hr
    exact ⟨_, rfl, ht, hJ msg⟩

/-- **A dependent signal follows a destroyed evaluation** (async.abort.destroy; DOM Standard
  `AbortSignal.any`; sec-annex-d-async-row08-destroy): in every reachable state, a signal that user
  code made with `AbortSignal.any(hs)` from signals that are not dependent, among them the signal of
  an evaluation of a destroyed expression that calls `getAbortSignal()`, is aborted. -/
theorem row08_destroy_any (hA : A.WF) (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    {n : Nat} {hs : List (H Rid)} (hp : (n, hs) ∈ s.anys) (hc : ∀ g ∈ hs, D.dependent s.w g = false)
    {x : Rid} (hx : H.spec x ∈ hs) (hm : x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd) (hs' : A.sig x.expr = true)
    (hd : dz P.inB s.f.failed x.expr = true) :
    D.aborted s.w (.user n) = true := by
  have I := yreach_wi hL hF h
  have hab := (yreach_ab hA h).destroyed x hm hs' hd
  simp only [Dom.aborted]
  cases hn : D.reason s.w (.user n) with
  | some _ => rfl
  | none =>
    have h1 := (I.anyLive _ hp hc hn).1 _ hx
    have h2 := I.specReason x
    rw [h1] at h2
    simp [hab] at h2

/-- **User code changes neither the machine nor the signals of evaluations**
  (sec-getabortsignal; sec-annex-d-async-row08-destroy). -/
theorem row08_destroy_user_frame (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A P D rsn w0 s)
    (i : YIn V R) (hi : ∀ e, i ≠ .mach e) (x : Rid) :
    (ystep A P D rsn s i).f = s.f ∧ D.reason (ystep A P D rsn s i).w (.spec x) = D.reason s.w (.spec x) := by
  have I := yreach_wi hL hF h
  have I' := yreach_wi hL hF (.step i h)
  have ho : (ystep A P D rsn s i).f = s.f ∧ (ystep A P D rsn s i).ab = s.ab := by
    cases i with
    | mach e => exact absurd rfl (hi e)
    | ctl => exact ⟨rfl, rfl⟩
    | userAbort n r => simp only [ystep]; split <;> exact ⟨rfl, rfl⟩
    | userAny hs => simp only [ystep]; split <;> exact ⟨rfl, rfl⟩
  refine ⟨ho.1, ?_⟩
  rw [I'.specReason x, I.specReason x, ho.2]

/-- **The signals of the content of a failed boundary of the template are aborted**
  (async.abort.destroy, svelte-boundary.remove-content, svelte-boundary.nested;
  sec-annex-d-async-row08-destroy): with the parameters of the template (`nestFP`), in every reachable
  state, for every failed boundary `B` other than the root, which handles errors, every current
  evaluation and every withdrawn run of an expression that calls `getAbortSignal()` and whose nearest
  boundary `B` encloses has an aborted signal with the runtime's reason. -/
theorem row08_destroy_nest {bpar : Nat → Nat} {isRej : V → Bool} {hnd : Nat → Bool} (hA : A.WF) (hN : NestWF A bpar)
    (hL : D.Lawful) (hF : D.Fresh w0) {s : YSt V W} (h : YReach A (nestFP A isRej bpar hnd) D rsn w0 s)
    {B : Nat} (hB : B ∈ s.f.failed) (h0 : B ≠ 0) (x : Rid) (hx : x ∈ liveEvals A s.f.st ∨ x ∈ s.f.wd)
    (hs : A.sig x.expr = true) (hBx : BAnc bpar B (A.nb x.expr)) :
    hnd B = true ∧ D.aborted s.w (.spec x) = true ∧ D.reason s.w (.spec x) = some rsn := by
  obtain ⟨_, _, _, hh, _⟩ := row08_nest_failed hA hN (yreach_zreach h) hB
  have hd : dz (nestFP A isRej bpar hnd).inB s.f.failed x.expr = true :=
    (hidB_iff hN.bpar_lt).2 ⟨B, hB, h0, hBx⟩
  exact ⟨hh h0, row08_destroy_abort hA hL hF h x hx hs hd⟩

end Reach

end SvelteAsync.Full.Row08
