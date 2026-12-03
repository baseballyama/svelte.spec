/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): the
  `AbortSignal` object of an evaluation and the errors of `getAbortSignal()`
  (sec-getabortsignal, async.abort.outside-reaction, async.abort.after-await,
  sec-annex-d-async-ext-signal).

  The signal of an evaluation is an `AbortSignal` (DOM Standard) whose `aborted` attribute is
  decided by the signals of the specification over the machine (`ExtSpec.lean`, `OSt`): it is
  aborted once the specification has aborted it. `GetAbortSignal` is modelled on evaluations
  written as programs (`EProg`) that call `getAbortSignal()`, await, and call async functions whose
  own awaits resume outside the reaction; the theorems hold for every program and every awaited
  value. An error of `getAbortSignal()` is an error of the expression: its outcome is a rejection,
  which reaches the boundary of the expression as `ExtError.lean` states. The `AbortSignal`
  interface itself (events, `reason`, `throwIfAborted`) is the DOM Standard's and is not modelled:
  the abort reason (async.abort.reason) is not part of the model.
-/
import SvelteAsync.ExtSpec
import SvelteAsync.ExtError

namespace SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The signal of an evaluation -/

/-- The `AbortSignal` of the evaluation `x` (sec-getabortsignal, step 5): the evaluation it is tied
  to and the value of its `aborted` attribute. (sec-annex-d-async-ext-signal) -/
structure Signal where
  eval : Rid
  aborted : Bool
  deriving DecidableEq, Repr

/-- The signal of evaluation `x` in state `s`: aborted once the specification has aborted it, as an
  evaluation that the machine replaced (`s.g.1`) or as a committed evaluation replaced by a run that
  started (`s.cmt`) (async.abort.rerun, sec-annex-d-async-ext-spec, sec-annex-d-async-ext-signal). -/
def signalOf (s : OSt V) (x : Rid) : Signal := ⟨x, decide (x ∈ s.g.1 ∨ x ∈ s.cmt)⟩

theorem relJ_mono (start : Run V → Bool) (bid j : Nat) (rs : List (Run V)) (new : List Rid) (g : Sg) :
    ∀ x ∈ g.1, x ∈ (relJ start bid j rs new g).1 := by
  intro x hx
  unfold relJ
  simp only
  split
  · split
    · exact List.mem_append_left _ hx
    · exact hx
  · exact hx

theorem revalBS_mono_fold (A : App V) (st : St V) (b : Batch V) :
    ∀ (l : List Nat) (acc : (Batch V × List Ev) × Sg), ∀ x ∈ acc.2.1,
      x ∈ (l.foldl (fun acc j =>
        let p := revalJ A st (view A st b) (ownView A st b) acc.1.1 j
        ((p.1, acc.1.2 ++ p.2), relJ (specStarted A st p.1) b.id j p.1.runs (abortsOf p.2) acc.2)) acc).2.1
  | [], _, _, hx => hx
  | j :: l, acc, x, hx => by
    simp only [List.foldl]
    exact revalBS_mono_fold A st b l _ x (relJ_mono _ _ _ _ _ _ x hx)

theorem revalHS_mono_fold (A : App V) (st : St V) :
    ∀ (l : List Nat) (acc : (List (Run V) × Nat × List Ev) × Sg), ∀ x ∈ acc.2.1,
      x ∈ (l.foldl (fun acc j =>
        let p := revalHJ A st acc.1 j
        (p, relJ (fun r => !r.blk || heldStart A st acc.1.1 j) 0 j p.1 (abortsOf (p.2.2.drop acc.1.2.2.length)) acc.2)) acc).2.1
  | [], _, _, hx => hx
  | j :: l, acc, x, hx => by
    simp only [List.foldl]
    exact revalHS_mono_fold A st l _ x (relJ_mono _ _ _ _ _ _ x hx)

theorem revalBS_all_mono (A : App V) (st : St V) : ∀ (bs : List (Batch V)) (g : Sg), ∀ x ∈ g.1,
    x ∈ (bs.foldl (fun g b => (revalBS A st b g).2) g).1
  | [], _, _, hx => hx
  | b :: bs, g, x, hx => by
    simp only [List.foldl]
    exact revalBS_all_mono A st bs _ x (revalBS_mono_fold A st b _ ((b, []), g) x hx)

theorem sigAll_mono (A : App V) (st : St V) (g : Sg) : ∀ x ∈ g.1, x ∈ (sigAll A st g).1 :=
  fun x hx => revalHS_mono_fold A st _ _ x (revalBS_all_mono A st st.bs g x hx)

theorem advanceS_mono (A : App V) {s s' : St V × Sg} (he : advanceS A s = some s') : ∀ x ∈ s.2.1, x ∈ s'.2.1 := by
  intro x hx
  unfold advanceS at he
  split at he
  · cases he
    exact sigAll_mono A _ _ x (List.mem_append_left _ hx)
  · split at he
    · cases he
      split
      · exact sigAll_mono A _ _ x (List.mem_append_left _ hx)
      · exact sigAll_mono A _ _ x hx
    · split at he
      · cases he
        exact sigAll_mono A _ _ x hx
      · cases he

theorem stabS_mono (A : App V) : ∀ (n : Nat) (s : St V × Sg), ∀ x ∈ s.2.1, x ∈ (stabS A n s).2.1
  | 0, _, _, hx => hx
  | n + 1, s, x, hx => by
    simp only [stabS]
    cases he : advanceS A s with
    | none => exact hx
    | some s' => exact stabS_mono A n s' x (advanceS_mono A he x hx)

/-- **A signal stays aborted** (sec-getabortsignal: the controller is aborted once): once the
  specification has aborted the signal of an evaluation, it is aborted after every later input. -/
theorem ext_signal_sticky (A : App V) (s : OSt V) (e : OEvent V) (x : Rid)
    (h : (signalOf s x).aborted = true) : (signalOf (ostep A s e) x).aborted = true := by
  simp only [signalOf, decide_eq_true_eq] at h ⊢
  cases e with
  | input e =>
    rcases h with h | h
    · exact .inl (stabS_mono A _ _ x (sigAll_mono A _ _ x h))
    · exact .inr (List.mem_append_left _ h)
  | settleCur _ _ => exact h

/-- **The signal of a current evaluation is not aborted as a replaced run** (async.abort.rerun): in
  every reachable state, the signal of a run of an open batch or of a held run is not among the
  evaluations that the specification aborted as replaced runs (`s.g.1`); the aborts of committed
  evaluations (`s.cmt`) name evaluations that are not current when they are aborted
  (`ext_spec_abort_committed`). -/
theorem ext_signal_current {A : App V} (hA : A.WF) {s : OSt V} (h : OReach A s) {r : Run V} (hc : Cur s.st r) :
    r.rid ∉ s.g.1 :=
  (ext_spec_not_current hA h hc).1

/-! ## GetAbortSignal -/

/-- An evaluation of a reaction, as far as `getAbortSignal()` is concerned (sec-getabortsignal): it
  returns a value, calls `getAbortSignal()` and continues with the signal, suspends at an `await` of
  its own and continues with the awaited value, or calls an async function (`call f c`) and awaits
  its result. The awaits of a called function are not those of the reaction: when the function
  resumes after one of them, no reaction is active. JavaScript is not modelled: the continuations
  are arbitrary functions. (sec-annex-d-async-ext-signal) -/
inductive EProg (V : Type) where
  | ret (v : V)
  | getSig (k : Rid → EProg V)
  | await (c : V → EProg V)
  | call (f : EProg V) (c : V → EProg V)

/-- GetAbortSignal() (sec-getabortsignal) when the evaluation `ctx` of the active reaction is
  running (`none` when no reaction is active), `sync` telling whether it has not been resumed after
  a suspending await (steps 2 and 3). The signal returned is the one of the current evaluation
  (steps 4 and 5: the controller is created once per evaluation). -/
def getAbortSignal (ctx : Option Rid) (sync : Bool) : Except String Rid :=
  match ctx with
  | none => .error "get_abort_signal_outside_reaction"
  | some x => if sync then .ok x else .error "get_abort_signal_after_await"

/-- Running an evaluation (sec-getabortsignal): the signals that its calls of `getAbortSignal()`
  returned and its result, or the error code of the call that threw, which rejects the evaluation.
  `own` tells whether the code is the expression's own (its awaits resume in the reaction) or the
  body of a called async function (its awaits resume with no active reaction); `aw` is the value of
  every awaited promise, and every theorem holds for every `aw`. (sec-annex-d-async-ext-signal) -/
def EProg.run (aw : V) : Option Rid → Bool → Bool → EProg V → Except String (List Rid × V)
  | _, _, _, .ret v => .ok ([], v)
  | ctx, sync, own, .getSig k =>
    match getAbortSignal ctx sync with
    | .error e => .error e
    | .ok x =>
      match EProg.run aw ctx sync own (k x) with
      | .error e => .error e
      | .ok (l, v) => .ok (x :: l, v)
  | ctx, _, own, .await c => EProg.run aw (if own then ctx else none) false own (c aw)
  | ctx, sync, own, .call f c =>
    match EProg.run aw ctx sync false f with
    | .error e => .error e
    | .ok (l, v) =>
      match EProg.run aw (if own then ctx else none) false own (c v) with
      | .error e => .error e
      | .ok (l', v') => .ok (l ++ l', v')

/-- The result of evaluating the expression of the evaluation `x` (sec-getabortsignal,
  sec-createasyncexpression step 2.b): its code runs with `x` as the active reaction, in the
  synchronous part. (sec-annex-d-async-ext-signal) -/
def EProg.eval (aw : V) (x : Rid) (p : EProg V) : Except String (List Rid × V) := p.run aw (some x) true true

/-- Every signal that the calls of `getAbortSignal()` return is the signal of the evaluation
  (sec-getabortsignal steps 4 and 5). -/
theorem run_signals (aw : V) (x : Rid) : ∀ (p : EProg V) (ctx : Option Rid) (sync own : Bool),
    (ctx = some x ∨ ctx = none) → ∀ l v, p.run aw ctx sync own = .ok (l, v) → ∀ y ∈ l, y = x
  | .ret _, _, _, _, _, l, v, h => by
    simp only [EProg.run, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | .getSig k, ctx, sync, own, hc, l, v, h => by
    simp only [EProg.run] at h
    cases hg : getAbortSignal ctx sync with
    | error e => rw [hg] at h; cases h
    | ok y =>
      rw [hg] at h
      simp only at h
      have hy : y = x := by
        rcases hc with rfl | rfl
        · simp only [getAbortSignal] at hg
          split at hg <;> cases hg
          rfl
        · simp [getAbortSignal] at hg
      cases hr : EProg.run aw ctx sync own (k y) with
      | error e => rw [hr] at h; cases h
      | ok p =>
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hy
        · exact run_signals aw x (k y) ctx sync own hc p.1 p.2 hr z hz
  | .await c, ctx, _, own, hc, l, v, h => by
    simp only [EProg.run] at h
    refine run_signals aw x (c aw) _ false own ?_ l v h
    split
    · exact hc
    · exact .inr rfl
  | .call f c, ctx, sync, own, hc, l, v, h => by
    simp only [EProg.run] at h
    cases hf : EProg.run aw ctx sync false f with
    | error e => rw [hf] at h; cases h
    | ok p =>
      rw [hf] at h
      simp only at h
      cases hr : EProg.run aw (if own then ctx else none) false own (c p.2) with
      | error e => rw [hr] at h; cases h
      | ok q =>
        rw [hr] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        intro z hz
        rcases List.mem_append.1 hz with hz | hz
        · exact run_signals aw x f ctx sync false hc p.1 p.2 hf z hz
        · refine run_signals aw x (c p.2) _ false own ?_ q.1 q.2 hr z hz
          split
          · exact hc
          · exact .inr rfl

/-- With no active reaction, the evaluation does not depend on whether it runs synchronously or in
  the expression's own code (sec-getabortsignal step 2). -/
theorem run_none (aw : V) : ∀ (p : EProg V) (sync own : Bool), p.run aw none sync own = p.run aw none false false
  | .ret _, _, _ => rfl
  | .getSig _, _, _ => by simp [EProg.run, getAbortSignal]
  | .await c, sync, own => by
    simp only [EProg.run, ite_self]
    exact run_none aw (c aw) false own
  | .call f c, sync, own => by
    simp only [EProg.run, ite_self]
    rw [run_none aw f sync false]
    cases f.run aw none false false with
    | error e => rfl
    | ok p => simp only; rw [run_none aw (c p.2) false own]

/-- The program calls `getAbortSignal()` on its executed path, for the awaited value `aw`
  (sec-annex-d-async-ext-signal). -/
def EProg.Calls (aw : V) : EProg V → Prop
  | .ret _ => False
  | .getSig _ => True
  | .await c => EProg.Calls aw (c aw)
  | .call f c => EProg.Calls aw f ∨ ∀ l v, f.run aw none false false = .ok (l, v) → EProg.Calls aw (c v)

/-- **`getAbortSignal()` outside a reaction** (async.abort.outside-reaction, sec-getabortsignal step 2):
  when no reaction is active, code that calls `getAbortSignal()` throws
  `get_abort_signal_outside_reaction`; code that does not call it is not affected. -/
theorem ext_get_abort_signal_outside (aw : V) : ∀ (p : EProg V) (sync own : Bool),
    (p.Calls aw → p.run aw none sync own = .error "get_abort_signal_outside_reaction") ∧
    (¬ p.Calls aw → ∃ v, p.run aw none sync own = .ok ([], v))
  | .ret v, _, _ => ⟨fun h => absurd h id, fun _ => ⟨v, rfl⟩⟩
  | .getSig _, _, _ => ⟨fun _ => by simp [EProg.run, getAbortSignal], fun h => absurd trivial h⟩
  | .await c, sync, own => by
    have ih := ext_get_abort_signal_outside aw (c aw) false own
    simp only [EProg.run, EProg.Calls, ite_self]
    exact ih
  | .call f c, sync, own => by
    rw [run_none aw (.call f c) sync own]
    have ihf := ext_get_abort_signal_outside aw f false false
    simp only [EProg.run, EProg.Calls, ite_self]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_cases hf : f.Calls aw
      · rw [ihf.1 hf]
      · obtain ⟨v, hv⟩ := ihf.2 hf
        rw [hv]
        rcases h with h | h
        · exact absurd h hf
        · simp only
          rw [(ext_get_abort_signal_outside aw (c v) false false).1 (h [] v hv)]
    · have hf : ¬ f.Calls aw := fun h' => h (.inl h')
      obtain ⟨v, hv⟩ := ihf.2 hf
      rw [hv]
      have hc : ¬ (c v).Calls aw := fun h' => h (.inr (fun l v' hlv => by
        rw [hv] at hlv
        simp only [Except.ok.injEq, Prod.mk.injEq] at hlv
        rw [← hlv.2]; exact h'))
      obtain ⟨v', hv'⟩ := (ext_get_abort_signal_outside aw (c v) false false).2 hc
      simp only
      rw [hv']
      exact ⟨v', rfl⟩

/-- **The signal is the evaluation's own** (sec-getabortsignal steps 4 and 5): every call of
  `getAbortSignal()` that returns, in the evaluation `x`, returns the signal of `x`, for every
  program and every awaited value. -/
theorem ext_get_abort_signal_own (aw : V) (x : Rid) (p : EProg V) {l : List Rid} {v : V}
    (h : p.eval aw x = .ok (l, v)) : ∀ y ∈ l, y = x :=
  run_signals aw x p _ _ _ (.inl rfl) l v h

/-- **`getAbortSignal()` after an await of the expression** (async.abort.after-await, sec-getabortsignal
  step 3): in the evaluation `x`, once the expression has been resumed after one of its own
  awaits, the reaction is active again but not running synchronously, and a call throws
  `get_abort_signal_after_await`. Before any await, the call returns the signal of `x`. -/
theorem ext_get_abort_signal_after_await (aw : V) (x : Rid) (c : V → EProg V) (k : Rid → EProg V)
    (hc : c aw = .getSig k) : (EProg.await c).eval aw x = .error "get_abort_signal_after_await" ∧
      (EProg.getSig k).eval aw x = (((k x).eval aw x).map (fun p => (x :: p.1, p.2))) := by
  refine ⟨by simp [EProg.eval, EProg.run, hc, getAbortSignal], ?_⟩
  simp only [EProg.eval, EProg.run, getAbortSignal, ↓reduceIte]
  cases (k x).run aw (some x) true true <;> rfl

/-- **`getAbortSignal()` in a called async function** (async.abort.outside-reaction,
  sec-getabortsignal step 2): when the expression awaits an async function `f` that suspends at an
  await of its own, the rest of `f` runs with no active reaction, so a call of `getAbortSignal()`
  there throws `get_abort_signal_outside_reaction` (not `get_abort_signal_after_await`), and that
  error rejects the evaluation. -/
theorem ext_get_abort_signal_nested (aw : V) (x : Rid) (sync own : Bool) (g : V → EProg V) (c : V → EProg V)
    (hg : (g aw).Calls aw) :
    (EProg.call (.await g) c).run aw (some x) sync own = .error "get_abort_signal_outside_reaction" := by
  simp only [EProg.run, Bool.false_eq_true, ↓reduceIte]
  rw [(ext_get_abort_signal_outside aw (g aw) false false).1 hg]

/-- The outcome of an evaluation (sec-createasyncexpression step 2.f): its value, or the rejection
  `rej e` for the error code `e` of `getAbortSignal()` (async.abort.after-await: "the error is handled
  like any other error of the expression"). (sec-annex-d-async-ext-signal) -/
def EProg.outcome (rej : String → V) (r : Except String (List Rid × V)) : V :=
  match r with
  | .ok p => p.2
  | .error e => rej e

/-- **An error of `getAbortSignal()` reaches the boundary like any other error of the expression**
  (async.abort.after-await, async.error.boundary): when the outcome of an evaluation that threw is
  a rejection (`isRej (rej e)`), and it is the committed outcome of its expression, the boundary
  that handles the errors of the expression is failed. -/
theorem ext_get_abort_signal_error {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V}
    (h : FReach A isRej eb f) (rej : String → V) (hrej : ∀ e, isRej (rej e) = true) {j : Nat} (hj : j < A.nA)
    {c : Shown V} (hc : f.st.shown j = some c) (aw : V) (p : EProg V) {e : String}
    (he : p.eval aw c.rid = .error e) (hv : c.val = EProg.outcome rej (p.eval aw c.rid)) : eb j ∈ f.failed := by
  apply ext_fail_commit h hj hc
  rw [hv, he]
  exact hrej e

end SvelteAsync.Full
