/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): rejections
  and the error boundaries they reach (async.error.boundary, async.abort.discard-outcome,
  sec-annex-d-async-ext-error).

  The machine of `Full*.lean` is generic in the type `V` of outcomes, so a rejection is an outcome
  like a fulfillment: `isRej v` tells that the outcome `v` is a rejection. The boundary that handles
  the errors of an expression is a parameter (`eb`). `failNow` is the set of boundaries whose
  expressions have a rejection as committed outcome in a state; the *failed* state of a boundary
  (`FSt`, `fstep`) is entered when a rejection is committed and is kept afterwards, whatever is
  committed later: the boundary shows its `failed` snippet in place of its content
  (async.error.boundary). The theorems prove when a boundary fails: exactly when a rejection of its
  expressions is committed, with the commit of its batch or the reveal of its unit, never for an
  obsolete or aborted run, and always from a run whose request read the real world. What the failed
  boundary then shows, the destruction of its content and the withdrawal of the work in it
  (async.pending.destroyed-work) are not modelled: the machine keeps evaluating the content.
-/
import SvelteAsync.ExtAbort

namespace SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Boundary `B` handles a rejection: the committed outcome of an async expression or async derived
  whose nearest boundary that handles errors is `B` (`eb`) is a rejection (`isRej`)
  (async.error.boundary, sec-svelte-boundary; sec-annex-d-async-ext-error). -/
def failedB (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (st : St V) (B : Nat) : Bool :=
  (List.range A.nA).any (fun j => decide (eb j = B) &&
    match st.shown j with
    | some c => isRej c.val
    | none => false)

/-- **A rejection reaches its boundary only with the commit of its batch** (async.error.boundary,
  async.batch.wait, async.batch.atomic): an input that commits no batch and reveals no unit changes
  no boundary's failure; the rejection of a run of a batch is handled when the batch is committed,
  with its other changes, not when the promise rejects. -/
theorem ext_error_waits (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (st : St V) (e : Event V) :
    ∃ ext, (step A st e).log = st.log ++ ext ∧ ((∀ ids, Ev.commit ids ∉ ext) → (∀ B, Ev.reveal B ∉ ext) →
      ∀ B, failedB A isRej eb (step A st e) B = failedB A isRej eb st B) := by
  obtain ⟨⟨ext, hl, hf⟩, _⟩ := full_step_wait A st e
  refine ⟨ext, hl, fun hc hr B => ?_⟩
  obtain ⟨_, hs, _, _⟩ := hf hc hr
  simp only [failedB, hs]

/-- **An obsolete rejection is never handled** (async.abort.discard-outcome, async.expr.destroyed,
  sec-settlerun step 2): in every reachable state, the rejection of a run that is not pending (its
  signal aborted, replaced, or already settled) changes nothing; in particular no boundary fails. -/
theorem ext_error_obsolete {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (x : Rid) (v : V)
    (hp : pendingRid st x = false) (isRej : V → Bool) (eb : Nat → Nat) (B : Nat) :
    step A st (.resolve x v) = st ∧ failedB A isRej eb (step A st (.resolve x v)) B = failedB A isRej eb st B := by
  have := full_obsolete_ignored hA h x v hp
  exact ⟨this, by rw [this]⟩

/-- **The rejection of an aborted evaluation is never handled** (async.abort.discard-outcome: "a
  rejection is never passed to an error boundary"). -/
theorem ext_error_aborted {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {x : Rid}
    (hx : Ev.abort x ∈ st.log) (v : V) (isRej : V → Bool) (eb : Nat → Nat) (B : Nat) :
    failedB A isRej eb (step A st (.resolve x v)) B = failedB A isRej eb st B :=
  (ext_error_obsolete hA h x v (ext_abort_dead hA h hx).2 isRej eb B).2

/-- **A handled rejection comes from the real world** (async.error.boundary, async.batch.atomic):
  in every reachable state, a failed boundary has an expression of a unit that shows its content
  whose committed outcome is a rejection and whose request read the committed state (no torn
  reads), or the expression is in content that does not show yet. -/
theorem ext_error_real {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {isRej : V → Bool}
    {eb : Nat → Nat} {B : Nat} (hf : failedB A isRej eb st B = true) :
    ∃ j < A.nA, eb j = B ∧ ∃ c, st.shown j = some c ∧ isRej c.val = true ∧
      (A.pb j ∈ st.rev → (∀ q ∈ c.deps, K A st q.1 = q.2) ∧ c.req = (A.req j).eval (K A st)) := by
  simp only [failedB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨j, hj, hjB, hc⟩ := hf
  cases hs : st.shown j with
  | none => simp [hs] at hc
  | some c =>
    simp only [hs] at hc
    refine ⟨j, hj, hjB, c, hs, hc, fun hact => ?_⟩
    obtain ⟨c', hc', hdeps, _, hreq⟩ := (full_no_torn_reads hA h).2 j hj hact
    rw [hs] at hc'
    cases hc'
    exact ⟨hdeps, hreq⟩

/-! ## The failed state -/

/-- The boundaries that handle a committed rejection in state `st` (async.error.boundary,
  sec-annex-d-async-ext-error). -/
def failNow (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (st : St V) : List Nat :=
  (List.range A.nA).filterMap (fun j => match st.shown j with
    | some c => if isRej c.val then some (eb j) else none
    | none => none)

theorem mem_failNow {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {st : St V} {B : Nat} :
    B ∈ failNow A isRej eb st ↔ failedB A isRej eb st B = true := by
  unfold failNow failedB
  rw [List.mem_filterMap, List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hm⟩
    refine ⟨j, hj, ?_⟩
    cases hs : st.shown j with
    | none => rw [hs] at hm; cases hm
    | some c =>
      rw [hs] at hm
      simp only at hm
      split at hm
      · cases hm; simp_all
      · cases hm
  · rintro ⟨j, hj, hm⟩
    refine ⟨j, hj, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    obtain ⟨rfl, hm⟩ := hm
    cases hs : st.shown j with
    | none => rw [hs] at hm; cases hm
    | some c =>
      rw [hs] at hm
      simp [hm]

/-- The machine with the failed boundaries (async.error.boundary, sec-annex-d-async-ext-error). -/
structure FSt (V : Type) where
  st : St V
  failed : List Nat

/-- One input: the machine's step, after which every boundary that handles a committed rejection is
  failed, and stays so (async.error.boundary, sec-annex-d-async-ext-error). -/
def fstep (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (f : FSt V) (e : Event V) : FSt V :=
  let st' := step A f.st e
  { st := st', failed := f.failed ++ (failNow A isRej eb st').filter (fun B => decide (B ∉ f.failed)) }

/-- Mounting (sec-async-initial, sec-annex-d-async-ext-error). -/
def finit (A : App V) (isRej : V → Bool) (eb : Nat → Nat) : FSt V :=
  { st := init A, failed := failNow A isRej eb (init A) }

/-- The reachable states (sec-annex-d-async-ext-error). -/
inductive FReach (A : App V) (isRej : V → Bool) (eb : Nat → Nat) : FSt V → Prop where
  | init : FReach A isRej eb (finit A isRej eb)
  | step {f : FSt V} (e : Event V) : FReach A isRej eb f → FReach A isRej eb (fstep A isRej eb f e)

theorem fstep_mem {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V} {e : Event V} {B : Nat} :
    B ∈ (fstep A isRej eb f e).failed ↔ B ∈ f.failed ∨ B ∈ failNow A isRej eb (step A f.st e) := by
  simp only [fstep, List.mem_append, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases hf : B ∈ f.failed
      · exact .inl hf
      · exact .inr ⟨h, hf⟩

theorem freach_reach {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V} (h : FReach A isRej eb f) :
    Reach A f.st := by
  induction h with
  | init => exact .init
  | step e _ ih => exact .step e ih

theorem freach_now {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V} (h : FReach A isRej eb f) :
    ∀ B ∈ failNow A isRej eb f.st, B ∈ f.failed := by
  induction h with
  | init => exact fun B hB => hB
  | step e _ _ => exact fun B hB => fstep_mem.2 (.inr hB)

/-- **A committed rejection makes its boundary fail** (async.error.boundary): in every reachable
  state, the boundary that handles an async expression whose committed outcome is a rejection is
  failed. -/
theorem ext_fail_commit {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V} (h : FReach A isRej eb f)
    {j : Nat} (hj : j < A.nA) {c : Shown V} (hc : f.st.shown j = some c) (hr : isRej c.val = true) :
    eb j ∈ f.failed :=
  freach_now h _ (mem_failNow.2 (by
    simp only [failedB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨j, hj, rfl, by rw [hc]; exact hr⟩))

/-- **A failed boundary stays failed** (async.error.boundary: the boundary shows its `failed`
  snippet in place of its content, which is destroyed): after any input, a failed boundary is still
  failed, whatever the input commits. -/
theorem ext_fail_sticky (A : App V) (isRej : V → Bool) (eb : Nat → Nat) (f : FSt V) (e : Event V) {B : Nat}
    (hB : B ∈ f.failed) : B ∈ (fstep A isRej eb f e).failed :=
  fstep_mem.2 (.inl hB)

/-- **A boundary fails only with a commit or a reveal** (async.error.boundary, async.batch.wait,
  async.batch.atomic): in every reachable state, an input after which a boundary is failed that was
  not, commits a batch or reveals a unit: the rejection of a run is handled when its batch is
  committed, with its other changes, not when its promise rejects. -/
theorem ext_fail_at_commit {A : App V} {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V} (h : FReach A isRej eb f)
    (e : Event V) {B : Nat} (hB : B ∉ f.failed) (hB' : B ∈ (fstep A isRej eb f e).failed) :
    ∃ ext, (step A f.st e).log = f.st.log ++ ext ∧ ((∃ ids, Ev.commit ids ∈ ext) ∨ ∃ U, Ev.reveal U ∈ ext) := by
  obtain ⟨ext, hl, hw⟩ := ext_error_waits A isRej eb f.st e
  refine ⟨ext, hl, ?_⟩
  apply Classical.byContradiction
  intro hn
  have hc : ∀ ids, Ev.commit ids ∉ ext := fun ids hi => hn (.inl ⟨ids, hi⟩)
  have hr : ∀ U, Ev.reveal U ∉ ext := fun U hi => hn (.inr ⟨U, hi⟩)
  rcases fstep_mem.1 hB' with h1 | h1
  · exact hB h1
  · have := mem_failNow.1 h1
    rw [hw hc hr B] at this
    exact hB (freach_now h B (mem_failNow.2 this))

/-- **An obsolete or aborted rejection makes no boundary fail** (async.abort.discard-outcome: "a
  rejection is never passed to an error boundary"; sec-settlerun step 2): in every reachable state,
  the settlement of a run that is not pending, in particular of a run whose signal was aborted,
  with any outcome, leaves the machine and the failed boundaries unchanged. -/
theorem ext_fail_obsolete {A : App V} (hA : A.WF) {isRej : V → Bool} {eb : Nat → Nat} {f : FSt V}
    (h : FReach A isRej eb f) (x : Rid) (v : V) (hp : pendingRid f.st x = false) :
    fstep A isRej eb f (.resolve x v) = f := by
  have hs := full_obsolete_ignored hA (freach_reach h) x v hp
  have hn := freach_now h
  cases f with
  | mk st failed =>
    simp only [fstep, FSt.mk.injEq]
    refine ⟨hs, ?_⟩
    simp only at hs hn ⊢
    rw [hs]
    have : (failNow A isRej eb st).filter (fun B => decide (B ∉ failed)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      intro B hB
      have := List.mem_filter.1 hB
      simp only [decide_eq_true_eq] at this
      exact this.2 (hn B this.1)
    rw [this, List.append_nil]

end SvelteAsync.Full
