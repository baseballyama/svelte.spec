/-
  Annex D.9 (SvelteAsync), extensions of the base model (sec-annex-d-async-ext): `$state.eager`
  over the batches of the machine of `Machine.lean` (sec-async-eager, sec-evaluateeager,
  state.eager.pending, async.eager.fork, sec-annex-d-async-ext-eager).

  `$state.eager(e)` evaluates `e` "with the latest value of every source it reads, ignoring the
  values that pending batches hide from the current view" (EvaluateEager, step 5). In the machine
  this is the source values of the writes of the open batches that are not forks over the committed
  writes (`eagerSrc`). The theorems prove that this is the latest write made to each source, at
  every reachable state and for every order of settlement, so that it reflects a change as soon as
  its batch is flushed, without waiting for the batch's async work (state.eager.pending), and that
  a fork changes it only once committed (async.eager.fork). Reactions that read `$state.eager` are
  not modelled: `eagerSrc` is the value that EvaluateEager computes, not the DOM.
-/
import SvelteAsync.Fork

namespace SvelteAsync

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The source values that `$state.eager` reads (sec-evaluateeager step 5): the writes of the open
  batches that are not forks, over the committed writes. Writes are ordered by the creation of
  their batches (`latest`), as in views. (sec-annex-d-async-ext-eager) -/
def eagerSrc (A : App V) (st : St V) : Nat → V := srcVal A.init (realWs st ++ st.done)

/-- **`$state.eager` reads the latest write** (state.eager.pending, sec-evaluateeager): in every
  reachable state, for every source, the value that `$state.eager` reads is the value of the latest
  write (by batch creation) among the writes made by updates and committed forks, or the initial
  value if there is none, whether or not the batches of these writes are still waiting for async
  work. Compare `no_lost_updates`, which gives this for the committed values only once every promise
  has settled. -/
theorem ext_eager_latest (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) (i : Nat) :
    ((∀ w ∈ st.hist, w.src ≠ i) ∧ eagerSrc A st i = A.init i) ∨
    (∃ w ∈ st.hist, w.src = i ∧ eagerSrc A st i = w.val ∧ ∀ w' ∈ st.hist, w'.src = i → w'.bid ≤ w.bid) := by
  obtain ⟨hb, _, _⟩ := reach_inv A hA h
  have hperm : ∀ w, w ∈ st.done ++ realWs st ↔ w ∈ realWs st ++ st.done := by
    intro w; simp only [List.mem_append]; exact Or.comm
  unfold eagerSrc srcVal
  cases hl : latest (realWs st ++ st.done) i with
  | none =>
    left
    refine ⟨?_, rfl⟩
    intro w hw hs
    obtain ⟨w', hw', hs', _⟩ := hb.h2 w hw
    exact latest_none hl w' ((hperm w').1 hw') (hs'.trans hs)
  | some w =>
    right
    obtain ⟨hw, hs, hmax⟩ := latest_spec hl
    have hwh : w ∈ st.hist := by
      rcases List.mem_append.1 hw with hw | hw
      · exact hb.h3 w hw
      · exact hb.h1 w hw
    refine ⟨w, hwh, hs, rfl, ?_⟩
    intro w' hw' hs'
    obtain ⟨w'', hw'', hs'', hle⟩ := hb.h2 w' hw'
    exact Nat.le_trans hle (hmax w'' ((hperm w'').1 hw'') (hs''.trans hs'))

theorem hist_revalAll (A : App V) (st : St V) : (revalAll A st).hist = st.hist := by
  simp [revalAll]

theorem hist_advance (A : App V) (st : St V) (c : Batch V) : (advance A st c).hist = st.hist := by
  unfold advance
  cases A.variant with
  | model =>
    simp only
    cases nearest st.bs c with
    | some a => simp [hist_revalAll, mergeSt]
    | none => simp [hist_revalAll, commitB]
  | literal => simp [advanceLit, commitB]

theorem hist_stab (A : App V) : ∀ (n : Nat) (st : St V), (stab A n st).hist = st.hist
  | 0, _ => rfl
  | n + 1, st => by
    unfold stab
    cases st.bs.find? ready with
    | none => rfl
    | some c => simp only; rw [hist_stab A n, hist_advance]

/-- The history of writes changes only with the input itself (sec-annex-d-async-ext-eager). -/
theorem hist_step (A : App V) (st : St V) (e : Event V) : (step A st e).hist = (pre st e).hist := by
  simp only [step, settle]
  rw [hist_stab, hist_revalAll]

/-- **`$state.eager` shows a change before its batch is committed** (state.eager.pending): in a
  reachable state, an update that writes `v` to source `i` makes `$state.eager` read a value written
  by a write at least as late as that one, whether or not the batch of the update waits for async
  work; the committed values meanwhile change only with a commit (`step_wait`). -/
theorem ext_eager_update (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st) {t : Nat}
    (ht : st.clock ≤ t) (ws : List (Nat × V)) (i : Nat) (hi : ∃ v, (i, v) ∈ dedup ws) :
    ∃ w ∈ (step A st (.update t ws)).hist, w.src = i ∧ t ≤ w.bid ∧ eagerSrc A (step A st (.update t ws)) i = w.val := by
  have h' : Reach A (step A st (.update t ws)) := .step _ h
  obtain ⟨v, hv⟩ := hi
  -- the write of the update is in the history after the step
  have hpre : (pre st (.update t ws)).hist = st.hist ++ (newBatch t ws false).ws := by
    simp [pre, ht, addBatch]
  have hsame : (step A st (.update t ws)).hist = (pre st (.update t ws)).hist := hist_step A st _
  have hw : (⟨i, v, t⟩ : W V) ∈ (step A st (.update t ws)).hist := by
    rw [hsame, hpre]
    refine List.mem_append_right _ ?_
    simp only [newBatch, List.mem_map]
    exact ⟨(i, v), hv, rfl⟩
  rcases ext_eager_latest A hA h' i with ⟨hno, _⟩ | ⟨w, hwm, hws, hval, hmax⟩
  · exact absurd rfl (hno _ hw)
  · exact ⟨w, hwm, hws, hmax _ hw rfl, hval⟩

/-- **A fork is not reflected by `$state.eager` until it is committed** (async.eager.fork): in a
  reachable state, creating a fork, and any later inputs that neither commit nor discard it, leave
  `$state.eager` reading the values that the same inputs give without the fork. -/
theorem ext_eager_fork (A : App V) (hA : A.variant = .model) {st : St V} (h : Reach A st)
    {t : Nat} (ht : st.clock ≤ t) (ws : List (Nat × V)) (es : List (Event V))
    (hes : ∀ e ∈ es, Avoids t e) :
    eagerSrc A (exec A st (.fork t ws :: es)) = eagerSrc A (exec A st es) := by
  have R := rel_exec A hA es (rel_fork A hA h ht ws) hes
  have hreal : realWs (exec A st (.fork t ws :: es)) = realWs (exec A st es) := by
    unfold realWs
    rw [← R.bs]
    congr 2
    simp only [fl]
    rw [List.filter_filter]
    apply List.filter_congr
    intro b hb
    by_cases hbt : b.id = t
    · simp [hbt, R.fork b hb hbt]
    · simp [hbt]
  have hdone : (exec A st (.fork t ws :: es)).done = (exec A st es).done := R.done
  unfold eagerSrc
  rw [hreal, hdone]

end SvelteAsync
