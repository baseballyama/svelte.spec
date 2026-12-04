/-
  Annex D.1, the teardown view of a flush with several batches (sec-annex-d-lean-rows-05-07): the
  invariant of every traversal of every flush from every reachable state of the base machine, and
  the value of every read of every teardown of such a flush.

  `FState st a` are the states at which FlushBatch starts a traversal (step 5 of sec-processbatch),
  with the values `a` that the sources had when the batch being processed started (its anchor):
  the start of a flush from a reachable state (step 1 of sec-flushbatch), whose anchor is the
  values at the end of the previous flush (`RAnch`); the state after a `step` that traverses the
  same batch again (`mid`), with the same anchor; and the state after a `step` that commits the
  batch (steps 6 to 12 of sec-processbatch), whose anchor is the values that the sources had when
  the user effects of the committed batch started (`(pass g st).src.val`,
  reactivity.effect.teardown-view-batches).

  `fstate_inv` gives `TInv a` at each such state for that anchor; `fstate_view` and
  `fstate_commit_view` state the view function there; `fstate_pass_reads`, `fstate_commit_reads` and
  `flush_reads` state the value of every read that a teardown of the flush makes, through the
  read-logging copy of the machine of `Rows0507Reads.lean` (reactivity.inv.teardown-view).

  Clause references: sec-flushbatch, sec-processbatch, sec-teardown-view, sec-teardownvalue,
  sec-teardownwrite, sec-recordpreviousvalue, sec-runteardown, reactivity.inv.teardown-view,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes,
  reactivity.effect.teardown-view-batches,
  reactivity.effect.teardown-current-values-outside-flush.
-/
import SvelteReactivity.Rows0507Reads

namespace SvelteReactivity.TView

open SvelteReactivity

section

variable {V : Type} [Inhabited V] [DecidableEq V]

variable (g : Graph V)

/-- The states at which a flush from a reachable state starts a traversal (sec-flushbatch,
  step 5 of sec-processbatch), with the anchor of the batch being processed: the values that the
  sources had when it started. The first batch of a flush is anchored at the values at the end of
  the previous flush (`RAnch`, step 1 of sec-flushbatch: TeardownView is created from [[Previous]]
  of the pending batch); a batch traversed again keeps its anchor; the batch that the user effects
  of a committed batch wrote is anchored at the values when those user effects started (step 6 of
  sec-processbatch: CurrentBatch becomes null, so their writes go to a new batch). -/
inductive FState : St V → (Nat → V) → Prop
  | start {st : St V} {a : Nat → V} : RAnch g st a →
      FState { st with flushing := true, tview := st.prev, mid := false, exc := false } a
  | again {st : St V} {a : Nat → V} : FState st a → (step g st).exc = false →
      (step g st).mid = true → FState (step g st) a
  | next {st : St V} {a : Nat → V} : FState st a → (step g st).exc = false →
      (step g st).mid = false → FState (step g st) (pass g st).src.val

/-- Every flush from a reachable state starts at an `FState`. -/
theorem fstate_start {st : St V} (h : Reachable g st) :
    ∃ a, FState g { st with flushing := true, tview := st.prev, mid := false, exc := false } a := by
  obtain ⟨a, ha⟩ := reachable_anchor g h
  exact ⟨a, .start ha⟩

/-- Each state at which a flush starts a traversal satisfies the invariant of the teardown view
  for its anchor `a` (reactivity.inv.teardown-view, reactivity.effect.teardown-view-batches). -/
theorem fstate_inv {st : St V} {a : Nat → V} (h : FState g st a) : ∃ W, TInv a W st := by
  induction h with
  | start ha => exact ⟨_, flush_start g ha⟩
  | again _ hx hm ih =>
    obtain ⟨W, hi⟩ := ih
    rcases step_view g hi hx with ⟨_, W', h'⟩ | ⟨hm', _⟩
    · exact ⟨W', h'⟩
    · rw [hm] at hm'; cases hm'
  | next _ hx hm ih =>
    obtain ⟨W, hi⟩ := ih
    rcases step_view g hi hx with ⟨hm', _⟩ | ⟨_, W', h'⟩
    · rw [hm] at hm'; cases hm'
    · exact ⟨W', h'⟩

/-- **The view function during a traversal of a flush** (reactivity.inv.teardown-view,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes,
  reactivity.effect.teardown-view-batches). At a state at which a flush starts a traversal of a
  batch anchored at `a`, in every state reached by elementary steps (`VSteps`), the teardown view
  gives, for each source, its current value if a teardown wrote it since the last write of user
  code to it in the batch (`W'`), and its value `a` from when the batch started otherwise. -/
theorem fstate_view {st : St V} {a : Nat → V} (h : FState g st a) :
    ∃ (W : Nat → Bool), ∀ (W' : Nat → Bool) (st' : St V), VSteps g (st, W) (st', W') → ∀ i,
      viewSrc st' i = if W' i = true then st'.src.val i else a i := by
  obtain ⟨W, hi⟩ := fstate_inv g h
  exact ⟨W, fun W' st' hs i => traversal_view g hi hs i⟩

/-- **The view function while a batch of a flush commits** (reactivity.inv.teardown-view, steps 6
  to 12 of sec-processbatch). After the traversals of a batch anchored at `a` (`pass`), while its
  user effects run, a source that a teardown wrote shows its current value; a source that the batch
  wrote, that no teardown wrote, and that no user effect has written since shows its value `a`;
  every other source shows its value at the end of the traversal. -/
theorem fstate_commit_view {st : St V} {a : Nat → V} (h : FState g st a) :
    ∃ (W : Nat → Bool), TInv a W (pass g st) ∧ ∀ (W' : Nat → Bool) (st' : St V),
      VSteps g (commitStart (pass g st), fun _ => false) (st', W') →
      ∀ i, viewSrc st' i = if W' i = true then st'.src.val i else
        if st'.prev i = none ∧ W i = false ∧ ((pass g st).prev i).isSome = true then a i
        else (pass g st).src.val i := by
  obtain ⟨W0, hi⟩ := fstate_inv g h
  obtain ⟨W, _, hp⟩ := pass_view g hi
  exact ⟨W, hp, fun W' st' hs i => commit_view g hp hs i⟩

/-- **Every read of a teardown of a traversal of a flush** (reactivity.inv.teardown-view,
  reactivity.effect.teardown-previous-values, reactivity.effect.teardown-own-writes,
  reactivity.effect.teardown-view-batches). At a state at which a flush starts a traversal of a
  batch anchored at `a`, every read that a teardown makes during the traversal (`passL`, whose
  state is that of `pass`) returned, at the state where it happened, the meaning of the signal for
  the source values "current value if a teardown wrote the source since the last write of user
  code to it in the batch, `a` otherwise". -/
theorem fstate_pass_reads {st : St V} {a : Nat → V} (h : FState g st a) :
    ∃ W, TInv a W st ∧ (passL g st).1 = pass g st ∧
      ∀ x ∈ (passL g st).2, ∃ st'' W'', VSteps g (st, W) (st'', W'') ∧
        x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else a i, st''.src.ver⟩ x.1 := by
  obtain ⟨W, hi⟩ := fstate_inv g h
  exact ⟨W, hi, pass_reads g hi⟩

/-- **Every read of a teardown while a batch of a flush commits** (reactivity.inv.teardown-view,
  steps 6 to 12 of sec-processbatch). After the traversals of a batch anchored at `a`, every read
  that a teardown makes while the user effects of the batch run (`commitL`, whose state is that of
  `commit`) returned the meaning of the signal for the source values of `commit_view`. -/
theorem fstate_commit_reads {st : St V} {a : Nat → V} (h : FState g st a) :
    ∃ W, TInv a W (pass g st) ∧ (commitL g (pass g st)).1 = commit g (pass g st) ∧
      ∀ x ∈ (commitL g (pass g st)).2, ∃ st'' W'',
        VSteps g (commitStart (pass g st), fun _ => false) (st'', W'') ∧
        x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else
          if st''.prev i = none ∧ W i = false ∧ ((pass g st).prev i).isSome = true then a i
          else (pass g st).src.val i, st''.src.ver⟩ x.1 := by
  obtain ⟨W0, hi⟩ := fstate_inv g h
  obtain ⟨W, _, hp⟩ := pass_view g hi
  exact ⟨W, hp, commit_reads g hp⟩

/-- The reads of a step are those of its traversal and, when it commits the batch, those of the
  user effects. -/
theorem stepL_reads (st : St V) (x : Sig × V) (hx : x ∈ (stepL g st).2) :
    x ∈ (passL g st).2 ∨
      ((pass g st).exc = false ∧ (pass g st).again = false ∧ x ∈ (commitL g (pass g st)).2) := by
  unfold stepL at hx
  have hp := passL_fst g st
  generalize passL g st = r at hp hx ⊢
  obtain ⟨s1, l1⟩ := r
  dsimp only at hp hx ⊢
  subst hp
  split at hx
  · exact Or.inl hx
  · rename_i he
    split at hx
    · exact Or.inl hx
    · rename_i ha
      rcases List.mem_append.mp hx with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨by simpa using he, by simpa using ha, hx⟩

/-- Every read of a teardown that the loop of a flush (step 3 of sec-flushbatch) makes from an
  `FState` is a read of the traversal of some `FState` of that flush, or of the user effects of a
  batch that such a traversal commits. -/
theorem flushLoopL_reads : ∀ (n : Nat) {st : St V} {a : Nat → V}, FState g st a →
    ∀ x ∈ (flushLoopL g n st).2, ∃ st₀ a₀, FState g st₀ a₀ ∧
      (x ∈ (passL g st₀).2 ∨
        ((pass g st₀).exc = false ∧ (pass g st₀).again = false ∧ x ∈ (commitL g (pass g st₀)).2))
  | 0, _, _, _, x, hx => by simp [flushLoopL] at hx
  | n + 1, st, a, h, x, hx => by
    simp only [flushLoopL] at hx
    split at hx
    · simp at hx
    · split at hx
      · exact ⟨st, a, h, stepL_reads g st x hx⟩
      · rename_i hx'
        have he : (step g st).exc = false := by rw [← stepL_fst]; simpa using hx'
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨st, a, h, stepL_reads g st x hx⟩
        · rw [stepL_fst] at hx
          cases hm : (step g st).mid with
          | true => exact flushLoopL_reads n (FState.again h he hm) x hx
          | false => exact flushLoopL_reads n (FState.next h he hm) x hx

/-- **Every read of a teardown of a flush** (reactivity.inv.teardown-view). For every flush from a
  reachable state (`flushL`, whose outcome is that of `flush`), every read that a teardown makes
  happened in the traversal of a batch at an `FState` `st₀` anchored at `a₀`, and returned the
  value of `fstate_pass_reads`, or while the user effects of such a batch ran, and returned the
  value of `fstate_commit_reads`. -/
theorem flush_reads {st : St V} (h : Reachable g st) (n : Nat) :
    (flushL g n st).1 = flush g n st ∧
    ∀ x ∈ (flushL g n st).2, ∃ st₀ a₀ W₀, FState g st₀ a₀ ∧
      ((TInv a₀ W₀ st₀ ∧ ∃ st'' W'', VSteps g (st₀, W₀) (st'', W'') ∧
          x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else a₀ i, st''.src.ver⟩ x.1) ∨
       (TInv a₀ W₀ (pass g st₀) ∧ ∃ st'' W'',
          VSteps g (commitStart (pass g st₀), fun _ => false) (st'', W'') ∧
          x.2 = trueVal g ⟨fun i => if W'' i = true then st''.src.val i else
            if st''.prev i = none ∧ W₀ i = false ∧ ((pass g st₀).prev i).isSome = true then a₀ i
            else (pass g st₀).src.val i, st''.src.ver⟩ x.1)) := by
  refine ⟨flushL_fst g n st, fun x hx => ?_⟩
  obtain ⟨a, ha⟩ := fstate_start g h
  obtain ⟨st₀, a₀, h₀, hr⟩ := flushLoopL_reads g n ha x hx
  rcases hr with hr | ⟨_, _, hr⟩
  · obtain ⟨W, hi, _, hl⟩ := fstate_pass_reads g h₀
    exact ⟨st₀, a₀, W, h₀, Or.inl ⟨hi, hl x hr⟩⟩
  · obtain ⟨W, hi, _, hl⟩ := fstate_commit_reads g h₀
    exact ⟨st₀, a₀, W, h₀, Or.inr ⟨hi, hl x hr⟩⟩

/-- The loop of a flush (step 3 of sec-flushbatch) stops at a state at which it would start a
  traversal, when it completes or reaches the round limit. -/
theorem flushLoop_end : ∀ (n : Nat) {st st' : St V} {a : Nat → V}, FState g st a →
    (flushLoop g n st = .ok st' ∨ flushLoop g n st = .depthExceeded st') → ∃ a', FState g st' a'
  | 0, st, st', a, h, hl => by
    simp only [flushLoop] at hl
    split at hl <;> rcases hl with hl | hl <;> cases hl <;> exact ⟨a, h⟩
  | n + 1, st, st', a, h, hl => by
    simp only [flushLoop] at hl
    split at hl
    · rcases hl with hl | hl <;> cases hl; exact ⟨a, h⟩
    · split at hl
      · rcases hl with hl | hl <;> cases hl
      · rename_i hx
        have he : (step g st).exc = false := by simpa using hx
        cases hm : (step g st).mid with
        | true => exact flushLoop_end n (FState.again h he hm) hl
        | false => exact flushLoop_end n (FState.next h he hm) hl

/-- **The view function outside a flush** (reactivity.inv.teardown-view: "A teardown run outside
  a flush sees the current values"). From every reachable state, in every state reached by
  elementary steps, the view gives the current value of every source. The view function is the
  current values whenever no flush runs, by its definition (step 1 of sec-teardownvalue); the
  content of this theorem is only that no flush runs in these states (`RAnch.inv`, `OInv.step`).
  `destroyTop_reads`, `suspend_reads` and `resumeOwned_reads` state it for the reads themselves. -/
theorem outside_view {st st' : St V} {W W' : Nat → Bool} (h : Reachable g st)
    (hs : VSteps g (st, W) (st', W')) (i : Nat) : viewSrc st' i = st'.src.val i := by
  obtain ⟨a, ha⟩ := reachable_anchor g h
  have : ∀ p q, VSteps g p q → OInv a p.1 → OInv a q.1 := by
    intro p q hs
    induction hs with
    | refl => exact id
    | tail _ s ih => exact fun h => OInv.step g s (ih h)
  have ho : st'.flushing = false := (this _ _ hs ha.inv).1
  simp [viewSrc, ho]

/-- Every read of a teardown that DestroyEffect called from outside a flush makes returns the
  meaning of the signal for the current values (reactivity.effect.teardown-current-values-outside-flush). -/
theorem destroyTop_reads {st : St V} (h : Reachable g st) (e : Nat) :
    (destroyTopL g e st).1 = destroyTop g e st ∧ ∀ x ∈ (destroyTopL g e st).2, ∃ st'' W'',
      VSteps g (st, fun _ => false) (st'', W'') ∧ x.2 = trueVal g st''.src x.1 :=
  ⟨(destroyTopL_both g e st).1, outside_reads g h (destroyTopL_both g e st).2⟩

/-- The same for SuspendOwnedEffects (step 1.b of sec-suspendownedeffects). -/
theorem suspend_reads {st : St V} (h : Reachable g st) (e : Nat) :
    (suspendL g e st).1 = suspend g e st ∧ ∀ x ∈ (suspendL g e st).2, ∃ st'' W'',
      VSteps g (st, fun _ => false) (st'', W'') ∧ x.2 = trueVal g st''.src x.1 :=
  ⟨(suspendL_both g e st).1, outside_reads g h (suspendL_both g e st).2⟩

/-- The same for ResumeOwnedEffects (sec-resumeownedeffects), whose run of the effect calls the
  teardowns of the children it destroys. -/
theorem resumeOwned_reads {st : St V} (h : Reachable g st) (e : Nat) :
    (resumeOwnedL g e st).1 = resumeOwned g e st ∧ ∀ x ∈ (resumeOwnedL g e st).2, ∃ st'' W'',
      VSteps g (st, fun _ => false) (st'', W'') ∧ x.2 = trueVal g st''.src x.1 :=
  ⟨(resumeOwnedL_both g e st).1, outside_reads g h (resumeOwnedL_both g e st).2⟩

end

end SvelteReactivity.TView
