/-
  Annex D.1, package 05-derived-effects-06: the flush of the base machine (`Lifecycle.lean`) with
  the two parts of sec-effect-ordering and sec-processbatch that the base flush simplifies.

  * RunUserEffects (sec-runusereffects) runs the user effects that the traversal collected. The
    base machine gives an effect that is destroyed and created again the number of the old one, and
    its `commit` runs the new effect in the round that created it. In the specification the new
    effect is another effect record, which the traversal did not collect: it runs in a later round
    (reactivity.effect.nested-user-order, effect.order.rounds). Here an effect record is the pair of
    the number and the number of creations so far (`gen`), and `visitC` visits a collected record
    only while it is that record.
  * When the round limit is reached, the error `effect_update_depth_exceeded` goes to
    InvokeErrorBoundary with the effect scheduled last (step 5.a of sec-processbatch,
    batch.depth-exceeded-boundary, effect.update-depth). The base flush always ends there.

  The traversal (`pass`), the visits and every operation outside a flush are those of the base
  machine. The invariants of the base machine hold in every state reachable with this flush
  (`reach_inv`, `reach_life`).

  Clause references: sec-effect-ordering, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-flushbatch, sec-flush, sec-invokeerrorboundary,
  sec-reactivity-update-depth.
-/
import SvelteReactivity.Pkg05DerivedEffects06Runs

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

section ops
variable (g : Graph V) (Q : St V → List Nat)

/-- How many times the effect with number `e` has been created (sec-createeffect). An effect
  record of the specification (sec-reactivity-effect-records) is the pair of the number of the
  effect in the static tree and of this count: a run of the parent that destroys `e` and creates it
  again makes another record. -/
def gen (st : St V) (e : Nat) : Nat := st.ev.count (.create e)

/-- Step 1 of RunUserEffects (sec-runusereffects) for the effect `e` that the traversal collected
  when its record was `g0 e`: an effect that has been destroyed since is skipped (step 1.a), also
  when a new effect was created in its place; that one was not collected. -/
def visitC (g0 : Nat → Nat) (st : St V) (e : Nat) : St V :=
  if gen st e = g0 e then visit g st e else st

/-- The user effects that a batch runs (step 9 of sec-processbatch), in tree order. `st` is the
  state when the traversal ended, and `Q st` are user effects that the batch collected although they
  are clean. The base machine leaves these out (`SvelteReactivity.userRun`), but they can run: an
  effect that a user effect invalidated in the round before, and that ran after the write in that
  same round, is clean and stays in the [[Unprocessed]] list of the next batch (step 3 of
  sec-scheduleeffect, step 2 of sec-processbatch), which collects it. RunUserEffects runs it if it is
  dirty by then (step 1.d of sec-runusereffects), that is, if an earlier user effect of the new batch
  wrote one of its dependencies again. The theorems hold for every `Q`, so also for the one of the
  algorithm; the state contains the events so far (`St.ev`), so that `Q` can depend on everything
  that happened. The executable computes it (`Cmd.queued`). -/
def userRunQ (st : St V) : List Nat :=
  (userList g).filter (fun e => st.live e && (decide (st.effStatus e ≠ .clean) || (Q st).contains e))

/-- The end of a batch (steps 6 to 12 of sec-processbatch), as `SvelteReactivity.commit`, with the
  user effects that the traversal collected (`userRunQ`) run by `visitC` in tree order: phase 2 of
  a round (sec-effect-ordering). -/
def commit (st : St V) : St V :=
  let st2 := (userRunQ g Q st).foldl (visitC g (gen st)) { st with prev := fun _ => none }
  { st2 with tview := prune st2.tview st2.prev, held := [], mid := false }

/-- One round of a flush (step 5 of sec-processbatch, sec-effect-ordering): a traversal, then, if
  the traversal scheduled nothing in the batch, the user effects of the batch. -/
def step (st : St V) : St V :=
  let st1 := pass g st
  if st1.exc = true then st1 else
  if st1.again = true then { st1 with mid := true } else commit g Q st1

/-- Whether the flush has nothing left to do (steps 5 and 11 of sec-processbatch, step 3 of
  sec-flushbatch): no effect is scheduled and no batch is being processed. -/
def settled (st : St V) : Prop := st.sched = [] ∧ st.mid = false

instance (st : St V) : Decidable (settled st) := inferInstanceAs (Decidable (_ ∧ _))

/-- Step 5.a of ProcessBatch (sec-processbatch): the error `effect_update_depth_exceeded` is
  passed to InvokeErrorBoundary with the effect scheduled last (batch.depth-exceeded-boundary). If
  an error boundary handles it, `exc` is false afterwards; otherwise the error propagates. -/
def raise (st : St V) : St V :=
  match st.sched.getLast? with
  | some e => invokeBoundary g e { st with exc := true }
  | none => { st with exc := true }

/-- The result of a flush (sec-flushbatch). -/
inductive Outcome (V : Type) where
  | ok (st : St V)
  /-- `effect_update_depth_exceeded`, thrown by the flush (effect.update-depth). -/
  | depthExceeded (st : St V)
  /-- An exception of an effect that no error boundary handled. -/
  | error (st : St V)

/-- The state in which a flush ended. -/
def Outcome.state : Outcome V → St V
  | .ok st => st
  | .depthExceeded st => st
  | .error st => st

/-- The rounds of a flush after the limit (step 5.a of sec-processbatch: the counter stays above
  the limit, so every further round starts with the error). `k` is the number of rounds between the
  round limit and the hard limit: when the hard limit is reached, the flush throws the error itself,
  and no error boundary handles it (step 5.a.ii). -/
def overLoop : Nat → St V → Outcome V
  | 0, st => if settled st then .ok st else .depthExceeded { st with exc := true }
  | k + 1, st => if settled st then .ok st else
    let st1 := raise g st
    if st1.exc = true then .depthExceeded st1 else
    let st2 := step g Q st1
    if st2.exc = true then .error st2 else overLoop k st2

/-- The rounds of a flush (step 3 of sec-flushbatch, step 5 of sec-processbatch): `n` rounds below
  the limit (batch.depth-limit), then `overLoop`. -/
def flushLoop (k : Nat) : Nat → St V → Outcome V
  | 0, st => overLoop g Q k st
  | n + 1, st => if settled st then .ok st else
    let st1 := step g Q st
    if st1.exc = true then .error st1 else flushLoop k n st1

/-- The start of a flush (step 1 of sec-flushbatch). -/
def flushStart (st : St V) : St V :=
  { st with flushing := true, tview := st.prev, mid := false, exc := false }

/-- The end of a flush that settled (step 4 of sec-flushbatch). -/
def flushEnd (st : St V) : St V := { st with flushing := false, prev := fun _ => none }

/-- The end of a flush that ended with an exception (step 3.b of sec-flushbatch): the batch is
  dropped, its effects keep their status and are recorded in `held` (instrumentation). -/
def flushDrop (st : St V) : St V :=
  { st with flushing := false, prev := fun _ => none, mid := false, sched := [],
            held := st.held ++ pending g st, exc := false }

/-- Flush (sec-flush, sec-flushbatch) with the round limit `n` and the hard limit `n + k`. -/
def flush (n k : Nat) (st : St V) : Outcome V :=
  match flushLoop g Q k n (flushStart st) with
  | .ok st' => .ok (flushEnd st')
  | .depthExceeded st' => .depthExceeded (flushDrop g st')
  | .error st' => .error (flushDrop g st')

end ops

/-! ### The states of a flush -/

section
variable (g : Graph V) (Q : St V → List Nat)

/-- The states of a flush at which a round starts or the flush ends, from the state `st0` at its
  first round: each is reached by a round (`step`), or by the error of the round limit
  (`raise`, step 5.a.iii of sec-processbatch) or of the hard limit (`stop`, step 5.a.ii). -/
inductive InFlush (st0 : St V) : St V → Prop
  | start : InFlush st0 st0
  | step {st : St V} : InFlush st0 st → st.exc = false → InFlush st0 (step g Q st)
  | raise {st : St V} : InFlush st0 st → st.exc = false → InFlush st0 (raise g st)
  | stop {st : St V} : InFlush st0 st → st.exc = false → InFlush st0 { st with exc := true }

theorem InFlush.trans {a b c : St V} (h1 : InFlush g Q a b) (h2 : InFlush g Q b c) : InFlush g Q a c := by
  induction h2 with
  | start => exact h1
  | step _ hx ih => exact .step ih hx
  | raise _ hx ih => exact .raise ih hx
  | stop _ hx ih => exact .stop ih hx

/-- The rounds after the limit go through `InFlush` states, and the end is one: settled for `ok`. -/
theorem overLoop_inFlush (st0 : St V) : ∀ (k : Nat) (st : St V), InFlush g Q st0 st → st.exc = false →
    InFlush g Q st0 (overLoop g Q k st).state ∧
    (∀ s, overLoop g Q k st = .ok s → settled s ∧ s.exc = false)
  | 0, st, h, hx => by
    unfold overLoop
    split
    · rename_i hs; exact ⟨h, fun s e => by cases e; exact ⟨hs, hx⟩⟩
    · exact ⟨.stop h hx, fun s e => by cases e⟩
  | k + 1, st, h, hx => by
    unfold overLoop
    split
    · rename_i hs; exact ⟨h, fun s e => by cases e; exact ⟨hs, hx⟩⟩
    · have h1 := InFlush.raise h hx
      dsimp only
      split
      · exact ⟨h1, fun s e => by cases e⟩
      · rename_i hx1
        have h2 := InFlush.step h1 (by simpa using hx1)
        split
        · exact ⟨h2, fun s e => by cases e⟩
        · rename_i hx2
          exact overLoop_inFlush st0 k _ h2 (by simpa using hx2)

theorem flushLoop_inFlush (st0 : St V) (k : Nat) : ∀ (n : Nat) (st : St V), InFlush g Q st0 st →
    st.exc = false → InFlush g Q st0 (flushLoop g Q k n st).state ∧
    (∀ s, flushLoop g Q k n st = .ok s → settled s ∧ s.exc = false)
  | 0, st, h, hx => by unfold flushLoop; exact overLoop_inFlush g Q st0 k st h hx
  | n + 1, st, h, hx => by
    unfold flushLoop
    split
    · rename_i hs; exact ⟨h, fun s e => by cases e; exact ⟨hs, hx⟩⟩
    · have h1 := InFlush.step h hx
      dsimp only
      split
      · exact ⟨h1, fun s e => by cases e⟩
      · rename_i hx1
        exact flushLoop_inFlush st0 k n _ h1 (by simpa using hx1)

/-! ### The visits of the user effects -/

theorem flat_cons (p : Nat × List Event) (S : List (Nat × List Event)) : flat (p :: S) = p.2 ++ flat S := by
  simp [flat]

theorem flat_append (S1 S2 : List (Nat × List Event)) : flat (S1 ++ S2) = flat S1 ++ flat S2 := by
  simp [flat]

/-- The visits of RunUserEffects (sec-runusereffects) from a state that emitted `P` since the
  traversal ended (with the events `ev0`): the effects that run do so in the order of the list, and
  each was not created again since the traversal ended. -/
theorem foldl_visitC_segs (ev0 : List Event) : ∀ (l : List Nat) (st : St V) (P : List Event),
    st.ev = ev0 ++ P →
    ∃ S, Fr g No (flat S) st (l.foldl (visitC g (fun e => ev0.count (.create e))) st) ∧ Segs g S ∧
      (S.map (·.1)).Sublist l ∧
      ∀ S1 p S2, S = S1 ++ p :: S2 → Event.create p.1 ∉ P ++ flat S1
  | [], st, _, _ => ⟨[], Fr.refl _ _, fun _ h => by simp at h, List.Sublist.refl _,
      fun S1 p S2 h => by simp at h⟩
  | e :: l, st, P, hP => by
    by_cases hg : gen st e = ev0.count (.create e)
    · have hP' : Event.create e ∉ P := by
        intro hm
        have hpos := List.count_pos_iff.mpr hm
        unfold gen at hg
        rw [hP, List.count_append] at hg
        omega
      obtain ⟨L, h1, hL⟩ := visit_seg g st e
      obtain ⟨S, h2, hs, hl, hc⟩ := foldl_visitC_segs ev0 l (visit g st e) (P ++ L)
        (by rw [h1.ev, hP, List.append_assoc])
      have hv : visitC g (fun e => ev0.count (.create e)) st e = visit g st e := by
        unfold visitC; rw [ite_eq_left hg]
      simp only [List.foldl_cons, hv]
      rcases hL with rfl | ⟨hL, _⟩
      · refine ⟨S, by simpa using h1.trans h2, hs, hl.cons _, fun S1 p S2 h => ?_⟩
        simpa using hc S1 p S2 h
      · refine ⟨(e, L) :: S, by rw [flat_cons]; exact h1.trans h2, fun p hp => ?_,
          by simpa using hl.cons_cons e, fun S1 p S2 h => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · exact hL
          · exact hs p hp
        · cases S1 with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, _⟩ := h
            simpa [flat] using hP'
          | cons q S1 =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, h⟩ := h
            have := hc S1 p S2 h
            rw [flat_cons]
            simpa [List.append_assoc] using this
    · obtain ⟨S, h2, hs, hl, hc⟩ := foldl_visitC_segs ev0 l st P hP
      have hv : visitC g (fun e => ev0.count (.create e)) st e = st := by
        unfold visitC; rw [ite_eq_right hg]
      simp only [List.foldl_cons, hv]
      exact ⟨S, h2, hs, hl.cons _, hc⟩

/-! ### The invariants of the base machine -/

/-- RunUserEffects keeps the invariant of the base machine: an effect that is skipped because it was
  created again is scheduled (step 4.b of sec-createeffect), so no live effect that is not clean is
  lost (reactivity.inv.no-lost-updates). -/
theorem foldl_visitC_ok (hgr : g.Acyclic) (hrm : g.Std) (st0 : St V) (R : List Nat) :
    ∀ (l : List Nat) (st : St V) (P : List Event), st.ev = st0.ev ++ P → Sg g P st0 st →
    (∀ e ∈ l, e < g.nEff ∧ g.kind e = .user) → InvR g st (excR g st (l ++ R)) →
    InvR g (l.foldl (visitC g (gen st0)) st) (excR g (l.foldl (visitC g (gen st0)) st) R)
  | [], _, _, _, _, _, h => h
  | e :: l, st, P, hP, hS, hl, h => by
    simp only [List.foldl_cons]
    have hl' := fun x hx => hl x (List.mem_cons_of_mem e hx)
    unfold visitC
    split
    · obtain ⟨L, h1, _⟩ := visit_seg g st e
      exact foldl_visitC_ok hgr hrm st0 R l _ (P ++ L) (by rw [h1.ev, hP, List.append_assoc])
        (hS.trans h1.sg) hl' (visit_ok g hgr hrm e (hl e (List.mem_cons_self ..)).1 _ st h)
    · rename_i hg
      refine foldl_visitC_ok hgr hrm st0 R l st P hP hS hl' ?_
      have hc : Event.create e ∈ P := by
        apply Classical.byContradiction
        intro hn
        apply hg
        unfold gen
        rw [hP, List.count_append, List.count_eq_zero.mpr hn, Nat.add_zero]
      by_cases hx : st.exc = true
      · unfold excR at h ⊢; rw [ite_eq_left hx] at h ⊢; exact h
      · unfold excR at h ⊢; rw [ite_eq_right hx] at h ⊢
        obtain ⟨a, b, c, d, f⟩ := h
        refine ⟨a, b, fun x hx hlx => ?_, d, f⟩
        obtain ⟨p, q⟩ := c x hx hlx
        refine ⟨p, ?_⟩
        rcases q with q | q
        · exact Or.inl q
        · rcases List.mem_cons.mp q with rfl | q
          · refine Or.inl (hS.crea x (hl x (List.mem_cons_self ..)).2 hc ?_)
            simp only [St.live, Bool.and_eq_true, Bool.not_eq_true'] at hlx; exact hlx.1
          · exact Or.inr q

theorem InvR.userRunQ {st : St V} (h : InvR g st (userList g)) : InvR g st (userRunQ g Q st) := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, fun x hx hl => ?_, d, e⟩
  have := c x hx hl
  refine ⟨this.1, this.2.imp id (fun hm => ?_)⟩
  exact List.mem_filter.mpr ⟨hm, by simp [hl, hx]⟩

theorem mem_userRun_kind {st : St V} {e : Nat} (h : e ∈ userRunQ g Q st) : e < g.nEff ∧ g.kind e = .user := by
  simp only [Pkg05DerivedEffects06.userRunQ, userList, List.mem_filter, List.mem_range, decide_eq_true_eq] at h
  exact h.1

theorem commit_ok (hgr : g.Acyclic) (hrm : g.Std) (st : St V)
    (h : InvR g st (userList g)) : InvR g (commit g Q st) (excR g (commit g Q st) []) := by
  have h1' : InvR g { st with prev := fun _ => none }
      (excR g { st with prev := fun _ => none } (userRunQ g Q st ++ [])) := by
    rw [List.append_nil]
    exact InvR.toExc g ((InvR.userRunQ g Q h).of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have h2 := foldl_visitC_ok g hgr hrm st [] _ { st with prev := fun _ => none } [] (by simp)
    (Sg.easy (fun _ h => h) rfl (fun _ h => h) (fun _ => by simp)) (fun e he => mem_userRun_kind g Q he) h1'
  exact h2.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **One round of a flush keeps the invariants** (sec-processbatch). -/
theorem step_ok (hgr : g.Acyclic) (hrm : g.Std) (st : St V) (h : InvF g st) : InvF g (step g Q st) := by
  have h1 := pass_ok g hgr hrm st h
  unfold step
  dsimp only
  split
  · rename_i hx
    unfold InvF excR; rw [ite_eq_left hx]
    unfold excR at h1; rw [ite_eq_left hx] at h1; exact h1
  · rename_i hx
    unfold excR at h1; rw [ite_eq_right hx] at h1
    split
    · unfold InvF
      apply InvR.toExc g
      show InvR g { pass g st with mid := true } ((pass g st).held ++ if true = true then userList g else [])
      simp only [ite_true]
      exact InvR.mono g (InvR.of_eq (st' := { pass g st with mid := true }) g h1
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun x hx => List.mem_append_right _ hx)
    · have h2 := commit_ok g Q hgr hrm _ h1
      unfold InvF
      exact h2.excMono g (fun x hx => by simp at hx)

theorem raise_held (st : St V) : (raise g st).held = st.held ∧ (raise g st).mid = st.mid := by
  unfold raise
  split
  · rename_i e _
    obtain ⟨L, h, _⟩ := invokeBoundary_fr g e { st with exc := true }
    refine ⟨?_, h.sg.mid⟩
    unfold invokeBoundary
    split
    · rfl
    · exact boundaryUp_held e _
  · exact ⟨rfl, rfl⟩
where
  boundaryUp_held : ∀ (a : Nat) (st : St V), (boundaryUp g a st).held = st.held := by
    intro a
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro st
      rw [boundaryUp]
      split
      · split
        · rw [destroyKids_held]
        · rfl
      · split
        · rfl
        · split
          · rename_i hp
            split
            · rfl
            · exact ih _ hp st
          · rfl

/-- **The error of the round limit keeps the invariants** (step 5.a of sec-processbatch). -/
theorem raise_ok (hrm : g.Std) (st : St V) (h : InvF g st) (hx : st.exc = false) : InvF g (raise g st) := by
  obtain ⟨r1, r2⟩ := raise_held g st
  have h0 : InvR g st (st.held ++ if st.mid = true then userList g else []) := by
    unfold InvF excR at h; rwa [ite_eq_right (by simp [hx])] at h
  unfold InvF
  rw [r1, r2]
  apply InvR.toExc g
  have h1 : InvR g { st with exc := true } (st.held ++ if st.mid = true then userList g else []) :=
    h0.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  unfold raise
  split
  · exact (invokeBoundary_ok g hrm _ _ h1).1
  · exact h1

/-- The error of the hard limit keeps the invariants (step 5.a.ii of sec-processbatch). -/
theorem stop_ok (st : St V) (h : InvF g st) (hx : st.exc = false) : InvF g { st with exc := true } := by
  have h0 : InvR g st (st.held ++ if st.mid = true then userList g else []) := by
    unfold InvF excR at h; rwa [ite_eq_right (by simp [hx])] at h
  unfold InvF
  apply InvR.toExc g
  exact h0.of_eq g ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem InFlush.inv (hgr : g.Acyclic) (hrm : g.Std) {st0 st : St V} (h0 : InvF g st0) (h : InFlush g Q st0 st) :
    InvF g st := by
  induction h with
  | start => exact h0
  | step _ _ ih => exact step_ok g Q hgr hrm _ ih
  | raise _ hx ih => exact raise_ok g hrm _ ih hx
  | stop _ hx ih => exact stop_ok g _ ih hx

/-! ### Reachable states -/

/-- The states reachable from an initial state by the operations of the base machine
  (`SvelteReactivity.Reachable`), with the flush of this file, whatever its outcome (sec-flush). -/
inductive Reach : St V → Prop
  | init (vals : Nat → V) : Reach (init g vals)
  | set {st : St V} (i : Nat) (v : V) : Reach st → Reach (set g st i v)
  | get {st : St V} (s : Sig) : Reach st → Reach { st with ds := (SvelteReactivity.get g st.src s st.ds).1 }
  | flush {st : St V} (Q : St V → List Nat) (n k : Nat) : Reach st → Reach (flush g Q n k st).state
  | destroy {st : St V} (e : Nat) : Reach st → Reach (destroyTop g e st)
  | createTop {st : St V} (e : Nat) : Reach st → Reach (createTop g e st)
  | pause {st : St V} (e : Nat) : Reach st → Reach (pause g e st)
  | resume {st : St V} (e : Nat) : Reach st → Reach (resume g e st)
  | suspend {st : St V} (e : Nat) : Reach st → Reach (suspend g e st)
  | resumeOwned {st : St V} (e : Nat) : Reach st → Reach (resumeOwned g e st)

/-- The state in which a flush ends: the last state of `InFlush`, with the end of the flush. -/
theorem flush_state (n k : Nat) (st : St V) : ∃ s, InFlush g Q (flushStart st) s ∧
    (((flush g Q n k st).state = flushEnd s ∧ settled s ∧ s.exc = false) ∨
      (flush g Q n k st).state = flushDrop g s) := by
  obtain ⟨h1, h2⟩ := flushLoop_inFlush g Q (flushStart st) k n (flushStart st) .start rfl
  unfold flush
  cases hl : flushLoop g Q k n (flushStart st) with
  | ok s => rw [hl] at h1; exact ⟨s, h1, Or.inl ⟨rfl, h2 s hl⟩⟩
  | depthExceeded s => rw [hl] at h1; exact ⟨s, h1, Or.inr rfl⟩
  | error s => rw [hl] at h1; exact ⟨s, h1, Or.inr rfl⟩

theorem flush_inv (hgr : g.Acyclic) (hrm : g.Std) (n k : Nat) {st : St V} (h : InvH g st) :
    InvH g (flush g Q n k st).state := by
  obtain ⟨s, hs, h1 | h1⟩ := flush_state g Q n k st
  · rw [h1.1]
    have := (hs.inv g Q hgr hrm (InvF.start g h)).invH g h1.2.1.2 h1.2.2
    exact InvR.of_eq g this ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [h1]
    exact (InvR.dropE g (hs.inv g Q hgr hrm (InvF.start g h))).of_eq g
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The invariants of the base machine hold in every state reachable with this flush**
  (sec-reactivity-invariant-consistency, sec-reactivity-invariant-no-lost-updates). -/
theorem reach_inv (hgr : g.Acyclic) (hrm : g.Std) {st : St V} (h : Reach g st) : InvH g st := by
  induction h with
  | init vals => exact init_ok g vals
  | @set st i v _ ih =>
    show InvR g _ _; rw [set_held]; exact set_invR g ih i v
  | @get st s _ ih =>
    obtain ⟨hg, hc, hs, he, hout⟩ := ih
    obtain ⟨g1, c1, t1⟩ := get_ok g hgr hrm hg hc s
    exact ⟨g1, c1, hs, he.dop t1, hout⟩
  | flush Q n k _ ih => exact flush_inv g Q hgr hrm n k ih
  | @destroy st e _ ih =>
    show InvR g _ _; rw [destroyTop_held]; exact destroyTop_ok g hrm e _ ih
  | @createTop st e _ ih =>
    show InvR g _ _; rw [createTop_held]; exact createTop_ok g e _ ih
  | @pause st e _ ih =>
    show InvR g _ _; rw [pause_held]; exact pause_ok g e _ ih
  | @resume st e _ ih =>
    show InvR g _ _; rw [resume_held]; exact resume_ok g e _ ih
  | @suspend st e _ ih =>
    show InvR g _ _; rw [suspend_held]; exact suspend_ok g hrm e _ ih
  | resumeOwned e _ ih => exact resumeOwned_ok g hgr hrm e _ ih

theorem step_tr (st : St V) : Tr g st (step g Q st) := by
  have h1 := foldl_visit_tr g (travList g) { st with sched := [], again := false }
  have h0 : Tr g st (pass g st) := (Tr.same g (by rfl) (by rfl) (by rfl)).trans g h1
  have hv : ∀ (g0 : Nat → Nat) (l : List Nat) (a : St V), Tr g a (l.foldl (visitC g g0) a) := by
    intro g0 l
    induction l with
    | nil => intro a; exact Tr.refl g a
    | cons e l ih =>
      intro a
      refine Tr.trans g ?_ (ih _)
      unfold visitC
      split
      · exact visit_tr g a e
      · exact Tr.refl g a
  show Tr g st (if (pass g st).exc = true then pass g st else
    if (pass g st).again = true then { pass g st with mid := true } else commit g Q (pass g st))
  split
  · exact h0
  split
  · exact h0.trans g (Tr.same g (by rfl) (by rfl) (by rfl))
  · exact h0.trans g ((Tr.same g (by rfl) (by rfl) (by rfl)).trans g
      ((hv (gen (pass g st)) (userRunQ g Q (pass g st)) { pass g st with prev := fun _ => none }).trans g
        (Tr.same g (by rfl) (by rfl) (by rfl))))

/-- **Theorem I (lifecycle of effects) for this flush** (`SvelteReactivity.lifecycle`): the
  automaton of the lifecycle accepts the events of every reachable state (sec-destroyeffect,
  sec-runeffect, sec-createeffect). -/
theorem reach_life {st : St V} (h : Reach g st) : Life g st := by
  induction h with
  | init vals => exact init_life g vals
  | set i v _ ih =>
    refine ih.tr g (Tr.life g (set_life' g _ i v))
  | get s _ ih => exact ih.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
  | @flush st Q n k _ ih =>
    obtain ⟨s, hs, h1⟩ := flush_state g Q n k st
    have hl : Life g s := by
      clear h1
      induction hs with
      | start => exact ih.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
      | step _ _ ih => exact ih.tr g (step_tr g Q _)
      | stop _ _ ih => exact ih.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
      | @raise s _ _ ih =>
        refine Life.tr g ih ?_
        have h0 : Tr g s { s with exc := true } := Tr.same g (by rfl) (by rfl) (by rfl)
        unfold raise
        split
        · exact h0.trans g (invokeBoundary_tr g _ _)
        · exact h0
    rcases h1 with ⟨h1, _⟩ | h1 <;> rw [h1] <;> exact hl.tr g (Tr.same g (by rfl) (by rfl) (by rfl))
  | destroy e _ ih => exact ih.tr g (destroyTop_tr g e _)
  | createTop e _ ih => exact ih.tr g (createTop_tr g e _)
  | pause e _ ih => exact ih.tr g (pause_tr g e _)
  | resume e _ ih => exact ih.tr g (resume_tr g e _)
  | suspend e _ ih => exact ih.tr g (suspend_tr g e _)
  | resumeOwned e _ ih => exact ih.tr g (resumeOwned_tr g e _)

end

end SvelteReactivity.Pkg05DerivedEffects06
