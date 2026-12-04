/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-discard): step 9.a
  of CommitBatch never discards a batch of the extended machine.

  Step 9.a of CommitBatch (sec-commitbatch) discards every other open batch that is earlier than the
  committed batch and every source of which the committed batch writes; a discarded batch is never
  committed, so the promises that `settled()` returned for it (sec-async-settled) are not resolved by
  step 8. The extended machine (FullMachine.lean) has no step 9.a, and the model of `settled()`
  (IntSettled.lean) resolves a promise when its batch is committed. Here: in every state of the
  settlement loop of every input from a reachable state (`LoopSt`), when the loop commits a batch
  (`commits`), no other open batch satisfies the condition of step 9.a (`row08_no_discard`): an
  earlier batch that writes a source overlaps the committed batch and would have been merged into it
  first (step 5), and an earlier batch that writes nothing is committed before it, since the batches
  are ordered by creation (`reach_sorted`) and such a batch has no work. So omitting step 9.a loses no
  behaviour of the machine, and no promise of `settled()` belongs to a discarded batch: only forks are
  discarded (sec-async-fork), which this machine does not have.

  Every step of the loop is classified (`row08_discard_step`): it commits the batch that `commits`
  names, with nothing for step 9.a to discard, or it does not commit (a merge or a reveal). The same
  holds for the loop of the machine with step 3 of CommitBatch for evaluations with the current value
  (`stepM`, Row08Merge.lean; `row08_discard_stepM`). On the promises of `settled()` (IntSettled.lean),
  every promise is either resolved after a commit of its id or carried by an open batch
  (`row08_settled_carried`): none is left with a batch that disappeared without a commit.
-/
import SvelteAsync.IntSettled
import SvelteAsync.Row08Merge

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full SvelteAsync.Full.Conn

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The order of the open batches -/

/-- The open batches are ordered by their creation (sec-async-commit: batches are ordered by the
  time they were created; sec-annex-d-async-row08-discard). -/
def Sorted (st : St V) : Prop := st.bs.Pairwise (fun a b => a.id < b.id)

theorem sorted_revalAll (A : App V) {st : St V} (h : Sorted st) : Sorted (revalAll A st) := by
  unfold Sorted
  rw [revalAll_bs, List.pairwise_map]
  refine h.imp (fun {a b} hab => ?_)
  rw [(revalB_skel A st a).1, (revalB_skel A st b).1]
  exact hab

theorem sorted_commitB {st : St V} (h : Sorted st) (c : Batch V) : Sorted (commitB st c) :=
  List.Pairwise.filter _ h

theorem mergeSt_id (a c x : Batch V) : (if x.id = a.id then mergeInto a c else x).id = x.id := by
  split
  · rename_i h; simp [mergeInto, h]
  · rfl

theorem sorted_mergeSt (A : App V) {st : St V} (h : Sorted st) (a c : Batch V) : Sorted (mergeSt A st a c) := by
  unfold Sorted
  simp only [mergeSt]
  rw [List.pairwise_map]
  refine (List.Pairwise.filter _ h).imp (fun {x y} hxy => ?_)
  rw [mergeSt_id, mergeSt_id]
  exact hxy

theorem sorted_revealB (A : App V) {st : St V} (h : Sorted st) (B : Nat) : Sorted (revealB A st B) := h

theorem sorted_advance (A : App V) {st st' : St V} (h : Sorted st) (he : advance A st = some st') : Sorted st' := by
  unfold advance at he
  split at he
  · cases he; exact sorted_revalAll A (sorted_mergeSt A h _ _)
  · split at he
    · cases he
      split
      · exact sorted_revalAll A (sorted_mergeSt A h _ _)
      · exact sorted_revalAll A (sorted_commitB h _)
    · split at he
      · cases he; exact sorted_revalAll A (sorted_revealB A h _)
      · cases he

theorem sorted_stab (A : App V) : ∀ (n : Nat) {st : St V}, Sorted st → Sorted (stab A n st)
  | 0, _, h => h
  | n + 1, st, h => by
    simp only [stab]
    split
    · exact h
    · rename_i st' he; exact sorted_stab A n (sorted_advance A h he)

theorem sorted_pre {st : St V} (hs : SI st) (h : Sorted st) (e : Event V) : Sorted (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · rename_i ht
      unfold Sorted
      simp only [addBatch]
      refine List.pairwise_append.2 ⟨h, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb
      have := hs.lt a ha a.id (hs.own a ha)
      simp only [newBatch]
      omega
    · exact h
  | resolve r v =>
    simp only [pre]
    split
    · unfold Sorted
      simp only
      rw [List.pairwise_map]
      exact h
    · exact h

/-- **The open batches are ordered by creation** in every reachable state
  (sec-async-commit; sec-annex-d-async-row08-discard). -/
theorem reach_sorted {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) : Sorted st := by
  induction h with
  | init => exact sorted_stab A _ (sorted_revalAll A List.Pairwise.nil)
  | step e hr ih => exact sorted_stab A _ (sorted_revalAll A (sorted_pre (reach_si hA hr) ih e))

/-! ## The states of the settlement loop -/

/-- The states of the settlement loop (sec-settlerun step 5, sec-commitbatch step 9) of mounting
  and of every input from a reachable state (sec-annex-d-async-row08-discard). -/
inductive LoopSt (A : App V) : St V → Prop where
  | init : LoopSt A (revalAll A St.empty)
  | input {st : St V} (e : Event V) : Reach A st → LoopSt A (revalAll A (pre st e))
  | next {s s' : St V} : LoopSt A s → advance A s = some s' → LoopSt A s'

theorem stab_loop {A : App V} : ∀ (n : Nat) {s : St V}, LoopSt A s → LoopSt A (stab A n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [stab]
    split
    · exact h
    · rename_i s' he; exact stab_loop n (.next h he)

/-- Every reachable state is a state of a settlement loop (sec-annex-d-async-row08-discard). -/
theorem reach_loop {A : App V} {st : St V} (h : Reach A st) : LoopSt A st := by
  cases h with
  | init => exact stab_loop _ .init
  | step e hr => exact stab_loop _ (.input e hr)

theorem loopSt_inv {A : App V} (hA : A.WF) {s : St V} (h : LoopSt A s) :
    Base A s ∧ Valid A s ∧ ValidH A s ∧ SI s ∧ Sorted s := by
  induction h with
  | init =>
    have hb := empty_base (V := V) A
    exact ⟨revalAll_base A hA _ hb, (revalAll_valid A hA _ hb).1, (revalAll_valid A hA _ hb).2,
      si_revalAll hA hb empty_si, sorted_revalAll A List.Pairwise.nil⟩
  | input e hr =>
    rename_i st
    have hb := pre_base A st e (reach_inv hA hr).base
    exact ⟨revalAll_base A hA _ hb, (revalAll_valid A hA _ hb).1, (revalAll_valid A hA _ hb).2,
      si_revalAll hA hb (pre_si (reach_si hA hr) e), sorted_revalAll A (sorted_pre (reach_si hA hr) (reach_sorted hA hr) e)⟩
  | next _ he ih =>
    obtain ⟨hb, hv, hh, hs, hsrt⟩ := ih
    obtain ⟨hb', hv', hh', _⟩ := advance_some hA hb hv hh he
    exact ⟨hb', hv', hh', (advance_si hA hb hv hh hs he).1, sorted_advance A hsrt he⟩

/-! ## Step 9.a -/

/-- The batch that a step of the settlement loop commits, if it commits one (sec-commitbatch,
  steps 4 to 8: a batch without pending work that no step 3 merge and no earlier overlapping batch
  holds back; sec-annex-d-async-row08-discard). -/
def commits (A : App V) (st : St V) : Option (Batch V) :=
  match findConflict A st with
  | some _ => none
  | none =>
    match st.bs.find? ready with
    | some c =>
      match nearest st.bs c with
      | some _ => none
      | none => some c
    | none => none

theorem commits_advance {A : App V} {st : St V} {c : Batch V} (h : commits A st = some c) :
    advance A st = some (revalAll A (commitB st c)) := by
  unfold commits at h
  unfold advance
  split at h
  · cases h
  · rename_i hfc
    rw [hfc]
    split at h
    · rename_i c' hc'
      rw [hc']
      split at h
      · cases h
      · rename_i hn
        cases h
        simp [hn]
    · cases h

/-- The open batches that step 9.a of CommitBatch(`c`) discards: the other batches earlier than
  `c` every source of which `c` writes (sec-commitbatch step 9.a; sec-annex-d-async-row08-discard). -/
def discards (st : St V) (c : Batch V) : List (Batch V) :=
  st.bs.filter (fun o => decide (o.id ≠ c.id) && decide (o.id < c.id) &&
    o.ws.all (fun w => c.ws.any (fun w' => decide (w'.src = w.src))))

/-- Step 9.a has nothing to discard in a state whose ids are consistent and whose batches are ordered
  by creation (sec-commitbatch steps 5 and 9.a; sec-annex-d-async-row08-discard). -/
theorem no_discard_of {A : App V} {s : St V} (hs : SI s) (hsrt : Sorted s) {c : Batch V}
    (hc : commits A s = some c) : discards s c = [] := by
  unfold commits at hc
  split at hc
  · cases hc
  · split at hc
    · rename_i c' hrd
      split at hc
      · cases hc
      · rename_i hn
        cases hc
        apply List.eq_nil_iff_forall_not_mem.2
        intro o ho
        simp only [discards, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ho
        obtain ⟨hob, ⟨hne, hlt⟩, hsub⟩ := ho
        by_cases hw : o.ws = []
        · -- a batch without writes has no work: it is ready, and before `c`
          have hr : ready o = true := by simp [ready, (hs.empty o hob hw).2]
          obtain ⟨_, l1, l2, hsplit, hl1⟩ := List.find?_eq_some_iff_append.1 hrd
          rw [hsplit] at hob
          rcases List.mem_append.1 hob with h1 | h1
          · have := hl1 o h1; rw [hr] at this; cases this
          · rcases List.mem_cons.1 h1 with h2 | h2
            · exact hne (by rw [h2])
            · have hsrt' := hsrt
              unfold Sorted at hsrt'
              rw [hsplit, List.pairwise_append, List.pairwise_cons] at hsrt'
              have := hsrt'.2.1.1 o h2
              omega
        · -- a batch with writes overlaps `c`, which would have been merged into it (step 5)
          obtain ⟨w, hwm⟩ := List.exists_mem_of_ne_nil _ hw
          have hw' := hsub w hwm
          obtain ⟨w', hw'm, hsrc⟩ := List.any_eq_true.1 hw'
          have hint : inter o c = true := List.any_eq_true.2 ⟨w', hw'm, List.any_eq_true.2 ⟨w, hwm, by
            simp only [decide_eq_true_eq] at hsrc ⊢; exact hsrc.symm⟩⟩
          have hea : earlier c o = true := by simp [earlier, hlt, hint]
          unfold nearest at hn
          rw [List.getLast?_eq_none_iff] at hn
          have : o ∈ s.bs.filter (earlier c) := List.mem_filter.2 ⟨hob, hea⟩
          rw [hn] at this
          cases this
    · cases hc

/-- **Step 9.a of CommitBatch discards no batch** (sec-commitbatch steps 5 and 9.a,
  async.settled.resolves, async.settled.merged; sec-annex-d-async-row08-discard): in every state of
  the settlement loop of every input from a reachable state, when the loop commits a batch `c`, no
  other open batch is earlier than `c` with only sources that `c` writes. Every batch is therefore
  committed or merged, never discarded (`row08_discard_step`, `row08_settled_carried`). -/
theorem row08_no_discard {A : App V} (hA : A.WF) {s : St V} (hl : LoopSt A s) {c : Batch V}
    (hc : commits A s = some c) : discards s c = [] := by
  obtain ⟨_, _, _, hs, hsrt⟩ := loopSt_inv hA hl
  exact no_discard_of hs hsrt hc

/-! ## Every step of the loop -/

/-- Every step of settlement commits the batch that `commits` names, or does not commit: it merges
  a batch into another (sec-commitbatch steps 3 and 5, sec-mergebatch) or shows the content of a
  unit (sec-createboundarycontent step 5) (sec-annex-d-async-row08-discard). -/
theorem advance_cases {A : App V} {st st' : St V} (he : advance A st = some st') :
    (∃ c, commits A st = some c ∧ st' = revalAll A (commitB st c)) ∨
    (commits A st = none ∧ ((∃ a b, st' = revalAll A (mergeSt A st a b)) ∨ ∃ B, st' = revalAll A (revealB A st B))) := by
  unfold advance at he
  unfold commits
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hfc] at he
    cases he
    exact .inr ⟨rfl, .inl ⟨a, b, rfl⟩⟩
  | none =>
    rw [hfc] at he
    simp only
    cases hrd : st.bs.find? ready with
    | some c =>
      rw [hrd] at he
      cases he
      cases hn : nearest st.bs c with
      | some a => exact .inr ⟨by simp only [hn], .inl ⟨a, c, rfl⟩⟩
      | none => exact .inl ⟨c, by simp only [hn], rfl⟩
    | none =>
      rw [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => rw [hrv] at he; cases he
      | some B => rw [hrv] at he; cases he; exact .inr ⟨rfl, .inr ⟨B, rfl⟩⟩

/-- **Every step of the settlement loop either commits with nothing to discard or does not
  commit** (sec-commitbatch steps 3 to 9, sec-mergebatch, sec-createboundarycontent step 5;
  sec-annex-d-async-row08-discard): in every state of the settlement loop of every input from a
  reachable state, a step commits exactly the batch `c` that `commits` names, and then step 9.a has
  no batch to discard; every other step is a merge or a reveal. -/
theorem row08_discard_step {A : App V} (hA : A.WF) {s s' : St V} (hl : LoopSt A s) (he : advance A s = some s') :
    (∃ c, commits A s = some c ∧ s' = revalAll A (commitB s c) ∧ discards s c = []) ∨
    (commits A s = none ∧ ((∃ a b, s' = revalAll A (mergeSt A s a b)) ∨ ∃ B, s' = revalAll A (revealB A s B))) := by
  rcases advance_cases he with ⟨c, hc, rfl⟩ | h
  · exact .inl ⟨c, hc, rfl, row08_no_discard hA hl hc⟩
  · exact .inr h

/-! ## The machine with step 3 of CommitBatch for evaluations with the current value -/

/-- The invariants that step 9.a uses (sec-annex-d-async-row08-discard). -/
def Inv5 (A : App V) (s : St V) : Prop := Base A s ∧ Valid A s ∧ ValidH A s ∧ SI s ∧ Sorted s

theorem advM_inv5 {A : App V} (hA : A.WF) {s s' : St V} (h : Inv5 A s) (he : advM A s = some s') : Inv5 A s' := by
  obtain ⟨hb, hv, hh, hs, hsrt⟩ := h
  obtain ⟨hb', hv', hh', _⟩ := advM_some hA hb hv hh he
  refine ⟨hb', hv', hh', ?_⟩
  unfold advM at he
  cases hc : findCur A s with
  | none =>
    rw [hc] at he
    exact ⟨(advance_si hA hb hv hh hs he).1, sorted_advance A hsrt he⟩
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hc] at he
    cases he
    obtain ⟨hbm, ham, hcc⟩ := findCur_spec hc
    have hea : earlier b a = true := by
      simp only [curConflict, Bool.and_eq_true] at hcc; exact hcc.1
    obtain ⟨hlt, hint⟩ := earlier_spec hea
    have hm := mergeSt_base A s a b hb ham hbm
    exact ⟨si_revalAll hA hm (si_mergeSt A hb hs ham hbm (by omega) hint), sorted_revalAll A (sorted_mergeSt A hsrt a b)⟩

theorem stabM_inv5 {A : App V} (hA : A.WF) : ∀ (n : Nat) {s : St V}, Inv5 A s → Inv5 A (stabM A n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [stabM]
    split
    · exact h
    · rename_i s' he; exact stabM_inv5 hA n (advM_inv5 hA h he)

theorem start_inv5 {A : App V} (hA : A.WF) {s : St V} (hb : Base A s) (hs : SI s) (hsrt : Sorted s) :
    Inv5 A (revalAll A s) :=
  ⟨revalAll_base A hA _ hb, (revalAll_valid A hA _ hb).1, (revalAll_valid A hA _ hb).2, si_revalAll hA hb hs,
    sorted_revalAll A hsrt⟩

theorem mreach_inv5 {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) : Inv5 A st := by
  induction h with
  | init => exact stabM_inv5 hA _ (start_inv5 hA (empty_base A) empty_si List.Pairwise.nil)
  | step e _ ih =>
    rename_i st0 _
    obtain ⟨hb, _, _, hs, hsrt⟩ := ih
    exact stabM_inv5 hA _ (start_inv5 hA (pre_base A st0 e hb) (pre_si hs e) (sorted_pre hs hsrt e))

/-- The states of the settlement loop of the machine with step 3 of CommitBatch for evaluations
  with the current value (sec-settlerun step 5, sec-commitbatch; Row08Merge.lean;
  sec-annex-d-async-row08-discard). -/
inductive LoopStM (A : App V) : St V → Prop where
  | init : LoopStM A (revalAll A St.empty)
  | input {st : St V} (e : Event V) : MReach A st → LoopStM A (revalAll A (pre st e))
  | next {s s' : St V} : LoopStM A s → advM A s = some s' → LoopStM A s'

theorem loopStM_inv {A : App V} (hA : A.WF) {s : St V} (h : LoopStM A s) : Inv5 A s := by
  induction h with
  | init => exact start_inv5 hA (empty_base A) empty_si List.Pairwise.nil
  | input e hr =>
    rename_i st
    obtain ⟨hb, _, _, hs, hsrt⟩ := mreach_inv5 hA hr
    exact start_inv5 hA (pre_base A st e hb) (pre_si hs e) (sorted_pre hs hsrt e)
  | next _ he ih => exact advM_inv5 hA ih he

theorem stabM_loop {A : App V} : ∀ (n : Nat) {s : St V}, LoopStM A s → LoopStM A (stabM A n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [stabM]
    split
    · exact h
    · rename_i s' he; exact stabM_loop n (.next h he)

/-- Every reachable state of that machine is a state of a settlement loop
  (sec-annex-d-async-row08-discard). -/
theorem mreach_loop {A : App V} {st : St V} (h : MReach A st) : LoopStM A st := by
  cases h with
  | init => exact stabM_loop _ .init
  | step e hr => exact stabM_loop _ (.input e hr)

/-- **Step 9.a discards no batch of the machine with step 3 for evaluations with the current
  value** (sec-commitbatch steps 3, 5 and 9.a, sec-mergebatch; Row08Merge.lean;
  sec-annex-d-async-row08-discard): in every state of the settlement loop of every input from a
  reachable state of `stepM`, a step is the merge of step 3 for evaluations with the current value,
  or commits exactly the batch `c` that `commits` names with nothing for step 9.a to discard, or is
  another merge or a reveal. -/
theorem row08_discard_stepM {A : App V} (hA : A.WF) {s s' : St V} (hl : LoopStM A s) (he : advM A s = some s') :
    (∃ b a, findCur A s = some (b, a) ∧ s' = revalAll A (mergeSt A s a b)) ∨
    (∃ c, commits A s = some c ∧ s' = revalAll A (commitB s c) ∧ discards s c = []) ∨
    (commits A s = none ∧ ((∃ a b, s' = revalAll A (mergeSt A s a b)) ∨ ∃ B, s' = revalAll A (revealB A s B))) := by
  obtain ⟨_, _, _, hs, hsrt⟩ := loopStM_inv hA hl
  unfold advM at he
  cases hc : findCur A s with
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hc] at he
    cases he
    exact .inl ⟨b, a, rfl, rfl⟩
  | none =>
    rw [hc] at he
    rcases advance_cases he with ⟨c, hcm, rfl⟩ | h
    · exact .inr (.inl ⟨c, hcm, rfl, no_discard_of hs hsrt hcm⟩)
    · exact .inr (.inr h)

/-! ## The promises of `settled()` -/

/-- **No promise of `settled()` is left with a batch that disappeared without a commit**
  (async.settled.resolves, async.settled.merged, sec-commitbatch step 9.a;
  sec-annex-d-async-row08-discard): in every reachable state of the machine with the promises of
  `settled()` (IntSettled.lean), every promise is either resolved, and its id has been committed, or
  pending, and its id is carried by an open batch (its own, or the batch it was merged into), which
  can still be committed. A batch discarded by step 9.a would leave its promises with neither. -/
theorem row08_settled_carried {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) :
    ∀ p ∈ ts.proms, (p.2 = true ∧ Cmtd ts.st p.1) ∨ (p.2 = false ∧ ∃ b ∈ ts.st.bs, p.1 ∈ b.ids) := by
  intro p hp
  obtain ⟨_, h2, h3⟩ := treach_ti hA h p hp
  cases hp2 : p.2
  · right
    refine ⟨rfl, openId_iff.1 ?_⟩
    cases ho : openId ts.st p.1
    · exact absurd (h2.2 ho) (by rw [hp2]; simp)
    · rfl
  · left
    refine ⟨rfl, ?_⟩
    rcases h3 with h3 | h3
    · rw [h2.1 hp2] at h3; cases h3
    · exact h3

end SvelteAsync.Full.Row08
