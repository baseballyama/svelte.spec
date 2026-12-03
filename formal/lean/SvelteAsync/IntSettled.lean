/-
  Annex D.9 (SvelteAsync), the connected models of the extended machine (sec-annex-d-async-int):
  `settled()` (sec-async-settled; async.settled.resolves, async.settled.merged, async.settled.idle).

  `settled()` returns a promise that resolves once the batch that is current when it is called (a
  new batch if none is) has been committed; a batch merged into an earlier batch (MergeBatch,
  sec-mergebatch) resolves its promises when the earlier batch is committed. The model adds to the
  extended machine of `Full*.lean` (unchanged) the promises of `settled()` calls (`TSt`): a call in
  the same task as an update registers the batch of that update, and a call without a current batch
  is an update without writes (EnsureBatch, sec-ensurebatch) with the call. After every input, the
  promise of every registered batch id that no open batch carries any more is resolved.

  The theorems are invariants of the reachable states of the machine (`TReach`): a resolved promise
  belongs to a committed batch whose writes are all committed; an unresolved one to an open batch
  that has not been committed; a promise resolves at the input that commits its batch, together
  with every batch merged into it; and a call made without a current batch resolves at once, even
  while other batches wait for their async work: EnsureBatch (sec-ensurebatch) creates a batch
  without writes, which overlaps no other batch, so CommitBatch (sec-commitbatch, steps 4 to 8)
  commits it and resolves its promise without waiting for them.
-/
import SvelteAsync.FullTheorems
import SvelteAsync.ExtAbort

namespace SvelteAsync.Full.Conn

open SvelteAsync.Full

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Batch ids -/

/-- Batch id `t` belongs to an open batch: the batch created with id `t`, or the earlier batch it
  was merged into (`ids`, async.settled.merged; sec-mergebatch). -/
def openId (st : St V) (t : Nat) : Bool := st.bs.any (fun b => decide (t ∈ b.ids))

/-- Batch id `t` has been committed (sec-commitbatch, step 6: the log records the ids of the
  committed batch and of the batches merged into it). -/
def Cmtd (st : St V) (t : Nat) : Prop := ∃ ids, Ev.commit ids ∈ st.log ∧ t ∈ ids

theorem openId_iff {st : St V} {t : Nat} : openId st t = true ↔ ∃ b ∈ st.bs, t ∈ b.ids := by
  simp [openId]

/-- The invariants of batch ids that `settled()` relies on (sec-async-settled, sec-mergebatch,
  sec-commitbatch):
  * every id of an open batch is earlier than the clock, and an open batch carries its own id;
  * open batches with different ids carry disjoint ids;
  * a committed id is earlier than the clock and is carried by no open batch;
  * the writes of an open batch carry ids of the batch and are recorded in `hist`;
  * every write of `hist` is earlier than the clock and is either a write of an open batch or a
    committed write;
  * a batch without writes has no runs and carries only its own id (nothing is merged into it or
    from it: merges need overlapping writes, sec-async-commit);
  * every id of a batch with writes is the id of one of its writes. -/
structure SI (st : St V) : Prop where
  lt : ∀ b ∈ st.bs, ∀ i ∈ b.ids, i < st.clock
  own : ∀ b ∈ st.bs, b.id ∈ b.ids
  disj : ∀ a ∈ st.bs, ∀ b ∈ st.bs, a.id ≠ b.id → ∀ i ∈ a.ids, i ∉ b.ids
  cmt : ∀ ids, Ev.commit ids ∈ st.log → ∀ i ∈ ids, i < st.clock ∧ ∀ b ∈ st.bs, i ∉ b.ids
  wsIds : ∀ b ∈ st.bs, ∀ w ∈ b.ws, w.bid ∈ b.ids
  wsHist : ∀ b ∈ st.bs, ∀ w ∈ b.ws, w ∈ st.hist
  hist : ∀ w ∈ st.hist, w.bid < st.clock ∧ ((∃ b ∈ st.bs, w ∈ b.ws) ∨ (w ∈ st.done ∧ Cmtd st w.bid))
  empty : ∀ b ∈ st.bs, b.ws = [] → b.ids = [b.id] ∧ b.runs = []
  wsOf : ∀ b ∈ st.bs, b.ws ≠ [] → ∀ i ∈ b.ids, ∃ w ∈ b.ws, w.bid = i

/- `eq_of_id` (ExtAbort.lean, `SvelteAsync.Full.eq_of_id`) is reused: batches with the same id in a
  list of distinct ids are equal. -/

/-! ## Events of validation -/

theorem revalJ_evs (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) :
    ∀ e ∈ (revalJ A st s sOwn b j).2, ∃ r, e = .abort r := by
  unfold revalJ
  split
  · split
    · split
      · simp
      · split
        · simp
        · simp only
          split <;> simp
    · split
      · simp
      · simp only
        split
        · split <;> simp
        · simp
  · simp

theorem revalB_evs (A : App V) (st : St V) (b : Batch V) : ∀ e ∈ (revalB A st b).2, ∃ r, e = .abort r := by
  unfold revalB
  generalize view A st b = s
  generalize ownView A st b = sOwn
  suffices h : ∀ (l : List Nat) (acc : Batch V × List Ev), (∀ e ∈ acc.2, ∃ r, e = .abort r) →
      ∀ e ∈ (l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) acc).2,
        ∃ r, e = .abort r from h _ (b, []) (by simp)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih =>
    intro acc h
    apply ih
    intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact h e he
    · exact revalJ_evs A st s sOwn acc.1 j e he

theorem revalH_evs (A : App V) (st : St V) :
    ∀ e ∈ (revalH A st).2.2, (∃ r, e = .abort r) ∨ ∃ r, e = .start r := by
  unfold revalH
  suffices h : ∀ (l : List Nat) (acc : List (Run V) × Nat × List Ev),
      (∀ e ∈ acc.2.2, (∃ r, e = .abort r) ∨ ∃ r, e = .start r) →
      ∀ e ∈ (l.foldl (revalHJ A st) acc).2.2, (∃ r, e = .abort r) ∨ ∃ r, e = .start r from
    h _ _ (by simp)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih =>
    intro acc h
    apply ih
    intro e he
    unfold revalHJ at he
    split at he
    · exact h e he
    · split at he
      · split at he
        · exact h e he
        · simp only [List.mem_append] at he
          rcases he with ((he | he) | he)
          · exact h e he
          · split at he
            · simp only [List.mem_singleton] at he; exact .inl ⟨_, he⟩
            · cases he
          · split at he
            · cases he
            · simp only [List.mem_singleton] at he; exact .inr ⟨_, he⟩
      · simp only [List.mem_append] at he
        rcases he with he | he
        · exact h e he
        · split at he
          · cases he
          · simp only [List.mem_singleton] at he; exact .inr ⟨_, he⟩

/-- Validation logs no commit (sec-async-batch-view). -/
theorem revalAll_log (A : App V) (st : St V) :
    ∃ ext, (revalAll A st).log = st.log ++ ext ∧ ∀ ids, Ev.commit ids ∉ ext := by
  refine ⟨((st.bs.map (revalB A st)).map Prod.snd).flatten ++ (revalH A st).2.2,
    by simp only [revalAll, List.append_assoc], ?_⟩
  intro ids hm
  simp only [List.mem_append, List.mem_flatten, List.mem_map] at hm
  rcases hm with ⟨l, ⟨p, ⟨b, _, rfl⟩, rfl⟩, he⟩ | he
  · obtain ⟨r, hr⟩ := revalB_evs A st b _ he
    cases hr
  · rcases revalH_evs A st _ he with ⟨r, hr⟩ | ⟨r, hr⟩ <;> cases hr

/-! ## A batch without writes -/

/-- A batch without writes and without runs gets no run from validation: every expression of a
  unit that shows its content has a committed value that read the real world, which is the own
  view of the batch (sec-async-commit: the expression does not depend on a change of the batch). -/
theorem revalB_empty {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {b : Batch V}
    (hw : b.ws = []) (hr : b.runs = []) : (revalB A st b).1.runs = [] := by
  unfold revalB
  have hso : ownView A st b = sigma A st := by
    funext i; simp [ownView, sigma, hw]
  generalize view A st b = s
  rw [hso]
  suffices hg : ∀ (l : List Nat) (acc : Batch V × List Ev), (∀ j ∈ l, j < A.nA) → acc.1.runs = [] →
      (l.foldl (fun acc j => let q := revalJ A st s (sigma A st) acc.1 j; (q.1, acc.2 ++ q.2)) acc).1.runs = [] from
    hg _ (b, []) (fun j hj => List.mem_range.1 hj) hr
  intro l
  induction l with
  | nil => intro acc _ h; exact h
  | cons j l ih =>
    intro acc hl hacc
    apply ih _ (fun k hk => hl k (List.mem_cons_of_mem _ hk))
    have hj := hl j (by simp)
    simp only
    unfold revalJ
    split
    · rename_i hact
      have hnone : ownRun acc.1.runs j = none := by simp [ownRun, hacc]
      rw [hnone]
      simp only
      obtain ⟨c, hc, hcons⟩ := h.coh j hj hact
      have hok : cokJ A st (sigma A st) acc.1 j = true := by
        unfold cokJ
        rw [hc]
        simp only
        rw [cons_iff] at hcons ⊢
        intro q hq
        have hq' := hcons q hq
        obtain ⟨_, _, po, hpo⟩ := h.shownWF j c hc
        have hP := KProg.run_reads (hA.reads j) hpo q hq
        cases hk : q.1 with
        | sig x =>
          rw [hk] at hq'
          simpa [bO, K] using hq'
        | asy k =>
          rw [hk] at hq' hP
          obtain ⟨hkj, hanc⟩ := hP k rfl
          have hkr : A.pb k ∈ st.rev := anc_in_rev h.revTop hanc hact
          obtain ⟨c', hc', _⟩ := h.coh k (by omega) hkr
          have hnk : ownRun acc.1.runs k = none := by simp [ownRun, hacc]
          simp only [K, hc', Option.some.injEq] at hq'
          simp [bO, hnk, hc', hq']
      simp [hok, hacc]
    · exact hacc

/-! ## Preservation of the invariants -/

/-- The invariants survive an operation that changes only the runs of the open batches and adds
  no commit to the log (validation, the settlement of a run). -/
theorem si_mapBs {st st' : St V} (hs : SI st) (f : Batch V → Batch V) (hbs : st'.bs = st.bs.map f)
    (hf : ∀ b ∈ st.bs, (f b).id = b.id ∧ (f b).ids = b.ids ∧ (f b).ws = b.ws ∧ (b.ws = [] → (f b).runs = []))
    (hc : st'.clock = st.clock) (hh : st'.hist = st.hist) (hd : st'.done = st.done)
    (hl : ∃ ext, st'.log = st.log ++ ext ∧ ∀ ids, Ev.commit ids ∉ ext) : SI st' := by
  obtain ⟨ext, hl, hne⟩ := hl
  have hmem : ∀ b' ∈ st'.bs, ∃ b ∈ st.bs, b' = f b := by
    intro b' hb'
    rw [hbs, List.mem_map] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    exact ⟨b, hb, rfl⟩
  have hcm : ∀ ids, Ev.commit ids ∈ st'.log → Ev.commit ids ∈ st.log := by
    intro ids hi
    rw [hl, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hi
    · exact absurd hi (hne ids)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' hb' i hi
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [hc]; rw [(hf b hb).2.1] at hi; exact hs.lt b hb i hi
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).1, (hf b hb).2.1]; exact hs.own b hb
  · intro a' ha' b' hb' hne' i hi
    obtain ⟨a, ha, rfl⟩ := hmem a' ha'
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf a ha).1, (hf b hb).1] at hne'
    rw [(hf a ha).2.1] at hi
    rw [(hf b hb).2.1]
    exact hs.disj a ha b hb hne' i hi
  · intro ids hi i hii
    obtain ⟨h1, h2⟩ := hs.cmt ids (hcm ids hi) i hii
    refine ⟨hc ▸ h1, ?_⟩
    intro b' hb'
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).2.1]; exact h2 b hb
  · intro b' hb' w hw
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).2.2.1] at hw; rw [(hf b hb).2.1]; exact hs.wsIds b hb w hw
  · intro b' hb' w hw
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).2.2.1] at hw; rw [hh]; exact hs.wsHist b hb w hw
  · intro w hw
    rw [hh] at hw
    obtain ⟨h1, h2⟩ := hs.hist w hw
    refine ⟨hc ▸ h1, ?_⟩
    rcases h2 with ⟨b, hb, hwb⟩ | ⟨hwd, ids, hi, hii⟩
    · refine .inl ⟨f b, by rw [hbs]; exact List.mem_map_of_mem hb, by rw [(hf b hb).2.2.1]; exact hwb⟩
    · exact .inr ⟨hd ▸ hwd, ids, by rw [hl]; exact List.mem_append_left _ hi, hii⟩
  · intro b' hb' hw
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).2.2.1] at hw
    rw [(hf b hb).2.1, (hf b hb).1]
    exact ⟨(hs.empty b hb hw).1, (hf b hb).2.2.2 hw⟩
  · intro b' hb' hw i hi
    obtain ⟨b, hb, rfl⟩ := hmem b' hb'
    rw [(hf b hb).2.2.1] at hw ⊢
    rw [(hf b hb).2.1] at hi
    exact hs.wsOf b hb hw i hi

theorem si_revalAll {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hs : SI st) : SI (revalAll A st) :=
  si_mapBs hs (fun b => (revalB A st b).1) (revalAll_bs A st)
    (fun b hb => ⟨(revalB_skel A st b).1, (revalB_skel A st b).2.1, (revalB_skel A st b).2.2,
      fun hw => revalB_empty hA h hw (hs.empty b hb hw).2⟩) rfl rfl rfl (revalAll_log A st)

theorem si_revealB (A : App V) {st : St V} (hs : SI st) (B : Nat) : SI (revealB A st B) :=
  si_mapBs hs id (by simp [revealB]) (fun b _ => ⟨rfl, rfl, rfl, fun hw => (hs.empty _ ‹_› hw).2⟩) rfl rfl rfl
    ⟨[.reveal B], rfl, by simp⟩

theorem si_commitB {A : App V} {st : St V} (h : Base A st) (hs : SI st) {c : Batch V} (hc : c ∈ st.bs) : SI (commitB st c) := by
  have hmem : ∀ b ∈ (commitB st c).bs, b ∈ st.bs ∧ b.id ≠ c.id := by
    intro b hb
    simp only [commitB, List.mem_filter, decide_eq_true_eq] at hb
    exact hb
  have hlog : (commitB st c).log = st.log ++ [.commit c.ids] := rfl
  refine ⟨fun b hb => hs.lt b (hmem b hb).1, fun b hb => hs.own b (hmem b hb).1,
    fun a ha b hb => hs.disj a (hmem a ha).1 b (hmem b hb).1, ?_,
    fun b hb => hs.wsIds b (hmem b hb).1, fun b hb => hs.wsHist b (hmem b hb).1, ?_,
    fun b hb => hs.empty b (hmem b hb).1, fun b hb => hs.wsOf b (hmem b hb).1⟩
  · intro ids hi i hii
    rw [hlog, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · obtain ⟨h1, h2⟩ := hs.cmt ids hi i hii
      exact ⟨h1, fun b hb => h2 b (hmem b hb).1⟩
    · cases hi
      exact ⟨hs.lt c hc i hii, fun b hb => hs.disj c hc b (hmem b hb).1 (hmem b hb).2.symm i hii⟩
  · intro w hw
    obtain ⟨h1, h2⟩ := hs.hist w hw
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨b, hb, hwb⟩ | ⟨hwd, ids, hi, hii⟩
    · by_cases hbc : b.id = c.id
      · have := eq_of_id h.ids hb hc hbc
        subst this
        exact .inr ⟨List.mem_append_left _ hwb, b.ids, by rw [hlog]; simp, hs.wsIds b hb w hwb⟩
      · exact .inl ⟨b, by simp [commitB, hb, hbc], hwb⟩
    · exact .inr ⟨List.mem_append_right _ hwd, ids, by rw [hlog]; exact List.mem_append_left _ hi, hii⟩

theorem inter_ne {a c : Batch V} (h : inter a c = true) : a.ws ≠ [] ∧ c.ws ≠ [] := by
  simp only [inter, List.any_eq_true] at h
  obtain ⟨w, hw, w', hw', _⟩ := h
  exact ⟨List.ne_nil_of_mem hw', List.ne_nil_of_mem hw⟩

theorem si_mergeSt (A : App V) {st : St V} (h : Base A st) (hs : SI st) {a c : Batch V} (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (hac : a.id ≠ c.id) (hi : inter a c = true) : SI (mergeSt A st a c) := by
  have hM : mergeInto a c ∈ (mergeSt A st a c).bs := by
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨ha, hac⟩, by simp⟩
  have hK : ∀ b ∈ st.bs, b.id ≠ c.id → b.id ≠ a.id → b ∈ (mergeSt A st a c).bs := by
    intro b hb h1 h2
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨b, ⟨hb, h1⟩, by simp [h2]⟩
  have hlog : ∃ ext, (mergeSt A st a c).log = st.log ++ ext ∧ ∀ ids, Ev.commit ids ∉ ext :=
    ⟨_, rfl, by simp⟩
  obtain ⟨ext, hl, hne⟩ := hlog
  have hcm : ∀ ids, Ev.commit ids ∈ (mergeSt A st a c).log → Ev.commit ids ∈ st.log := by
    intro ids hi'
    rw [hl, List.mem_append] at hi'
    rcases hi' with hi' | hi'
    · exact hi'
    · exact absurd hi' (hne ids)
  obtain ⟨haw, hcw⟩ := inter_ne hi
  have hMids : ∀ i, i ∈ (mergeInto a c).ids ↔ i ∈ a.ids ∨ i ∈ c.ids := by simp [mergeInto]
  have hMws : ∀ w, w ∈ (mergeInto a c).ws ↔ w ∈ c.ws ∨ w ∈ a.ws := by simp [mergeInto]
  have hMid : (mergeInto a c).id = a.id := rfl
  -- every batch of the result is a kept batch or the merged batch
  have hcases : ∀ b ∈ (mergeSt A st a c).bs, (b ∈ st.bs ∧ b.id ≠ c.id ∧ b.id ≠ a.id) ∨ b = mergeInto a c := by
    intro b hb
    rcases mem_mergeSt hb with h1 | ⟨h1, _⟩
    · exact .inl h1
    · exact .inr h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb i hi'
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.lt b hb' i hi'
    · rcases (hMids i).1 hi' with hi' | hi'
      · exact hs.lt a ha i hi'
      · exact hs.lt c hc i hi'
  · intro b hb
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.own b hb'
    · exact (hMids _).2 (.inl (hs.own a ha))
  · intro x hx y hy hxy i hix hiy
    rcases hcases x hx with ⟨hx', hxc, hxa⟩ | rfl <;> rcases hcases y hy with ⟨hy', hyc, hya⟩ | rfl
    · exact hs.disj x hx' y hy' hxy i hix hiy
    · rcases (hMids i).1 hiy with hiy | hiy
      · exact hs.disj x hx' a ha hxa i hix hiy
      · exact hs.disj x hx' c hc hxc i hix hiy
    · rcases (hMids i).1 hix with hix | hix
      · exact hs.disj a ha y hy' (Ne.symm hya) i hix hiy
      · exact hs.disj c hc y hy' (Ne.symm hyc) i hix hiy
    · exact hxy rfl
  · intro ids hi' i hii
    obtain ⟨h1, h2⟩ := hs.cmt ids (hcm ids hi') i hii
    refine ⟨h1, fun b hb hib => ?_⟩
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact h2 b hb' hib
    · rcases (hMids i).1 hib with hib | hib
      · exact h2 a ha hib
      · exact h2 c hc hib
  · intro b hb w hw
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.wsIds b hb' w hw
    · rcases (hMws w).1 hw with hw | hw
      · exact (hMids _).2 (.inr (hs.wsIds c hc w hw))
      · exact (hMids _).2 (.inl (hs.wsIds a ha w hw))
  · intro b hb w hw
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.wsHist b hb' w hw
    · rcases (hMws w).1 hw with hw | hw
      · exact hs.wsHist c hc w hw
      · exact hs.wsHist a ha w hw
  · intro w hw
    obtain ⟨h1, h2⟩ := hs.hist w hw
    refine ⟨h1, ?_⟩
    rcases h2 with ⟨b, hb, hwb⟩ | ⟨hwd, ids, hi', hii⟩
    · by_cases hbc : b.id = c.id
      · have := eq_of_id h.ids hb hc hbc
        subst this
        exact .inl ⟨_, hM, (hMws w).2 (.inl hwb)⟩
      · by_cases hba : b.id = a.id
        · have := eq_of_id h.ids hb ha hba
          subst this
          exact .inl ⟨_, hM, (hMws w).2 (.inr hwb)⟩
        · exact .inl ⟨b, hK b hb hbc hba, hwb⟩
    · exact .inr ⟨hwd, ids, by rw [hl]; exact List.mem_append_left _ hi', hii⟩
  · intro b hb hw
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.empty b hb' hw
    · exact absurd (List.append_eq_nil_iff.1 (show c.ws ++ a.ws = [] from hw)).1 hcw
  · intro b hb _ i hi'
    rcases hcases b hb with ⟨hb', _, _⟩ | rfl
    · exact hs.wsOf b hb' ‹_› i hi'
    · rcases (hMids i).1 hi' with hi' | hi'
      · obtain ⟨w, hw, hwi⟩ := hs.wsOf a ha haw i hi'
        exact ⟨w, (hMws w).2 (.inr hw), hwi⟩
      · obtain ⟨w, hw, hwi⟩ := hs.wsOf c hc hcw i hi'
        exact ⟨w, (hMws w).2 (.inl hw), hwi⟩

/-! ## Batches stay together until they are committed -/

/-- `st'` follows `st` for the ids of batches: the clock and the recorded writes are unchanged, the
  log grows, and the ids of every open batch of `st` are carried by one open batch of `st'` or
  committed together by a commit logged in between (sec-mergebatch, sec-commitbatch). -/
def Tr (st st' : St V) : Prop :=
  st'.clock = st.clock ∧ st'.hist = st.hist ∧ ∃ ext, st'.log = st.log ++ ext ∧
    ∀ b ∈ st.bs, (∃ b' ∈ st'.bs, ∀ i ∈ b.ids, i ∈ b'.ids) ∨ (∃ ids, Ev.commit ids ∈ ext ∧ ∀ i ∈ b.ids, i ∈ ids)

theorem Tr.refl (st : St V) : Tr st st :=
  ⟨rfl, rfl, [], by simp, fun b hb => .inl ⟨b, hb, fun _ h => h⟩⟩

theorem Tr.trans {s1 s2 s3 : St V} (h1 : Tr s1 s2) (h2 : Tr s2 s3) : Tr s1 s3 := by
  obtain ⟨c1, hh1, e1, hl1, hb1⟩ := h1
  obtain ⟨c2, hh2, e2, hl2, hb2⟩ := h2
  refine ⟨c2.trans c1, hh2.trans hh1, e1 ++ e2, by rw [hl2, hl1, List.append_assoc], fun b hb => ?_⟩
  rcases hb1 b hb with ⟨b', hb', hs'⟩ | ⟨ids, hi, hs'⟩
  · rcases hb2 b' hb' with ⟨b'', hb'', hs''⟩ | ⟨ids, hi, hs''⟩
    · exact .inl ⟨b'', hb'', fun i h => hs'' i (hs' i h)⟩
    · exact .inr ⟨ids, List.mem_append_right _ hi, fun i h => hs'' i (hs' i h)⟩
  · exact .inr ⟨ids, List.mem_append_left _ hi, hs'⟩

theorem tr_revalAll (A : App V) (st : St V) : Tr st (revalAll A st) := by
  obtain ⟨ext, hl, _⟩ := revalAll_log A st
  refine ⟨rfl, rfl, ext, hl, fun b hb => .inl ⟨(revalB A st b).1, ?_, ?_⟩⟩
  · rw [revalAll_bs]; exact List.mem_map_of_mem hb
  · rw [(revalB_skel A st b).2.1]; exact fun _ h => h

theorem tr_revealB (A : App V) (st : St V) (B : Nat) : Tr st (revealB A st B) :=
  ⟨rfl, rfl, [.reveal B], rfl, fun b hb => .inl ⟨b, hb, fun _ h => h⟩⟩

theorem tr_commitB {A : App V} {st : St V} (h : Base A st) {c : Batch V} (hc : c ∈ st.bs) : Tr st (commitB st c) := by
  refine ⟨rfl, rfl, [.commit c.ids], rfl, fun b hb => ?_⟩
  by_cases hbc : b.id = c.id
  · have := eq_of_id h.ids hb hc hbc
    subst this
    exact .inr ⟨b.ids, by simp, fun _ h => h⟩
  · exact .inl ⟨b, by simp [commitB, hb, hbc], fun _ h => h⟩

theorem tr_mergeSt (A : App V) {st : St V} (h : Base A st) {a c : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs)
    (hac : a.id ≠ c.id) : Tr st (mergeSt A st a c) := by
  have hM : mergeInto a c ∈ (mergeSt A st a c).bs := by
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨ha, hac⟩, by simp⟩
  refine ⟨rfl, rfl, _, rfl, fun b hb => ?_⟩
  by_cases hbc : b.id = c.id
  · have := eq_of_id h.ids hb hc hbc
    subst this
    exact .inl ⟨_, hM, fun i hi => by simp [mergeInto, hi]⟩
  · by_cases hba : b.id = a.id
    · have := eq_of_id h.ids hb ha hba
      subst this
      exact .inl ⟨_, hM, fun i hi => by simp [mergeInto, hi]⟩
    · refine .inl ⟨b, ?_, fun _ h => h⟩
      simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨b, ⟨hb, hbc⟩, by simp [hba]⟩

theorem earlier_spec {b a : Batch V} (h : earlier b a = true) : a.id < b.id ∧ inter a b = true := by
  simp only [earlier, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- One step of settlement preserves the invariants of ids and keeps batches together
  (sec-commitbatch steps 3 to 9, sec-createboundarycontent step 5). -/
theorem advance_si {A : App V} (hA : A.WF) {st st' : St V} (h : Base A st) (hV : Valid A st)
    (hH : ValidH A st) (hs : SI st) (he : advance A st = some st') : SI st' ∧ Tr st st' := by
  unfold advance at he
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    simp only [hfc, Option.some.injEq] at he
    subst he
    obtain ⟨hb, ha, hcf⟩ := findConflict_spec hfc
    have hea : earlier b a = true := by
      simp only [conflict, Bool.and_eq_true] at hcf; exact hcf.1
    obtain ⟨hlt, hint⟩ := earlier_spec hea
    have hm := mergeSt_base A st a b h ha hb
    exact ⟨si_revalAll hA hm (si_mergeSt A h hs ha hb (by omega) hint),
      (tr_mergeSt A h ha hb (by omega)).trans (tr_revalAll A _)⟩
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c =>
      simp only [hrd, Option.some.injEq] at he
      subst he
      have hc := List.mem_of_find?_eq_some hrd
      have hcr := List.find?_some hrd
      cases hn : nearest st.bs c with
      | some a =>
        have hfa := List.mem_filter.1 (List.mem_of_getLast? hn)
        obtain ⟨hlt, hint⟩ := earlier_spec hfa.2
        have hm := mergeSt_base A st a c h hfa.1 hc
        simp only
        exact ⟨si_revalAll hA hm (si_mergeSt A h hs hfa.1 hc (by omega) hint),
          (tr_mergeSt A h hfa.1 hc (by omega)).trans (tr_revalAll A _)⟩
      | none =>
        have hf : folded st c = [] := by
          unfold nearest at hn
          rw [List.getLast?_eq_none_iff] at hn
          simp [folded, hn]
        have hm := commitB_base A st c h hV hc hcr hf
        simp only
        exact ⟨si_revalAll hA hm (si_commitB h hs hc), (tr_commitB h hc).trans (tr_revalAll A _)⟩
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => simp [hrv] at he
      | some B =>
        simp only [hrv, Option.some.injEq] at he
        subst he
        have hB := List.find?_some hrv
        exact ⟨si_revalAll hA (revealB_base A hA st B h hH hB) (si_revealB A hs B),
          (tr_revealB A st B).trans (tr_revalAll A _)⟩

theorem stab_si {A : App V} (hA : A.WF) : ∀ (n : Nat) (st : St V), Base A st → Valid A st → ValidH A st →
    SI st → SI (stab A n st) ∧ Tr st (stab A n st)
  | 0, st, _, _, _, hs => ⟨hs, Tr.refl st⟩
  | n + 1, st, h, hV, hH, hs => by
    simp only [stab]
    cases he : advance A st with
    | none => exact ⟨hs, Tr.refl st⟩
    | some st' =>
      obtain ⟨h', hV', hH', _⟩ := advance_some hA h hV hH he
      obtain ⟨hs', ht'⟩ := advance_si hA h hV hH hs he
      obtain ⟨hs'', ht''⟩ := stab_si hA n st' h' hV' hH' hs'
      exact ⟨hs'', ht'.trans ht''⟩

/-- Validation and settlement after the part of an input that precedes them
  (sec-annex-d-async-full-operations). -/
theorem post_si {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hs : SI st) :
    SI (settle A (revalAll A st)) ∧ Tr st (settle A (revalAll A st)) := by
  have hb := revalAll_base A hA _ h
  obtain ⟨hv, hhv⟩ := revalAll_valid A hA _ h
  obtain ⟨hs2, ht2⟩ := stab_si hA _ _ hb hv hhv (si_revalAll hA h hs)
  exact ⟨hs2, (tr_revalAll A st).trans ht2⟩

theorem empty_si : SI (St.empty : St V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [St.empty]

theorem newBatch_ws (t : Nat) (ws : List (Nat × V)) : ∀ w ∈ (newBatch t ws).ws, w.bid = t := by
  intro w hw
  simp only [newBatch, List.mem_map] at hw
  obtain ⟨p, _, rfl⟩ := hw
  rfl

theorem pre_si {st : St V} (hs : SI st) (e : Event V) : SI (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · rename_i ht
      have hmem : ∀ b ∈ (addBatch st t ws).bs, b ∈ st.bs ∨ b = newBatch t ws := by
        intro b hb
        simp only [addBatch, List.mem_append, List.mem_singleton] at hb
        exact hb
      have hN : newBatch t ws ∈ (addBatch st t ws).bs := by simp [addBatch]
      have hclk : (addBatch st t ws).clock = t + 1 := rfl
      have hlog : (addBatch st t ws).log = st.log := rfl
      have hhist : (addBatch st t ws).hist = st.hist ++ (newBatch t ws).ws := rfl
      have hNids : (newBatch t ws).ids = [t] := rfl
      have hNid : (newBatch t ws).id = t := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb i hi
        rw [hclk]
        rcases hmem b hb with hb | rfl
        · have := hs.lt b hb i hi; omega
        · rw [hNids, List.mem_singleton] at hi; omega
      · intro b hb
        rcases hmem b hb with hb | rfl
        · exact hs.own b hb
        · simp [hNids, hNid]
      · intro x hx y hy hxy i hix hiy
        rcases hmem x hx with hx | rfl <;> rcases hmem y hy with hy | rfl
        · exact hs.disj x hx y hy hxy i hix hiy
        · rw [hNids, List.mem_singleton] at hiy; have := hs.lt x hx i hix; omega
        · rw [hNids, List.mem_singleton] at hix; have := hs.lt y hy i hiy; omega
        · exact hxy rfl
      · intro ids hi i hii
        rw [hlog] at hi
        obtain ⟨h1, h2⟩ := hs.cmt ids hi i hii
        refine ⟨by rw [hclk]; omega, fun b hb hib => ?_⟩
        rcases hmem b hb with hb | rfl
        · exact h2 b hb hib
        · rw [hNids, List.mem_singleton] at hib; omega
      · intro b hb w hw
        rcases hmem b hb with hb | rfl
        · exact hs.wsIds b hb w hw
        · rw [hNids, newBatch_ws t ws w hw]; simp
      · intro b hb w hw
        rw [hhist]
        rcases hmem b hb with hb | rfl
        · exact List.mem_append_left _ (hs.wsHist b hb w hw)
        · exact List.mem_append_right _ hw
      · intro w hw
        rw [hhist, List.mem_append] at hw
        rcases hw with hw | hw
        · obtain ⟨h1, h2⟩ := hs.hist w hw
          refine ⟨by rw [hclk]; omega, ?_⟩
          rcases h2 with ⟨b, hb, hwb⟩ | ⟨hwd, ids, hi, hii⟩
          · exact .inl ⟨b, by simp [addBatch, hb], hwb⟩
          · exact .inr ⟨hwd, ids, by rw [hlog]; exact hi, hii⟩
        · rw [hclk, newBatch_ws t ws w hw]
          exact ⟨by omega, .inl ⟨_, hN, hw⟩⟩
      · intro b hb hw
        rcases hmem b hb with hb | rfl
        · exact hs.empty b hb hw
        · exact ⟨rfl, rfl⟩
      · intro b hb hw i hi
        rcases hmem b hb with hb | rfl
        · exact hs.wsOf b hb hw i hi
        · rw [hNids, List.mem_singleton] at hi
          obtain ⟨w, hw'⟩ := List.exists_mem_of_ne_nil _ hw
          exact ⟨w, hw', by rw [newBatch_ws t ws w hw', hi]⟩
    · exact hs
  | resolve r v =>
    simp only [pre]
    split
    · exact si_mapBs hs (fun b => { b with runs := b.runs.map (resolveRun r v) }) rfl
        (fun b hb => ⟨rfl, rfl, rfl, fun hw => by simp [(hs.empty b hb hw).2]⟩) rfl rfl rfl
        ⟨[.settle r], rfl, by simp⟩
    · exact hs

theorem init_si {A : App V} (hA : A.WF) : SI (init A) :=
  (post_si hA (empty_base A) empty_si).1

theorem step_si {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hs : SI st) (e : Event V) :
    SI (step A st e) :=
  (post_si hA (pre_base A st e h) (pre_si hs e)).1

/-- Every reachable state satisfies the invariants of ids (sec-annex-d-async-int-settled). -/
theorem reach_si {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) : SI st := by
  induction h with
  | init => exact init_si hA
  | step e hr ih => exact step_si hA (reach_inv hA hr).base ih e

/-! ## The promises of `settled()` -/

/-- The extended machine with the promises returned by `settled()` (sec-async-settled): each
  promise is the id of the batch that was current when `settled()` was called, and whether it has
  resolved. -/
structure TSt (V : Type) where
  st : St V
  proms : List (Nat × Bool)

/-- An input: an input of the machine, or an update with the writes `ws` followed, in the same
  task, by a call of `settled()`, whose current batch is the batch of the update; with `ws = []`
  it is a call of `settled()` without a current batch, which creates one (sec-async-settled,
  sec-ensurebatch: `settled()` uses the current batch, a new one if none is). The batch id is the
  clock, so the update is never ignored. -/
inductive TIn (V : Type) where
  | input (e : Event V)
  | settled (ws : List (Nat × V))

/-- A promise resolves once no open batch carries its id: the batch has been committed, alone or
  with the batch it was merged into (async.settled.resolves, async.settled.merged). -/
def resolveP (st : St V) (p : Nat × Bool) : Nat × Bool := (p.1, p.2 || !openId st p.1)

/-- One input of the machine with the promises of `settled()` (sec-async-settled). -/
def tstep (A : App V) (ts : TSt V) : TIn V → TSt V
  | .input e => let st' := step A ts.st e; ⟨st', ts.proms.map (resolveP st')⟩
  | .settled ws =>
    let st' := step A ts.st (.update ts.st.clock ws)
    ⟨st', (ts.proms ++ [(ts.st.clock, false)]).map (resolveP st')⟩

/-- Mounting: no promise (sec-async-initial, sec-async-settled). -/
def tinit (A : App V) : TSt V := ⟨init A, []⟩

/-- The reachable states (sec-async-settled). -/
inductive TReach (A : App V) : TSt V → Prop where
  | init : TReach A (tinit A)
  | step {ts : TSt V} (i : TIn V) : TReach A ts → TReach A (tstep A ts i)

theorem treach_reach {A : App V} {ts : TSt V} (h : TReach A ts) : Reach A ts.st := by
  induction h with
  | init => exact .init
  | step i _ ih =>
    cases i with
    | input e => exact .step e ih
    | settled ws => exact .step _ ih

/-- The invariant of the promises: every registered id is earlier than the clock; a promise is
  resolved exactly when no open batch carries its id; and its id is carried by an open batch or
  has been committed. (sec-async-settled) -/
def TI (ts : TSt V) : Prop :=
  ∀ p ∈ ts.proms, p.1 < ts.st.clock ∧ (p.2 = true ↔ openId ts.st p.1 = false) ∧
    (openId ts.st p.1 = true ∨ Cmtd ts.st p.1)

theorem cmtd_mono {st st' : St V} {ext : List Ev} (hl : st'.log = st.log ++ ext) {t : Nat} (h : Cmtd st t) :
    Cmtd st' t := by
  obtain ⟨ids, hi, ht⟩ := h
  exact ⟨ids, by rw [hl]; exact List.mem_append_left _ hi, ht⟩

theorem closed_stays {st' : St V} (hs : SI st') {t : Nat} (h : Cmtd st' t) : openId st' t = false := by
  obtain ⟨ids, hi, ht⟩ := h
  cases ho : openId st' t
  · rfl
  · obtain ⟨b, hb, htb⟩ := openId_iff.1 ho
    exact absurd htb ((hs.cmt ids hi t ht).2 b hb)

/-- The ids carried before an input are carried after it or committed (sec-mergebatch,
  sec-commitbatch). -/
theorem carried {st st' : St V} (ht : Tr st st') {t : Nat} (h : openId st t = true) :
    openId st' t = true ∨ Cmtd st' t := by
  obtain ⟨_, _, ext, hl, hb⟩ := ht
  obtain ⟨b, hb', htb⟩ := openId_iff.1 h
  rcases hb b hb' with ⟨b', hb'', hs⟩ | ⟨ids, hi, hs⟩
  · exact .inl (openId_iff.2 ⟨b', hb'', hs t htb⟩)
  · exact .inr ⟨ids, by rw [hl]; exact List.mem_append_right _ hi, hs t htb⟩

theorem resolveP_mem {st : St V} {l : List (Nat × Bool)} {p : Nat × Bool} (h : p ∈ l.map (resolveP st)) :
    ∃ q ∈ l, p = resolveP st q := by
  rw [List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, hq, rfl⟩

theorem resolveP_spec (st : St V) (q : Nat × Bool) (hq : q.2 = true → openId st q.1 = false) :
    ((resolveP st q).2 = true ↔ openId st (resolveP st q).1 = false) := by
  simp only [resolveP]
  cases h2 : q.2 <;> cases ho : openId st q.1 <;> simp_all

theorem treach_ti {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) : TI ts := by
  induction h with
  | init => intro p hp; cases hp
  | step i hr ih =>
    rename_i ts0
    have hR := treach_reach hr
    have hB := (reach_inv hA hR).base
    have hS := reach_si hA hR
    -- the machine's step, from the state after `pre`
    have gen : ∀ (e : Event V) (extra : List (Nat × Bool)),
        (∀ p ∈ extra, p.1 < (pre ts0.st e).clock ∧ p.2 = false ∧ openId (pre ts0.st e) p.1 = true) →
        (∀ p ∈ ts0.proms, openId ts0.st p.1 = true → openId (pre ts0.st e) p.1 = true) →
        (pre ts0.st e).clock ≥ ts0.st.clock → (∃ ext, (pre ts0.st e).log = ts0.st.log ++ ext) →
        TI ⟨step A ts0.st e, (ts0.proms ++ extra).map (resolveP (step A ts0.st e))⟩ := by
      intro e extra hx hpre hclk hplog
      obtain ⟨hS', hT⟩ := post_si hA (pre_base A ts0.st e hB) (pre_si hS e)
      obtain ⟨hc, _, ext, hl, _⟩ := hT
      obtain ⟨ext0, hl0⟩ := hplog
      have hl' : (step A ts0.st e).log = ts0.st.log ++ (ext0 ++ ext) := by
        show (settle A (revalAll A (pre ts0.st e))).log = _
        rw [hl, hl0, List.append_assoc]
      intro p hp
      obtain ⟨q, hq, rfl⟩ := resolveP_mem hp
      have hres := resolveP_spec (step A ts0.st e) q
      rw [List.mem_append] at hq
      have hck : (step A ts0.st e).clock = (pre ts0.st e).clock := hc
      rcases hq with hq | hq
      · obtain ⟨h1, h2, h3⟩ := ih q hq
        have hcl : Cmtd ts0.st q.1 → Cmtd (step A ts0.st e) q.1 := cmtd_mono hl'
        have hstay : q.2 = true → openId (step A ts0.st e) q.1 = false := by
          intro hq2
          rcases h3 with h3 | h3
          · rw [h2.1 hq2] at h3; cases h3
          · exact closed_stays hS' (hcl h3)
        refine ⟨by simp only [resolveP]; rw [hck]; omega, hres hstay, ?_⟩
        simp only [resolveP]
        rcases h3 with h3 | h3
        · exact carried (post_si hA (pre_base A ts0.st e hB) (pre_si hS e)).2 (hpre q hq h3)
        · exact .inr (hcl h3)
      · obtain ⟨h1, h2, h3⟩ := hx q hq
        refine ⟨by simp only [resolveP]; rw [hck]; exact h1, hres (fun h => by rw [h2] at h; cases h), ?_⟩
        exact carried (post_si hA (pre_base A ts0.st e hB) (pre_si hS e)).2 h3
    have hpre_open : ∀ (e : Event V) (t : Nat), openId ts0.st t = true → openId (pre ts0.st e) t = true := by
      intro e t ho
      obtain ⟨b, hb, htb⟩ := openId_iff.1 ho
      apply openId_iff.2
      cases e with
      | update t' ws =>
        simp only [pre]
        split
        · exact ⟨b, by simp [addBatch, hb], htb⟩
        · exact ⟨b, hb, htb⟩
      | resolve r v =>
        simp only [pre]
        split
        · exact ⟨{ b with runs := b.runs.map (resolveRun r v) },
            List.mem_map_of_mem (f := fun b : Batch V => { b with runs := b.runs.map (resolveRun r v) }) hb, htb⟩
        · exact ⟨b, hb, htb⟩
    have hpre_clk : ∀ (e : Event V), (pre ts0.st e).clock ≥ ts0.st.clock := by
      intro e
      cases e with
      | update t' ws =>
        simp only [pre]
        split
        · rename_i ht; simp only [addBatch]; omega
        · exact Nat.le_refl _
      | resolve r v =>
        simp only [pre]
        split <;> exact Nat.le_refl _
    have hpre_log : ∀ (e : Event V), ∃ ext, (pre ts0.st e).log = ts0.st.log ++ ext := by
      intro e
      obtain ⟨⟨ext, hl, _⟩, _⟩ := follows_pre ts0.st e
      exact ⟨ext, hl⟩
    cases i with
    | input e =>
      have := gen e [] (by simp) (fun p _ h => hpre_open e p.1 h) (hpre_clk e) (hpre_log e)
      simpa [tstep] using this
    | settled ws =>
      apply gen _ [(ts0.st.clock, false)] _ (fun p _ h => hpre_open _ p.1 h) (hpre_clk _) (hpre_log _)
      intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      have hpre : pre ts0.st (.update ts0.st.clock ws) = addBatch ts0.st ts0.st.clock ws := by simp [pre]
      rw [hpre]
      refine ⟨by simp [addBatch], rfl, openId_iff.2 ⟨newBatch ts0.st.clock ws, by simp [addBatch], by simp [newBatch]⟩⟩

/-! ## The theorems -/

/-- **A promise of `settled()` resolves only after its batch is committed** (async.settled.resolves):
  in every reachable state, the batch of a resolved promise has been committed, no open batch
  carries its id any more (all the async work caused by its changes has settled), and every write
  of the batch is a committed write, which the DOM shows (`dom` renders the committed writes, with no
  torn reads, `full_no_torn_reads`). -/
theorem int_settled_resolves {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) {t : Nat}
    (hp : (t, true) ∈ ts.proms) :
    Cmtd ts.st t ∧ (∀ b ∈ ts.st.bs, t ∉ b.ids) ∧ ∀ w ∈ ts.st.hist, w.bid = t → w ∈ ts.st.done := by
  obtain ⟨_, h2, h3⟩ := treach_ti hA h _ hp
  have hS := reach_si hA (treach_reach h)
  have ho : openId ts.st t = false := h2.1 rfl
  have hno : ∀ b ∈ ts.st.bs, t ∉ b.ids := by
    intro b hb htb
    have := openId_iff.2 ⟨b, hb, htb⟩
    rw [ho] at this; cases this
  refine ⟨?_, hno, ?_⟩
  · rcases h3 with h3 | h3
    · rw [ho] at h3; cases h3
    · exact h3
  · intro w hw hwt
    rcases (hS.hist w hw).2 with ⟨b, hb, hwb⟩ | ⟨hwd, _⟩
    · exact absurd (hwt ▸ hS.wsIds b hb w hwb) (hno b hb)
    · exact hwd

/-- **A promise of `settled()` does not resolve while its batch is open** (async.settled.resolves):
  in every reachable state, the batch of an unresolved promise, or the batch it was merged into, is
  open and has not been committed. -/
theorem int_settled_waits {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) {t : Nat}
    (hp : (t, false) ∈ ts.proms) : (∃ b ∈ ts.st.bs, t ∈ b.ids) ∧ ¬ Cmtd ts.st t := by
  obtain ⟨_, h2, _⟩ := treach_ti hA h _ hp
  have hS := reach_si hA (treach_reach h)
  have ho : openId ts.st t = true := by
    cases hx : openId ts.st t
    · have := h2.2 hx; cases this
    · rfl
  refine ⟨openId_iff.1 ho, fun hc => ?_⟩
  rw [closed_stays hS hc] at ho
  cases ho

theorem pre_carries (st : St V) (e : Event V) {b : Batch V} (hb : b ∈ st.bs) :
    ∃ b' ∈ (pre st e).bs, b'.ids = b.ids := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · exact ⟨b, by simp [addBatch, hb], rfl⟩
    · exact ⟨b, hb, rfl⟩
  | resolve r v =>
    simp only [pre]
    split
    · exact ⟨{ b with runs := b.runs.map (resolveRun r v) },
        List.mem_map_of_mem (f := fun b : Batch V => { b with runs := b.runs.map (resolveRun r v) }) hb, rfl⟩
    · exact ⟨b, hb, rfl⟩

/-- **A promise of `settled()` resolves with the commit of its batch, and a merged batch with the
  batch it was merged into** (async.settled.resolves, async.settled.merged): in every reachable
  state, if the promise of id `t` is pending and `t` is carried by the open batch `b` (its own batch,
  or the earlier batch into which it was merged, sec-mergebatch), an input after which the promise
  is resolved logs the commit of a batch that carries every id of `b`, including `b.id`: the
  promises of `b` and of every batch merged into it resolve together, when `b` is committed. -/
theorem int_settled_merged {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) (i : TIn V) {t : Nat}
    {b : Batch V} (hb : b ∈ ts.st.bs) (htb : t ∈ b.ids) (hr : (t, true) ∈ (tstep A ts i).proms) :
    ∃ ext, (tstep A ts i).st.log = ts.st.log ++ ext ∧ ∃ ids, Ev.commit ids ∈ ext ∧ b.id ∈ ids ∧ ∀ k ∈ b.ids, k ∈ ids := by
  have hR := treach_reach h
  have hB := (reach_inv hA hR).base
  have hS := reach_si hA hR
  have hown := hS.own b hb
  have h' : TReach A (tstep A ts i) := .step i h
  have hti := treach_ti hA h' _ hr
  have hclosed : openId (tstep A ts i).st t = false := hti.2.1.1 rfl
  have key : ∀ e, (tstep A ts i).st = step A ts.st e → ∃ ext, (tstep A ts i).st.log = ts.st.log ++ ext ∧
      ∃ ids, Ev.commit ids ∈ ext ∧ b.id ∈ ids ∧ ∀ k ∈ b.ids, k ∈ ids := by
    intro e he
    obtain ⟨b1, hb1, hids1⟩ := pre_carries ts.st e hb
    obtain ⟨_, hT⟩ := post_si hA (pre_base A ts.st e hB) (pre_si hS e)
    obtain ⟨_, _, ext, hl, hc⟩ := hT
    obtain ⟨⟨ext0, hl0, _⟩, _⟩ := follows_pre ts.st e
    rw [he]
    refine ⟨ext0 ++ ext, by show (settle A (revalAll A (pre ts.st e))).log = _; rw [hl, hl0, List.append_assoc], ?_⟩
    rcases hc b1 hb1 with ⟨b', hb', hsub⟩ | ⟨ids, hi, hsub⟩
    · have : openId (step A ts.st e) t = true := openId_iff.2 ⟨b', hb', hsub t (hids1 ▸ htb)⟩
      rw [he] at hclosed
      rw [hclosed] at this; cases this
    · exact ⟨ids, List.mem_append_right _ hi, hsub _ (hids1 ▸ hown), fun k hk => hsub k (hids1 ▸ hk)⟩
  cases i with
  | input e => exact key e rfl
  | settled ws => exact key (.update ts.st.clock ws) rfl

/-- **`settled()` without a current batch resolves at once** (async.settled.idle): in every
  reachable state, a call of `settled()` made when no state has been changed in the current task
  creates a batch without writes (EnsureBatch, sec-ensurebatch), which is committed by the same
  input, so its promise is resolved (sec-commitbatch, step 8). This is stronger than
  async.settled.idle, which requires it only when no work is pending: other open batches may still
  wait for their async work, since a batch without writes has no pending work (step 4) and
  overlaps no batch (step 5, sec-async-commit). -/
theorem int_settled_idle {A : App V} (hA : A.WF) {ts : TSt V} (h : TReach A ts) :
    (ts.st.clock, true) ∈ (tstep A ts (.settled [])).proms := by
  have hR := treach_reach h
  have hB := (reach_inv hA hR).base
  have hS := reach_si hA hR
  have hR' : Reach A (step A ts.st (.update ts.st.clock [])) := .step _ hR
  have hS' := reach_si hA hR'
  have hI' := reach_inv hA hR'
  obtain ⟨_, hT⟩ := post_si hA (pre_base A ts.st (.update ts.st.clock []) hB) (pre_si hS _)
  obtain ⟨_, hhist, _⟩ := hT
  have hpre : pre ts.st (.update ts.st.clock ([] : List (Nat × V))) = addBatch ts.st ts.st.clock [] := by simp [pre]
  have hclosed : openId (step A ts.st (.update ts.st.clock [])) ts.st.clock = false := by
    cases ho : openId (step A ts.st (.update ts.st.clock [])) ts.st.clock
    · rfl
    · exfalso
      obtain ⟨b, hb, htb⟩ := openId_iff.1 ho
      by_cases hw : b.ws = []
      · have hrn := (hS'.empty b hb hw).2
        have := hI'.noReady.2.1 b hb
        simp [ready, hrn] at this
      · obtain ⟨w, hw', hwt⟩ := hS'.wsOf b hb hw _ htb
        have hwh := hS'.wsHist b hb w hw'
        have hh : (step A ts.st (.update ts.st.clock [])).hist = ts.st.hist := by
          show (settle A (revalAll A (pre ts.st _))).hist = _
          rw [hhist, hpre]
          simp [addBatch, newBatch, dedup]
        rw [hh] at hwh
        have := (hS.hist w hwh).1
        omega
  simp only [tstep, List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
  right
  simp [resolveP, hclosed]

end SvelteAsync.Full.Conn
