/-
  Annex D.9 (SvelteAsync), work package 08-async-03: the invariants of the machine with forks and
  effects, in every state between two operations (sec-async-commit, sec-async-batch-view).
-/
import SvelteAsync.Pkg08Async03

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync.Full.Row08 (Sorted sorted_revalAll sorted_commitB sorted_mergeSt sorted_revealB)
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Runs, committed writes and the batches they belong to -/

/-- The invariant that connects runs, committed values and committed writes with batch ids
  (async.batch.wait, async.batch.supersede):
  * `own`, `seq`: a run of an open batch carries an id of the batch; if it is the id of the batch
    itself, its number is below the counter of the batch;
  * `pos`: batch ids are positive; `held`: the runs of content that does not show yet have id `0`;
  * `shownC`, `doneC`: the run of a committed value of a batch, and a committed write, carry the id of a
    committed batch. -/
structure CI (st : St V) : Prop where
  own : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid.bid ∈ b.ids
  seq : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid.bid = b.id → r.rid.seq < b.nseq
  pos : ∀ b ∈ st.bs, ∀ i ∈ b.ids, 0 < i
  held : ∀ r ∈ st.held, r.rid.bid = 0
  shownC : ∀ j c, st.shown j = some c → c.rid.bid = 0 ∨ Cmtd st c.rid.bid
  doneC : ∀ w ∈ st.done, Cmtd st w.bid

theorem cmtd_log {st st' : St V} (h : ∃ ext, st'.log = st.log ++ ext) {t : Nat} (hc : Cmtd st t) : Cmtd st' t := by
  obtain ⟨ext, hl⟩ := h
  exact cmtd_mono hl hc

theorem ci_revalAll {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hs : SI st) (c : CI st) : CI (revalAll A st) := by
  have hl : ∃ ext, (revalAll A st).log = st.log ++ ext := by
    obtain ⟨ext, hl, _⟩ := Conn.revalAll_log A st; exact ⟨ext, hl⟩
  have hR : ∀ b ∈ st.bs, RB A st b A.nA (revalB A st b) := fun b hb =>
    revalB_rbA A st b (h.nd b hb) (c.seq b hb)
  have hH := revalH_fold A hA st A.nA (st.held, st.hseq, []) h.hruns h.hnd
  refine ⟨?_, ?_, ?_, ?_, fun j x hx => ?_, fun w hw => cmtd_log hl (c.doneC w hw)⟩
  · intro b' hb' r hr
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [(revalB_skel A st b).2.1]
    rcases (hR b hb).runs r hr with h1 | ⟨h1, _⟩
    · exact c.own b hb r h1
    · rw [h1]; exact hs.own b hb
  · intro b' hb' r hr hid
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rcases (hR b hb).runs r hr with h1 | ⟨_, _, h1, _⟩
    · exact Nat.lt_of_lt_of_le (c.seq b hb r h1 (by rw [hid, (revalB_skel A st b).1])) (hR b hb).nseq
    · exact h1
  · intro b' hb' i hi
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [(revalB_skel A st b).2.1] at hi
    exact c.pos b hb i hi
  · intro r hr
    rcases hH.runs r hr with h1 | ⟨h1, _⟩
    · exact c.held r h1
    · exact h1
  · rcases c.shownC j x hx with h1 | h1
    · exact .inl h1
    · exact .inr (cmtd_log hl h1)

theorem mem_commitB {st : St V} {c b : Batch V} : b ∈ (commitB st c).bs ↔ b ∈ st.bs ∧ b.id ≠ c.id := by
  simp [commitB]

theorem ci_commitB {st : St V} (hs : SI st) (c : CI st) {x : Batch V} (hx : x ∈ st.bs) : CI (commitB st x) := by
  have hl : ∃ ext, (commitB st x).log = st.log ++ ext := ⟨_, rfl⟩
  have hx' : ∀ i ∈ x.ids, Cmtd (commitB st x) i := fun i hi => ⟨x.ids, by simp [commitB], hi⟩
  refine ⟨fun b hb => c.own b (mem_commitB.1 hb).1, fun b hb => c.seq b (mem_commitB.1 hb).1,
    fun b hb => c.pos b (mem_commitB.1 hb).1, c.held, ?_, ?_⟩
  · intro j y hy
    have hold : st.shown j = some y → y.rid.bid = 0 ∨ Cmtd (commitB st x) y.rid.bid := by
      intro h
      rcases c.shownC j y h with h1 | h1
      · exact .inl h1
      · exact .inr (cmtd_log hl h1)
    simp only [commitB, commitShown] at hy
    cases hr : ownRun x.runs j with
    | none => rw [hr] at hy; exact hold hy
    | some r =>
      rw [hr] at hy
      cases ho : r.out with
      | none => simp only [ho] at hy; exact hold hy
      | some v =>
        simp only [ho, Option.some.injEq] at hy
        subst hy
        exact .inr (hx' _ (c.own x hx r (ownRun_mem hr).1))
  · intro w hw
    simp only [commitB, List.mem_append] at hw
    rcases hw with hw | hw
    · exact hx' _ (hs.wsIds x hx w hw)
    · exact cmtd_log hl (c.doneC w hw)

theorem ci_mergeSt (A : App V) {st : St V} (hs : SI st) (c : CI st) {a x : Batch V}
    (ha : a ∈ st.bs) (hx : x ∈ st.bs) (hax : a.id ≠ x.id) : CI (mergeSt A st a x) := by
  have hl : ∃ ext, (mergeSt A st a x).log = st.log ++ ext := ⟨_, rfl⟩
  refine ⟨?_, ?_, ?_, c.held, fun j y hy => ?_, fun w hw => cmtd_log hl (c.doneC w hw)⟩
  · intro b hb r hr
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact c.own b hb' r hr
    · simp only [mergeInto, List.mem_append]
      rcases mergeInto_runs hr with hr | hr
      · exact .inr (c.own x hx r hr)
      · exact .inl (c.own a ha r hr)
  · intro b hb r hr hid
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact c.seq b hb' r hr hid
    · rcases mergeInto_runs hr with hr | hr
      · have h1 := c.own x hx r hr
        rw [hid] at h1
        exact absurd h1 (hs.disj a ha x hx hax _ (hs.own a ha))
      · exact c.seq a ha r hr hid
  · intro b hb i hi
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact c.pos b hb' i hi
    · simp only [mergeInto, List.mem_append] at hi
      rcases hi with hi | hi
      · exact c.pos a ha i hi
      · exact c.pos x hx i hi
  · rcases c.shownC j y hy with h1 | h1
    · exact .inl h1
    · exact .inr (cmtd_log hl h1)

theorem ci_revealB (A : App V) {st : St V} (c : CI st) (B : Nat) : CI (revealB A st B) := by
  have hl : ∃ ext, (revealB A st B).log = st.log ++ ext := ⟨_, rfl⟩
  refine ⟨c.own, c.seq, c.pos, fun r hr => c.held r (List.mem_filter.1 hr).1, ?_, fun w hw => cmtd_log hl (c.doneC w hw)⟩
  intro j y hy
  have hold : st.shown j = some y → y.rid.bid = 0 ∨ Cmtd (revealB A st B) y.rid.bid := by
    intro h
    rcases c.shownC j y h with h1 | h1
    · exact .inl h1
    · exact .inr (cmtd_log hl h1)
  simp only [revealB, revealShown] at hy
  split at hy
  · cases hr : ownRun st.held j with
    | none => rw [hr] at hy; exact hold hy
    | some r =>
      rw [hr] at hy
      cases ho : r.out with
      | none => simp only [ho] at hy; exact hold hy
      | some v =>
        simp only [ho, Option.some.injEq] at hy
        subst hy
        exact .inl (c.held r (ownRun_mem hr).1)
  · exact hold hy

theorem ci_pre {st : St V} (c : CI st) (hck : 0 < st.clock) (e : Event V) : CI (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · rename_i ht
      have hmem : ∀ b ∈ (addBatch st t ws).bs, b ∈ st.bs ∨ b = newBatch t ws := by
        intro b hb; simpa [addBatch] using hb
      refine ⟨?_, ?_, ?_, c.held, c.shownC, c.doneC⟩
      · intro b hb r hr
        rcases hmem b hb with hb | rfl
        · exact c.own b hb r hr
        · simp [newBatch] at hr
      · intro b hb r hr
        rcases hmem b hb with hb | rfl
        · exact c.seq b hb r hr
        · simp [newBatch] at hr
      · intro b hb i hi
        rcases hmem b hb with hb | rfl
        · exact c.pos b hb i hi
        · simp only [newBatch, List.mem_singleton] at hi; omega
    · exact c
  | resolve r v =>
    simp only [pre]
    split
    · have hl : ∃ ext, st.log ++ [Ev.settle r] = st.log ++ ext := ⟨_, rfl⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro b hb x hx
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [resolveRun_rid]; exact c.own b0 hb0 y hy
      · intro b hb x hx hid
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [resolveRun_rid] at hid ⊢; exact c.seq b0 hb0 y hy hid
      · intro b hb i hi
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        exact c.pos b0 hb0 i hi
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [resolveRun_rid]; exact c.held y hy
      · intro j y hy
        rcases c.shownC j y hy with h1 | h1
        · exact .inl h1
        · exact .inr (cmtd_mono (ext := [.settle r]) rfl h1)
      · intro w hw; exact cmtd_mono (ext := [.settle r]) rfl (c.doneC w hw)
    · exact c

theorem ci_empty : CI (St.empty : St V) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [St.empty]

/-! ## The invariants of the open batches -/

/-- The invariants of the state of the open batches (sec-async-commit). -/
structure Inv6 (A : App V) (st : St V) : Prop where
  base : Base A st
  si : SI st
  sorted : Sorted st
  ci : CI st

/-- An operation of settlement on the open batches (sec-commitbatch steps 3 and 5,
  sec-createboundarycontent step 5): the raw state before validation. -/
inductive Op (A : App V) (st : St V) : St V → Prop where
  | merge {a c : Batch V} : a ∈ st.bs → c ∈ st.bs → earlier c a = true → Op A st (mergeSt A st a c)
  | commit {c : Batch V} : c ∈ st.bs → ready c = true → nearest st.bs c = none → Op A st (commitB st c)
  | reveal {B : Nat} : readyB A st B = true → Op A st (revealB A st B)

theorem nearest_none_iff {bs : List (Batch V)} {c : Batch V} :
    nearest bs c = none ↔ ∀ a ∈ bs, earlier c a = false := by
  unfold nearest
  rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
  simp

theorem folded_of_nearest {st : St V} {c : Batch V} (h : nearest st.bs c = none) : folded st c = [] := by
  unfold nearest at h
  rw [List.getLast?_eq_none_iff] at h
  simp [folded, h]

theorem nearest_some {bs : List (Batch V)} {c a : Batch V} (h : nearest bs c = some a) :
    a ∈ bs ∧ earlier c a = true := by
  have := List.mem_of_getLast? h
  exact ⟨(List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

theorem op_inv {A : App V} (hA : A.WF) {st st' : St V} (i : Inv6 A st) (hV : Valid A st) (hH : ValidH A st)
    (o : Op A st st') : Inv6 A st' := by
  cases o with
  | merge ha hc he =>
    obtain ⟨hlt, hint⟩ := earlier_spec he
    exact ⟨mergeSt_base A st _ _ i.base ha hc, si_mergeSt A i.base i.si ha hc (by omega) hint,
      sorted_mergeSt A i.sorted _ _, ci_mergeSt A i.si i.ci ha hc (by omega)⟩
  | commit hc hr hn =>
    exact ⟨commitB_base A st _ i.base hV hc hr (folded_of_nearest hn), si_commitB i.base i.si hc,
      sorted_commitB i.sorted _, ci_commitB i.si i.ci hc⟩
  | reveal hB =>
    exact ⟨revealB_base A hA st _ i.base hH hB, si_revealB A i.si _, sorted_revealB A i.sorted _, ci_revealB A i.ci _⟩

theorem inv6_revalAll {A : App V} (hA : A.WF) {st : St V} (i : Inv6 A st) : Inv6 A (revalAll A st) :=
  ⟨revalAll_base A hA _ i.base, si_revalAll hA i.base i.si, sorted_revalAll A i.sorted, ci_revalAll hA i.base i.si i.ci⟩

/-- A step of settlement is one operation, followed by the validation of every batch. -/
theorem advance_op {A : App V} {st st' : St V} (h : advance A st = some st') : ∃ s0, Op A st s0 ∧ st' = revalAll A s0 := by
  unfold advance at h
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hfc] at h; cases h
    obtain ⟨hb, ha, hcf⟩ := findConflict_spec hfc
    simp only [conflict, Bool.and_eq_true] at hcf
    exact ⟨_, .merge ha hb hcf.1, rfl⟩
  | none =>
    rw [hfc] at h
    cases hrd : st.bs.find? ready with
    | some c =>
      rw [hrd] at h; cases h
      have hc := List.mem_of_find?_eq_some hrd
      cases hn : nearest st.bs c with
      | some a => exact ⟨_, .merge (nearest_some hn).1 hc (nearest_some hn).2, rfl⟩
      | none => exact ⟨_, .commit hc (List.find?_some hrd) hn, rfl⟩
    | none =>
      rw [hrd] at h
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => rw [hrv] at h; cases h
      | some B => rw [hrv] at h; cases h; exact ⟨_, .reveal (List.find?_some hrv), rfl⟩

theorem commitOrMerge_op {A : App V} {st : St V} {c : Batch V} (hc : c ∈ st.bs) (hr : ready c = true) :
    ∃ s0, Op A st s0 ∧ commitOrMerge A st c = revalAll A s0 := by
  unfold commitOrMerge
  cases hn : nearest st.bs c with
  | some a => exact ⟨_, .merge (nearest_some hn).1 hc (nearest_some hn).2, rfl⟩
  | none => exact ⟨_, .commit hc hr hn, rfl⟩

/-- What operations and validation do to batch ids: no new id is open, and only open ids are
  committed (sec-mergebatch, sec-commitbatch). -/
def Sub (st st' : St V) : Prop :=
  st'.clock = st.clock ∧ (∀ b' ∈ st'.bs, ∀ i ∈ b'.ids, ∃ b ∈ st.bs, i ∈ b.ids) ∧
    (∀ i, Cmtd st' i → Cmtd st i ∨ ∃ b ∈ st.bs, i ∈ b.ids)

theorem Sub.trans {a b c : St V} (h1 : Sub a b) (h2 : Sub b c) : Sub a c := by
  refine ⟨h2.1.trans h1.1, fun b' hb' i hi => ?_, fun i hi => ?_⟩
  · obtain ⟨x, hx, hix⟩ := h2.2.1 b' hb' i hi
    exact h1.2.1 x hx i hix
  · rcases h2.2.2 i hi with h | ⟨x, hx, hix⟩
    · exact h1.2.2 i h
    · exact .inr (h1.2.1 x hx i hix)

theorem sub_revalAll (A : App V) (st : St V) : Sub st (revalAll A st) := by
  refine ⟨rfl, fun b' hb' i hi => ?_, fun i hi => ?_⟩
  · rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ⟨b, hb, by rwa [(revalB_skel A st b).2.1] at hi⟩
  · obtain ⟨ids, h1, h2⟩ := hi
    obtain ⟨ext, hl, hn⟩ := Conn.revalAll_log A st
    rw [hl, List.mem_append] at h1
    rcases h1 with h1 | h1
    · exact .inl ⟨ids, h1, h2⟩
    · exact absurd h1 (hn ids)

theorem sub_op {A : App V} {st st' : St V} (o : Op A st st') : Sub st st' := by
  cases o with
  | merge ha hc he =>
    rename_i a c
    refine ⟨rfl, fun b' hb' i hi => ?_, fun i hi => ?_⟩
    · rcases mem_mergeSt hb' with ⟨h, _, _⟩ | ⟨rfl, _⟩
      · exact ⟨b', h, hi⟩
      · simp only [mergeInto, List.mem_append] at hi
        rcases hi with hi | hi
        · exact ⟨a, ha, hi⟩
        · exact ⟨c, hc, hi⟩
    · obtain ⟨ids, h1, h2⟩ := hi
      simp only [mergeSt, List.mem_append, List.mem_map] at h1
      rcases h1 with h1 | ⟨_, _, h1⟩
      · exact .inl ⟨ids, h1, h2⟩
      · cases h1
  | commit hc _ _ =>
    refine ⟨rfl, fun b' hb' i hi => ⟨b', (mem_commitB.1 hb').1, hi⟩, fun i hi => ?_⟩
    obtain ⟨ids, h1, h2⟩ := hi
    simp only [commitB, List.mem_append, List.mem_singleton, Ev.commit.injEq] at h1
    rcases h1 with h1 | rfl
    · exact .inl ⟨ids, h1, h2⟩
    · exact .inr ⟨_, hc, h2⟩
  | reveal _ =>
    refine ⟨rfl, fun b' hb' i hi => ⟨b', hb', hi⟩, fun i hi => ?_⟩
    obtain ⟨ids, h1, h2⟩ := hi
    simp only [revealB, List.mem_append, List.mem_singleton] at h1
    rcases h1 with h1 | h1
    · exact .inl ⟨ids, h1, h2⟩
    · cases h1

/-! ## Forks -/

/-- The invariant of a fork `f` next to the open batches of `st`, except that it is valid in its view
  (sec-async-fork, sec-async-batch-view): its id is its own, neither open nor committed; its writes and
  runs are its own. -/
structure FkInv (A : App V) (st : St V) (f : Batch V) : Prop where
  ids : f.ids = [f.id]
  pos : 0 < f.id
  lt : f.id < st.clock
  ws : ∀ w ∈ f.ws, w.bid = f.id
  act : ∀ r ∈ f.runs, r.rid.expr < A.nA ∧ A.pb r.rid.expr ∈ st.rev
  runs : ∀ r ∈ f.runs, RunWF A r
  nd : (f.runs.map (·.rid.expr)).Nodup
  own : ∀ r ∈ f.runs, r.rid.bid = f.id ∧ r.rid.seq < f.nseq
  empty : f.ws = [] → f.runs = []
  open' : ∀ b ∈ st.bs, f.id ∉ b.ids
  cmt : ¬ Cmtd st f.id

theorem fk_sub {A : App V} {st st' : St V} {f : Batch V} (k : FkInv A st f) (hs : Sub st st')
    (hrev : ∀ B ∈ st.rev, B ∈ st'.rev) : FkInv A st' f := by
  refine ⟨k.ids, k.pos, hs.1 ▸ k.lt, k.ws, fun r hr => ⟨(k.act r hr).1, hrev _ (k.act r hr).2⟩, k.runs, k.nd, k.own,
    k.empty, fun b hb hi => ?_, fun hc => ?_⟩
  · obtain ⟨x, hx, hix⟩ := hs.2.1 b hb _ hi
    exact k.open' x hx hix
  · rcases hs.2.2 _ hc with h | ⟨x, hx, hix⟩
    · exact k.cmt h
    · exact k.open' x hx hix

theorem fk_revalB {A : App V} (hA : A.WF) {st : St V} (hb : Base A st) {f : Batch V} (k : FkInv A st f) :
    FkInv A st (revalB A st f).1 := by
  obtain ⟨h1, h2, h3⟩ := revalB_skel A st f
  have S := revalB_spec A hA st hb.shownWF f k.runs k.nd
  have R := revalB_rbA A st f k.nd (fun r hr _ => (k.own r hr).2)
  refine ⟨by rw [h2, h1]; exact k.ids, by rw [h1]; exact k.pos, by rw [h1]; exact k.lt, by rw [h3, h1]; exact k.ws, ?_,
    S.wf, S.nd, ?_, ?_, by rw [h1]; exact k.open', by rw [h1]; exact k.cmt⟩
  · intro r hr
    rcases S.runs r hr with h | ⟨_, h, _, h'⟩
    · exact k.act r h
    · exact ⟨h', h⟩
  · intro r hr
    rw [h1]
    rcases R.runs r hr with h | ⟨h, _, h', _⟩
    · exact ⟨(k.own r h).1, Nat.lt_of_lt_of_le (k.own r h).2 R.nseq⟩
    · exact ⟨h, h'⟩
  · intro hw
    rw [h3] at hw
    exact revalB_empty hA hb hw (k.empty hw)

/-- Every fork is valid in its view, which includes the earlier open batches that it overlaps
  (sec-async-batch-view, sec-fork step 6). -/
def FkValid (A : App V) (st : St V) (f : Batch V) : Prop := ∀ j < A.nA, okJ A st (view A st f) (ownView A st f) f j

theorem fkValid_revalB {A : App V} (hA : A.WF) {st : St V} (hb : Base A st) {f : Batch V} (hr : ∀ r ∈ f.runs, RunWF A r)
    (hn : (f.runs.map (·.rid.expr)).Nodup) : FkValid A st (revalB A st f).1 := by
  intro j hj
  have hv : view A st (revalB A st f).1 = view A st f := by
    unfold view folded
    rw [(revalB_skel A st f).2.2]
    have : earlier (revalB A st f).1 = earlier f := by
      funext a; exact earlier_skel rfl rfl (revalB_skel A st f).1 (revalB_skel A st f).2.2
    rw [this]
  have ho : ownView A st (revalB A st f).1 = ownView A st f := by unfold ownView; rw [(revalB_skel A st f).2.2]
  rw [hv, ho]
  exact (revalB_spec A hA st hb.shownWF f hr hn).ok j hj

/-! ## Effects -/

/-- An effect whose last run recorded the dependencies `o` has run, and every value that it read is
  the current value in `st` (sec-commitbatch step 7). -/
def EffOk (P : Comp V) (st : St V) (o : Option (List (Key × V))) : Prop :=
  ∃ d, o = some d ∧ cons (PK P.A st) d = true

theorem PK_total {A : App V} {st : St V} (h : Base A st) (h0 : 0 ∈ st.rev) {key : Key}
    (hk : ∀ k, key = .asy k → k < A.nA ∧ A.pb k = 0) : PK A st key = some (K A st key) := by
  cases key with
  | sig x => rfl
  | asy k =>
    obtain ⟨h1, h2⟩ := hk k rfl
    obtain ⟨c, hc, _⟩ := h.coh k h1 (h2 ▸ h0)
    simp [PK, K, hc]

/-- An effect of a component whose root content shows runs to its end, with the current values. -/
theorem eff_run {P : Comp V} (hP : P.WF) {st : St V} (h : Base P.A st) (h0 : 0 ∈ st.rev) (i : Nat) :
    ∃ d, (P.ep i).run (PK P.A st) = some (d, (P.ep i).eval (K P.A st)) ∧ cons (PK P.A st) d = true := by
  obtain ⟨d, hd⟩ := KProg.run_of_agree (hP.eff i) (fun k hk => PK_total h h0 hk)
  exact ⟨d, hd, cons_run hd⟩

/-- What the effects of a component do after an operation, for the effects `0 .. n - 1`: an effect runs
  exactly when it has not run yet or when a value that it read has changed; it computes its value with
  the current values, and then has read the current values (sec-commitbatch step 7). -/
structure EffPost (P : Comp V) (st : St V) (e0 : Nat → Option (List (Key × V))) (l0 : List (Nat × V)) (n : Nat)
    (p : (Nat → Option (List (Key × V))) × List (Nat × V)) : Prop where
  ok : ∀ i < n, EffOk P st (p.1 i)
  rest : ∀ i, n ≤ i → p.1 i = e0 i
  keep : ∀ i, EffOk P st (e0 i) → p.1 i = e0 i
  log : ∃ ext, p.2 = l0 ++ ext ∧ ∀ i v, (i, v) ∈ ext ↔ i < n ∧ ¬ EffOk P st (e0 i) ∧ v = (P.ep i).eval (K P.A st)

theorem effs_fold {P : Comp V} (hP : P.WF) {st : St V} (h : Base P.A st) (h0 : 0 ∈ st.rev)
    (e0 : Nat → Option (List (Key × V))) (l0 : List (Nat × V)) :
    ∀ n, EffPost P st e0 l0 n ((List.range n).foldl (runEff P st) (e0, l0))
  | 0 => ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun _ _ => rfl, fun _ _ => rfl, [], by simp, by simp⟩
  | n + 1 => by
    have ih := effs_fold hP h h0 e0 l0 n
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl (runEff P st) (e0, l0) = p at ih ⊢
    have hpn : p.1 n = e0 n := ih.rest n (Nat.le_refl n)
    obtain ⟨ext, hext, hmem⟩ := ih.log
    by_cases hok : EffOk P st (e0 n)
    · have hsame : runEff P st p n = p := by
        obtain ⟨d, hd, hc⟩ := hok
        simp [runEff, hpn, hd, hc]
      rw [hsame]
      refine ⟨fun i hi => ?_, fun i hi => ih.rest i (by omega), ih.keep, ext, hext, fun i v => ?_⟩
      · by_cases hin : i = n
        · subst hin; rw [hpn]; exact hok
        · exact ih.ok i (by omega)
      · rw [hmem]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          refine ⟨?_, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
          · exact h
          · exact absurd hok h2
    · obtain ⟨d, hd, hdc⟩ := eff_run hP h h0 n
      have hgo : runEff P st p n = ((fun k => if k = n then some d else p.1 k), p.2 ++ [(n, (P.ep n).eval (K P.A st))]) := by
        unfold runEff
        rw [hpn, hd]
        cases he : e0 n with
        | none => rfl
        | some d0 =>
          have : cons (PK P.A st) d0 = false := by
            cases hc : cons (PK P.A st) d0
            · rfl
            · exact absurd ⟨d0, he, hc⟩ hok
          simp [this]
      rw [hgo]
      refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, ext ++ [(n, (P.ep n).eval (K P.A st))], ?_, fun i v => ?_⟩
      · by_cases hin : i = n
        · subst hin; exact ⟨d, by simp, hdc⟩
        · simp only [hin, ↓reduceIte]; exact ih.ok i (by omega)
      · have : i ≠ n := by omega
        simp only [this, ↓reduceIte]; exact ih.rest i (by omega)
      · have : i ≠ n := fun hin => hok (hin ▸ hi)
        simp only [this, ↓reduceIte]; exact ih.keep i hi
      · simp only [hext, List.append_assoc]
      · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq, hmem]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨rfl, rfl⟩)
          · exact ⟨by omega, h2, h3⟩
          · exact ⟨Nat.lt_succ_self _, hok, rfl⟩
        · rintro ⟨h1, h2, h3⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | rfl
          · exact .inl ⟨h, h2, h3⟩
          · exact .inr ⟨rfl, h3⟩

theorem effs_post {P : Comp V} (hP : P.WF) {st : St V} (h : Base P.A st) (h0 : 0 ∈ st.rev)
    (e : Nat → Option (List (Key × V))) (l : List (Nat × V)) : EffPost P st e l P.nE (effs P st (e, l)) := by
  unfold effs
  rw [ite_eq_left h0]
  exact effs_fold hP h h0 e l P.nE

/-! ## Every state between two operations -/

/-- The invariants of every state between two operations (sec-async-commit, sec-async-fork,
  sec-commitbatch step 7). -/
structure FInv (P : Comp V) (s : FSt V) : Prop where
  inv : Inv6 P.A s.st
  valid : Valid P.A s.st
  validH : ValidH P.A s.st
  forks : ∀ f ∈ s.forks, FkInv P.A s.st f ∧ FkValid P.A s.st f
  fnd : (s.forks.map (·.id)).Nodup
  eff : 0 ∈ s.st.rev → ∀ i < P.nE, EffOk P s.st (s.eff i)

theorem follow_forks (P : Comp V) (s : FSt V) (st' : St V) :
    (follow P s st').forks = s.forks.map (fun f => (revalB P.A st' f).1) := by
  simp [follow, List.map_map, Function.comp_def]

/-- Validation of the open batches of `s0` and of the forks, after an operation that gave `s0`. -/
theorem follow_inv {P : Comp V} (hP : P.WF) {s : FSt V} {s0 : St V} (i : Inv6 P.A s0)
    (hf : ∀ f ∈ s.forks, FkInv P.A s0 f) (hn : (s.forks.map (·.id)).Nodup) :
    FInv P (follow P s (revalAll P.A s0)) := by
  have hA := hP.app
  have i' := inv6_revalAll hA i
  obtain ⟨hV, hH⟩ := revalAll_valid P.A hA s0 i.base
  refine ⟨i', hV, hH, ?_, ?_, ?_⟩
  · intro f hf'
    rw [follow_forks] at hf'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf'
    have k : FkInv P.A (revalAll P.A s0) g := fk_sub (hf g hg) (sub_revalAll P.A s0) (fun _ h => h)
    exact ⟨fk_revalB hA i'.base k, fkValid_revalB hA i'.base k.runs k.nd⟩
  · rw [follow_forks, List.map_map]
    have : ((fun b : Batch V => b.id) ∘ fun f => (revalB P.A (revalAll P.A s0) f).1) = fun b => b.id := by
      funext b; exact (revalB_skel P.A _ b).1
    rw [this]; exact hn
  · intro h0 j hj
    exact (effs_post hP i'.base h0 s.eff s.elog).ok j hj

theorem op_rev {A : App V} {st st' : St V} (o : Op A st st') : ∀ B ∈ st.rev, B ∈ st'.rev := by
  cases o with
  | merge _ _ _ => exact fun _ h => h
  | commit _ _ _ => exact fun _ h => h
  | reveal _ => exact fun _ h => List.mem_cons_of_mem _ h

theorem op_follow {P : Comp V} (hP : P.WF) {s : FSt V} {s0 : St V} (i : FInv P s) (o : Op P.A s.st s0) :
    FInv P (follow P s (revalAll P.A s0)) :=
  follow_inv hP (op_inv hP.app i.inv i.valid i.validH o)
    (fun f hf => fk_sub (i.forks f hf).1 (sub_op o) (op_rev o)) i.fnd

theorem fadvance_inv {P : Comp V} (hP : P.WF) {s s' : FSt V} (i : FInv P s) (h : fadvance P s = some s') :
    FInv P s' := by
  obtain ⟨ha, he⟩ := fadvance_st h
  obtain ⟨s0, o, hs0⟩ := advance_op ha
  rw [he, hs0]
  exact op_follow hP i o

theorem fstab_inv {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → FInv P (fstab P n s)
  | 0, _, i => i
  | n + 1, s, i => by
    simp only [fstab]
    split
    · exact i
    · rename_i s' he; exact fstab_inv hP n (fadvance_inv hP i he)

/-! ## Inputs -/

theorem mem_insertB {f b : Batch V} {bs : List (Batch V)} (h : b ∈ insertB f bs) : b ∈ bs ∨ b = f := by
  simp only [insertB, List.mem_append, List.mem_filter, List.mem_cons] at h
  rcases h with h | h | h
  · exact .inl h.1
  · exact .inr h
  · exact .inl h.1

theorem insertB_self (f : Batch V) (bs : List (Batch V)) : f ∈ insertB f bs := by simp [insertB]

theorem insertB_old {f b : Batch V} {bs : List (Batch V)} (hb : b ∈ bs) (hne : b.id ≠ f.id) : b ∈ insertB f bs := by
  simp only [insertB, List.mem_append, List.mem_filter, List.mem_cons, decide_eq_true_eq]
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact .inl ⟨hb, h⟩
  · exact .inr (.inr ⟨hb, h⟩)

theorem insertB_sorted {f : Batch V} {bs : List (Batch V)} (h : bs.Pairwise (fun a b => a.id < b.id)) :
    (insertB f bs).Pairwise (fun a b => a.id < b.id) := by
  unfold insertB
  refine List.pairwise_append.2 ⟨h.filter _, List.pairwise_cons.2 ⟨fun b hb => ?_, h.filter _⟩, fun a ha b hb => ?_⟩
  · simpa using (List.mem_filter.1 hb).2
  · have h1 : a.id < f.id := by simpa using (List.mem_filter.1 ha).2
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · have h2 : f.id < b.id := by simpa using (List.mem_filter.1 hb).2
      omega

/-- A fork that becomes an open batch keeps the invariants (sec-async-fork-client, commit()
  step 3). -/
theorem insert_inv {A : App V} {st : St V} (i : Inv6 A st) {f : Batch V} (k : FkInv A st f) :
    Inv6 A { st with bs := insertB f st.bs, hist := st.hist ++ f.ws } := by
  have hso : (insertB f st.bs).Pairwise (fun a b => a.id < b.id) := insertB_sorted i.sorted
  have hall : ∀ {Q : Batch V → Prop}, (∀ b ∈ st.bs, Q b) → Q f → ∀ b ∈ insertB f st.bs, Q b := by
    intro Q h1 h2 b hb
    rcases mem_insertB hb with h | rfl
    · exact h1 b h
    · exact h2
  have hne : ∀ b ∈ st.bs, b.id ≠ f.id := fun b hb he => k.open' b hb (he ▸ i.si.own b hb)
  have B := i.base
  have S := i.si
  have C := i.ci
  refine ⟨⟨B.clock, ?_, hall B.fresh ⟨k.pos, k.lt⟩, hall B.act k.act, hall B.runs k.runs, hall B.nd k.nd, B.hact,
      B.hruns, B.hnd, B.shownWF, B.coh, B.revTop, B.revU, B.revNd, B.abortSig⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hso, ⟨?_, ?_, ?_, C.held, C.shownC, C.doneC⟩⟩
  · exact (List.pairwise_map.2 (hso.imp (fun h => Nat.ne_of_lt h)))
  · exact hall S.lt (by rw [k.ids]; intro j hj; rw [List.mem_singleton.1 hj]; exact k.lt)
  · exact hall S.own (by rw [k.ids]; simp)
  · intro a ha b hb hab x hxa hxb
    rcases mem_insertB ha with ha1 | ha1 <;> rcases mem_insertB hb with hb1 | hb1
    · exact S.disj a ha1 b hb1 hab x hxa hxb
    · rw [hb1, k.ids, List.mem_singleton] at hxb
      exact k.open' a ha1 (hxb ▸ hxa)
    · rw [ha1, k.ids, List.mem_singleton] at hxa
      exact k.open' b hb1 (hxa ▸ hxb)
    · exact hab (by rw [ha1, hb1])
  · intro ids hc x hx
    refine ⟨(S.cmt ids hc x hx).1, hall (S.cmt ids hc x hx).2 ?_⟩
    rw [k.ids, List.mem_singleton]
    intro he
    exact k.cmt ⟨ids, hc, he ▸ hx⟩
  · exact hall S.wsIds (fun w hw => by rw [k.ids, k.ws w hw]; simp)
  · exact hall (fun b hb w hw => List.mem_append_left _ (S.wsHist b hb w hw)) (fun w hw => List.mem_append_right _ hw)
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨h1, h2⟩ := S.hist w hw
      refine ⟨h1, ?_⟩
      rcases h2 with ⟨b, hb, hwb⟩ | h2
      · exact .inl ⟨b, insertB_old hb (hne b hb), hwb⟩
      · exact .inr h2
    · exact ⟨by rw [k.ws w hw]; exact k.lt, .inl ⟨f, insertB_self f _, hw⟩⟩
  · exact hall S.empty (fun hw => ⟨k.ids, k.empty hw⟩)
  · refine hall S.wsOf (fun hw x hx => ?_)
    obtain ⟨w, hw'⟩ := List.exists_mem_of_ne_nil _ hw
    rw [k.ids, List.mem_singleton] at hx
    exact ⟨w, hw', by rw [k.ws w hw', hx]⟩
  · exact hall C.own (fun r hr => by rw [k.ids, (k.own r hr).1]; simp)
  · exact hall C.seq (fun r hr _ => (k.own r hr).2)
  · exact hall C.pos (by rw [k.ids]; intro j hj; rw [List.mem_singleton.1 hj]; exact k.pos)

theorem inv6_pre {A : App V} {st : St V} (i : Inv6 A st) (e : Event V) : Inv6 A (pre st e) :=
  ⟨pre_base A st e i.base, pre_si i.si e, Row08.sorted_pre i.si i.sorted e, ci_pre i.ci i.base.clock e⟩

theorem inv6_clock {A : App V} {st : St V} (i : Inv6 A st) {t : Nat} (ht : st.clock ≤ t) :
    Inv6 A { st with clock := t + 1 } := by
  have B := i.base
  have S := i.si
  have C := i.ci
  exact ⟨⟨Nat.succ_pos _, B.ids, fun b hb => ⟨(B.fresh b hb).1, by have := (B.fresh b hb).2; simp only; omega⟩, B.act, B.runs, B.nd,
      B.hact, B.hruns, B.hnd, B.shownWF, B.coh, B.revTop, B.revU, B.revNd, B.abortSig⟩,
    ⟨fun b hb x hx => by have := S.lt b hb x hx; simp only; omega, S.own, S.disj,
      fun ids hc x hx => ⟨by have := (S.cmt ids hc x hx).1; simp only; omega, (S.cmt ids hc x hx).2⟩, S.wsIds, S.wsHist,
      fun w hw => ⟨by have := (S.hist w hw).1; simp only; omega, (S.hist w hw).2⟩, S.empty, S.wsOf⟩, i.sorted,
    ⟨C.own, C.seq, C.pos, C.held, C.shownC, C.doneC⟩⟩

theorem findFork_spec {s : FSt V} {t : Nat} {f : Batch V} (h : findFork s t = some f) : f ∈ s.forks ∧ f.id = t :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem fk_mono {A : App V} {st st' : St V} {f : Batch V} (k : FkInv A st f) (hc : st.clock ≤ st'.clock)
    (hr : st'.rev = st.rev) (ho : ∀ b ∈ st'.bs, f.id ∉ b.ids) (hl : ∀ i, Cmtd st' i → Cmtd st i) : FkInv A st' f :=
  ⟨k.ids, k.pos, Nat.lt_of_lt_of_le k.lt hc, k.ws, fun r hr' => hr ▸ k.act r hr', k.runs, k.nd, k.own, k.empty, ho,
    fun h => k.cmt (hl _ h)⟩

theorem pre_resolve_ids {st : St V} (r : Rid) (v : V) : ∀ b' ∈ (pre st (.resolve r v)).bs, ∃ b ∈ st.bs, b'.ids = b.ids := by
  intro b' hb'
  simp only [pre] at hb'
  split at hb'
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact ⟨b, hb, rfl⟩
  · exact ⟨b', hb', rfl⟩

theorem cmtd_pre {st : St V} (e : Event V) {i : Nat} (h : Cmtd (pre st e) i) : Cmtd st i := by
  obtain ⟨ids, h1, h2⟩ := h
  refine ⟨ids, ?_, h2⟩
  cases e with
  | update t ws => simp only [pre] at h1; split at h1 <;> exact h1
  | resolve r v =>
    simp only [pre] at h1
    split at h1
    · simp only [List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1 | h1
      · exact h1
      · cases h1
    · exact h1

theorem pre_clock_rev (st : St V) (e : Event V) : st.clock ≤ (pre st e).clock ∧ (pre st e).rev = st.rev := by
  cases e with
  | update t ws =>
    simp only [pre]; split
    · exact ⟨by simp only [addBatch]; omega, rfl⟩
    · exact ⟨Nat.le_refl _, rfl⟩
  | resolve r v => simp only [pre]; split <;> exact ⟨Nat.le_refl _, rfl⟩

/-- The part of an input before validation keeps the invariants. -/
theorem fpre_inv {P : Comp V} {s : FSt V} (i : FInv P s) (e : FEvent V) :
    Inv6 P.A (fpre P s e).st ∧ (∀ f ∈ (fpre P s e).forks, FkInv P.A (fpre P s e).st f) ∧
      ((fpre P s e).forks.map (·.id)).Nodup := by
  have hk := fun f hf => (i.forks f hf).1
  cases e with
  | input e =>
    have hcr := pre_clock_rev s.st e
    cases e with
    | update t ws =>
      refine ⟨inv6_pre i.inv (.update t ws), fun f hf => fk_mono (hk f hf) hcr.1 hcr.2 ?_ (fun _ => cmtd_pre _), i.fnd⟩
      intro b hb
      simp only [fpre, pre] at hb
      split at hb
      · simp only [addBatch, List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact (hk f hf).open' b hb
        · simp only [newBatch, List.mem_singleton]
          have := (hk f hf).lt; omega
      · exact (hk f hf).open' b hb
    | resolve r v =>
      refine ⟨inv6_pre i.inv (.resolve r v), fun f hf => ?_, ?_⟩
      · simp only [fpre] at hf
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
        have k := fk_mono (st' := pre s.st (.resolve r v)) (hk g hg) hcr.1 hcr.2 (fun b' hb' => by
          obtain ⟨b, hb, he⟩ := pre_resolve_ids r v b' hb'
          rw [he]; exact (hk g hg).open' b hb) (fun _ => cmtd_pre _)
        refine ⟨k.ids, k.pos, k.lt, k.ws, ?_, ?_, ?_, ?_, fun hw => by simp [k.empty hw], k.open', k.cmt⟩
        · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; rw [resolveRun_rid]; exact k.act y hy
        · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact resolveRun_wf (k.runs y hy)
        · simp only; rw [map_resolveRun_expr]; exact k.nd
        · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; rw [resolveRun_rid]; exact k.own y hy
      · simp only [fpre, List.map_map]; exact i.fnd
  | fork t ws =>
    simp only [fpre]
    split
    · rename_i ht
      refine ⟨inv6_clock i.inv ht, fun f hf => ?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton] at hf
        rcases hf with hf | rfl
        · have k := hk f hf
          exact ⟨k.ids, k.pos, by have := k.lt; simp only; omega, k.ws, k.act, k.runs, k.nd, k.own, k.empty, k.open', k.cmt⟩
        · have hc := i.inv.base.clock
          refine ⟨rfl, by simp only [newBatch]; omega, by simp only [newBatch]; omega, newBatch_ws t ws, by simp [newBatch], by simp [newBatch], by simp [newBatch],
            by simp [newBatch], fun _ => rfl, fun b hb hi => ?_, fun hcm => ?_⟩
          · have h1 := i.inv.si.lt b hb _ hi
            simp only [newBatch] at h1; omega
          · obtain ⟨ids, h1, h2⟩ := hcm
            have h3 := (i.inv.si.cmt ids h1 _ h2).1
            simp only [newBatch] at h3; omega
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨i.fnd, by simp, ?_⟩
        intro x hx y hy he
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        have h1 := (hk f hf).lt
        simp only [List.mem_singleton] at hy
        rw [he, hy] at h1
        simp only [newBatch] at h1; omega
    · exact ⟨i.inv, hk, i.fnd⟩
  | commitFork t =>
    simp only [fpre]
    cases hff : findFork s t with
    | none => exact ⟨i.inv, hk, i.fnd⟩
    | some f =>
      obtain ⟨hfm, hfid⟩ := findFork_spec hff
      refine ⟨insert_inv i.inv (hk f hfm), fun g hg => ?_, List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) i.fnd⟩
      obtain ⟨hgm, hgne⟩ := List.mem_filter.1 hg
      simp only [ne_eq, decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hgne
      refine fk_mono (hk g hgm) (Nat.le_refl _) rfl (fun b hb => ?_) (fun _ h => h)
      rcases mem_insertB hb with hb | rfl
      · exact (hk g hgm).open' b hb
      · rw [(hk b hfm).ids, List.mem_singleton]
        exact fun he => hgne (he.trans hfid)
  | discard t =>
    simp only [fpre]
    cases hff : findFork s t with
    | none => exact ⟨i.inv, hk, i.fnd⟩
    | some f =>
      exact ⟨i.inv, fun g hg => hk g (List.mem_filter.1 hg).1, List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) i.fnd⟩

theorem fstart_inv {P : Comp V} (hP : P.WF) {s : FSt V} (i : FInv P s) (e : FEvent V) : FInv P (fstart P s e) := by
  obtain ⟨h1, h2, h3⟩ := fpre_inv i e
  exact follow_inv hP h1 h2 h3

theorem forkReady_spec {s : FSt V} {e : FEvent V} {c : Batch V} (h : forkReady s e = some c) :
    c ∈ s.st.bs ∧ ready c = true ∧ ∃ t, e = .commitFork t ∧ c.id = t := by
  cases e with
  | commitFork t =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact ⟨h1, h2.2, t, rfl, h2.1⟩
  | _ => cases h

theorem ffirst_inv {P : Comp V} (hP : P.WF) {s : FSt V} (i : FInv P s) (e : FEvent V) : FInv P (ffirst P s e) := by
  have i1 := fstart_inv hP i e
  unfold ffirst
  split
  · rename_i c hc
    obtain ⟨h1, h2, _⟩ := forkReady_spec hc
    obtain ⟨s0, o, he⟩ := commitOrMerge_op (A := P.A) h1 h2
    rw [he]
    exact op_follow hP i1 o
  · exact i1

theorem finit0_inv {P : Comp V} (hP : P.WF) : FInv P (finit0 P) :=
  follow_inv (s := FSt.empty) hP ⟨empty_base P.A, empty_si, List.Pairwise.nil, ci_empty⟩ (by simp [FSt.empty]) (by simp [FSt.empty])

theorem freach_inv {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) : FInv P s := by
  induction h with
  | init => exact fstab_inv hP _ (finit0_inv hP)
  | step e _ ih => exact fstab_inv hP _ (ffirst_inv hP ih e)

/-- Every state between two operations satisfies the invariants. -/
theorem floop_inv {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) : FInv P s := by
  induction h with
  | init => exact finit0_inv hP
  | start e hr => exact fstart_inv hP (freach_inv hP hr) e
  | first e hr => exact ffirst_inv hP (freach_inv hP hr) e
  | next _ he ih => exact fadvance_inv hP ih he

/-- Nothing is left to do in a reachable state: no batch without pending work is open, and no conflict
  of step 3 of CommitBatch is left (sec-settlerun step 5, sec-commitbatch). -/
theorem fstab_noReady {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → measure P.A s.st ≤ n →
    NoReady P.A (fstab P n s).st := by
  intro n s i hm
  rw [fstab_st]
  exact (stab_inv hP.app n s.st i.inv.base i.valid i.validH hm).noReady

theorem freach_noReady {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) : NoReady P.A s.st := by
  cases h with
  | init => exact fstab_noReady hP _ (finit0_inv hP) (Nat.le_refl _)
  | step e hr => exact fstab_noReady hP _ (ffirst_inv hP (freach_inv hP hr) e) (Nat.le_refl _)

end SvelteAsync.Full.Pkg08Async03
