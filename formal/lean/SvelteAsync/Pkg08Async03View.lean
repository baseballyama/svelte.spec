/-
  Annex D.9 (SvelteAsync), work package 08-async-03: the view of a batch (async.batch.view), what the
  DOM shows of an open batch (async.batch.wait), and the validation of the open batches after a commit
  (async.batch.rebase).
-/
import SvelteAsync.Pkg08Async03Ready
import SvelteAsync.FullTheorems
import SvelteAsync.Lemmas

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteReactivity (Sig trueVal)
open SvelteAsync (W Rid latest srcVal dedup latest_spec latest_none)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The value of a source among a set of writes -/

/-- Two batches overlap: they write a common source (sec-async-commit). -/
def Overlap (a b : Batch V) : Prop := ∃ w ∈ a.ws, ∃ w' ∈ b.ws, w.src = w'.src

/-- `v` is the value of source `i` given by the writes that satisfy `M`: the value of the write to `i`
  of the latest batch, or the initial value if there is none (sec-async-batch-view: writes are ordered
  by the creation of the batch that made them). -/
def LastWrite (A : App V) (M : W V → Prop) (i : Nat) (v : V) : Prop :=
  (∃ w, M w ∧ w.src = i ∧ w.val = v ∧ ∀ w', M w' → w'.src = i → w'.bid ≤ w.bid) ∨ ((∀ w, M w → w.src ≠ i) ∧ v = A.init i)

theorem earlier_iff {a b : Batch V} : earlier b a = true ↔ a.id < b.id ∧ Overlap a b := by
  simp only [earlier, inter, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Overlap]
  constructor
  · rintro ⟨h, w, hw, w', hw', he⟩; exact ⟨h, w', hw', w, hw, he⟩
  · rintro ⟨h, w', hw', w, hw, he⟩; exact ⟨h, w, hw, w', hw', he⟩

theorem lastWrite_srcVal (A : App V) {l : List (W V)} {M : W V → Prop} (h : ∀ w, w ∈ l ↔ M w) (i : Nat) :
    LastWrite A M i (srcVal A.init l i) := by
  unfold srcVal
  cases hl : latest l i with
  | none => exact .inr ⟨fun w hw => latest_none hl w ((h w).2 hw), rfl⟩
  | some w =>
    obtain ⟨h1, h2, h3⟩ := latest_spec hl
    exact .inl ⟨w, (h w).1 h1, h2, rfl, fun w' hw' hs => h3 w' ((h w').2 hw') hs⟩

/-- The writes that the requirement puts in the view of `b` (async.batch.view, sec-async-batch-view):
  its own, those of the earlier open batches that are not forks and overlap it, and the committed
  ones. -/
def InView (s : FSt V) (b : Batch V) (w : W V) : Prop :=
  w ∈ b.ws ∨ (∃ a ∈ s.st.bs, a.id < b.id ∧ Overlap a b ∧ w ∈ a.ws) ∨ w ∈ s.st.done

theorem mem_view {s : FSt V} {b : Batch V} (w : W V) : w ∈ b.ws ++ folded s.st b ++ s.st.done ↔ InView s b w := by
  simp only [List.mem_append, folded, List.mem_flatten, List.mem_map, List.mem_filter, InView, or_assoc]
  constructor
  · rintro (h | ⟨l, ⟨a, ⟨ha, he⟩, rfl⟩, hw⟩ | h)
    · exact .inl h
    · obtain ⟨h1, h2⟩ := earlier_iff.1 he
      exact .inr (.inl ⟨a, ha, h1, h2, hw⟩)
    · exact .inr (.inr h)
  · rintro (h | ⟨a, ha, h1, h2, hw⟩ | h)
    · exact .inl h
    · exact .inr (.inl ⟨a.ws, ⟨a, ⟨ha, earlier_iff.2 ⟨h1, h2⟩⟩, rfl⟩, hw⟩)
    · exact .inr (.inr h)

/-! ## async.batch.view -/

/-- An open batch, or a fork, is valid in its view, and its runs are well formed. -/
theorem live_spec {P : Comp V} {s : FSt V} (i : FInv P s) {b : Batch V} (hb : Live s b) :
    (∀ j < P.A.nA, okJ P.A s.st (view P.A s.st b) (ownView P.A s.st b) b j) ∧ (∀ r ∈ b.runs, RunWF P.A r) ∧
      (b.runs.map (·.rid.expr)).Nodup ∧ (∀ r ∈ b.runs, r.rid.expr < P.A.nA ∧ P.A.pb r.rid.expr ∈ s.st.rev) := by
  rcases hb with hb | hb
  · exact ⟨i.valid b hb, i.inv.base.runs b hb, i.inv.base.nd b hb, i.inv.base.act b hb⟩
  · obtain ⟨k, v⟩ := i.forks b hb
    exact ⟨v, k.runs, k.nd, k.act⟩

/-- **The view of a batch** (async.batch.view). In every state between two operations, for every open
  batch or fork `b` and every evaluation of an async expression or async derived that `b` has started:
  there are source values `σ`, each one the value of the latest write among the writes of `b`, those
  of the earlier open batches that are not forks and overlap `b`, and the committed ones, such that
  every signal that the evaluation read (a source, or a derived, whose value is computed from `σ`) had
  its value for `σ`, and the request is the one that these values give. The writes of the other open
  batches are not among them (`view_excludes`). -/
theorem batch_view {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {b : Batch V} (hb : Live s b)
    {r : Run V} (hr : r ∈ b.runs) (hs : r.blk = false) :
    ∃ σ : Nat → V, (∀ i, LastWrite P.A (InView s b) i (σ i)) ∧
      (∀ x v, (Key.sig x, v) ∈ r.deps → v = trueVal P.A.g ⟨σ, fun _ => 0⟩ x) ∧
      ∃ po : Key → Option V, (∀ x, po (.sig x) = some (trueVal P.A.g ⟨σ, fun _ => 0⟩ x)) ∧
        (P.A.req r.rid.expr).run po = some (r.deps, r.req) := by
  have i := floop_inv hP h
  obtain ⟨hv, hw, hn, ha⟩ := live_spec i hb
  have hok := hv _ (ha r hr).1 (ha r hr).2
  rw [ownRun_of_nodup hn hr] at hok
  have hc := hok.1
  simp only [okRun, hs, Bool.false_eq_true, ↓reduceIte] at hc
  rw [cons_iff] at hc
  refine ⟨view P.A s.st b, fun j => lastWrite_srcVal P.A mem_view j, fun x v hx => ?_,
    bO P.A s.st (view P.A s.st b) b, fun x => rfl, ?_⟩
  · have := hc _ hx
    simp only [bO, Option.some.injEq] at this
    exact this.symm
  · obtain ⟨po, hpo⟩ := (hw r hr).2 hs
    exact KProg.run_cons hpo hc

/-- The ids that an open batch or a fork carries, against the other ones and the committed ones. -/
theorem live_ids {P : Comp V} {s : FSt V} (i : FInv P s) {b : Batch V} (hb : Live s b) :
    (∀ w ∈ b.ws, w.bid ∈ b.ids) ∧ (∀ x ∈ b.ids, 0 < x ∧ ¬ Cmtd s.st x) ∧ (∀ r ∈ b.runs, r.rid.bid ∈ b.ids) ∧
      b.id ∈ b.ids := by
  rcases hb with hb | hb
  · refine ⟨i.inv.si.wsIds b hb, fun x hx => ⟨i.inv.ci.pos b hb x hx, ?_⟩, i.inv.ci.own b hb, i.inv.si.own b hb⟩
    rintro ⟨ids, h1, h2⟩
    exact (i.inv.si.cmt ids h1 x h2).2 b hb hx
  · have k := (i.forks b hb).1
    refine ⟨fun w hw => by rw [k.ids, k.ws w hw]; simp, fun x hx => ?_, fun r hr => by rw [k.ids, (k.own r hr).1]; simp, by rw [k.ids]; simp⟩
    rw [k.ids, List.mem_singleton] at hx
    subst hx
    exact ⟨k.pos, k.cmt⟩

theorem live_disj {P : Comp V} {s : FSt V} (i : FInv P s) {a b : Batch V} (ha : Live s a) (hb : Live s b)
    (hne : a.id ≠ b.id) : ∀ x ∈ a.ids, x ∉ b.ids := by
  intro x hxa hxb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact i.inv.si.disj a ha b hb hne x hxa hxb
  · have k := (i.forks b hb).1
    rw [k.ids, List.mem_singleton] at hxb
    exact k.open' a ha (hxb ▸ hxa)
  · have k := (i.forks a ha).1
    rw [k.ids, List.mem_singleton] at hxa
    exact k.open' b hb (hxa ▸ hxb)
  · rw [(i.forks a ha).1.ids, List.mem_singleton] at hxa
    rw [(i.forks b hb).1.ids, List.mem_singleton] at hxb
    exact hne (hxa.symm.trans hxb)

/-- A committed write is a write of a committed batch, and so of no open batch and of no fork. -/
theorem done_not_live {P : Comp V} {s : FSt V} (i : FInv P s) {b : Batch V} (hb : Live s b) {w : W V}
    (hw : w ∈ s.st.done) : w.bid ∉ b.ids :=
  fun h => ((live_ids i hb).2.1 _ h).2 (i.inv.ci.doneC w hw)

/-- **The writes of the other open batches are not in the view** (async.batch.view): a write of another
  open batch `o` is not in the view of `b` if `o` is a fork, is later than `b`, or does not overlap
  `b`. -/
theorem view_excludes {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {b o : Batch V} (hb : Live s b)
    (ho : Live s o) (hne : o.id ≠ b.id) (hx : o ∈ s.forks ∨ b.id < o.id ∨ ¬ Overlap o b) :
    ∀ w ∈ o.ws, ¬ InView s b w := by
  have i := floop_inv hP h
  intro w hw hv
  have hwo := (live_ids i ho).1 w hw
  rcases hv with hv | ⟨a, ha, hlt, hov, hwa⟩ | hv
  · exact live_disj i ho hb hne _ hwo ((live_ids i hb).1 w hv)
  · by_cases hao : a.id = o.id
    · rcases hx with hx | hx | hx
      · have k := (i.forks o hx).1
        exact k.open' a ha (hao ▸ i.inv.si.own a ha)
      · omega
      · rcases ho with ho | ho
        · exact hx (eq_of_id i.inv.base.ids ha ho hao ▸ hov)
        · exact (i.forks o ho).1.open' a ha (hao ▸ i.inv.si.own a ha)
    · exact live_disj i (.inl ha) ho hao _ (i.inv.si.wsIds a ha w hwa) hwo
  · exact done_not_live i ho hv hwo

/-! ## The operations that commit -/

/-- One operation of the machine: a step of the settlement loop, or CommitBatch for a committed fork
  without pending work (sec-commitbatch, sec-async-fork-client). -/
inductive OpStep (P : Comp V) : FSt V → FSt V → Prop where
  | adv {s s' : FSt V} : fadvance P s = some s' → OpStep P s s'
  | fork {s : FSt V} {e : FEvent V} {c : Batch V} : FReach P s → forkReady (fstart P s e) e = some c →
      OpStep P (fstart P s e) (ffirst P s e)

/-- The operation commits the batch `c` (sec-commitbatch steps 6 to 9): `c` is open, has no pending
  work, and no earlier open batch overlaps it. -/
structure CommitStep (P : Comp V) (s s' : FSt V) (c : Batch V) : Prop where
  mem : c ∈ s.st.bs
  ready : ready c = true
  first : nearest s.st.bs c = none
  eq : s' = follow P s (revalAll P.A (commitB s.st c))

theorem commitOrMerge_cases {P : Comp V} {s : FSt V} {c : Batch V} (hc : c ∈ s.st.bs) (hr : ready c = true) :
    CommitStep P s (follow P s (commitOrMerge P.A s.st c)) c ∨
      ∃ a, nearest s.st.bs c = some a ∧ commitOrMerge P.A s.st c = revalAll P.A (mergeSt P.A s.st a c) := by
  cases hn : nearest s.st.bs c with
  | none => exact .inl ⟨hc, hr, hn, by unfold commitOrMerge; rw [hn]⟩
  | some a => exact .inr ⟨a, rfl, by unfold commitOrMerge; rw [hn]⟩

/-- **Every operation commits one batch, or commits nothing** (sec-commitbatch): an operation that does
  not commit leaves the commits, the committed writes and the committed values of the content that shows
  as they were. -/
theorem opStep_cases {P : Comp V} {s s' : FSt V} (o : OpStep P s s') :
    (∃ c, CommitStep P s s' c) ∨ Quiet P.A s.st s'.st := by
  cases o with
  | adv he =>
    obtain ⟨ha, hf⟩ := fadvance_st he
    obtain ⟨s0, op, hs0⟩ := advance_op ha
    cases op with
    | merge _ _ _ => rw [hs0]; exact .inr ((quiet_mergeSt _ _ _ _).trans (quiet_revalAll _ _))
    | commit hc hr hn => exact .inl ⟨_, hc, hr, hn, by rw [hf, hs0]⟩
    | reveal hB => rw [hs0]; exact .inr ((quiet_revealB _ (readyB_spec hB).2.2.1).trans (quiet_revalAll _ _))
  | fork hr hc =>
    rename_i s0 e c
    obtain ⟨h1, h2, _⟩ := forkReady_spec hc
    unfold ffirst
    rw [hc]
    rcases commitOrMerge_cases (P := P) h1 h2 with h3 | ⟨a, _, h3⟩
    · exact .inl ⟨c, h3⟩
    · refine .inr ?_
      simp only
      rw [h3]
      exact (quiet_mergeSt _ _ _ _).trans (quiet_revalAll _ _)

/-! ## async.batch.wait -/

/-- The state without anything that the batches `ids` committed: neither their writes nor the values of
  their runs. -/
def erase (ids : List Nat) (st : St V) : St V :=
  { st with done := st.done.filter (fun w => decide (w.bid ∉ ids)),
            shown := fun j => (st.shown j).bind (fun c => if c.rid.bid ∈ ids then none else some c) }

/-- **Nothing of an open batch is visible** (async.batch.wait). In every state between two operations,
  for every open batch or fork `b`: none of its writes is a committed write, no committed value is the
  outcome of one of its runs, and the DOM is the one of the state from which everything made by `b` (and
  by the batches merged into it) is erased. Synchronous expressions such as `{a}` therefore show the
  values without the batch, like the async values next to them. -/
theorem batch_wait {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {b : Batch V} (hb : Live s b) :
    (∀ w ∈ b.ws, w ∉ s.st.done) ∧ (∀ j c, s.st.shown j = some c → ∀ r ∈ b.runs, r.rid ≠ c.rid) ∧
      dom P.A (erase b.ids s.st) = dom P.A s.st := by
  have i := floop_inv hP h
  obtain ⟨h1, h2, h3, _⟩ := live_ids i hb
  have hsh : ∀ j c, s.st.shown j = some c → c.rid.bid ∉ b.ids := by
    intro j c hc hm
    rcases i.inv.ci.shownC j c hc with h0 | h0
    · have := (h2 _ hm).1; omega
    · exact (h2 _ hm).2 h0
  refine ⟨fun w hw hd => done_not_live i hb hd (h1 w hw), fun j c hc r hr he => hsh j c hc (he ▸ h3 r hr), ?_⟩
  have he : erase b.ids s.st = s.st := by
    unfold erase
    have e1 : s.st.done.filter (fun w => decide (w.bid ∉ b.ids)) = s.st.done :=
      List.filter_eq_self.2 (fun w hw => by simpa using done_not_live i hb hw)
    have e2 : (fun j => (s.st.shown j).bind (fun c => if c.rid.bid ∈ b.ids then none else some c)) = s.st.shown := by
      funext j
      cases hc : s.st.shown j with
      | none => rfl
      | some c => simp [hsh j c hc]
    rw [e1, e2]
  rw [he]

/-- **A change becomes visible only when its batch is committed, and a batch is committed only without
  pending work** (async.batch.wait): if an operation makes a write a committed write, or gives an
  expression whose content shows another committed value, then it commits a batch all of whose runs have
  settled; the write is one of this batch, and the value is the outcome of one of its runs. -/
theorem wait_until_commit {P : Comp V} {s s' : FSt V} (o : OpStep P s s') :
    (∀ w ∈ s'.st.done, w ∉ s.st.done → ∃ c, CommitStep P s s' c ∧ w ∈ c.ws ∧ ∀ r ∈ c.runs, r.out.isSome = true) ∧
    (∀ j, P.A.pb j ∈ s.st.rev → s'.st.shown j ≠ s.st.shown j →
      ∃ c, CommitStep P s s' c ∧ (∀ r ∈ c.runs, r.out.isSome = true) ∧
        ∃ r ∈ c.runs, r.rid.expr = j ∧ (s'.st.shown j).map (·.val) = r.out) := by
  rcases opStep_cases o with ⟨c, hc⟩ | q
  · have hall : ∀ r ∈ c.runs, r.out.isSome = true := by
      have := hc.ready; simpa only [ready, List.all_eq_true] using this
    refine ⟨fun w hw hn => ⟨c, hc, ?_, hall⟩, fun j _ hne => ⟨c, hc, hall, ?_⟩⟩
    · rw [hc.eq] at hw
      rcases List.mem_append.1 (show w ∈ c.ws ++ s.st.done from hw) with hw | hw
      · exact hw
      · exact absurd hw hn
    · rw [hc.eq] at hne ⊢
      change commitShown s.st c j ≠ _ at hne
      change ∃ r ∈ c.runs, r.rid.expr = j ∧ (commitShown s.st c j).map (·.val) = r.out
      unfold commitShown at hne ⊢
      cases hr : ownRun c.runs j with
      | none => rw [hr] at hne; exact absurd rfl hne
      | some r =>
        obtain ⟨hrm, hre⟩ := ownRun_mem hr
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hall r hrm)
        exact ⟨r, hrm, hre, by simp [hv]⟩
  · refine ⟨fun w hw hn => absurd (q.done ▸ hw) hn, fun j hj hne => absurd (q.shown j hj) hne⟩

/-! ## async.batch.rebase -/

/-- Expression `j` depends on a change of `b` (sec-async-batch-view): its committed value read a value
  that is another one with the writes and the async values of `b` over the committed state. -/
def Depends (A : App V) (st : St V) (b : Batch V) (j : Nat) : Prop :=
  ∃ c, st.shown j = some c ∧ ∃ q ∈ c.deps, bO A st (ownView A st b) b q.1 ≠ some q.2

/-- The values that run `r` read are those of the view of `b` (sec-async-batch-view). -/
def Current (A : App V) (st : St V) (b : Batch V) (r : Run V) : Prop :=
  ∀ q ∈ r.deps, bO A st (view A st b) b q.1 = some q.2

/-- The open batch or fork `b` after an operation that commits another batch. -/
theorem after_commit {P : Comp V} (hP : P.WF) {s s' : FSt V} (h : FLoop P s) {c b : Batch V}
    (hc : CommitStep P s s' c) (hb : Live s b) (hne : b.id ≠ c.id) :
    ∃ b', Live s' b' ∧ b'.id = b.id ∧ b'.ids = b.ids ∧ b'.ws = b.ws ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (r.out = none ∧ ∀ r0 ∈ b.runs, r0.rid ≠ r.rid) := by
  have i := floop_inv hP h
  have i0 := op_inv hP.app i.inv i.valid i.validH (.commit hc.mem hc.ready hc.first)
  have key : ∀ (st : St V) (B : Base P.A st) (x : Batch V), (∀ r ∈ x.runs, RunWF P.A r) → (x.runs.map (·.rid.expr)).Nodup →
      (∀ r ∈ x.runs, r.rid.bid = x.id → r.rid.seq < x.nseq) →
      ∀ r ∈ (revalB P.A st x).1.runs, r ∈ x.runs ∨ (r.out = none ∧ ∀ r0 ∈ x.runs, r0.rid ≠ r.rid) := by
    intro st B x h1 h2 h3 r hr
    rcases (revalB_spec P.A hP.app st B.shownWF x h1 h2).runs r hr with h4 | ⟨h4, _, h5, _⟩
    · exact .inl h4
    · rcases (revalB_rbA P.A st x h2 h3).runs r hr with h6 | ⟨h6, h7, _, _⟩
      · exact .inl h6
      · refine .inr ⟨h5, fun r0 hr0 he => ?_⟩
        have := h3 r0 hr0 (by rw [he, h6])
        rw [he] at this; omega
  rw [hc.eq]
  rcases hb with hb | hb
  · have hb0 : b ∈ (commitB s.st c).bs := mem_commitB.2 ⟨hb, hne⟩
    obtain ⟨e1, e2, e3⟩ := revalB_skel P.A (commitB s.st c) b
    refine ⟨(revalB P.A (commitB s.st c) b).1, .inl ?_, e1, e2, e3, key _ i0.base b (i.inv.base.runs b hb) (i.inv.base.nd b hb) (i.inv.ci.seq b hb)⟩
    show _ ∈ (revalAll P.A (commitB s.st c)).bs
    rw [revalAll_bs]
    exact List.mem_map_of_mem hb0
  · have k := (i.forks b hb).1
    obtain ⟨e1, e2, e3⟩ := revalB_skel P.A (revalAll P.A (commitB s.st c)) b
    refine ⟨(revalB P.A (revalAll P.A (commitB s.st c)) b).1, .inr ?_, e1, e2, e3,
      key _ (revalAll_base P.A hP.app _ i0.base) b k.runs k.nd (fun r hr _ => (k.own r hr).2)⟩
    rw [follow_forks]
    exact List.mem_map_of_mem hb

theorem commitStep_loop {P : Comp V} {s s' : FSt V} (h : FLoop P s) (o : OpStep P s s') : FLoop P s' := by
  cases o with
  | adv he => exact .next h he
  | fork hr _ => exact .first _ hr

/-- **The open batches are validated after a commit** (async.batch.rebase). When an operation commits a
  batch, consider any other open batch or fork `b`, `b'` being the same batch after the operation, and
  any async expression `j` whose content shows and that depends on a change of the batch. Then `b'` has
  a run of `j` whose values are those of the new view; and if the run of `j` that `b` had read a value
  that differs in the new view, or `b` had none, this is a new, pending run, so the batch waits for it.
  A batch is committed only without pending runs (`wait_until_commit`), hence after this validation. -/
theorem batch_rebase {P : Comp V} (hP : P.WF) {s s' : FSt V} (h : FLoop P s) (o : OpStep P s s') {c b : Batch V}
    (hc : CommitStep P s s' c) (hb : Live s b) (hne : b.id ≠ c.id) :
    ∃ b', Live s' b' ∧ b'.id = b.id ∧ b'.ids = b.ids ∧ b'.ws = b.ws ∧
      ∀ j < P.A.nA, P.A.pb j ∈ s'.st.rev → Depends P.A s'.st b' j →
        ∃ r', ownRun b'.runs j = some r' ∧ (r'.blk = false → Current P.A s'.st b' r') ∧
          ((ownRun b.runs j = none ∨ ∃ r, ownRun b.runs j = some r ∧ r.blk = false ∧ ¬ Current P.A s'.st b' r) →
            r'.out = none ∧ (∀ r0 ∈ b.runs, r0.rid ≠ r'.rid) ∧ ready b' = false) := by
  have i' := floop_inv hP (commitStep_loop h o)
  obtain ⟨b', hb', e1, e2, e3, hruns⟩ := after_commit hP h hc hb hne
  refine ⟨b', hb', e1, e2, e3, fun j hj hact hdep => ?_⟩
  have hok := (live_spec i' hb').1 j hj hact
  have hcok : cokJ P.A s'.st (ownView P.A s'.st b') b' j = false := by
    obtain ⟨x, hx, q, hq, hne'⟩ := hdep
    cases hck : cokJ P.A s'.st (ownView P.A s'.st b') b' j with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hcons⟩ := (cokJ_iff P.A s'.st _ b' j).1 hck
      rw [hx] at hy; cases hy
      exact absurd ((cons_iff _ _).1 hcons q hq) hne'
  cases hr' : ownRun b'.runs j with
  | none => rw [hr'] at hok; rw [hcok] at hok; cases hok
  | some r' =>
    rw [hr'] at hok
    obtain ⟨hm', he'⟩ := ownRun_mem hr'
    have hcur : r'.blk = false → Current P.A s'.st b' r' := by
      intro hbl
      have := hok.1
      simp only [okRun, hbl, Bool.false_eq_true, ↓reduceIte] at this
      exact (cons_iff _ _).1 this
    refine ⟨r', rfl, hcur, fun hold => ?_⟩
    have hnew : r' ∉ b.runs := by
      intro hm
      have hown := ownRun_of_nodup (live_spec (floop_inv hP h) hb).2.2.1 hm
      rw [he'] at hown
      rcases hold with hold | ⟨r, hr, hbl, hnc⟩
      · rw [hown] at hold; cases hold
      · rw [hown] at hr; cases hr
        exact hnc (hcur hbl)
    rcases hruns r' hm' with h1 | ⟨h1, h2⟩
    · exact absurd h1 hnew
    · exact ⟨h1, h2, not_ready_iff.2 ⟨r', hm', h1⟩⟩

/-- **The committed state is the view of the committed batch** (async.batch.view, async.batch.rebase,
  sec-commitbatch steps 6 and 7): after the commit of `c`, every source has the value that it had in the
  view of `c`, so the deriveds, the template and the effects are evaluated in this view; and the value of
  every run of `c` was computed with exactly the values that are now committed. -/
theorem commit_in_view {P : Comp V} (hP : P.WF) {s s' : FSt V} (h : FLoop P s) (o : OpStep P s s') {c : Batch V}
    (hc : CommitStep P s s' c) :
    (∀ i, sigma P.A s'.st i = view P.A s.st c i ∧ LastWrite P.A (InView s c) i (sigma P.A s'.st i)) ∧
      ∀ r ∈ c.runs, ∃ x, s'.st.shown r.rid.expr = some x ∧ r.out = some x.val ∧ x.rid = r.rid ∧ x.deps = r.deps ∧
        (∀ q ∈ r.deps, K P.A s'.st q.1 = q.2) ∧ r.req = (P.A.req r.rid.expr).eval (K P.A s'.st) := by
  have i := floop_inv hP h
  have i' := floop_inv hP (commitStep_loop h o)
  have hσ : ∀ x, sigma P.A s'.st x = view P.A s.st c x := by
    intro x
    rw [hc.eq]
    show srcVal P.A.init (c.ws ++ s.st.done) x = _
    simp [view, folded_of_nearest hc.first]
  refine ⟨fun x => ⟨hσ x, by rw [hσ x]; exact lastWrite_srcVal P.A mem_view x⟩, fun r hr => ?_⟩
  have hall : ∀ r ∈ c.runs, r.out.isSome = true := by
    have := hc.ready; simpa only [ready, List.all_eq_true] using this
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hall r hr)
  have hsh : s'.st.shown r.rid.expr = some ⟨r.rid, r.req, v, r.deps⟩ := by
    rw [hc.eq]
    show commitShown s.st c r.rid.expr = _
    simp [commitShown, ownRun_of_nodup (i.inv.base.nd c hc.mem) hr, hv]
  obtain ⟨h1, h2⟩ := i.inv.base.act c hc.mem r hr
  have hrev : P.A.pb r.rid.expr ∈ s'.st.rev := by rw [hc.eq]; exact h2
  obtain ⟨y, hy, hcons⟩ := i'.inv.base.coh _ h1 hrev
  rw [hsh] at hy; cases hy
  rw [cons_iff] at hcons
  have hd : ∀ q ∈ r.deps, K P.A s'.st q.1 = q.2 := fun q hq => by simpa using hcons q hq
  refine ⟨_, hsh, hv, rfl, rfl, hd, ?_⟩
  obtain ⟨_, _, po, hpo⟩ := i'.inv.base.shownWF _ _ hsh
  exact KProg.run_total_eq (KProg.run_cons hpo (fun q hq => by simp [hd q hq]))

/-- **The DOM never shows a value computed in an earlier view** (async.batch.rebase, async.batch.wait):
  in every state between two operations, the value of every async expression whose content shows was
  computed with the committed values of everything that its evaluation read, and the DOM is the template
  evaluated in this one state, with no value missing. -/
theorem never_torn {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) :
    (∀ j < P.A.nA, P.A.pb j ∈ s.st.rev → ∃ c, s.st.shown j = some c ∧ (∀ q ∈ c.deps, K P.A s.st q.1 = q.2) ∧
      c.req = (P.A.req j).eval (K P.A s.st)) ∧
    (0 ∈ s.st.rev → dom P.A s.st = some (renderO P.A.snip (PK P.A s.st) (fun B => decide (B ∈ s.st.rev)) P.A.tmpl 0) ∧
      ∀ d, dom P.A s.st = some d → DTok.val none ∉ d) := by
  have I := (floop_inv hP h).inv.base
  refine ⟨fun j hj hact => ?_, fun h0 => ?_⟩
  · obtain ⟨c, hc, hcc⟩ := I.coh j hj hact
    rw [cons_iff] at hcc
    have hd : ∀ q ∈ c.deps, K P.A s.st q.1 = q.2 := fun q hq => by simpa using hcc q hq
    refine ⟨c, hc, hd, ?_⟩
    obtain ⟨_, _, po, hpo⟩ := I.shownWF j c hc
    exact KProg.run_total_eq (KProg.run_cons hpo (fun q hq => by simp [hd q hq]))
  · have hr := render_coh I h0 P.A.tmpl 0 [] [] rfl (by simp) hP.app.tmpl
    have hd : dom P.A s.st = some (renderT P.A.snip (K P.A s.st) (fun j => (s.st.shown j).map (·.val))
        (fun B => decide (B ∈ s.st.rev)) P.A.tmpl 0) := by simp [dom, h0]
    exact ⟨by rw [hd, hr.1], fun d hd' => by rw [hd] at hd'; cases hd'; exact hr.2⟩

end SvelteAsync.Full.Pkg08Async03
