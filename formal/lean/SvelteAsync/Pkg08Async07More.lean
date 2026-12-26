/-
  Annex D.9 (SvelteAsync), work package 08-async-07, continued: three more invariants of the machine with blocks.
  `Ids`: open batches have different ids. `OutOK`: the outcome of a run is the one that its promise settled with, and
  a run is pending exactly while its promise has not settled. `OpW`: the latest evaluation of the operand of an await
  block, which the block shows, is that of the real world, or an open batch made it. From them: what an await block
  shows once no batch is open (async.expr.await-block), the steps of the processing of an input
  (async.batch.new-content), that no write is lost, and `unmount` (async.abort.destroy, async.expr.destroyed).
-/
import SvelteAsync.Pkg08Async07Thm

namespace SvelteAsync.Full.Pkg08Async07

set_option linter.unusedSectionVars false

open SvelteReactivity (Sig)
open SvelteAsync (W srcVal dedup)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- What holds after the mount, and is kept by the start of an update, by the record of an outcome and by every step of
  settlement, holds in every reachable state. (sec-async-commit) -/
theorem reach_ind {A : App V} {P : St V → Prop} (h0 : P (init A))
    (hu : ∀ st t ws, Inv A st → P st → st.clock ≤ t → P (validate A (addBatch st t ws)))
    (hs : ∀ st x o, Inv A st → P st → pendingRid st x = true → P (post A (record st x o)))
    (ha : ∀ st st', Inv A st → P st → advance A st = some st' → P st') {st : St V} (h : Reach A st) : P st := by
  have hset : ∀ s, Inv A s → P s → P (settle A s) := fun s h1 h2 =>
    (stab_ind (P := fun s => Inv A s ∧ P s) (fun s s' h e => ⟨inv_advance h.1 e, ha s s' h.1 h.2 e⟩) _ _ ⟨h1, h2⟩).2
  induction h with
  | init => exact h0
  | @step st e h ih =>
    have hinv := (reach_inv h).1
    cases e with
    | update t ws =>
      simp only [step]
      split
      · rename_i hc
        exact hset _ (inv_validate (core_addBatch hinv.core t ws) (wq_congr hinv.wq rfl rfl rfl rfl)) (hu st t ws hinv ih hc)
      · exact ih
    | settle x o =>
      simp only [step]
      split
      · rename_i hp
        exact hset _ ⟨core_post (core_record hinv.core x o), bok_post (bok_record hinv.bok x o), wq_post⟩ (hs st x o hinv ih hp)
      · exact ih

/-! ## The ids of the open batches -/

/-- The open batches have different ids, smaller than that of the next batch, and each is one of its own ids.
  (sec-async-commit) -/
structure Ids (st : St V) : Prop where
  nodup : (st.bs.map (·.id)).Nodup
  lt : ∀ b ∈ st.bs, b.id < st.clock
  self : ∀ b ∈ st.bs, b.id ∈ b.ids

theorem Ids.eq {st : St V} (h : Ids st) {a b : Batch V} (ha : a ∈ st.bs) (hb : b ∈ st.bs) (e : a.id = b.id) : a = b := by
  have := h.nodup
  revert ha hb
  generalize st.bs = bs at this
  induction bs with
  | nil => intro ha; cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at this
    intro ha hb
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · exact absurd (List.mem_map.2 ⟨b, hb', by rw [← e, ha']⟩) this.1
    · exact absurd (List.mem_map.2 ⟨a, ha', by rw [e, hb']⟩) this.1
    · exact ih this.2 ha' hb'

/-- The batches of a validated state are those from before it, with other runs. (sec-commitbatch, step 1) -/
theorem validate_bs {A : App V} {st : St V} {b' : Batch V} (h : b' ∈ (validate A st).bs) :
    ∃ b ∈ st.bs, ∃ acc, (∀ a ∈ acc, a ∈ (validate A st).bs) ∧ b' = { b with runs := valRuns A st acc b } := by
  obtain ⟨_, _, s3, _, _⟩ := valL_spec (A := A) (st := st) st.bs []
  obtain ⟨b, hb, acc, h1, h2, _⟩ := (s3 b' h).resolve_left (by simp)
  exact ⟨b, hb, acc, h1, h2⟩

theorem validate_mem {A : App V} {st : St V} {b : Batch V} (h : b ∈ st.bs) :
    ∃ acc, { b with runs := valRuns A st acc b } ∈ (validate A st).bs := by
  obtain ⟨_, _, _, s4, _⟩ := valL_spec (A := A) (st := st) st.bs []
  obtain ⟨acc, h1, _⟩ := s4 b h
  exact ⟨acc, h1⟩

theorem ids_validate {A : App V} {st : St V} (h : Ids st) : Ids (validate A st) := by
  refine ⟨?_, ?_, ?_⟩
  · have : (validate A st).bs.map (·.id) = st.bs.map (·.id) := by
      have := congrArg (List.map Prod.fst) (validate_key (A := A) (st := st))
      simpa only [List.map_map, Function.comp_def, Batch.key] using this
    rw [this]; exact h.nodup
  · intro b' hb'
    obtain ⟨b, hb, _, _, rfl⟩ := validate_bs hb'
    exact h.lt b hb
  · intro b' hb'
    obtain ⟨b, hb, _, _, rfl⟩ := validate_bs hb'
    exact h.self b hb

theorem ids_merge {st : St V} (h : Ids st) (a c : Batch V) (ha : a ∈ st.bs) : Ids (mergeB st a c) := by
  refine ⟨?_, ?_, ?_⟩
  · have : (mergeB st a c).bs.map (·.id) = (st.bs.filter (fun x => decide (x.id ≠ c.id))).map (·.id) := by
      simp only [mergeB, List.map_map]
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply]
      split
      · rename_i e; exact e.symm
      · rfl
    rw [this]
    exact h.nodup.sublist (List.filter_sublist.map _)
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    split
    · exact h.lt a ha
    · exact h.lt x (List.mem_filter.1 hx).1
  · intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    split
    · exact List.mem_append_left _ (h.self a ha)
    · exact h.self x (List.mem_filter.1 hx).1

theorem ids_commit {A : App V} {st : St V} (h : Ids st) (c : Batch V) : Ids (post A (commitB A st c)) :=
  ⟨h.nodup.sublist (List.filter_sublist.map _), fun b hb => h.lt b (List.mem_filter.1 hb).1,
    fun b hb => h.self b (List.mem_filter.1 hb).1⟩

theorem ids_advance {A : App V} {st st' : St V} (h : Ids st) (e : advance A st = some st') : Ids st' := by
  rcases advance_cases e with ⟨a, ha, c, _, _, rfl⟩ | ⟨c, _, _, _, rfl⟩
  · exact ids_validate (ids_merge h a c ha)
  · exact ids_validate (ids_commit h c)

theorem ids_addBatch {st : St V} (h : Ids st) {t : Nat} (ws : List (Nat × V)) (ht : st.clock ≤ t) : Ids (addBatch st t ws) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [addBatch, List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.2 ⟨h.nodup, by simp, ?_⟩
    intro x hx y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    rw [List.mem_singleton.1 hy]
    have := h.lt b hb
    omega
  · intro b hb
    show b.id < t + 1
    rcases List.mem_append.1 hb with hb | hb
    · have := h.lt b hb; omega
    · rw [List.mem_singleton.1 hb]; exact Nat.lt_succ_self _
  · intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · exact h.self b hb
    · rw [List.mem_singleton.1 hb]; exact List.mem_singleton_self _

theorem ids_record {A : App V} {st : St V} (h : Ids st) (x : RId V) (o : Out V) : Ids (post A (record st x o)) := by
  refine ⟨?_, ?_, ?_⟩
  · have : (post A (record st x o)).bs.map (·.id) = st.bs.map (·.id) := by
      show (st.bs.map _).map _ = _
      rw [List.map_map]; rfl
    rw [this]; exact h.nodup
  · intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact h.lt b0 hb0
  · intro b hb
    obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
    exact h.self b0 hb0

theorem ids_init (A : App V) : Ids (init A) :=
  ⟨List.nodup_nil, fun b hb => (by cases hb), fun b hb => (by cases hb)⟩

theorem reach_ids {A : App V} {st : St V} (h : Reach A st) : Ids st :=
  reach_ind (P := Ids) (ids_init A) (fun _ _ ws _ h ht => ids_validate (ids_addBatch h ws ht)) (fun _ x o _ h _ => ids_record h x o)
    (fun _ _ _ h e => ids_advance h e) h

/-! ## The outcomes of the runs -/

/-- The outcome of a run is the one that its promise settled with: a run that some world has shows the outcome `o` if
  its settlement with `o` is in the log, and only then. (sec-settlerun, async.expr.value) -/
structure OutOK (st : St V) : Prop where
  sound : ∀ r ∈ held st, ∀ o, r.out = some o → .settle r.rid o ∈ st.log
  full : ∀ x o, .settle x o ∈ st.log → x.seq < st.nseq ∧ ∀ r ∈ held st, r.rid = x → r.out = some o

theorem out_congr {s t : St V} (h : OutOK s) (hl : ∀ x o, .settle x o ∈ t.log ↔ .settle x o ∈ s.log) (hn : s.nseq ≤ t.nseq)
    (hh : ∀ r ∈ held t, (∃ r0 ∈ held s, r0.rid = r.rid ∧ r0.out = r.out) ∨ (s.nseq ≤ r.rid.seq ∧ r.out = none)) : OutOK t := by
  constructor
  · intro r hr o ho
    rcases hh r hr with ⟨r0, h0, h1, h2⟩ | ⟨_, h2⟩
    · rw [hl, ← h1]; exact h.sound r0 h0 o (h2.trans ho)
    · rw [h2] at ho; cases ho
  · intro x o hx
    obtain ⟨h1, h2⟩ := h.full x o ((hl x o).1 hx)
    refine ⟨Nat.lt_of_lt_of_le h1 hn, fun r hr e => ?_⟩
    rcases hh r hr with ⟨r0, h0, h3, h4⟩ | ⟨h3, _⟩
    · rw [← h4]; exact h2 r0 h0 (h3.trans e)
    · rw [e] at h3; omega

theorem out_validate {A : App V} {st : St V} (h : OutOK st) : OutOK (validate A st) := by
  refine out_congr h ?_ (Nat.le_succ _) ?_
  · intro x o
    show _ ∈ st.log ++ _ ↔ _
    simp
  · obtain ⟨_, _, _, _, s5⟩ := valL_spec (A := A) (st := st) st.bs []
    have key : ∀ b ∈ st.bs, ∀ acc, ∀ r ∈ valRuns A st acc b,
        (∃ r0 ∈ held st, r0.rid = r.rid ∧ r0.out = r.out) ∨ (st.nseq ≤ r.rid.seq ∧ r.out = none) := by
      intro b hb acc r hr
      rcases (mem_valRuns hr).2.2 with h1 | ⟨r0, h0, _, h1⟩
      · rw [h1]; exact .inr ⟨Nat.le_refl _, rfl⟩
      · exact .inl ⟨r0, mem_held.2 (.inr (.inr ⟨b, hb, h0⟩)), by rw [h1], by rw [h1]⟩
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b', hb', hr⟩
    · exact .inl ⟨r, mem_held.2 (.inl hr), rfl, rfl⟩
    · rcases List.mem_append.1 (List.mem_filter.1 hr).1 with hr | hr
      · obtain ⟨b, hb, acc, _, hf⟩ := s5 r (List.mem_reverse.1 (List.mem_filter.1 hr).1)
        exact key b hb acc r (mem_fresh.1 hf).1
      · exact .inl ⟨r, mem_held.2 (.inr (.inl hr)), rfl, rfl⟩
    · obtain ⟨b, hb, acc, _, rfl⟩ := validate_bs hb'
      exact key b hb acc r hr

theorem mem_post_log {A : App V} {st : St V} {x : RId V} {o : Out V} : .settle x o ∈ (post A st).log ↔ .settle x o ∈ st.log := by
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · exact h
      · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
    · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
  · intro h; exact List.mem_append_left _ (List.mem_append_left _ h)

theorem out_advance {A : App V} {st st' : St V} (h : OutOK st) (e : advance A st = some st') : OutOK st' := by
  rcases advance_cases e with ⟨a, ha, c, hc, _, rfl⟩ | ⟨c, hc, _, _, rfl⟩
  · refine out_validate (out_congr h (fun _ _ => Iff.rfl) (Nat.le_refl _) fun r hr => .inl ⟨r, ?_, rfl, rfl⟩)
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · exact mem_held.2 (.inl hr)
    · exact mem_held.2 (.inr (.inl hr))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      split at hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact mem_held.2 (.inr (.inr ⟨c, hc, hr⟩))
        · exact mem_held.2 (.inr (.inr ⟨a, ha, (List.mem_filter.1 hr).1⟩))
      · exact mem_held.2 (.inr (.inr ⟨y, (List.mem_filter.1 hy).1, hr⟩))
  · refine out_validate (out_congr h (fun x o => mem_post_log.trans ?_) (Nat.le_refl _) fun r hr => .inl ?_)
    · show _ ∈ st.log ++ _ ↔ _
      simp
    · rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
      · obtain ⟨i, _, r0, h0, rfl⟩ := mem_keep.1 hr
        refine ⟨r0, ?_, rfl, rfl⟩
        rcases List.mem_append.1 (look_some h0).1 with h0 | h0
        · exact mem_held.2 (.inr (.inr ⟨c, hc, h0⟩))
        · exact mem_held.2 (.inl h0)
      · exact ⟨r, mem_held.2 (.inr (.inl hr)), rfl, rfl⟩
      · exact ⟨r, mem_held.2 (.inr (.inr ⟨b, (List.mem_filter.1 hb).1, hr⟩)), rfl, rfl⟩

theorem setOut_out {x : RId V} {o : Out V} {r : Run V} :
    (setOut x o r).out = if r.rid = x ∧ r.out = none then some o else r.out := by
  simp only [setOut]; split <;> rfl

theorem out_record {A : App V} {st : St V} (hc : Core A st) (h : OutOK st) {x : RId V} (o : Out V) (hp : pendingRid st x = true) :
    OutOK (post A (record st x o)) := by
  -- a run `x` that some world has is pending, so every world has it as pending
  obtain ⟨r1, h1, e1, o1⟩ : ∃ r ∈ held st, r.rid = x ∧ r.out = none := by
    simp only [pendingRid, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Option.any_eq_true,
      Option.isNone_iff_eq_none] at hp
    rcases hp with ⟨_, (⟨r, hr, e, ho⟩ | ⟨r, hr, e, ho⟩) | ⟨b, hb, r, hr, e, ho⟩⟩ | ⟨r, hr, e, ho⟩
    · exact ⟨r, mem_held.2 (.inl hr), e, ho⟩
    · exact ⟨r, mem_held.2 (.inr (.inl hr)), e, ho⟩
    · exact ⟨r, mem_held.2 (.inr (.inr ⟨b, hb, hr⟩)), e, ho⟩
    · exact ⟨r, mem_held.2 (.inr (.inl (look_some hr).1)), e, ho⟩
  have hnone : ∀ r ∈ held st, r.rid = x → r.out = none := by
    intro r hr e
    cases ho : r.out with
    | none => rfl
    | some o' =>
      have := (h.full x o' (e ▸ h.sound r hr o' ho)).2 r1 h1 e1
      rw [o1] at this; cases this
  have hlog : ∀ y o', .settle y o' ∈ (post A (record st x o)).log ↔ .settle y o' ∈ st.log ∨ (y = x ∧ o' = o) := by
    intro y o'
    rw [mem_post_log]
    show _ ∈ st.log ++ _ ↔ _
    simp
  have hheld : ∀ r ∈ held (post A (record st x o)), ∃ r0 ∈ held st, r = setOut x o r0 := fun r hr => mem_held_record hr
  constructor
  · intro r hr o' ho
    obtain ⟨r0, h0, rfl⟩ := hheld r hr
    rw [setOut_rid, hlog]
    rw [setOut_out] at ho
    split at ho
    · rename_i hx; cases ho; exact .inr ⟨hx.1, rfl⟩
    · exact .inl (h.sound r0 h0 o' ho)
  · intro y o' hy
    rcases (hlog y o').1 hy with hy | ⟨rfl, rfl⟩
    · obtain ⟨h2, h3⟩ := h.full y o' hy
      refine ⟨h2, fun r hr e => ?_⟩
      obtain ⟨r0, h0, rfl⟩ := hheld r hr
      rw [setOut_rid] at e
      have := h3 r0 h0 e
      rw [setOut_out, this]; simp
    · refine ⟨e1 ▸ hc.seq r1 h1, fun r hr e => ?_⟩
      obtain ⟨r0, h0, rfl⟩ := hheld r hr
      rw [setOut_rid] at e
      rw [setOut_out, ite_eq_left ⟨e, hnone r0 h0 e⟩]

theorem out_init (A : App V) : OutOK (init A) := by
  have hl : ∀ x o, .settle x o ∉ (init A).log := by
    intro x o hx
    have := mem_post_log.1 hx
    obtain ⟨_, _, e⟩ := List.mem_map.1 this
    cases e
  refine ⟨fun r hr o ho => ?_, fun x o hx => absurd hx (hl x o)⟩
  have : r ∈ (asyncs A (sg A [])).map (mkRun (sg A []) 0 0) := by
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, _⟩
    · exact hr
    · exact (List.mem_filter.1 hr).1
    · cases hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 this
  cases ho

/-- async.expr.value, async.expr.await-block, async.pending.destroyed-work: in every reachable state, a run that some
  world has is pending exactly while its promise has not settled, and its outcome is what its promise settled with. -/
theorem outcome_iff {A : App V} {st : St V} (h : Reach A st) {r : Run V} (hr : r ∈ held st) (o : Out V) :
    r.out = some o ↔ .settle r.rid o ∈ st.log := by
  have : OutOK st := reach_ind (P := OutOK) (out_init A)
    (fun st t ws _ h _ => out_validate (out_congr h (fun _ _ => Iff.rfl) (Nat.le_refl _) fun r hr => .inl ⟨r, by rwa [held_addBatch] at hr, rfl, rfl⟩))
    (fun st x o hi h hp => out_record hi.core h o hp) (fun _ _ _ h e => out_advance h e) h
  exact ⟨this.sound r hr o, fun hx => (this.full _ o hx).2 r hr rfl⟩

/-! ## The run that an await block shows -/

/-- The latest evaluation of the operand of an await block of the real world is the run of the real world, or was made by
  a batch that is still open. (sec-async-await-block) -/
def OpW (st : St V) : Prop :=
  ∀ p r a, look st.recs p = some r → isOp r = true → look st.aw p = some a → a.rid = r.rid ∨ ∃ b ∈ st.bs, a.rid.bid ∈ b.ids

/-- `a` was evaluated by an open batch other than `b`. (sec-async-await-block) -/
def Other (st : St V) (b : Batch V) (a : Run V) : Prop := ∃ b' ∈ st.bs, b'.id ≠ b.id ∧ a.rid.bid ∈ b'.ids

/-- For a batch: the same for its own run, and for the run of the real world if the batch has none and its view includes
  no other batch. (sec-async-await-block) -/
structure OpB (A : App V) (st : St V) : Prop where
  own : ∀ b ∈ st.bs, ∀ p r a, look b.runs p = some r → isOp r = true → look st.aw p = some a → a.rid = r.rid ∨ Other st b a
  none_ : ∀ b ∈ st.bs, nearest st.bs b = none → ∀ i ∈ asyncs A (view A st b), i.kind = .op → look b.runs i.path = none →
    ∀ r a, look st.recs i.path = some r → look st.aw i.path = some a → a.rid = r.rid ∨ Other st b a

theorem stale_false {st : St V} {b : Batch V} {own : Bool} {r a : Run V} (h : stale st b own r = false) (hk : r.inst.kind = .op)
    (ha : look st.aw r.inst.path = some a) : a.rid = r.rid ∨ Other st b a := by
  by_cases e : a.rid = r.rid
  · exact .inl e
  · simp only [stale, hk, ha, Option.any_some, beq_self_eq_true, Bool.true_and, ne_eq, e, not_false_eq_true, decide_true,
      List.all_eq_false, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, not_or,
      Classical.not_not] at h
    obtain ⟨b', h1, ⟨h2, h3⟩, _⟩ := h
    exact .inr ⟨b', h1, h3, h2⟩

theorem valRuns_look {A : App V} {st : St V} {acc : List (Batch V)} {b : Batch V} {i : Inst V} (hi : i ∈ asyncs A (view A st b)) :
    look (valRuns A st acc b) i.path = pick (view A st b) (stale st b) b.runs (baseOf st.recs acc b) b.id st.nseq i :=
  look_filterMap (fun j r h => by rw [pick_inst h]) (fun j hj hp => selected_eq (mem_asyncs.1 hj).1 (mem_asyncs.1 hi).1 hp) hi

theorem look_valRuns {A : App V} {st : St V} {acc : List (Batch V)} {b : Batch V} {r : Run V} (h : r ∈ valRuns A st acc b) :
    look (valRuns A st acc b) r.inst.path = some r := by
  obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 h
  have e := pick_inst h
  subst e
  rw [valRuns_look hi, h]

/-- The latest evaluation at the place of an await block after a validation: one that the validation started, by a batch
  `b`, or the one from before it, if it started none there. (sec-commitbatch, step 1) -/
theorem latest_validate {A : App V} {st : St V} (hc : Core A st) {σ : Sig → V} {i : Inst V} (hi : Selected A σ i)
    (hk : i.kind = .op) {a : Run V} (h : look (validate A st).aw i.path = some a) :
    (∃ b acc, { b with runs := valRuns A st acc b } ∈ (validate A st).bs ∧ b ∈ st.bs ∧ a.rid.bid = b.id ∧
      look (valRuns A st acc b) i.path = some a) ∨
    (look st.aw i.path = some a ∧ ∀ b' ∈ (validate A st).bs, ∀ r ∈ b'.runs, r.inst.path = i.path → r.rid.seq ≠ st.nseq) := by
  obtain ⟨_, _, s3, _, s5⟩ := valL_spec (A := A) (st := st) st.bs []
  have hrun : ∀ b ∈ st.bs, ∀ acc, ∀ r ∈ fresh b.runs (valRuns A st acc b), r = mkRun (view A st b) b.id st.nseq r.inst := by
    intro b hb acc r hr
    obtain ⟨h1, h2⟩ := mem_fresh.1 hr
    refine (mem_valRuns h1).2.2.resolve_right ?_
    rintro ⟨r0, h0, _, e⟩
    exact Bool.eq_false_iff.1 h2 (hasRid_iff.2 ⟨r0, h0, by rw [e]⟩)
  have hrw : ∀ r ∈ (valL A st [] st.bs).2.1, RW A r := by
    intro r hr
    obtain ⟨b, hb, acc, _, hf⟩ := s5 r hr
    rw [hrun b hb acc r hf]; exact mkRun_rw (mem_valRuns (mem_fresh.1 hf).1).1 _ _
  have hop : ∀ r : Run V, RW A r → r.inst.path = i.path → isOp r = true := by
    intro r h1 h2
    simp [isOp, (h1.same hi h2).1, hk]
  have hex : exists_ A st i.path = true := by
    have := (List.mem_filter.1 (look_some h).1).2
    rwa [(look_some h).2] at this
  have hl : look (validate A st).aw i.path = (look (valL A st [] st.bs).2.1.reverse i.path).or (look st.aw i.path) := by
    show look (((valL A st [] st.bs).2.1.reverse.filter isOp ++ st.aw).filter (fun r => exists_ A st r.inst.path)) _ = _
    rw [look_filter (fun r' _ hp => by rw [hp]; exact hex), look_append,
      look_filter (fun r' hr' hp => hop r' (hrw r' (List.mem_reverse.1 hr')) hp)]
  rw [hl] at h
  cases hq : look (valL A st [] st.bs).2.1.reverse i.path with
  | some a' =>
    rw [hq] at h; cases h
    obtain ⟨h1, h2⟩ := look_some hq
    obtain ⟨b, hb, acc, h3, h4⟩ := s5 a (List.mem_reverse.1 h1)
    refine .inl ⟨b, acc, h3, hb, by rw [hrun b hb acc a h4]; rfl, ?_⟩
    rw [← h2]; exact look_valRuns (mem_fresh.1 h4).1
  | none =>
    rw [hq] at h
    refine .inr ⟨by simpa using h, fun b' hb' r hr hp e => ?_⟩
    obtain ⟨b, hb, acc, _, rfl, hf⟩ := (s3 b' hb').resolve_left (by simp)
    refine look_none.1 hq r (List.mem_reverse.2 (hf r (mem_fresh.2 ⟨hr, Bool.eq_false_iff.2 fun hh => ?_⟩))) hp
    obtain ⟨r1, h1, e1⟩ := hasRid_iff.1 hh
    have := hc.seq r1 (mem_held.2 (.inr (.inr ⟨b, hb, h1⟩)))
    rw [e1, e] at this
    exact Nat.lt_irrefl _ this

theorem op_validate {A : App V} {st : St V} (hc : Core A st) (hid : Ids st) (h : OpW st) :
    OpW (validate A st) ∧ OpB A (validate A st) := by
  have hid' : Ids (validate A st) := ids_validate hid
  have hother : ∀ b b1 : Batch V, b1 ∈ st.bs → b1.id ≠ b.id → ∀ a : Run V, a.rid.bid ∈ b1.ids → Other (validate A st) b a := by
    intro b b1 h1 h2 a h3
    obtain ⟨acc, h4⟩ := validate_mem (A := A) h1
    exact ⟨_, h4, h2, h3⟩
  have hopen : ∀ b a, Other st b a → Other (validate A st) b a := by
    rintro b a ⟨b1, h1, h2, h3⟩
    exact hother b b1 h1 h2 a h3
  refine ⟨?_, ?_, ?_⟩
  · intro p r a h1 h2 h3
    obtain ⟨h4, rfl⟩ := look_some h1
    have hs := (mem_asyncs.1 (hc.mem r h4)).1
    rcases latest_validate hc hs (by simpa [isOp] using h2) h3 with ⟨b, acc, g1, g2, g3, _⟩ | ⟨g1, _⟩
    · exact .inr ⟨_, g1, by rw [g3]; exact hid.self b g2⟩
    · refine (h _ r a h1 h2 g1).imp id ?_
      rintro ⟨b, hb, hm⟩
      obtain ⟨acc, h5⟩ := validate_mem (A := A) hb
      exact ⟨_, h5, hm⟩
  · intro b' hb' p r a h1 h2 h3
    obtain ⟨b, hb, acc, _, rfl⟩ := validate_bs hb'
    obtain ⟨h4, rfl⟩ := look_some h1
    have hi := (mem_valRuns h4).1
    have hk : r.inst.kind = .op := by simpa [isOp] using h2
    rcases latest_validate hc (mem_asyncs.1 hi).1 hk h3 with ⟨b1, acc1, g1, g2, g3, g4⟩ | ⟨g1, g2⟩
    · by_cases e : b1.id = b.id
      · have := hid'.eq g1 hb' e
        have hr : valRuns A st acc1 b1 = valRuns A st acc b := congrArg Batch.runs this
        rw [hr] at g4
        rw [show look (valRuns A st acc b) r.inst.path = some r from h1] at g4
        cases g4; exact .inl rfl
      · exact .inr (hother _ b1 g2 e a (by rw [g3]; exact hid.self b1 g2))
    · have hp := h1
      rw [show look ({ b with runs := valRuns A st acc b } : Batch V).runs r.inst.path = _ from valRuns_look hi] at hp
      rcases pick_kept hp with e | ⟨r0, q1, q2, q3⟩
      · exact absurd (by rw [e]; rfl) (g2 _ hb' r h4 rfl)
      · obtain ⟨q4, q5⟩ := look_some q1
        have hs := (hc.rw_ r0 (mem_held.2 (.inr (.inr ⟨b, hb, q4⟩)))).same (mem_asyncs.1 hi).1 q5
        have := stale_false q2 (hs.1.trans hk) (by rw [q5]; exact g1)
        rw [q3]
        exact this.imp id (hopen b a)
  · intro b' hb' hn i hi hk h1 r a h2 h3
    obtain ⟨b, hb, acc, hacc, rfl⟩ := validate_bs hb'
    have hv : view A (validate A st) { b with runs := valRuns A st acc b } = view A st b := view_congr rfl validate_key rfl
    rw [hv] at hi
    rcases latest_validate hc (mem_asyncs.1 hi).1 hk h3 with ⟨b1, acc1, g1, g2, g3, g4⟩ | ⟨g1, g2⟩
    · by_cases e : b1.id = b.id
      · have := hid'.eq g1 hb' e
        have hr : valRuns A st acc1 b1 = valRuns A st acc b := congrArg Batch.runs this
        rw [hr, show look (valRuns A st acc b) i.path = none from h1] at g4
        cases g4
      · exact .inr (hother _ b1 g2 e a (by rw [g3]; exact hid.self b1 g2))
    · rw [show look ({ b with runs := valRuns A st acc b } : Batch V).runs i.path = _ from valRuns_look hi] at h1
      obtain ⟨r0, q1, q2⟩ := pick_none h1
      have hbase : baseOf st.recs acc b = st.recs := by
        exact (baseOf_congr (a := b) (b := { b with runs := valRuns A st acc b }) rfl).trans (base_nearest hn hacc)
      rw [hbase, show look st.recs i.path = some r from h2] at q1
      cases q1
      obtain ⟨q4, q5⟩ := look_some h2
      have hs := (hc.rw_ r (mem_held.2 (.inl q4))).same (mem_asyncs.1 hi).1 q5
      exact (stale_false q2 (hs.1.trans hk) (by rw [q5]; exact g1)).imp id (hopen b a)

theorem opW_merge {st : St V} (hid : Ids st) (h : OpW st) {a c : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs) (hlt : a.id < c.id) :
    OpW (mergeB st a c) := by
  intro p r x h1 h2 h3
  refine (h p r x h1 h2 h3).imp id ?_
  rintro ⟨b, hb, hm⟩
  by_cases e : b.id = a.id ∨ b.id = c.id
  · refine ⟨_, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp; omega⟩, ite_eq_left rfl⟩, ?_⟩
    rcases e with e | e
    · rw [hid.eq hb ha e] at hm; exact List.mem_append_left _ hm
    · rw [hid.eq hb hc e] at hm; exact List.mem_append_right _ hm
  · obtain ⟨e1, e2⟩ := not_or.1 e
    exact ⟨b, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using e2⟩, ite_eq_right e1⟩, hm⟩

theorem opW_commit {A : App V} {st : St V} (hc : Core A st) (hB : OpB A st) {c : Batch V} (hcm : c ∈ st.bs)
    (hn : nearest st.bs c = none) : OpW (post A (commitB A st c)) := by
  intro p r a h1 h2 h3
  have h3 : look st.aw p = some a := h3
  have hr := look_some h1
  obtain ⟨i, hi, r0, h0, e⟩ := mem_keep.1 (show r ∈ keep A (sg A (c.ws ++ st.done)) (c.runs ++ st.recs) from hr.1)
  have hp : i.path = p := by rw [← hr.2, e]
  have hk : i.kind = .op := by rw [e] at h2; simpa [isOp] using h2
  have hrid : r.rid = r0.rid := by rw [e]
  have hmem := look_some h0
  have hstay : Other st c a → ∃ b ∈ (post A (commitB A st c)).bs, a.rid.bid ∈ b.ids := by
    rintro ⟨b, hb, hne, hm⟩
    exact ⟨b, List.mem_filter.2 ⟨hb, by simpa using hne⟩, hm⟩
  rw [hrid]
  rw [look_append] at h0
  cases hl : look c.runs i.path with
  | some r1 =>
    rw [hl] at h0; cases h0
    have h4 := (look_some hl)
    have hs := (hc.rw_ r0 (mem_held.2 (.inr (.inr ⟨c, hcm, h4.1⟩)))).same (mem_asyncs.1 hi).1 h4.2
    exact (hB.own c hcm i.path r0 a hl (by simp [isOp, hs.1, hk]) (by rw [hp]; exact h3)).imp id hstay
  | none =>
    rw [hl] at h0
    have h0 : look st.recs i.path = some r0 := by simpa using h0
    refine (hB.none_ c hcm hn i ?_ hk hl r0 a h0 (by rw [hp]; exact h3)).imp id hstay
    rw [view_nearest hn]; exact hi

theorem op_record {A : App V} {st : St V} (h : OpW st) (hB : OpB A st) (x : RId V) (o : Out V) :
    OpW (post A (record st x o)) ∧ OpB A (post A (record st x o)) := by
  have hl : ∀ (rs : List (Run V)) p r, look (rs.map (setOut x o)) p = some r → ∃ r0, look rs p = some r0 ∧ r0.rid = r.rid ∧ isOp r0 = isOp r := by
    intro rs p r h1
    rw [look_map (setOut_inst x o)] at h1
    obtain ⟨r0, h2, rfl⟩ := Option.map_eq_some_iff.1 h1
    exact ⟨r0, h2, (setOut_rid x o r0).symm, by simp only [isOp, setOut_inst]⟩
  have hoth : ∀ (b : Batch V) (a a' : Run V), a'.rid = a.rid → Other st b a' →
      Other (post A (record st x o)) { b with runs := b.runs.map (setOut x o) } a := by
    rintro b a a' e ⟨b', hb', h1, h2⟩
    exact ⟨_, List.mem_map_of_mem hb', h1, by rw [← e]; exact h2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p r a h1 h2 h3
    obtain ⟨r0, g1, g2, g3⟩ := hl _ _ _ h1
    obtain ⟨a0, g4, g5, _⟩ := hl _ _ _ h3
    rw [← g2, ← g5]
    refine (h p r0 a0 g1 (g3.trans h2) g4).imp id ?_
    rintro ⟨b, hb, hm⟩
    exact ⟨_, List.mem_map_of_mem hb, hm⟩
  · intro b' hb' p r a h1 h2 h3
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨r0, g1, g2, g3⟩ := hl _ _ _ h1
    obtain ⟨a0, g4, g5, _⟩ := hl _ _ _ h3
    rw [← g2]
    refine g5 ▸ ?_
    exact (hB.own b hb p r0 a0 g1 (g3.trans h2) g4).imp id (hoth b a a0 g5)
  · intro b' hb' hn i hi hk h1 r a h2 h3
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    obtain ⟨r0, g1, g2, _⟩ := hl _ _ _ h2
    obtain ⟨a0, g4, g5, _⟩ := hl _ _ _ h3
    have hv : view A (post A (record st x o)) { b with runs := b.runs.map (setOut x o) } = view A st b :=
      view_congr rfl record_key rfl
    rw [hv] at hi
    have hn' : nearest st.bs b = none := by
      rw [nearest, List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
      intro b1 hb1
      have hb2 : ({ b1 with runs := b1.runs.map (setOut x o) } : Batch V) ∈ (post A (record st x o)).bs := List.mem_map_of_mem hb1
      have h6 := nearest_none hn _ hb2
      exact Bool.eq_false_iff.1 h6
    have h1' : look b.runs i.path = none := by
      have : look (b.runs.map (setOut x o)) i.path = none := h1
      rw [look_map (setOut_inst x o)] at this
      exact Option.map_eq_none_iff.1 this
    rw [← g2, ← g5]
    exact (hB.none_ b hb hn' i hi hk h1' r0 a0 g1 g4).imp id (hoth b a a0 g5)

theorem opW_init (A : App V) : OpW (init A) ∧ OpB A (init A) := by
  refine ⟨?_, fun b hb => (by cases hb), fun b hb => (by cases hb)⟩
  intro p r a h1 h2 h3
  have h1 : look (mounted A).recs p = some r := h1
  have h3 : look ((mounted A).recs.filter isOp) p = some a := h3
  have hc := core_mounted A
  obtain ⟨h4, h5⟩ := look_some h1
  rw [look_filter (fun r' hr' hp => ?_), h1] at h3
  · cases h3; exact .inl rfl
  · have := (hc.rw_ r' (mem_held.2 (.inl hr'))).same (mem_asyncs.1 (hc.mem r h4)).1 (hp.trans h5.symm)
    simp only [isOp, this.1]; exact h2

/-- async.expr.await-block: which run an await block shows. The real world has a run `r` of its operand for the committed
  values; the block shows the state of its promise, or that of a later evaluation that a batch made that is still
  open. So once no batch is open, the block shows the promise for the current values, whatever batches were merged,
  committed or validated again before. -/
theorem await_current {A : App V} {st : St V} (h : Reach A st) {i : Inst V} (hi : Selected A (world A st) i) (hk : i.kind = .op) :
    ∃ r ∈ st.recs, r.inst = i ∧ r.req = i.p.eval (env (world A st) i.loc) ∧
      (awShown st i.path = awTok r.out ∨ ∃ a, look st.aw i.path = some a ∧ awShown st i.path = awTok a.out ∧
        ∃ b ∈ st.bs, a.rid.bid ∈ b.ids) := by
  have hop : Ids st ∧ OpW st ∧ OpB A st := reach_ind (P := fun st => Ids st ∧ OpW st ∧ OpB A st) ⟨ids_init A, opW_init A⟩
    (fun st t ws hi h ht => by
      have hid := ids_addBatch h.1 ws ht
      refine ⟨ids_validate hid, op_validate (core_addBatch hi.core t ws) hid fun p r a h1 h2 h3 => ?_⟩
      refine (h.2.1 p r a h1 h2 h3).imp id fun ⟨b, hb, hm⟩ => ⟨b, List.mem_append_left _ hb, hm⟩)
    (fun st x o _ h _ => ⟨ids_record h.1 x o, op_record h.2.1 h.2.2 x o⟩)
    (fun st st' hi h e => by
      refine ⟨ids_advance h.1 e, ?_⟩
      rcases advance_cases e with ⟨a, ha, c, hc, hlt, rfl⟩ | ⟨c, hc, hr, hn, rfl⟩
      · exact op_validate (core_merge hi.core ha hc hlt) (ids_merge h.1 a c ha) (opW_merge h.1 h.2.1 ha hc hlt)
      · exact op_validate (core_post (core_commit hi.core hi.bok hc hr hn)) (ids_commit h.1 c) (opW_commit hi.core h.2.2 hc hn)) h
  obtain ⟨hinv, _⟩ := reach_inv h
  obtain ⟨r, h1, h2⟩ := hinv.core.all i (mem_asyncs.2 ⟨hi, by simp [Inst.isAsync, hk]⟩)
  have hr := look_some h1
  have e : r.inst = i := selected_eq (mem_asyncs.1 (hinv.core.mem r hr.1)).1 hi hr.2
  have ho : isOp r = true := by simp [isOp, e, hk]
  have hh := mem_held.2 (.inl hr.1)
  obtain ⟨a, _, h3, _, _⟩ := hinv.core.aw r hh ho
  rw [e] at h3
  have hs : awShown st i.path = awTok a.out := by simp [awShown, h3]
  refine ⟨r, hr.1, e, ?_, ?_⟩
  · have := (hinv.core.rw_ r hh).req (σ := world A st) (by rw [e]; exact h2)
    rwa [e] at this
  · refine (hop.2.1 i.path r a h1 ho h3).imp (fun e' => ?_) (fun hb => ⟨a, h3, hs, hb⟩)
    have ha := mem_held.2 (.inr (.inl (look_some h3).1))
    rw [hs]
    congr 1
    refine Option.ext fun o => ?_
    rw [outcome_iff h ha, outcome_iff h hh, e']

/-! ## Deferred effects -/

/-- async.pending.destroyed-work, async.batch.new-content: whenever effects run, each is an effect of content that the real
  world has and whose boundary shows, and it runs with the committed values: the effects of a boundary that still
  waits, and those of content that a pending batch creates, do not run. (sec-createboundarycontent, step 4) -/
theorem effects_only_shown {A : App V} {st : St V} {n : Nat} {v : V} (h : .eff n v ∈ (post A st).log) :
    .eff n v ∈ st.log ∨ ∃ i, Selected A (world A st) i ∧ i.kind = .eff ∧ i.unit ∈ (post A st).rev ∧ i.id = n ∧
      v = i.p.eval (env (world A st) i.loc) := by
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · exact .inl h
    · obtain ⟨_, _, e⟩ := List.mem_map.1 h; cases e
  · obtain ⟨i, hi, e⟩ := List.mem_map.1 h
    cases e
    obtain ⟨h1, h2⟩ := List.mem_filter.1 (List.mem_filter.1 hi).1
    exact .inr ⟨i, (mem_effects.1 h1).1, (mem_effects.1 h1).2, of_decide_eq_true h2, rfl, rfl⟩

/-! ## The processing of an input -/

/-- The state in which an input has been recorded, before the settlement: the update has its batch, with the runs that it
  starts; or the promise has its outcome, and the boundaries that waited only for it show. (sec-settlerun) -/
def begun (A : App V) (st : St V) : Event V → St V
  | .update t ws => if st.clock ≤ t then validate A (addBatch st t ws) else st
  | .settle x o => if pendingRid st x then post A (record st x o) else st

/-- `t` is one of the states that the settlement of `s` passes. (sec-settlerun, step 5) -/
inductive Passes (A : App V) (s : St V) : St V → Prop where
  | refl : Passes A s s
  | next {t u : St V} : Passes A s t → advance A t = some u → Passes A s u

theorem passes_stab {A : App V} {s : St V} : ∀ (n : Nat) (t : St V), Passes A s t → Passes A s (stab A n t) := by
  intro n
  induction n with
  | zero => intro t h; exact h
  | succ n ih =>
    intro t h
    simp only [stab]
    split
    · exact h
    · rename_i u e; exact ih u (.next h e)

theorem step_passes {A : App V} (st : St V) (e : Event V) : Passes A (begun A st e) (step A st e) := by
  cases e with
  | update t ws =>
    simp only [begun, step]
    split
    · exact passes_stab _ _ .refl
    · exact .refl
  | settle x o =>
    simp only [begun, step]
    split
    · exact passes_stab _ _ .refl
    · exact .refl

/-- The DOM depends only on the outcomes of the async expressions that show. (sec-async-template-instantiation) -/
theorem render_congr {A : App V} {σ : Sig → V} {out out' : Path V → Option (Out V)} {aw : Path V → AwTok V} {rev : List (Path V)}
    {n : Path V → Nat} {t : T V} : ∀ {c : Ctx V}, c.unit ∈ rev →
    (∀ i, Sel A σ t c i → i.kind = .expr → i.unit ∈ rev → out i.path = out' i.path) →
    render A σ out aw (fun u => decide (u ∈ rev)) n t c = render A σ out' aw (fun u => decide (u ∈ rev)) n t c := by
  induction t with
  | nil | eff _ _ | tag _ | cnt | awb _ _ _ => intro c _ _; rfl
  | aexp id p s => intro c hu h; simp only [render]; rw [show out c.path = out' c.path from h _ .aexp rfl hu]
  | seq a b iha ihb =>
    intro c hu h
    simp only [render]
    rw [iha (c := c.push .l) hu fun i hi => h i (.seqL hi), ihb (c := c.push .r) hu fun i hi => h i (.seqR hi)]
  | el t ih => intro c hu h; simp only [render]; rw [ih (c := c.push .inn) hu fun i hi => h i (.el hi)]
  | ifb p t e iht ihe =>
    intro c hu h
    simp only [render]
    split
    · rename_i hc; exact iht (c := c.push .tt) hu fun i hi => h i (.ifT hc hi)
    · rename_i hc; exact ihe (c := c.push .ff) hu fun i hi => h i (.ifF (Bool.eq_false_iff.2 hc) hi)
  | each p k t e iht ihe =>
    intro c hu h
    simp only [render]
    split
    · rename_i hc; exact ihe (c := c.push .els) hu fun i hi => h i (.eachElse hc hi)
    · rename_i v0 vs hc
      simp only [List.flatMap_def]
      refine congrArg _ (List.map_congr_left fun x hx => ?_)
      rw [List.mem_zipIdx_iff_getElem?, ← hc] at hx
      exact iht (c := c.item k x.1 x.2) hu fun i hi => h i (.item x.2 x.1 hx hi)
  | bnd s t ih =>
    intro c hu h
    simp only [render]
    split
    · rfl
    · rename_i hc
      refine ih (c := c.bnd s) ?_ fun i hi => h i (.bnd hi)
      cases s with
      | false => exact hu
      | true => simpa [Ctx.bnd] using hc

/-- async.batch.new-content (with async.batch.wait): recording an input commits nothing, and does not change what shows:
  the committed values stay; the boundaries that show stay; and unless a boundary shows its first content now, the DOM
  is the same, except for the branches of await blocks and the counts of `$effect.pending()`. -/
theorem begun_same {A : App V} {st : St V} (h : Reach A st) (e : Event V) :
    (begun A st e).done = st.done ∧ (∀ u ∈ st.rev, u ∈ (begun A st e).rev) ∧
    ((begun A st e).rev = st.rev → ∀ aw n, domWith A (begun A st e) aw n = domWith A st aw n) := by
  obtain ⟨hinv, _⟩ := reach_inv h
  cases e with
  | update t ws =>
    simp only [begun]
    split
    · exact ⟨rfl, fun _ h => h, fun _ _ _ => rfl⟩
    · exact ⟨rfl, fun _ h => h, fun _ _ _ => rfl⟩
  | settle x o =>
    simp only [begun]
    split
    · refine ⟨rfl, fun u hu => ?_, fun hrev aw n => ?_⟩
      · obtain ⟨l, hl, _⟩ := revealL_mono (recs := (record st x o).recs) (us := rootUnit :: units A (world A (record st x o)))
          (rev := (record st x o).rev)
        show u ∈ revealL _ _ _
        rw [hl]; exact List.mem_append_left _ hu
      · have hw : world A (post A (record st x o)) = world A st := rfl
        simp only [domWith, hrev, hw]
        split
        · rename_i h0
          congr 1
          refine render_congr (c := Ctx.root) h0 fun i hi hk hu => ?_
          obtain ⟨r, h1, _⟩ := hinv.core.all i (mem_asyncs.2 ⟨hi, by simp [Inst.isAsync, hk]⟩)
          have hr := look_some h1
          have hs := (selected_same (mem_asyncs.1 (hinv.core.mem r hr.1)).1 hi hr.2)
          have hset := hinv.core.set r hr.1 (by simp [blocking, hs.1, hs.2.2.2.2.1, hk, hu])
          show (look (st.recs.map (setOut x o)) i.path).bind (·.out) = (look st.recs i.path).bind (·.out)
          rw [look_map (setOut_inst x o), h1]
          show (setOut x o r).out = r.out
          rw [setOut_out]
          split
          · rename_i hx; rw [hx.2] at hset; cases hset
          · rfl
        · rfl
    · exact ⟨rfl, fun _ h => h, fun _ _ _ => rfl⟩

/-- async.batch.new-content (with async.batch.wait, async.batch.atomic): the processing of an input, step by step. Between
  the record of the input (`begun_same`) and its end, every step either merges two open batches and leaves the real
  world as it is, or commits a batch `c`. A commit happens only when every async expression that exists in the view of `c`,
  also in the content that `c` creates, and whose boundary shows, has a run whose promise has settled, for the values
  of the view; so the runs of new content are pending work of the batch, and what the new content replaces stays until
  then. After the commit, the values of the real world are those of the view, and the DOM is the template for them. -/
theorem content_waits {A : App V} {st : St V} (h : Reach A st) (e : Event V) :
    Passes A (begun A st e) (step A st e) ∧ ∀ s s', Passes A (begun A st e) s → advance A s = some s' →
      SameWorld s s' ∨ ∃ c ∈ s.bs, s'.done = c.ws ++ s.done ∧ world A s' = view A s c ∧
        (∀ i, Selected A (view A s c) i → i.kind = .expr → i.unit ∈ s.rev → ∃ r ∈ c.runs ++ s.recs, r.inst.path = i.path ∧
          r.req = i.p.eval (env (view A s c) i.loc) ∧ r.out.isSome = true) ∧
        ∀ aw n d, domWith A s' aw n = some d →
          d = render A (view A s c) (outAt s') aw (fun u => decide (u ∈ s'.rev)) n A.tmpl Ctx.root := by
  obtain ⟨hinv, _⟩ := reach_inv h
  refine ⟨step_passes st e, fun s s' hs hadv => ?_⟩
  have hi : Inv A s := by
    clear hadv
    induction hs with
    | refl =>
      cases e with
      | update t ws =>
        simp only [begun]
        split
        · exact inv_validate (core_addBatch hinv.core t ws) (wq_congr hinv.wq rfl rfl rfl rfl)
        · exact hinv
      | settle x o =>
        simp only [begun]
        split
        · exact ⟨core_post (core_record hinv.core x o), bok_post (bok_record hinv.bok x o), wq_post⟩
        · exact hinv
    | next _ e ih => exact inv_advance ih e
  rcases advance_cases hadv with ⟨a, _, c, _, _, rfl⟩ | ⟨c, hc, hr, hn, rfl⟩
  · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := commit_dom (A := A) hn
    refine .inr ⟨c, hc, rfl, h1, fun i hi' hk hu => ?_, fun aw n d hd => h2 aw n d hd⟩
    obtain ⟨acc, g1, g2⟩ := hi.bok.all c hc
    obtain ⟨r, g3, g4⟩ := g2 i (mem_asyncs.2 ⟨hi', by simp [Inst.isAsync, hk]⟩)
    rw [base_nearest hn g1] at g3
    obtain ⟨g5, g6⟩ := look_some g3
    have hh : r ∈ held s := by
      rcases List.mem_append.1 g5 with g5 | g5
      · exact mem_held.2 (.inr (.inr ⟨c, hc, g5⟩))
      · exact mem_held.2 (.inl g5)
    have hsm := (hi.core.rw_ r hh).same hi' g6
    have hq : r.req = i.p.eval (env (view A s c) i.loc) := by
      obtain ⟨_, _, _, o, h4⟩ := hi.core.rw_ r hh
      rw [hsm.2.2.1] at h4
      rw [Prg.eval, run_det h4 g4]
    have hb : blocking s.rev r = true := by simp [blocking, hsm.1, hsm.2.2.2.2.1, hk, hu]
    refine ⟨r, g5, g6, hq, ?_⟩
    rcases List.mem_append.1 g5 with g5 | g5
    · have := List.all_eq_true.1 hr r g5
      simpa [hb] using this
    · exact hi.core.set r g5 hb

/-! ## No write is lost -/

/-- A write is committed, or an open batch has it. (sec-async-commit) -/
def Carried (st : St V) (w : W V) : Prop := w ∈ st.done ∨ ∃ b ∈ st.bs, w ∈ b.ws

theorem carried_validate {A : App V} {st : St V} {w : W V} (h : Carried st w) : Carried (validate A st) w := by
  refine h.imp id ?_
  rintro ⟨b, hb, hw⟩
  obtain ⟨acc, h1⟩ := validate_mem (A := A) hb
  exact ⟨_, h1, hw⟩

theorem carried_advance {A : App V} {st st' : St V} {w : W V} (hid : Ids st) (h : Carried st w) (e : advance A st = some st') :
    Carried st' w := by
  rcases advance_cases e with ⟨a, ha, c, hc, hlt, rfl⟩ | ⟨c, hc, _, _, rfl⟩
  · refine carried_validate (h.imp id ?_)
    rintro ⟨b, hb, hw⟩
    by_cases e : b.id = a.id ∨ b.id = c.id
    · refine ⟨_, List.mem_map.2 ⟨a, List.mem_filter.2 ⟨ha, by simp; omega⟩, ite_eq_left rfl⟩, ?_⟩
      rcases e with e | e
      · rw [hid.eq hb ha e] at hw; exact List.mem_append_right _ hw
      · rw [hid.eq hb hc e] at hw; exact List.mem_append_left _ hw
    · obtain ⟨e1, e2⟩ := not_or.1 e
      exact ⟨b, List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, by simpa using e2⟩, ite_eq_right e1⟩, hw⟩
  · refine carried_validate ?_
    rcases h with h | ⟨b, hb, hw⟩
    · exact .inl (List.mem_append_right _ h)
    · by_cases e : b.id = c.id
      · rw [hid.eq hb hc e] at hw; exact .inl (List.mem_append_left _ hw)
      · exact .inr ⟨b, List.mem_filter.2 ⟨hb, by simpa using e⟩, hw⟩

theorem carried_settle {A : App V} {st : St V} {w : W V} (hid : Ids st) (h : Carried st w) : Carried (settle A st) w :=
  (stab_ind (P := fun s => Ids s ∧ Carried s w) (fun _ _ h e => ⟨ids_advance h.1 e, carried_advance h.1 h.2 e⟩) _ _ ⟨hid, h⟩).2

theorem carried_step {A : App V} {st : St V} {w : W V} (hid : Ids st) (h : Carried st w) (e : Event V) : Carried (step A st e) w := by
  cases e with
  | update t ws =>
    simp only [step]
    split
    · rename_i ht
      refine carried_settle (ids_validate (ids_addBatch hid ws ht)) (carried_validate (h.imp id ?_))
      rintro ⟨b, hb, hw⟩
      exact ⟨b, List.mem_append_left _ hb, hw⟩
    · exact h
  | settle x o =>
    simp only [step]
    split
    · refine carried_settle (ids_record hid x o) (h.imp id ?_)
      rintro ⟨b, hb, hw⟩
      exact ⟨_, List.mem_map_of_mem hb, hw⟩
    · exact h

/-- async.batch.new-content (with async.batch.commit): the new content does appear. After an update and any further
  inputs, each of its writes is committed, so that the real world has the content that it selects (`dom_values`), or it
  belongs to an open batch that still waits for a pending async expression of its view. -/
theorem update_kept {A : App V} {st : St V} (h : Reach A st) {t : Nat} {ws : List (Nat × V)} (ht : st.clock ≤ t) {n : Nat} {v : V}
    (hw : (n, v) ∈ dedup ws) (es : List (Event V)) :
    ⟨n, v, t⟩ ∈ (exec A (step A st (.update t ws)) es).done ∨ ∃ b ∈ (exec A (step A st (.update t ws)) es).bs, ⟨n, v, t⟩ ∈ b.ws ∧
      ∃ r ∈ b.runs, r.inst.kind = .expr ∧ r.inst.unit ∈ (exec A (step A st (.update t ws)) es).rev ∧ r.out = none ∧
        Selected A (view A (exec A (step A st (.update t ws)) es) b) r.inst := by
  have h0 : Carried (step A st (.update t ws)) ⟨n, v, t⟩ := by
    simp only [step, ht, ite_true]
    refine carried_settle (ids_validate (ids_addBatch (reach_ids h) ws ht)) (carried_validate (.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ?_⟩))
    exact List.mem_map.2 ⟨(n, v), hw, rfl⟩
  have key : ∀ (es : List (Event V)) (s : St V), Reach A s → Carried s ⟨n, v, t⟩ → Reach A (exec A s es) ∧ Carried (exec A s es) ⟨n, v, t⟩ := by
    intro es
    induction es with
    | nil => intro s h1 h2; exact ⟨h1, h2⟩
    | cons e es ih => intro s h1 h2; exact ih _ (.step e h1) (carried_step (reach_ids h1) h2 e)
  obtain ⟨h1, h2⟩ := key es _ (.step _ h) h0
  exact h2.imp id fun ⟨b, hb, hm⟩ => ⟨b, hb, hm, open_waits h1 hb⟩

/-! ## Unmount -/

/-- async.abort.destroy, async.expr.destroyed: `unmount` removes the DOM and aborts the signal of every evaluation that has ever
  requested one, settled or not, committed or of an open batch; and it stays aborted. Whatever settles later changes
  nothing: no DOM, no log, no effect. -/
theorem unmount_destroys {A : App V} {st : St V} (h : Reach A st) :
    dom A (unmount st) = none ∧ (∀ r, .start r ∈ st.log → r.inst.sig = true → r.rid ∈ (unmount st).aborted) ∧
    (∀ B, pendingIn (unmount st) B = 0) ∧ ∀ x o, step A (unmount st) (.settle x o) = unmount st := by
  obtain ⟨hi, _⟩ := reach_inv h
  refine ⟨rfl, fun r hr hs => ?_, fun _ => rfl, fun x o => ?_⟩
  · rcases hi.core.sig r (mem_startsOf.2 hr) hs with h1 | h1
    · exact List.mem_append_left _ h1
    · obtain ⟨r', h2, e⟩ := hasRid_iff.1 h1
      exact List.mem_append_right _ (mem_lost.2 ⟨r', h2, (hi.core.same (mem_startsOf.2 hr) h2 e).1.2.2.2.1.trans hs, rfl, e⟩)
  · simp [step, pendingRid, unmount, look]

end SvelteAsync.Full.Pkg08Async07
