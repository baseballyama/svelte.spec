/-
  Annex D.9 (SvelteAsync), work package 08-async-07: the theorems for the requirements of the package, for every
  component, every value type and every reachable state of the machine of `Pkg08Async07.lean`:
  async.expr.untaken-branch, async.expr.destroyed, async.expr.await-block, async.batch.new-content,
  async.pending.destroyed-work, async.abort.destroy; and async.pending.initial and async.pending.only-if-pending for
  boundaries that an update creates.
-/
import SvelteAsync.Pkg08Async07Inv

namespace SvelteAsync.Full.Pkg08Async07

set_option linter.unusedSectionVars false

open SvelteReactivity (Sig)
open SvelteAsync (W srcVal)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- No world has an async expression at the place `p`: the branches that enclose it are selected neither in the real
  world nor in the view of an open batch. Its effect is destroyed, or was never created
  (async.expr.destroyed, async.expr.untaken-branch). -/
def Gone (A : App V) (st : St V) (p : Path V) : Prop :=
  (∀ i, Selected A (world A st) i → i.path ≠ p) ∧ ∀ b ∈ st.bs, ∀ i, Selected A (view A st b) i → i.path ≠ p

theorem Gone.exists {A : App V} {st : St V} {p : Path V} (h : Gone A st p) : exists_ A st p = false := by
  rw [Bool.eq_false_iff]
  intro he
  simp only [exists_, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at he
  rcases he with ⟨i, hi, e⟩ | ⟨b, hb, i, hi, e⟩
  · exact h.1 i (mem_asyncs.1 hi).1 e
  · exact h.2 b hb i (mem_asyncs.1 hi).1 e

/-! ## async.expr.untaken-branch -/

/-- The branches of blocks (async.expr.untaken-branch): an instance in an `{#if}` block is in the branch that the
  condition selects; an instance in an `{#each}` block is in the body, for an item, if the collection has one, and in the
  `{:else}` branch otherwise. -/
theorem untaken_blocks {A : App V} {σ : Sig → V} {c : Ctx V} {i : Inst V} {p : Prg V} {k : Bool} {t e : T V} :
    (Sel A σ (.ifb p t e) c i → if A.truthy (p.eval (env σ c.loc)) then Sel A σ t (c.push .tt) i else Sel A σ e (c.push .ff) i) ∧
    (Sel A σ (.each p k t e) c i → if A.items (p.eval (env σ c.loc)) = [] then Sel A σ e (c.push .els) i
      else ∃ n v, (A.items (p.eval (env σ c.loc)))[n]? = some v ∧ Sel A σ t (c.item k v n) i) := by
  constructor
  · intro h; cases h with
    | ifT h1 h2 => rw [h1]; exact h2
    | ifF h1 h2 => rw [h1]; exact h2
  · intro h; cases h with
    | item n v h1 h2 =>
      have : A.items (p.eval (env σ c.loc)) ≠ [] := by intro h; rw [h] at h1; simp at h1
      rw [ite_eq_right this]; exact ⟨n, v, h1, h2⟩
    | eachElse h1 h2 => rw [ite_eq_left h1]; exact h2

/-- async.expr.untaken-branch, on the client: every evaluation that has ever started was of an async expression all of
  whose enclosing branches were selected for the values for which it was evaluated. -/
theorem untaken_started {A : App V} {st : St V} (h : Reach A st) {r : Run V} (hr : .start r ∈ st.log) :
    Selected A r.view r.inst :=
  (mem_asyncs.1 ((reach_inv h).1.core.log r (mem_startsOf.2 hr)).2.1).1

/-- async.expr.untaken-branch, on the client, for the evaluations that a validation starts (after the mount, nothing else
  starts one): each is of an expression that exists in the current view of an open batch. -/
theorem untaken_validate {A : App V} {st : St V} {r : Run V} (hr : .start r ∈ (validate A st).log) :
    .start r ∈ st.log ∨ ∃ b ∈ st.bs, Selected A (view A st b) r.inst := by
  rcases List.mem_append.1 hr with hr | hr
  · exact .inl hr
  · obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
    cases e
    obtain ⟨b, hb, acc, _, hf⟩ := (valL_spec (A := A) (st := st) st.bs []).2.2.2.2 r hr'
    exact .inr ⟨b, hb, (mem_asyncs.1 (mem_valRuns (mem_fresh.1 hf).1).1).1⟩

/-- async.expr.untaken-branch, on the client: the runs of a world are those of the expressions whose branches it selects; so
  nothing waits for, or handles the outcome of, an expression in a branch that is not selected. Conversely, every
  expression that is selected in the real world has a run. -/
theorem untaken_runs {A : App V} {st : St V} (h : Reach A st) :
    (∀ r ∈ st.recs, Selected A (world A st) r.inst) ∧ (∀ b ∈ st.bs, ∀ r ∈ b.runs, Selected A (view A st b) r.inst) ∧
    ∀ i, Selected A (world A st) i → i.isAsync = true → ∃ r ∈ st.recs, r.inst = i ∧ r.req = i.p.eval (env (world A st) i.loc) := by
  obtain ⟨⟨hc, hb, _⟩, _⟩ := reach_inv h
  refine ⟨fun r hr => (mem_asyncs.1 (hc.mem r hr)).1, fun b hb' r hr => (mem_asyncs.1 (hb.mem b hb' r hr).1).1, ?_⟩
  intro i hi ha
  obtain ⟨r, h1, h2⟩ := hc.all i (mem_asyncs.2 ⟨hi, ha⟩)
  have e : r.inst = i := selected_eq (mem_asyncs.1 (hc.mem r (look_some h1).1)).1 hi (look_some h1).2
  subst e
  exact ⟨r, (look_some h1).1, rfl, (hc.rw_ r (mem_held.2 (.inl (look_some h1).1))).req h2⟩

/-- What the server evaluates of a template is selected in the template. (async.expr.untaken-branch) -/
theorem sel_srvT {A : App V} {σ : Sig → V} {t : T V} : ∀ {c : Ctx V} {i : Inst V}, Sel A σ (srvT t) c i → Sel A σ t c i := by
  induction t with
  | nil | tag _ | aexp _ _ _ | awb _ _ _ | eff _ _ | cnt => intro c i h; exact h
  | seq a b iha ihb => intro c i h; cases h with
    | seqL h => exact .seqL (iha h)
    | seqR h => exact .seqR (ihb h)
  | el t ih => intro c i h; cases h with | el h => exact .el (ih h)
  | ifb p t e iht ihe => intro c i h; cases h with
    | ifT h1 h => exact .ifT h1 (iht h)
    | ifF h1 h => exact .ifF h1 (ihe h)
  | each p k t e iht ihe => intro c i h; cases h with
    | item n v h1 h => exact .item n v h1 (iht h)
    | eachElse h1 h => exact .eachElse h1 (ihe h)
  | bnd s t ih =>
    intro c i h
    cases s with
    | true => cases h with
      | unit => exact .unit
      | bnd h => cases h
    | false => cases h with
      | bnd h => exact .bnd (ih h)

theorem sreach_runs {A : App V} {rs : List (Run V)} (h : SReach A rs) : ∃ rs0 : List (Run V), rs0 = srvInit A ∧
    rs.map (·.inst) = rs0.map (·.inst) := by
  refine ⟨_, rfl, ?_⟩
  induction h with
  | init => rfl
  | settle x o _ ih =>
    rw [← ih, List.map_map]
    exact List.map_congr_left fun r _ => setOut_inst x o r

/-- async.expr.untaken-branch, on the server: a render starts only the async expressions whose enclosing branches are
  selected, whatever settles later. -/
theorem untaken_server {A : App V} {rs : List (Run V)} (h : SReach A rs) {r : Run V} (hr : r ∈ rs) :
    Selected A (sg A []) r.inst := by
  obtain ⟨_, rfl, e⟩ := sreach_runs h
  have : r.inst ∈ rs.map (·.inst) := List.mem_map_of_mem hr
  rw [e] at this
  obtain ⟨r0, h0, e0⟩ := List.mem_map.1 this
  obtain ⟨i, hi, e1⟩ := List.mem_map.1 h0
  rw [← e0, ← e1]
  exact sel_srvT (mem_walk.1 (List.mem_filter.1 hi).1)

/-! ## async.expr.destroyed -/

/-- Every run that a world has is of an expression that exists. (sec-createasyncexpression, step 3) -/
theorem held_exists {A : App V} {st : St V} (h : Inv A st) {r : Run V} (hr : r ∈ held st) : ¬Gone A st r.inst.path := by
  intro hg
  rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
  · exact hg.1 _ (mem_asyncs.1 (h.core.mem r hr)).1 rfl
  · have := h.bok.aw r hr
    rw [hg.exists] at this; cases this
  · exact hg.2 b hb _ (mem_asyncs.1 (h.bok.mem b hb r hr).1).1 rfl

/-- The run `x` has started, and no world has it any more: it is obsolete, and is not pending work (sec-async-terms). -/
def Dropped (x : RId V) (st : St V) : Prop := x.seq < st.nseq ∧ ∀ r ∈ held st, r.rid ≠ x

theorem dropped_validate {A : App V} {x : RId V} {st : St V} (h : Dropped x st) : Dropped x (validate A st) := by
  refine ⟨Nat.lt_succ_of_lt h.1, ?_⟩
  obtain ⟨_, _, s3, _, s5⟩ := valL_spec (A := A) (st := st) st.bs []
  have hv : ∀ b ∈ st.bs, ∀ acc, ∀ r ∈ valRuns A st acc b, r.rid ≠ x := by
    intro b hb acc r hr e
    rcases (mem_valRuns hr).2.2 with h3 | ⟨r0, h0, _, h3⟩
    · have := h.1; rw [← e, h3] at this; exact Nat.lt_irrefl _ this
    · exact h.2 r0 (mem_held.2 (.inr (.inr ⟨b, hb, h0⟩))) (by rw [← e, h3])
  intro r hr
  rcases mem_held.1 hr with hr | hr | ⟨b', hb', hr⟩
  · exact h.2 r (mem_held.2 (.inl hr))
  · rcases List.mem_append.1 (List.mem_filter.1 hr).1 with hr | hr
    · obtain ⟨b, hb, acc, _, hf⟩ := s5 r (List.mem_reverse.1 (List.mem_filter.1 hr).1)
      exact hv b hb acc r (mem_fresh.1 hf).1
    · exact h.2 r (mem_held.2 (.inr (.inl hr)))
  · rcases s3 b' hb' with hb' | ⟨b, hb, acc, _, rfl, _⟩
    · cases hb'
    · exact hv b hb acc r hr

theorem dropped_advance {A : App V} {x : RId V} {st st' : St V} (h : Dropped x st) (e : advance A st = some st') : Dropped x st' := by
  rcases advance_cases e with ⟨a, ha, c, hc, _, rfl⟩ | ⟨c, hc, _, _, rfl⟩
  · refine dropped_validate ⟨h.1, ?_⟩
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · exact h.2 r (mem_held.2 (.inl hr))
    · exact h.2 r (mem_held.2 (.inr (.inl hr)))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
      split at hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact h.2 r (mem_held.2 (.inr (.inr ⟨c, hc, hr⟩)))
        · exact h.2 r (mem_held.2 (.inr (.inr ⟨a, ha, (List.mem_filter.1 hr).1⟩)))
      · exact h.2 r (mem_held.2 (.inr (.inr ⟨y, (List.mem_filter.1 hy).1, hr⟩)))
  · refine dropped_validate ⟨h.1, ?_⟩
    intro r hr
    rcases mem_held.1 hr with hr | hr | ⟨b, hb, hr⟩
    · obtain ⟨i, _, r0, h0, rfl⟩ := mem_keep.1 hr
      rcases List.mem_append.1 (look_some h0).1 with h0 | h0
      · exact h.2 r0 (mem_held.2 (.inr (.inr ⟨c, hc, h0⟩)))
      · exact h.2 r0 (mem_held.2 (.inl h0))
    · exact h.2 r (mem_held.2 (.inr (.inl hr)))
    · exact h.2 r (mem_held.2 (.inr (.inr ⟨b, (List.mem_filter.1 hb).1, hr⟩)))

theorem dropped_step {A : App V} {x : RId V} {st : St V} (h : Dropped x st) (e : Event V) : Dropped x (step A st e) := by
  have hs : ∀ s, Dropped x s → Dropped x (settle A s) := fun s hs =>
    stab_ind (P := Dropped x) (fun _ _ h e => dropped_advance h e) _ _ hs
  cases e with
  | update t ws =>
    simp only [step]
    split
    · exact hs _ (dropped_validate ⟨h.1, by rw [held_addBatch]; exact h.2⟩)
    · exact h
  | settle y o =>
    simp only [step]
    split
    · refine hs _ ⟨h.1, ?_⟩
      intro r hr
      obtain ⟨r0, h0, rfl⟩ := mem_held_record (st := st) (x := y) (o := o) hr
      rw [setOut_rid]; exact h.2 r0 h0
    · exact h

theorem dropped_exec {A : App V} {x : RId V} : ∀ {es : List (Event V)} {st : St V}, Dropped x st → Dropped x (exec A st es) := by
  intro es
  induction es with
  | nil => intro st h; exact h
  | cons e es ih => intro st h; exact ih (dropped_step h e)

/-- The settlement of a run that no world has is ignored (sec-settlerun, step 2). -/
theorem dropped_ignored {A : App V} {x : RId V} {st : St V} (h : Dropped x st) (o : Out V) : step A st (.settle x o) = st := by
  have : pendingRid st x = false := by
    rw [Bool.eq_false_iff]
    intro hp
    simp only [pendingRid, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Option.any_eq_true] at hp
    rcases hp.symm with ⟨r, hr, e, _⟩ | hp
    · exact h.2 r (mem_held.2 (.inr (.inl (look_some hr).1))) e
    rcases hp.2 with (⟨r, hr, e, _⟩ | ⟨r, hr, e, _⟩) | ⟨b, hb, r, hr, e, _⟩
    · exact h.2 r (mem_held.2 (.inl hr)) e
    · exact h.2 r (mem_held.2 (.inr (.inl hr))) e
    · exact h.2 r (mem_held.2 (.inr (.inr ⟨b, hb, hr⟩))) e
  simp only [step, this, Bool.false_eq_true, ite_false]

/-- A run whose expression does not exist any more is not held by any world. (async.expr.destroyed) -/
theorem gone_dropped {A : App V} {st : St V} (h : Inv A st) {r : Run V} (hr : .start r ∈ st.log)
    (hg : Gone A st r.inst.path) : Dropped r.rid st := by
  have hr := mem_startsOf.2 hr
  refine ⟨(h.core.log r hr).1, fun r' hr' e => held_exists h hr' ?_⟩
  rw [(h.core.same hr hr' e).2]; exact hg

/-- async.expr.destroyed: once the content of an async expression is removed, the outcome of its run is ignored, whether the
  promise fulfills or rejects, whenever it settles, and also if the branch is created again in the meantime: the state
  of the machine does not change, so neither the DOM, nor a batch, nor a boundary, nor the log (no settlement is
  recorded, whose rejection a boundary could handle, async.error.boundary). -/
theorem destroyed_ignored {A : App V} {st : St V} (h : Reach A st) {r : Run V} (hr : .start r ∈ st.log)
    (hg : Gone A st r.inst.path) (es : List (Event V)) (o : Out V) :
    step A (exec A st es) (.settle r.rid o) = exec A st es :=
  dropped_ignored (dropped_exec (gone_dropped (reach_inv h).1 hr hg)) o

/-! ## async.abort.destroy -/

theorem aborted_mono_step {A : App V} {st : St V} {x : RId V} (h : x ∈ st.aborted) (e : Event V) : x ∈ (step A st e).aborted := by
  have hs : ∀ s, x ∈ s.aborted → x ∈ (settle A s).aborted := fun s hs => by
    refine stab_ind (P := fun s : St V => x ∈ s.aborted) (fun s s' h e => ?_) _ _ hs
    rcases advance_cases e with ⟨a, _, c, _, _, rfl⟩ | ⟨c, _, _, _, rfl⟩
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  cases e with
  | update t ws =>
    simp only [step]
    split
    · exact hs _ (List.mem_append_left _ h)
    · exact h
  | settle y o =>
    simp only [step]
    split
    · exact hs _ h
    · exact h

/-- async.abort.destroy: when the content of an async expression, or of the operand of an await block, has been removed, the
  signal of every one of its evaluations that requested one is aborted: in the state after the input that removed it,
  for committed evaluations and pending ones, and from then on. -/
theorem destroyed_aborted {A : App V} {st : St V} (h : Reach A st) {r : Run V} (hr : .start r ∈ st.log)
    (hs : r.inst.sig = true) (hg : Gone A st r.inst.path) (es : List (Event V)) : r.rid ∈ (exec A st es).aborted := by
  have h0 : r.rid ∈ st.aborted := by
    obtain ⟨hi, _⟩ := reach_inv h
    refine (hi.core.sig r (mem_startsOf.2 hr) hs).resolve_right fun hh => ?_
    obtain ⟨r', hr', e⟩ := hasRid_iff.1 hh
    exact (gone_dropped hi hr hg).2 r' hr' e
  clear hr hs hg h
  induction es generalizing st with
  | nil => exact h0
  | cons e es ih => exact ih (aborted_mono_step h0 e)

/-! ## What waits for what -/

/-- async.expr.await-block, async.batch.new-content, async.pending.destroyed-work: an open batch waits for an async expression
  that is pending, that exists in its view, and whose boundary shows its content. So no batch waits for the operand of
  an await block, or for an expression whose content its changes remove. -/
theorem open_waits {A : App V} {st : St V} (h : Reach A st) {b : Batch V} (hb : b ∈ st.bs) :
    ∃ r ∈ b.runs, r.inst.kind = .expr ∧ r.inst.unit ∈ st.rev ∧ r.out = none ∧ Selected A (view A st b) r.inst := by
  obtain ⟨hi, hq⟩ := reach_inv h
  have hnr : ready st.rev b = false := by
    rw [Bool.eq_false_iff]
    intro hr
    simp only [advance] at hq
    split at hq
    · cases hq
    · split at hq
      · split at hq <;> cases hq
      · rename_i hf
        exact absurd hr (List.find?_eq_none.1 hf b hb)
  simp only [ready, List.all_eq_false, Bool.not_eq_true, Bool.or_eq_false_iff, Bool.not_eq_false'] at hnr
  obtain ⟨r, hr, h1, h2⟩ := hnr
  simp only [blocking, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
  exact ⟨r, hr, h1.1, h1.2, by simpa using h2, (mem_asyncs.1 (hi.bok.mem b hb r hr).1).1⟩

/-- async.pending.initial, async.pending.only-if-pending, async.pending.destroyed-work, for the root and every boundary with a
  `pending` snippet, created by the mount or by any later update: when the content around it shows, it shows its own
  content if and only if none of the async expressions of its content, those that exist and that no inner boundary with a
  `pending` snippet encloses, is pending. The runs of removed content (`Gone`) and of the operands of await blocks do
  not count. -/
theorem unit_shows_iff {A : App V} {st : St V} (h : Reach A st) {u : Inst V} (hu : u = rootUnit ∨ u ∈ units A (world A st))
    (hp : u.path = [] ∨ u.unit ∈ st.rev) :
    u.path ∈ st.rev ↔ ∀ r ∈ st.recs, r.inst.kind = .expr → r.inst.unit = u.path → Selected A (world A st) r.inst →
      r.out.isSome = true := by
  obtain ⟨⟨hc, _, hw⟩, _⟩ := reach_inv h
  constructor
  · intro h1 r hr h2 h3 _
    exact hc.set r hr (by simp [blocking, h2, h3, h1])
  · intro h1
    have := hw.done u (by simpa using hu)
    refine Classical.byContradiction fun hn => ?_
    rw [Bool.eq_false_iff] at this
    refine this (shows_iff.2 ⟨hn, hp, ?_⟩)
    refine List.all_eq_true.2 fun r hr => ?_
    by_cases h2 : r.inst.kind = .expr ∧ r.inst.unit = u.path
    · simp [h1 r hr h2.1 h2.2 (mem_asyncs.1 (hc.mem r hr)).1]
    · have : (r.inst.kind == .expr && decide (r.inst.unit = u.path)) = false := by
        rw [Bool.eq_false_iff]; simpa using h2
      simp [this]

/-- async.pending.destroyed-work: a boundary of shown content that waits only for runs whose content has been removed does
  not wait any more, although the promises of these runs have not settled: it shows its content. -/
theorem withdrawn_shows {A : App V} {st : St V} (h : Reach A st) {u : Inst V} (hu : u = rootUnit ∨ u ∈ units A (world A st))
    (hp : u.path = [] ∨ u.unit ∈ st.rev)
    (hr : ∀ r ∈ held st, r.inst.kind = .expr → r.inst.unit = u.path → r.out = none → Gone A st r.inst.path) :
    u.path ∈ st.rev := by
  refine (unit_shows_iff h hu hp).2 fun r hr' h1 h2 _ => ?_
  have hh : r ∈ held st := mem_held.2 (.inl hr')
  cases ho : r.out with
  | some o => rfl
  | none => exact absurd (hr r hh h1 h2 ho) (held_exists (reach_inv h).1 hh)

/-- async.pending.destroyed-work, async.expr.await-block: `$effect.pending()` counts only pending runs of async expressions
  that exist: not those of removed content, from the input on that removes it, and not the operands of await blocks. -/
theorem counted_exists {A : App V} {st : St V} (h : Reach A st) {B : Path V} {r : Run V} (hr : r ∈ counted st B) :
    r.inst.kind = .expr ∧ r.out = none ∧ r.inst.nb = B ∧ ¬Gone A st r.inst.path := by
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hr
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  refine ⟨h2.1.1, by simpa using h2.1.2, h2.2, held_exists (reach_inv h).1 ?_⟩
  rcases List.mem_append.1 h1 with h1 | h1
  · exact mem_held.2 (.inr (.inr (mem_batchRuns.1 h1)))
  · exact mem_held.2 (.inl h1)

/-- async.pending.destroyed-work (the deferred effects), async.batch.new-content: every `$effect` of content that shows has
  run with the current values, also when the content showed because the work that held it up was withdrawn. -/
theorem effects_run {A : App V} {st : St V} (h : Reach A st) {i : Inst V} (hi : Selected A (world A st) i)
    (hk : i.kind = .eff) (hu : i.unit ∈ st.rev) : .eff i.id (i.p.eval (env (world A st) i.loc)) ∈ st.log := by
  obtain ⟨⟨hc, _, hw⟩, _⟩ := reach_inv h
  obtain ⟨e, h1, h2⟩ := hw.effs i (List.mem_filter.2 ⟨mem_effects.2 ⟨hi, hk⟩, by simpa using hu⟩)
  obtain ⟨j, σ, h3, _, h5, o, v, h6, h7⟩ := hc.eff e (List.mem_of_find?_eq_some h1)
  have hp : j.path = i.path := h5.trans (by simpa using List.find?_some h1)
  have hs := selected_same h3 hi hp
  rw [hs.2.2.1] at h6
  rw [Prg.eval, run_det h6 h2, ← hs.2.1]
  exact h7

/-- async.pending.destroyed-work: the effects of a boundary are deferred while it does not show its content: only effects of
  content that shows have run. (sec-createboundarycontent, step 4) -/
theorem effects_deferred {A : App V} {st : St V} (h : Reach A st) {e : ERec V} (he : e ∈ st.effs) :
    ∃ i, Selected A (world A st) i ∧ i.kind = .eff ∧ i.path = e.path ∧ i.unit ∈ st.rev := by
  obtain ⟨i, hi, hp⟩ := (reach_inv h).1.wq.only e he
  have := List.mem_filter.1 hi
  exact ⟨i, (mem_effects.1 this.1).1, (mem_effects.1 this.1).2, hp, by simpa using this.2⟩

/-! ## The DOM -/

/-- What the DOM of a part of the template shows for an instance of it whose boundary shows: the content around it shows
  too, and the token of an async expression or of an await block is there. (sec-async-template-instantiation) -/
theorem sel_shown {A : App V} {σ : Sig → V} {out : Path V → Option (Out V)} {aw : Path V → AwTok V} {rev : List (Path V)}
    {n : Path V → Nat} {t : T V} {c : Ctx V} {i : Inst V} (h : Sel A σ t c i)
    (hr : ∀ u, Sel A σ t c u → u.kind = .unit → u.path ∈ rev → u.unit ∈ rev) (hi : i.unit ∈ rev) :
    c.unit ∈ rev ∧
    (i.kind = .expr → valTok i.path (out i.path) ∈ render A σ out aw (fun u => decide (u ∈ rev)) n t c) ∧
    (i.kind = .op → .aw i.path (aw i.path) ∈ render A σ out aw (fun u => decide (u ∈ rev)) n t c) := by
  induction h with
  | aexp => exact ⟨hi, fun _ => List.mem_singleton_self _, fun h => by cases h⟩
  | awb => exact ⟨hi, fun h => (by cases h), fun _ => List.mem_singleton_self _⟩
  | unit | eff => exact ⟨hi, fun h => (by cases h), fun h => (by cases h)⟩
  | seqL _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.seqL hu)) hi
    exact ⟨h1, fun h => List.mem_append_left _ (h2 h), fun h => List.mem_append_left _ (h3 h)⟩
  | seqR _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.seqR hu)) hi
    exact ⟨h1, fun h => List.mem_append_right _ (h2 h), fun h => List.mem_append_right _ (h3 h)⟩
  | el _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.el hu)) hi
    exact ⟨h1, fun h => List.mem_cons_of_mem _ (List.mem_append_left _ (h2 h)),
      fun h => List.mem_cons_of_mem _ (List.mem_append_left _ (h3 h))⟩
  | ifT hc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.ifT hc hu)) hi
    exact ⟨h1, by simpa only [render, hc, ite_true] using h2, by simpa only [render, hc, ite_true] using h3⟩
  | ifF hc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.ifF hc hu)) hi
    exact ⟨h1, by simpa only [render, hc, Bool.false_eq_true, ite_false] using h2,
      by simpa only [render, hc, Bool.false_eq_true, ite_false] using h3⟩
  | eachElse hc _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.eachElse hc hu)) hi
    exact ⟨h1, by simpa only [render, hc] using h2, by simpa only [render, hc] using h3⟩
  | @item p k t e c i m v hv _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.item m v hv hu)) hi
    have hmem : ∀ tok, tok ∈ render A σ out aw (fun u => decide (u ∈ rev)) n t (c.item k v m) →
        tok ∈ render A σ out aw (fun u => decide (u ∈ rev)) n (.each p k t e) c := by
      intro tok ht
      simp only [render]
      split
      · rename_i hc; rw [hc] at hv; simp at hv
      · rename_i v0 vs hc
        exact List.mem_flatMap.2 ⟨(v, m), List.mem_zipIdx_iff_getElem?.2 (by rw [← hc]; exact hv), ht⟩
    exact ⟨h1, fun h => hmem _ (h2 h), fun h => hmem _ (h3 h)⟩
  | @bnd s t c i _ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun u hu => hr u (.bnd hu)) hi
    cases s with
    | false => exact ⟨h1, by simpa only [render, Bool.false_and, Bool.false_eq_true, ite_false] using h2,
        by simpa only [render, Bool.false_and, Bool.false_eq_true, ite_false] using h3⟩
    | true =>
      have hin : c.path ∈ rev := h1
      have hd : (true && !decide (c.path ∈ rev)) = false := by simp [hin]
      exact ⟨hr _ .unit rfl hin, by simpa only [render, hd, Bool.false_eq_true, ite_false] using h2,
        by simpa only [render, hd, Bool.false_eq_true, ite_false] using h3⟩

/-- Where the tokens of the DOM come from: an async expression, an await block or a boundary that does not show its
  content, of content that the blocks select and that shows. (sec-async-template-instantiation) -/
def TokOK (A : App V) (σ : Sig → V) (out : Path V → Option (Out V)) (aw : Path V → AwTok V) (rev : List (Path V)) (t : T V) (c : Ctx V) :
    DTok V → Prop
  | .hole p => ∃ i, Sel A σ t c i ∧ i.kind = .expr ∧ i.path = p ∧ i.unit ∈ rev ∧ out p = none
  | .val p v => ∃ i, Sel A σ t c i ∧ i.kind = .expr ∧ i.path = p ∧ i.unit ∈ rev ∧ out p = some (.ok v)
  | .thrown p e => ∃ i, Sel A σ t c i ∧ i.kind = .expr ∧ i.path = p ∧ i.unit ∈ rev ∧ out p = some (.err e)
  | .aw p a => ∃ i, Sel A σ t c i ∧ i.kind = .op ∧ i.path = p ∧ i.unit ∈ rev ∧ aw p = a
  | .snippet p => ∃ i, Sel A σ t c i ∧ i.kind = .unit ∧ i.path = p ∧ i.unit ∈ rev ∧ p ∉ rev
  | _ => True

theorem TokOK.imp {A : App V} {σ : Sig → V} {out : Path V → Option (Out V)} {aw : Path V → AwTok V} {rev : List (Path V)}
    {t t' : T V} {c c' : Ctx V} (h : ∀ i, Sel A σ t c i → Sel A σ t' c' i) {tok : DTok V}
    (ht : TokOK A σ out aw rev t c tok) : TokOK A σ out aw rev t' c' tok := by
  cases tok <;> first | trivial | exact Exists.imp (fun i h' => ⟨h i h'.1, h'.2⟩) ht

theorem render_tok {A : App V} {σ : Sig → V} {out : Path V → Option (Out V)} {aw : Path V → AwTok V} {rev : List (Path V)}
    {n : Path V → Nat} {t : T V} : ∀ {c : Ctx V} {tok : DTok V}, c.unit ∈ rev →
    tok ∈ render A σ out aw (fun u => decide (u ∈ rev)) n t c → TokOK A σ out aw rev t c tok := by
  induction t with
  | nil | eff _ _ => intro c tok _ h; cases h
  | tag p | cnt => intro c tok _ h; cases List.mem_singleton.1 h; trivial
  | aexp id p s =>
    intro c tok hu h
    rw [List.mem_singleton.1 h]
    cases ho : out c.path with
    | none => exact ⟨_, .aexp, rfl, rfl, hu, ho⟩
    | some o => cases o with
      | ok v => exact ⟨_, .aexp, rfl, rfl, hu, ho⟩
      | err e => exact ⟨_, .aexp, rfl, rfl, hu, ho⟩
  | awb id p s =>
    intro c tok hu h
    rw [List.mem_singleton.1 h]
    exact ⟨_, .awb, rfl, rfl, hu, rfl⟩
  | seq a b iha ihb =>
    intro c tok hu h
    rcases List.mem_append.1 h with h | h
    · exact (iha (c := c.push .l) hu h).imp fun _ => .seqL
    · exact (ihb (c := c.push .r) hu h).imp fun _ => .seqR
  | el t ih =>
    intro c tok hu h
    rcases List.mem_cons.1 h with rfl | h
    · trivial
    · rcases List.mem_append.1 h with h | h
      · exact (ih (c := c.push .inn) hu h).imp fun _ => .el
      · cases List.mem_singleton.1 h; trivial
  | ifb p t e iht ihe =>
    intro c tok hu h
    simp only [render] at h
    split at h
    · rename_i hc; exact (iht (c := c.push .tt) hu h).imp fun _ => .ifT hc
    · rename_i hc; exact (ihe (c := c.push .ff) hu h).imp fun _ => .ifF (Bool.eq_false_iff.2 hc)
  | each p k t e iht ihe =>
    intro c tok hu h
    simp only [render] at h
    split at h
    · rename_i hc; exact (ihe (c := c.push .els) hu h).imp fun _ => .eachElse hc
    · rename_i v0 vs hc
      obtain ⟨⟨v, m⟩, hm, h⟩ := List.mem_flatMap.1 h
      rw [List.mem_zipIdx_iff_getElem?, ← hc] at hm
      exact (iht (c := c.item k v m) hu h).imp fun _ => .item m v hm
  | bnd s t ih =>
    intro c tok hu h
    simp only [render] at h
    split at h
    · rename_i hc
      rw [List.mem_singleton.1 h]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
      rw [hc.1]
      exact ⟨_, .unit, rfl, rfl, hu, hc.2⟩
    · rename_i hc
      refine (ih (c := c.bnd s) ?_ h).imp fun _ => .bnd
      cases s with
      | false => exact hu
      | true => simpa [Ctx.bnd] using hc

/-- The boundaries that show are closed under the enclosing ones. (async.pending.nearest) -/
theorem rev_closed {A : App V} {st : St V} (h : Inv A st) : ∀ u, Sel A (world A st) A.tmpl Ctx.root u → u.kind = .unit →
    u.path ∈ st.rev → u.unit ∈ st.rev := by
  intro u hu _ hr
  rcases h.core.rev _ hr with h0 | ⟨j, hj, h1, h2⟩
  · exact absurd h0 (selected_ne_root hu)
  · rw [selected_eq (σ := world A st) hu (mem_units.1 hj).1 h1.symm]; exact h2

theorem mem_domWith {A : App V} {st : St V} {aw : Path V → AwTok V} {n : Path V → Nat} {d : List (DTok V)}
    (h : domWith A st aw n = some d) : [] ∈ st.rev ∧
      d = render A (world A st) (outAt st) aw (fun u => decide (u ∈ st.rev)) n A.tmpl Ctx.root := by
  simp only [domWith] at h
  split at h
  · exact ⟨by assumption, (Option.some.inj h).symm⟩
  · cases h

/-- async.batch.new-content, async.expr.untaken-branch: every async expression of content that shows is in the DOM with the
  outcome of a run for the current values: content that a batch created appears complete, and never with a part that is
  still waiting. -/
theorem dom_values {A : App V} {st : St V} (h : Reach A st) {aw : Path V → AwTok V} {n : Path V → Nat} {d : List (DTok V)}
    (hd : domWith A st aw n = some d) :
    (∀ p, .hole p ∉ d) ∧ ∀ i, Selected A (world A st) i → i.kind = .expr → i.unit ∈ st.rev →
      ∃ r ∈ st.recs, r.inst = i ∧ r.req = i.p.eval (env (world A st) i.loc) ∧ ∃ o, r.out = some o ∧ valTok i.path (some o) ∈ d := by
  obtain ⟨hi, _⟩ := reach_inv h
  obtain ⟨h0, rfl⟩ := mem_domWith hd
  have key : ∀ i, Selected A (world A st) i → i.kind = .expr → i.unit ∈ st.rev →
      ∃ r ∈ st.recs, r.inst = i ∧ r.req = i.p.eval (env (world A st) i.loc) ∧ ∃ o, r.out = some o ∧ outAt st i.path = some o := by
    intro i hs hk hu
    obtain ⟨r, h1, h2⟩ := hi.core.all i (mem_asyncs.2 ⟨hs, by simp [Inst.isAsync, hk]⟩)
    have hr := (look_some h1).1
    have e : r.inst = i := selected_eq (mem_asyncs.1 (hi.core.mem r hr)).1 hs (look_some h1).2
    subst e
    have ho := hi.core.set r hr (by simp [blocking, hk, hu])
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 ho
    exact ⟨r, hr, rfl, (hi.core.rw_ r (mem_held.2 (.inl hr))).req h2, o, ho, by simp [outAt, h1, ho]⟩
  constructor
  · intro p hp
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := render_tok (c := Ctx.root) h0 hp
    obtain ⟨_, _, _, _, o, _, h6⟩ := key i h1 h2 h4
    rw [h3, h5] at h6; cases h6
  · intro i hs hk hu
    obtain ⟨r, h1, h2, h3, o, h4, h5⟩ := key i hs hk hu
    refine ⟨r, h1, h2, h3, o, h4, ?_⟩
    rw [← h5]
    exact (sel_shown hs (rev_closed hi) hu).2.1 hk

/-- async.batch.new-content, async.pending.only-if-pending: a `pending` snippet in the DOM is that of a boundary that has not
  shown its content since it was created, and an async expression of its own content is pending. -/
theorem snippet_waits {A : App V} {st : St V} (h : Reach A st) {aw : Path V → AwTok V} {n : Path V → Nat} {d : List (DTok V)}
    (hd : domWith A st aw n = some d) {u : Path V} (hu : .snippet u ∈ d) :
    u ∉ st.rev ∧ ∃ r ∈ st.recs, r.inst.kind = .expr ∧ r.inst.unit = u ∧ r.out = none ∧ Selected A (world A st) r.inst := by
  obtain ⟨h0, rfl⟩ := mem_domWith hd
  obtain ⟨i, h1, h2, h3, h4, h5⟩ := render_tok (c := Ctx.root) h0 hu
  refine ⟨h5, Classical.byContradiction fun hn => h5 ?_⟩
  rw [← h3]
  refine (unit_shows_iff h (.inr (mem_units.2 ⟨h1, h2⟩)) (.inr h4)).2 fun r hr q1 q2 q3 => ?_
  cases ho : r.out with
  | some o => rfl
  | none => exact absurd ⟨r, hr, q1, q2.trans h3, ho, q3⟩ hn

/-! ## async.batch.new-content -/

/-- async.batch.new-content: the async expressions of content that a batch creates, and that the real world does not have, are
  evaluated in its view: the batch, or an earlier batch that its view includes, into which it is merged, has the run. -/
theorem new_content_runs {A : App V} {st : St V} (h : Reach A st) {b : Batch V} (hb : b ∈ st.bs) {i : Inst V}
    (hi : Selected A (view A st b) i) (ha : i.isAsync = true) (hn : ∀ j, Selected A (world A st) j → j.path ≠ i.path) :
    ∃ b' ∈ st.bs, (b' = b ∨ earlier b b' = true) ∧ ∃ r ∈ b'.runs, r.inst.path = i.path ∧ okR (view A st b) i r = true := by
  obtain ⟨hinv, _⟩ := reach_inv h
  obtain ⟨acc, h1, h2⟩ := hinv.bok.all b hb
  obtain ⟨r, h3, h4⟩ := h2 i (mem_asyncs.2 ⟨hi, ha⟩)
  obtain ⟨h5, h6⟩ := look_some h3
  rcases List.mem_append.1 h5 with h5 | h5
  · exact ⟨b, hb, .inl rfl, r, h5, h6, h4⟩
  · rcases mem_baseOf.1 h5 with ⟨b', h7, h8, h9⟩ | h5
    · exact ⟨b', h1 b' h7, .inr h8, r, h9, h6, h4⟩
    · exact absurd h6 (hn _ (mem_asyncs.1 (hinv.core.mem r h5)).1)

/-- Two states have the same real world. (sec-async-commit) -/
def SameWorld (s t : St V) : Prop := t.done = s.done ∧ t.recs = s.recs ∧ t.rev = s.rev ∧ t.effs = s.effs

theorem SameWorld.dom {A : App V} {s t : St V} (h : SameWorld s t) (aw : Path V → AwTok V) (n : Path V → Nat) :
    domWith A t aw n = domWith A s aw n := by
  obtain ⟨h1, h2, h3, _⟩ := h
  have ho : outAt t = outAt s := by funext p; simp only [outAt, h2]
  simp only [domWith, world, h1, h3, ho]

/-- async.batch.new-content (with async.batch.atomic): the commit of a batch replaces the DOM once: after it, the DOM is the
  template for the values of the view of the batch, so the new content appears together with all its other changes. -/
theorem commit_dom {A : App V} {st : St V} {c : Batch V} (hn : nearest st.bs c = none) :
    world A (post A (commitB A st c)) = view A st c ∧ ∀ aw n d, domWith A (post A (commitB A st c)) aw n = some d →
      d = render A (view A st c) (outAt (post A (commitB A st c))) aw (fun u => decide (u ∈ (post A (commitB A st c)).rev)) n
        A.tmpl Ctx.root := by
  have hw : world A (post A (commitB A st c)) = view A st c := (view_nearest hn).symm
  refine ⟨hw, fun aw n d hd => ?_⟩
  rw [← hw]; exact (mem_domWith hd).2

/-- async.batch.new-content (with async.pending.not-for-updates): a commit shows no `pending` snippet of a boundary that has
  shown its content: the async expressions of new content in such a boundary hold up the batch instead. -/
theorem commit_no_snippet {A : App V} {st : St V} {c : Batch V} {aw : Path V → AwTok V} {n : Path V → Nat} {d : List (DTok V)}
    (hd : domWith A (post A (commitB A st c)) aw n = some d) {u : Path V} (hu : .snippet u ∈ d) : u ∉ st.rev := by
  intro hr
  obtain ⟨h0, rfl⟩ := mem_domWith hd
  obtain ⟨i, h1, h2, h3, _, h5⟩ := render_tok (c := Ctx.root) h0 hu
  apply h5
  obtain ⟨l, hl, _⟩ := revealL_mono (recs := (commitB A st c).recs) (us := rootUnit :: units A (world A (commitB A st c)))
    (rev := (commitB A st c).rev)
  show u ∈ revealL _ _ _
  rw [hl]
  refine List.mem_append_left _ (List.mem_filter.2 ⟨hr, ?_⟩)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact .inr ⟨i, mem_units.2 ⟨h1, h2⟩, h3⟩

/-! ## async.expr.await-block -/

/-- async.expr.await-block: the outcomes of the operands of await blocks do not matter for whether a batch can be committed,
  whether a boundary shows its content, and what `$effect.pending()` counts. -/
theorem await_not_pending (f : Run V → Run V) (hf : ∀ r, (f r).inst = r.inst ∧ (r.inst.kind ≠ .op → f r = r)) :
    (∀ rev (b : Batch V), ready rev { b with runs := b.runs.map f } = ready rev b) ∧
    (∀ recs u, ownDone (recs.map f) u = ownDone recs u) ∧
    ∀ (st : St V) B, pendingIn { st with recs := st.recs.map f, bs := st.bs.map (fun b => { b with runs := b.runs.map f }) } B =
      pendingIn st B := by
  have hne : (Kind.op == Kind.expr) = false := rfl
  have hall : ∀ (p : Run V → Bool), (∀ r, r.inst.kind = .op → p (f r) = p r) → ∀ rs : List (Run V), (rs.map f).all p = rs.all p := by
    intro p hp rs
    rw [List.all_map]
    congr 1
    funext r
    by_cases hk : r.inst.kind = .op
    · exact hp r hk
    · simp [(hf r).2 hk]
  refine ⟨fun rev b => ?_, fun recs u => ?_, fun st B => ?_⟩
  · refine hall _ (fun r hk => ?_) b.runs
    simp [blocking, (hf r).1, hk, hne]
  · refine hall _ (fun r hk => ?_) recs
    simp [(hf r).1, hk, hne]
  · have : (st.bs.map (fun b => ({ b with runs := b.runs.map f } : Batch V))).map (·.runs) = (st.bs.map (·.runs)).map (List.map f) := by
      simp only [List.map_map]; rfl
    simp only [pendingIn, counted, this, ← List.map_flatten, ← List.map_append, List.filter_map, List.length_map]
    congr 2
    funext r
    by_cases hk : r.inst.kind = .op
    · simp [(hf r).1, hk, hne]
    · simp [(hf r).2 hk]

/-- async.expr.await-block: the thenable of an await block is the promise of the latest evaluation of its operand (`s`, the
  last one that started at its place), in whichever world it was evaluated, and what the block shows is the state of
  this promise: its pending branch while the run is pending, on creation and after every update, and then its then or
  catch branch. -/
theorem await_latest {A : App V} {st : St V} (h : Reach A st) {i : Inst V} (hi : Selected A (world A st) i) (hk : i.kind = .op) :
    ∃ a ∈ st.aw, ∃ s, look (startsOf st.log).reverse i.path = some s ∧ a.rid = s.rid ∧ a.inst.path = i.path ∧
      awShown st i.path = awTok a.out ∧
      ∀ d, dom A st = some d → i.unit ∈ st.rev → .aw i.path (awTok a.out) ∈ d := by
  obtain ⟨hinv, _⟩ := reach_inv h
  obtain ⟨r, h1, _⟩ := hinv.core.all i (mem_asyncs.2 ⟨hi, by simp [Inst.isAsync, hk]⟩)
  have hr := look_some h1
  have e : r.inst = i := selected_eq (mem_asyncs.1 (hinv.core.mem r hr.1)).1 hi hr.2
  obtain ⟨a, s, h2, h3, h4⟩ := hinv.core.aw r (mem_held.2 (.inl hr.1)) (by simp [isOp, e, hk])
  rw [e] at h2 h3
  have hs : awShown st i.path = awTok a.out := by simp [awShown, h2]
  refine ⟨a, (look_some h2).1, s, h3, h4, (look_some h2).2, hs, fun d hd hu => ?_⟩
  obtain ⟨_, rfl⟩ := mem_domWith hd
  rw [← hs]
  exact (sel_shown hi (rev_closed hinv) hu).2.2 hk

theorem advance_none {A : App V} {st : St V} : advance A st = none ↔
    (∀ b ∈ st.bs, ∀ a ∈ st.bs, conflict b a = false) ∧ ∀ b ∈ st.bs, ready st.rev b = false := by
  have hc : findConflict st.bs = none ↔ ∀ b ∈ st.bs, ∀ a ∈ st.bs, conflict b a = false := by
    simp only [findConflict, List.findSome?_eq_none_iff, Option.map_eq_none_iff, List.getLast?_eq_none_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true]
  have hr : st.bs.find? (ready st.rev) = none ↔ ∀ b ∈ st.bs, ready st.rev b = false := by
    simp only [List.find?_eq_none, Bool.not_eq_true]
  rw [← hc, ← hr]
  simp only [advance]
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · split at h <;> cases h
      · rename_i h1 _ h2; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]

theorem stab_none {A : App V} {st : St V} (h : advance A st = none) : ∀ n, stab A n st = st := by
  intro n
  cases n with
  | zero => rfl
  | succ n => simp only [stab, h]

/-- async.expr.await-block: when the promise of the latest run of an await block settles, the block shows its then or catch
  branch at once, also while a batch is pending; nothing is committed. -/
theorem await_settles {A : App V} {st : St V} (h : Reach A st) {r : Run V} (hk : r.inst.kind = .op)
    (hl : look st.aw r.inst.path = some r) (ho : r.out = none) (o : Out V) :
    awShown (step A st (.settle r.rid o)) r.inst.path = awTok (some o) ∧ (step A st (.settle r.rid o)).done = st.done ∧
    (step A st (.settle r.rid o)).rev = st.rev ∧
    (step A st (.settle r.rid o)).bs.map Batch.key = st.bs.map Batch.key := by
  obtain ⟨hinv, hq⟩ := reach_inv h
  have hmem := (look_some hl).1
  have hp : pendingRid st r.rid = true := by
    have hp : r.rid.path = r.inst.path := (hinv.core.rw_ r (mem_held.2 (.inr (.inl hmem)))).2.2.1
    simp only [pendingRid, hp, hl, Option.any_some, ho, Option.isNone_none, decide_true, Bool.and_self, Bool.or_true]
  have hrw := hinv.core.rw_ r (mem_held.2 (.inr (.inl hmem)))
  have hne : (Kind.op == Kind.expr) = false := rfl
  -- the run that settles is that of an operand, in every world that has it
  have hop : ∀ r' ∈ held st, r'.rid = r.rid → r'.inst.kind = .op := by
    intro r' hr' e
    have h1 := hinv.core.rw_ r' hr'
    obtain ⟨σ, h2⟩ := hrw.1
    rw [(h1.same h2 (by rw [← h1.2.2.1, e, hrw.2.2.1])).1]; exact hk
  have hall : ∀ (p : Run V → Bool), (∀ r', r'.inst.kind = .op → p (setOut r.rid o r') = p r') → ∀ rs : List (Run V),
      (∀ r' ∈ rs, r' ∈ held st) → (rs.map (setOut r.rid o)).all p = rs.all p := by
    intro p h1 rs h2
    rw [List.all_map, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun r' => forall_congr' fun hr' => ?_
    by_cases e : r'.rid = r.rid
    · rw [Function.comp_apply, h1 r' (hop r' (h2 r' hr') e)]
    · simp [setOut, e]
  have hdone : ∀ u, ownDone (record st r.rid o).recs u = ownDone st.recs u := fun u =>
    hall _ (fun r' h1 => by simp [setOut_inst, h1, hne]) st.recs (fun r' hr' => mem_held.2 (.inl hr'))
  have hrev : (post A (record st r.rid o)).rev = st.rev := by
    have : ∀ us : List (Inst V), (∀ u ∈ us, shows st.recs st.rev u = false) → revealL (record st r.rid o).recs us st.rev = st.rev := by
      intro us
      induction us with
      | nil => intro _; rfl
      | cons u us ih =>
        intro h1
        have h2 : shows (record st r.rid o).recs st.rev u = false := by
          have := h1 u List.mem_cons_self
          simpa only [shows, hdone] using this
        simp only [revealL, h2, Bool.false_eq_true, ite_false]
        exact ih fun v hv => h1 v (List.mem_cons_of_mem _ hv)
    exact this _ hinv.wq.done
  have hadv : advance A (post A (record st r.rid o)) = none := by
    rw [advance_none] at hq ⊢
    constructor
    · intro b hb a ha'
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha'
      rw [← hq.1 b0 hb0 a0 ha0]
      simp only [conflict, earlier, Batch.key, List.any_map]
      congr 2
      funext r'
      simp only [Function.comp_apply, setOut_inst, look_map (setOut_inst r.rid o), Option.isSome_map]
    · intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
      rw [hrev, ← hq.2 b0 hb0]
      exact hall _ (fun r' h1 => by simp [blocking, setOut_inst, h1, hne]) b0.runs (fun r' hr' => mem_held.2 (.inr (.inr ⟨b0, hb0, hr'⟩)))
  have hst : step A st (.settle r.rid o) = post A (record st r.rid o) := by
    simp only [step, hp, ite_true]; exact stab_none hadv _
  rw [hst]
  refine ⟨?_, rfl, hrev, record_key⟩
  have : look (post A (record st r.rid o)).aw r.inst.path = some (setOut r.rid o r) := by
    show look (st.aw.map (setOut r.rid o)) _ = _
    rw [look_map (setOut_inst r.rid o), hl]; rfl
  simp [awShown, this, setOut, ho]

/-- An await block shows the branch that it is given. (sec-async-await-block) -/
theorem render_aw {A : App V} {σ : Sig → V} {out : Path V → Option (Out V)} {aw : Path V → AwTok V} {rev : Path V → Bool}
    {n : Path V → Nat} {p : Path V} {a : AwTok V} {t : T V} : ∀ {c : Ctx V}, .aw p a ∈ render A σ out aw rev n t c → a = aw p := by
  induction t with
  | nil | eff _ _ => intro c h; cases h
  | tag _ | cnt => intro c h; cases List.mem_singleton.1 h
  | aexp id q s =>
    intro c h
    have := List.mem_singleton.1 h
    cases ho : out c.path with
    | none => rw [ho] at this; cases this
    | some o => cases o <;> (rw [ho] at this; cases this)
  | awb id q s => intro c h; cases List.mem_singleton.1 h; rfl
  | seq a b iha ihb =>
    intro c h
    rcases List.mem_append.1 h with h | h
    · exact iha h
    · exact ihb h
  | el t ih =>
    intro c h
    rcases List.mem_cons.1 h with h | h
    · cases h
    · rcases List.mem_append.1 h with h | h
      · exact ih h
      · cases List.mem_singleton.1 h
  | ifb q t e iht ihe =>
    intro c h
    simp only [render] at h
    split at h
    · exact iht h
    · exact ihe h
  | each q k t e iht ihe =>
    intro c h
    simp only [render] at h
    split at h
    · exact ihe h
    · obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
      exact iht h
  | bnd s t ih =>
    intro c h
    simp only [render] at h
    split at h
    · cases List.mem_singleton.1 h
    · exact ih h

/-- What the server evaluates of an await block, it also renders. (await.server.pending) -/
theorem srv_shown {A : App V} {σ : Sig → V} {out : Path V → Option (Out V)} {aw : Path V → AwTok V} {n : Path V → Nat}
    {i : Inst V} (hk : i.kind = .op) {t : T V} : ∀ {c : Ctx V}, Sel A σ (srvT t) c i →
    .aw i.path (aw i.path) ∈ render A σ out aw (fun _ => false) n t c := by
  induction t with
  | nil | tag _ | cnt => intro c h; cases h
  | aexp _ _ _ | eff _ _ => intro c h; cases h; cases hk
  | awb _ _ _ => intro c h; cases h; exact List.mem_singleton_self _
  | seq a b iha ihb => intro c h; cases h with
    | seqL h => exact List.mem_append_left _ (iha h)
    | seqR h => exact List.mem_append_right _ (ihb h)
  | el t ih => intro c h; cases h with
    | el h => exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih h))
  | ifb p t e iht ihe => intro c h; cases h with
    | ifT h1 h => simp only [render, h1, ite_true]; exact iht h
    | ifF h1 h => simp only [render, h1, Bool.false_eq_true, ite_false]; exact ihe h
  | each p k t e iht ihe => intro c h; cases h with
    | item m v h1 h =>
      simp only [render]
      split
      · rename_i hc; rw [hc] at h1; simp at h1
      · rename_i v0 vs hc
        exact List.mem_flatMap.2 ⟨(v, m), List.mem_zipIdx_iff_getElem?.2 (by rw [← hc]; exact h1), iht h⟩
    | eachElse h1 h => simp only [render, h1]; exact ihe h
  | bnd s t ih =>
    intro c h
    cases s with
    | true => cases h with
      | unit => cases hk
      | bnd h => cases h
    | false => cases h with
      | bnd h => simp only [render, Bool.false_and, Bool.false_eq_true, ite_false]; exact ih h

/-- async.expr.await-block, on the server: the body does not wait for the operand of an await block, and the block is
  rendered with its pending branch, whether or not the promise has settled (await.server.pending). -/
theorem await_server {A : App V} {rs : List (Run V)} (h : SReach A rs) :
    ((srvBody A rs).isSome = true ↔ ∀ r ∈ rs, r.inst.kind = .expr → r.out.isSome = true) ∧
    ∀ d, srvBody A rs = some d → (∀ p a, .aw p a ∈ d → a = .pending) ∧
      ∀ r ∈ rs, r.inst.kind = .op → .aw r.inst.path .pending ∈ d := by
  constructor
  · simp only [srvBody]
    split
    · rename_i h; simp only [Option.isSome_some, true_iff]
      intro r hr hk
      have := List.all_eq_true.1 h r hr
      simpa [hk] using this
    · rename_i h; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      intro h1
      apply h
      refine List.all_eq_true.2 fun r hr => ?_
      by_cases hk : r.inst.kind = .expr
      · simp [h1 r hr hk]
      · simp [hk]
  · intro d hd
    simp only [srvBody] at hd
    split at hd
    · cases hd
      refine ⟨fun p a ha => render_aw ha, fun r hr hk => ?_⟩
      obtain ⟨_, rfl, e⟩ := sreach_runs h
      have : r.inst ∈ rs.map (·.inst) := List.mem_map_of_mem hr
      rw [e] at this
      obtain ⟨r0, h0, e0⟩ := List.mem_map.1 this
      obtain ⟨i, hi, e1⟩ := List.mem_map.1 h0
      have e2 : r.inst = i := by rw [← e0, ← e1]; rfl
      rw [e2] at hk ⊢
      exact srv_shown (aw := fun _ => .pending) hk (mem_walk.1 (List.mem_filter.1 hi).1)
    · cases hd

end SvelteAsync.Full.Pkg08Async07
