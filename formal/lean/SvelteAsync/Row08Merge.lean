/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08): step 3 of
  CommitBatch (sec-commitbatch) for the evaluations that the specification starts with the current
  value, performed by a machine instead of being flagged.

  The extended machine (`Full*.lean`) merges a later batch into an earlier one at once only when
  both have a *started* run of an expression that calls `getAbortSignal()` (`conflict`,
  `findConflict`). A run that reads an async value pending in its batch is *blocked* in the machine,
  but the specification evaluates it at once with the current value when the expression also
  depends on another change of the batch (sec-createasyncexpression; `specStarted`, `extraEval`,
  sec-annex-d-async-ext-spec), and that evaluation requests its signal and replaces the run of an
  earlier batch included in the view (async.abort.rerun), so the two batches are merged at once
  (step 3 of CommitBatch, async.abort.discard-outcome). `ExtExe.lean` only flags the case
  (`unmerged`).

  The machine of this file (`stepM`, `MReach`) is the extended machine with one more operation of
  settlement, tried first: when a batch and an earlier batch included in its view both have an
  evaluation of the same expression that calls `getAbortSignal()` started in the specification, one
  of them blocked in the machine (`curConflict`), the later batch is merged into the earlier one
  (`mergeSt`, the machine's own MergeBatch, which aborts the replaced started runs). Everything else
  is the machine's: `pre`, `revalAll`, `advance`, `measure`. The invariants of the extended machine
  (`Inv`) are proved for every reachable state from the machine's own preservation lemmas, and with
  them the machine's theorems hold for this machine; in addition no such conflict is left in any
  reachable state, and the machine coincides with the extended machine on programs without
  `getAbortSignal()`.
-/
import SvelteAsync.ExtSpec

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Step 3 of CommitBatch for evaluations with the current value (sec-commitbatch, step 3;
  async.abort.rerun, async.abort.discard-outcome; sec-annex-d-async-row08): `a` is included in the
  view of `b`, and for an expression `j` that calls `getAbortSignal()`, both have an evaluation
  started in the specification (`specStarted`), at least one of which is blocked in the machine
  (the case of two started runs is `conflict`): the evaluation of `b` replaces that of `a`. -/
def curConflict (A : App V) (st : St V) (b a : Batch V) : Bool :=
  earlier b a && (List.range A.nA).any (fun j => A.sig j &&
    match ownRun a.runs j, ownRun b.runs j with
    | some r, some r2 => specStarted A st a r && specStarted A st b r2 && (r.blk || r2.blk)
    | _, _ => false)

/-- The latest batch with which `b` is in such a conflict (sec-commitbatch, step 3.b). -/
def curConflictWith (A : App V) (st : St V) (b : Batch V) : Option (Batch V) :=
  (st.bs.filter (curConflict A st b)).getLast?

/-- A batch in such a conflict, and the latest batch it conflicts with (sec-commitbatch, step 3;
  sec-annex-d-async-row08). -/
def findCur (A : App V) (st : St V) : Option (Batch V × Batch V) :=
  st.bs.findSome? (fun b => (curConflictWith A st b).map (fun a => (b, a)))

/-- One step of settlement (sec-annex-d-async-row08): first step 3 of CommitBatch for evaluations
  with the current value, merging the later batch into the earlier one (MergeBatch, sec-mergebatch,
  which aborts the signals of the replaced started runs) and validating everything again; otherwise
  a step of the extended machine (`advance`). -/
def advM (A : App V) (st : St V) : Option (St V) :=
  match findCur A st with
  | some (b, a) => some (revalAll A (mergeSt A st a b))
  | none => advance A st

/-- Settlement with fuel `n` (sec-settlerun step 5; sec-annex-d-async-row08). -/
def stabM (A : App V) : Nat → St V → St V
  | 0, st => st
  | n + 1, st =>
    match advM A st with
    | none => st
    | some st' => stabM A n st'

/-- Settlement (sec-settlerun step 5; sec-annex-d-async-row08). -/
def settleM (A : App V) (st : St V) : St V := stabM A (measure A st) st

/-- The machine with step 3 of CommitBatch for evaluations with the current value
  (sec-annex-d-async-row08). -/
def stepM (A : App V) (st : St V) (e : Event V) : St V := settleM A (revalAll A (pre st e))

/-- Mounting (sec-async-initial; sec-annex-d-async-row08). -/
def initM (A : App V) : St V := settleM A (revalAll A St.empty)

/-- The reachable states (sec-annex-d-async-row08). -/
inductive MReach (A : App V) : St V → Prop where
  | init : MReach A (initM A)
  | step {st : St V} (e : Event V) : MReach A st → MReach A (stepM A st e)

/-! ## Invariants -/

/-- No conflict of step 3 for evaluations with the current value is left (sec-commitbatch step 3;
  sec-annex-d-async-row08). -/
def NoCur (A : App V) (st : St V) : Prop := findCur A st = none

theorem findCur_spec {A : App V} {st : St V} {b a : Batch V} (h : findCur A st = some (b, a)) :
    b ∈ st.bs ∧ a ∈ st.bs ∧ curConflict A st b a = true := by
  obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some h
  cases hc : curConflictWith A st x with
  | none => rw [hc] at hfx; simp at hfx
  | some a' =>
    rw [hc] at hfx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨rfl, rfl⟩ := hfx
    have := List.mem_of_getLast? hc
    exact ⟨hx, (List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

theorem findCur_none {A : App V} {st : St V} (h : findCur A st = none) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, curConflict A st b a = false := by
  intro b hb a ha
  have := List.findSome?_eq_none_iff.1 h b hb
  cases hc : curConflictWith A st b with
  | some a' => rw [hc] at this; simp at this
  | none =>
    unfold curConflictWith at hc
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hc
    simpa using hc a ha

theorem advM_some {A : App V} (hA : A.WF) {st st' : St V} (h : Base A st) (hV : Valid A st)
    (hH : ValidH A st) (he : advM A st = some st') :
    Base A st' ∧ Valid A st' ∧ ValidH A st' ∧ measure A st' < measure A st := by
  unfold advM at he
  cases hc : findCur A st with
  | none => rw [hc] at he; exact advance_some hA h hV hH he
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hc] at he
    cases he
    obtain ⟨hb, ha, _⟩ := findCur_spec hc
    have hm := mergeSt_base A st a b h ha hb
    exact ⟨revalAll_base A hA _ hm, (revalAll_valid A hA _ hm).1, (revalAll_valid A hA _ hm).2,
      by rw [measure_revalAll]; exact measure_mergeSt A st a hb⟩

theorem advM_none {A : App V} {st : St V} (he : advM A st = none) : NoReady A st ∧ NoCur A st := by
  unfold advM at he
  cases hc : findCur A st with
  | some p => obtain ⟨b, a⟩ := p; rw [hc] at he; cases he
  | none => rw [hc] at he; exact ⟨advance_none he, hc⟩

/-- The invariants of this machine: those of the extended machine, and no conflict of step 3 for
  evaluations with the current value (sec-annex-d-async-row08). -/
structure MInv (A : App V) (st : St V) : Prop where
  inv : Inv A st
  noCur : NoCur A st

theorem noCur_of_measure_zero {A : App V} {st : St V} (hm : measure A st = 0) : NoCur A st := by
  unfold measure at hm
  have hbs : st.bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [NoCur, findCur, hbs]

theorem stabM_inv {A : App V} (hA : A.WF) : ∀ (n : Nat) (st : St V), Base A st → Valid A st → ValidH A st →
    measure A st ≤ n → MInv A (stabM A n st)
  | 0, st, h, hV, hH, hm =>
    ⟨⟨h, hV, hH, noReady_of_measure_zero (Nat.le_zero.1 hm)⟩, noCur_of_measure_zero (Nat.le_zero.1 hm)⟩
  | n + 1, st, h, hV, hH, hm => by
    simp only [stabM]
    cases he : advM A st with
    | none => exact ⟨⟨h, hV, hH, (advM_none he).1⟩, (advM_none he).2⟩
    | some st' =>
      obtain ⟨h', hV', hH', hm'⟩ := advM_some hA h hV hH he
      exact stabM_inv hA n st' h' hV' hH' (by omega)

theorem settleM_inv {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hV : Valid A st) (hH : ValidH A st) :
    MInv A (settleM A st) :=
  stabM_inv hA _ st h hV hH (Nat.le_refl _)

/-- **The invariants of every reachable state** (sec-annex-d-async-row08): the invariants of the
  extended machine (`Inv`: `Base`, `Valid`, `ValidH`, `NoReady`) and `NoCur`. -/
theorem mreach_inv {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) : MInv A st := by
  induction h with
  | init =>
    have hp := empty_base (V := V) A
    exact settleM_inv hA (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1 (revalAll_valid A hA _ hp).2
  | step e _ ih =>
    rename_i st0 _
    have hp := pre_base A st0 e ih.inv.base
    exact settleM_inv hA (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1 (revalAll_valid A hA _ hp).2

/-! ## Theorems -/

/-- **Step 3 of CommitBatch, including evaluations with the current value** (sec-commitbatch,
  step 3; async.abort.rerun, async.abort.discard-outcome; sec-annex-d-async-row08): in every
  reachable state, no open batch and earlier open batch included in its view both have an
  evaluation, started in the specification, of the same expression that calls `getAbortSignal()`:
  the later evaluation replaced the earlier one, and the later batch was merged into the earlier one
  at once, whether the evaluations were started in the machine or evaluated by the specification
  with the current value. -/
theorem row08_merge_no_conflict {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, earlier b a = true → ∀ j < A.nA, A.sig j = true →
      ∀ r r2, ownRun a.runs j = some r → ownRun b.runs j = some r2 →
        ¬(specStarted A st a r = true ∧ specStarted A st b r2 = true) := by
  intro b hb a ha he j hj hs r r2 hr hr2 ⟨h1, h2⟩
  have I := mreach_inv hA h
  cases hbl : (r.blk || r2.blk)
  · -- both started in the machine: the conflict of the extended machine
    have hbl' : r.blk = false ∧ r2.blk = false := by simpa using hbl
    have := findConflict_none I.inv.noReady.1 b hb a ha
    simp only [conflict, he, Bool.true_and, List.any_eq_false, List.mem_range] at this
    apply this j hj
    simp only [hs, Bool.true_and, Bool.and_eq_true, startedIn, List.any_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    exact ⟨⟨r, (ownRun_mem hr).1, (ownRun_mem hr).2, hbl'.1⟩, ⟨r2, (ownRun_mem hr2).1, (ownRun_mem hr2).2, hbl'.2⟩⟩
  · have := findCur_none I.noCur b hb a ha
    simp only [curConflict, he, Bool.true_and, List.any_eq_false, List.mem_range] at this
    apply this j hj
    simp [hs, hr, hr2, h1, h2, hbl]

/-- **No torn reads** (async.batch.atomic, async.batch.wait, async.derived.value; as
  `full_no_torn_reads`, sec-annex-d-async-row08): in every reachable state of this machine, the DOM
  is absent exactly while the root content does not show, and every async expression of a unit that
  shows its content has a committed value whose request read the real world. -/
theorem row08_merge_no_torn_reads {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) :
    (dom A st = none ↔ 0 ∉ st.rev) ∧
    ∀ j < A.nA, A.pb j ∈ st.rev → ∃ c, st.shown j = some c ∧ (∀ q ∈ c.deps, K A st q.1 = q.2) ∧
      (A.req j).run (fun k => some (K A st k)) = some (c.deps, c.req) ∧ c.req = (A.req j).eval (K A st) := by
  have I := (mreach_inv hA h).inv.base
  refine ⟨by unfold dom; split <;> simp_all, ?_⟩
  intro j hj hact
  obtain ⟨c, hc, hcc⟩ := I.coh j hj hact
  have hdeps : ∀ q ∈ c.deps, K A st q.1 = q.2 := by
    intro q hq
    have := (cons_iff _ _).1 hcc q hq
    simpa using this
  obtain ⟨_, _, po, hpo⟩ := I.shownWF j c hc
  have hrun := KProg.run_cons (po' := fun k => some (K A st k)) hpo (fun q hq => by simp [hdeps q hq])
  exact ⟨c, hc, hdeps, hrun, KProg.run_total_eq hrun⟩

/-- **The DOM is coherent** (async.batch.atomic, async.batch.wait; as `full_dom_coherent`,
  sec-annex-d-async-row08): in every reachable state, the DOM is the template evaluated in the real
  world, with no text without a value. -/
theorem row08_merge_dom_coherent {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) {d : List (DTok V)}
    (hd : dom A st = some d) :
    d = renderO A.snip (PK A st) (fun B => decide (B ∈ st.rev)) A.tmpl 0 ∧ DTok.val none ∉ d := by
  have I := (mreach_inv hA h).inv.base
  have h0 : 0 ∈ st.rev := by
    by_cases h0 : 0 ∈ st.rev
    · exact h0
    · simp [dom, h0] at hd
  simp only [dom, h0, ↓reduceIte, Option.some.injEq] at hd
  subst hd
  exact render_coh I h0 A.tmpl 0 [] [] rfl (by simp) hA.tmpl

/-- **A batch with pending work is not committed** (async.batch.commit, sec-commitbatch step 4; as
  `full_pending_or_committed`, sec-annex-d-async-row08). -/
theorem row08_merge_pending_or_committed {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) :
    ∀ b ∈ st.bs, ∃ r ∈ b.runs, r.out = none := by
  intro b hb
  have := (mreach_inv hA h).inv.noReady.2.1 b hb
  simp only [ready, List.all_eq_false, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not] at this
  exact this

theorem follows_advM (A : App V) {st st' : St V} (he : advM A st = some st') : Follows st st' := by
  unfold advM at he
  cases hc : findCur A st with
  | none => rw [hc] at he; exact follows_advance A he
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hc] at he; cases he
    exact (follows_mergeSt A st a b).trans (follows_revalAll A _)

theorem follows_stabM (A : App V) : ∀ (n : Nat) (st : St V), Follows st (stabM A n st)
  | 0, st => Follows.refl st
  | n + 1, st => by
    simp only [stabM]
    cases he : advM A st with
    | none => exact Follows.refl st
    | some st' => exact (follows_advM A he).trans (follows_stabM A n st')

/-- **Updates wait, and the DOM changes only at a commit or a reveal** (async.batch.wait,
  async.batch.effects, async.pending.not-for-updates; as `full_step_wait`,
  sec-annex-d-async-row08). -/
theorem row08_merge_step_wait (A : App V) (st : St V) (e : Event V) :
    (∃ ext, (stepM A st e).log = st.log ++ ext ∧ ((∀ ids, Ev.commit ids ∉ ext) → (∀ B, Ev.reveal B ∉ ext) →
      (stepM A st e).done = st.done ∧ (stepM A st e).shown = st.shown ∧ (stepM A st e).rev = st.rev ∧
      dom A (stepM A st e) = dom A st)) ∧
    ∀ B ∈ st.rev, B ∈ (stepM A st e).rev := by
  have hf : Follows st (stepM A st e) :=
    ((follows_pre st e).trans (follows_revalAll A _)).trans (follows_stabM A _ _)
  obtain ⟨⟨ext, hl, hf⟩, hr⟩ := hf
  refine ⟨⟨ext, hl, fun hc hrv => ?_⟩, hr⟩
  obtain ⟨h1, h2, h3⟩ := hf hc hrv
  refine ⟨h1, h2, h3, ?_⟩
  have hK : K A (stepM A st e) = K A st := by
    funext k; cases k <;> simp [K, sigma, h1, h2]
  unfold dom
  rw [hK, h2, h3]

/-- **Obsolete outcomes are ignored** (async.abort.discard-outcome, async.batch.supersede,
  sec-settlerun step 2; as `full_obsolete_ignored`, sec-annex-d-async-row08): in every reachable
  state, the settlement of a run that is not a started pending run, in particular of a replaced run
  whose signal was aborted by the merge, changes nothing. -/
theorem row08_merge_obsolete_ignored {A : App V} (hA : A.WF) {st : St V} (h : MReach A st) (r : Rid) (v : V)
    (hp : pendingRid st r = false) : stepM A st (.resolve r v) = st := by
  have I := mreach_inv hA h
  have hpre : pre st (.resolve r v) = st := by simp [pre, hp]
  unfold stepM settleM
  rw [hpre, revalAll_id I.inv.valid I.inv.validH]
  generalize measure A st = n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [stabM]
    have : advM A st = none := by
      unfold advM
      rw [I.noCur]
      unfold advance
      rw [I.inv.noReady.1]
      have h1 : st.bs.find? ready = none := List.find?_eq_none.2 (fun b hb => by simp [I.inv.noReady.2.1 b hb])
      have h2 : (List.range A.nB).find? (readyB A st) = none :=
        List.find?_eq_none.2 (fun B hB => by simp [I.inv.noReady.2.2 B (List.mem_range.1 hB)])
      simp [h1, h2]
    rw [this]

/-- **Without `getAbortSignal()`, the machine is the extended machine** (sec-annex-d-async-row08): for
  a program in which no expression calls `getAbortSignal()`, mounting and every input give the
  states of the extended machine, so its theorems and generated tests apply unchanged. -/
theorem row08_merge_nosig (A : App V) (hs : ∀ j, A.sig j = false) :
    initM A = init A ∧ ∀ st e, stepM A st e = step A st e := by
  have hf : ∀ st : St V, findCur A st = none := by
    intro st
    apply List.findSome?_eq_none_iff.2
    intro b _
    have : curConflictWith A st b = none := by
      unfold curConflictWith
      rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
      intro a _
      simp [curConflict, hs]
    simp [this]
  have hadv : ∀ st : St V, advM A st = advance A st := by intro st; simp [advM, hf st]
  have hstab : ∀ n (st : St V), stabM A n st = stab A n st := by
    intro n
    induction n with
    | zero => intro st; rfl
    | succ n ih =>
      intro st
      simp only [stabM, stab, hadv]
      cases advance A st with
      | none => rfl
      | some st' => exact ih st'
  refine ⟨by simp [initM, init, settleM, settle, hstab], fun st e => by simp [stepM, step, settleM, settle, hstab]⟩

/-- **The added operation merges only for step 3** (sec-commitbatch step 3, async.abort.rerun;
  sec-annex-d-async-row08-merge): every operation of settlement of this machine is an operation of the
  extended machine (`advance`), or merges a batch `b` into an earlier batch `a` included in its view
  such that, for an expression that calls `getAbortSignal()`, both have an evaluation started in the
  specification, one of them blocked in the machine (`curConflict`). -/
theorem row08_merge_only_cur (A : App V) {st st' : St V} (he : advM A st = some st') :
    advance A st = some st' ∨ ∃ b ∈ st.bs, ∃ a ∈ st.bs, earlier b a = true ∧
      (∃ j < A.nA, A.sig j = true ∧ ∃ r r2, ownRun a.runs j = some r ∧ ownRun b.runs j = some r2 ∧
        specStarted A st a r = true ∧ specStarted A st b r2 = true ∧ (r.blk || r2.blk) = true) ∧
      st' = revalAll A (mergeSt A st a b) := by
  unfold advM at he
  cases hc : findCur A st with
  | none => rw [hc] at he; exact .inl he
  | some p =>
    obtain ⟨b, a⟩ := p
    rw [hc] at he
    cases he
    obtain ⟨hb, ha, hcc⟩ := findCur_spec hc
    simp only [curConflict, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hcc
    obtain ⟨hea, j, hj, hs, hm⟩ := hcc
    refine .inr ⟨b, hb, a, ha, hea, ⟨j, hj, hs, ?_⟩, rfl⟩
    cases h1 : ownRun a.runs j with
    | none => rw [h1] at hm; cases hm
    | some r =>
      cases h2 : ownRun b.runs j with
      | none => rw [h1, h2] at hm; cases hm
      | some r2 =>
        rw [h1, h2] at hm
        simp only [Bool.and_eq_true] at hm
        exact ⟨r, r2, rfl, rfl, hm.1.1, hm.1.2, hm.2⟩

end SvelteAsync.Full.Row08
