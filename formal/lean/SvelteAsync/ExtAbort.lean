/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): which
  evaluation an abort event of the machine belongs to (async.abort.rerun,
  async.abort.discard-outcome, sec-annex-d-async-ext-abort).

  The extended machine logs `abort r` when it replaces the evaluation `r` of an expression that
  calls `getAbortSignal()`. It logs the event when it creates the replacing run, even when that run
  is blocked; the specification aborts the signal only when the replacing run starts, which
  `ExtSpec.lean` decides over the same machine (sec-annex-d-async-ext-spec). This file proves the
  facts about the events of the machine that `ExtSpec.lean` builds on, for every program and every
  order of settlement:

  * a started pending run of an expression that calls `getAbortSignal()` never stops being current
    (a run of an open batch, or a held run) without its promise settling or an abort event naming
    it (`ext_abort_on_replace`);
  * once an abort event names a run, the run is never current again, in any batch or held, so its
    outcome is ignored when its promise settles (`ext_abort_dead`, and `ext_abort_ignored` with
    `full_obsolete_ignored`).

  These do not exclude a machine that aborts runs it does not replace; which runs an abort can name
  is stated in `ExtSpec.lean` (`ext_abort_validation_own`, `ext_abort_merge_view`).

  The proof is an invariant of run identities (`AInv`): run identities are fresh (each batch and
  the held runs number their runs), identities with the id of a batch are only in that batch, and
  the identities of aborted evaluations and of committed values are not those of current runs and
  are never given again.
-/
import SvelteAsync.FullTheorems

namespace SvelteAsync.Full

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Current runs and the invariant of run identities -/

/-- Run `r` is a current evaluation: a run of an open batch, or a held run of content that does not
  show yet (sec-async-terms, sec-createboundarycontent; sec-annex-d-async-ext-abort). -/
def Cur (st : St V) (r : Run V) : Prop := (∃ b ∈ st.bs, r ∈ b.runs) ∨ r ∈ st.held

/-- No current run has the identity `x` (sec-annex-d-async-ext-abort). -/
def NotLive (st : St V) (x : Rid) : Prop :=
  (∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid ≠ x) ∧ ∀ r ∈ st.held, r.rid ≠ x

/-- The identity `x` will not be given to a new run: held runs are numbered from `hseq`, and the
  runs of a batch from its `nseq` (sec-createasyncexpression step 2; sec-annex-d-async-ext-abort). -/
def Fresh (st : St V) (x : Rid) : Prop :=
  (x.bid = 0 → x.seq < st.hseq) ∧ (x.bid ≠ 0 → x.bid < st.clock ∧ ∀ b ∈ st.bs, b.id = x.bid → x.seq < b.nseq)

/-- The invariant of run identities (sec-annex-d-async-ext-abort):
  * a run of a batch has the id of that batch and a number below its counter, or the id of a batch
    that has been merged into it, which no open batch has;
  * runs with the same batch id are in the same batch;
  * held runs have batch id `0` and a number below `hseq`;
  * an aborted evaluation, and the evaluation of a committed value, are not current and their
    identities are not given again. -/
structure AInv (st : St V) : Prop where
  bat : ∀ b ∈ st.bs, ∀ r ∈ b.runs, 0 < r.rid.bid ∧ r.rid.bid < st.clock ∧ (r.rid.bid = b.id → r.rid.seq < b.nseq) ∧
    (r.rid.bid ≠ b.id → ∀ a ∈ st.bs, a.id ≠ r.rid.bid)
  part : ∀ b ∈ st.bs, ∀ a ∈ st.bs, ∀ r ∈ b.runs, ∀ r' ∈ a.runs, r.rid.bid = r'.rid.bid → b.id = a.id
  hel : ∀ r ∈ st.held, r.rid.bid = 0 ∧ r.rid.seq < st.hseq
  dead : ∀ x, Ev.abort x ∈ st.log → NotLive st x ∧ Fresh st x
  shown : ∀ j c, st.shown j = some c → NotLive st c.rid ∧ Fresh st c.rid

/-! ## Validation of one expression -/

/-- What `revalJ` does to run identities (sec-async-batch-view, sec-annex-d-async-ext-abort). -/
structure RJ (A : App V) (st : St V) (b : Batch V) (j : Nat) (p : Batch V × List Ev) : Prop where
  id : p.1.id = b.id
  nseq : b.nseq ≤ p.1.nseq
  runs : ∀ r ∈ p.1.runs, r ∈ b.runs ∨ (r.rid.bid = b.id ∧ b.nseq ≤ r.rid.seq ∧ r.rid.seq < p.1.nseq ∧ r.rid.expr = j)
  nd : (p.1.runs.map (·.rid.expr)).Nodup
  evs : ∀ e ∈ p.2, ∃ x, e = .abort x ∧
    ((∃ r ∈ b.runs, r.rid = x ∧ r.rid.expr = j ∧ r ∉ p.1.runs) ∨ ∃ c, st.shown j = some c ∧ c.rid = x)
  live : ∀ r ∈ b.runs, r.blk = false → A.sig r.rid.expr = true → r ∈ p.1.runs ∨ Ev.abort r.rid ∈ p.2

theorem mem_dropJ {b : Batch V} {j : Nat} {r : Run V} : r ∈ (dropJ b j).runs ↔ r ∈ b.runs ∧ r.rid.expr ≠ j := by
  simp [dropJ]

theorem rj_id (A : App V) (st : St V) (b : Batch V) (j : Nat) (hnd : (b.runs.map (·.rid.expr)).Nodup) :
    RJ A st b j (b, []) :=
  ⟨rfl, Nat.le_refl _, fun r hr => .inl hr, hnd, by simp, fun r hr _ _ => .inl hr⟩

theorem revalJ_rj (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat)
    (hnd : (b.runs.map (·.rid.expr)).Nodup) (hb : ∀ r ∈ b.runs, r.rid.bid = b.id → r.rid.seq < b.nseq) :
    RJ A st b j (revalJ A st s sOwn b j) := by
  have hnr : ∀ r ∈ b.runs, r ≠ mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩ := by
    intro r hr he
    have h1 := congrArg (fun x : Run V => x.rid) he
    simp only [mkRun_rid] at h1
    have := hb r hr (by rw [h1])
    rw [h1] at this
    simp at this
  -- dropping the run of `j`, then adding a new run or not
  have hdrop : ∀ (r : Run V), ownRun b.runs j = some r → ∀ (q : Bool) (e : List Ev),
      (∀ x ∈ e, x = .abort r.rid) → (r.blk = false → A.sig j = true → Ev.abort r.rid ∈ e) →
      RJ A st b j (if q then dropJ b j else addRun (dropJ b j) (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩), e) := by
    intro r hr q e he hab
    have ⟨hrm, hrj⟩ := ownRun_mem hr
    have hgone : ∀ r' ∈ b.runs, r'.rid.expr = j → r' = r := by
      intro r' hr' he'
      have := ownRun_of_nodup hnd hr'
      rw [he', hr] at this
      exact (Option.some.inj this).symm
    have hndd : ((dropJ b j).runs.map (·.rid.expr)).Nodup := nodup_filter_map hnd _
    cases q with
    | true =>
      simp only [↓reduceIte]
      refine ⟨rfl, Nat.le_refl _, fun r' hr' => .inl (mem_dropJ.1 hr').1, hndd, ?_, ?_⟩
      · intro x hx
        obtain rfl := he x hx
        exact ⟨r.rid, rfl, .inl ⟨r, hrm, rfl, hrj, fun h => (mem_dropJ.1 h).2 hrj⟩⟩
      · intro r' hr' hbl hsg
        by_cases he' : r'.rid.expr = j
        · obtain rfl := hgone r' hr' he'
          exact .inr (hab hbl (he' ▸ hsg))
        · exact .inl (mem_dropJ.2 ⟨hr', he'⟩)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨rfl, by simp [addRun, dropJ], ?_, ?_, ?_, ?_⟩
      · intro r' hr'
        simp only [addRun, List.mem_append, List.mem_singleton] at hr'
        rcases hr' with hr' | rfl
        · exact .inl (mem_dropJ.1 hr').1
        · exact .inr ⟨by rw [mkRun_rid], by rw [mkRun_rid]; exact Nat.le_refl _, by rw [mkRun_rid]; show b.nseq < b.nseq + 1; omega, by rw [mkRun_rid]⟩
      · exact nodup_append_none hndd _ (ownRun_filter_self _ _) (by rw [mkRun_rid])
      · intro x hx
        obtain rfl := he x hx
        refine ⟨r.rid, rfl, .inl ⟨r, hrm, rfl, hrj, ?_⟩⟩
        simp only [addRun, List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => (mem_dropJ.1 h).2 hrj, hnr r hrm⟩
      · intro r' hr' hbl hsg
        by_cases he' : r'.rid.expr = j
        · obtain rfl := hgone r' hr' he'
          exact .inr (hab hbl (he' ▸ hsg))
        · exact .inl (by simp only [addRun, List.mem_append]; exact .inl (mem_dropJ.2 ⟨hr', he'⟩))
  unfold revalJ
  split
  · cases hr : ownRun b.runs j with
    | some r =>
      have ⟨_, hrj⟩ := ownRun_mem hr
      simp only
      split
      · have := hdrop r hr true [] (by simp) (by intro hbl; simp_all)
        simpa using this
      · split
        · exact rj_id A st b j hnd
        · apply hdrop r hr _ _ (by intro x hx; split at hx <;> simp_all)
          intro hbl hsg
          simp [hbl, hsg]
    | none =>
      simp only
      split
      · exact rj_id A st b j hnd
      · refine ⟨rfl, by simp [addRun], ?_, nodup_append_none hnd _ hr (by rw [mkRun_rid]), ?_, ?_⟩
        · intro r' hr'
          simp only [addRun, List.mem_append, List.mem_singleton] at hr'
          rcases hr' with hr' | rfl
          · exact .inl hr'
          · exact .inr ⟨by rw [mkRun_rid], by rw [mkRun_rid]; exact Nat.le_refl _, by rw [mkRun_rid]; simp [addRun], by rw [mkRun_rid]⟩
        · intro x hx
          cases hs : st.shown j with
          | none => simp [hs] at hx
          | some c =>
            simp only [hs] at hx
            split at hx
            · simp only [List.mem_singleton] at hx
              exact ⟨c.rid, hx, .inr ⟨c, rfl, rfl⟩⟩
            · simp at hx
        · intro r' hr' _ _
          exact .inl (by simp only [addRun, List.mem_append]; exact .inl hr')
  · exact rj_id A st b j hnd

/-! ## Validation of a batch and of the held runs -/

/-- What the validation of the expressions `0 .. n - 1` of batch `b0` does to run identities
  (sec-async-batch-view, sec-annex-d-async-ext-abort). -/
structure RB (A : App V) (st : St V) (b0 : Batch V) (n : Nat) (p : Batch V × List Ev) : Prop where
  id : p.1.id = b0.id
  nseq : b0.nseq ≤ p.1.nseq
  runs : ∀ r ∈ p.1.runs, r ∈ b0.runs ∨
    (r.rid.bid = b0.id ∧ b0.nseq ≤ r.rid.seq ∧ r.rid.seq < p.1.nseq ∧ r.rid.expr < n)
  nd : (p.1.runs.map (·.rid.expr)).Nodup
  evs : ∀ e ∈ p.2, ∃ x, e = .abort x ∧
    ((∃ r ∈ b0.runs, r.rid = x ∧ r ∉ p.1.runs) ∨ ∃ j c, st.shown j = some c ∧ c.rid = x)
  live : ∀ r ∈ b0.runs, r.blk = false → A.sig r.rid.expr = true → r ∈ p.1.runs ∨ Ev.abort r.rid ∈ p.2

theorem revalB_rb (A : App V) (st : St V) (s sOwn : Nat → V) (b0 : Batch V)
    (hnd : (b0.runs.map (·.rid.expr)).Nodup) (hb : ∀ r ∈ b0.runs, r.rid.bid = b0.id → r.rid.seq < b0.nseq) :
    ∀ n, RB A st b0 n ((List.range n).foldl
      (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b0, []))
  | 0 => ⟨rfl, Nat.le_refl _, fun r hr => .inl hr, hnd, by simp, fun r hr _ _ => .inl hr⟩
  | n + 1 => by
    have ih := revalB_rb A st s sOwn b0 hnd hb n
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl
      (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b0, []) = p at ih ⊢
    have hbp : ∀ r ∈ p.1.runs, r.rid.bid = p.1.id → r.rid.seq < p.1.nseq := by
      intro r hr hbid
      rcases ih.runs r hr with h | ⟨_, _, h, _⟩
      · exact Nat.lt_of_lt_of_le (hb r h (by rw [hbid, ih.id])) ih.nseq
      · exact h
    have hj := revalJ_rj A st s sOwn p.1 n ih.nd hbp
    refine ⟨hj.id.trans ih.id, Nat.le_trans ih.nseq hj.nseq, ?_, hj.nd, ?_, ?_⟩
    · intro r hr
      rcases hj.runs r hr with h | ⟨h1, h2, h3, h4⟩
      · rcases ih.runs r h with h' | ⟨g1, g2, g3, g4⟩
        · exact .inl h'
        · exact .inr ⟨g1, g2, Nat.lt_of_lt_of_le g3 hj.nseq, by omega⟩
      · exact .inr ⟨h1.trans ih.id, Nat.le_trans ih.nseq h2, h3, by omega⟩
    · intro e he
      simp only [List.mem_append] at he
      rcases he with he | he
      · obtain ⟨x, rfl, hx⟩ := ih.evs e he
        refine ⟨x, rfl, ?_⟩
        rcases hx with ⟨r, hr, hrx, hnot⟩ | hx
        · refine .inl ⟨r, hr, hrx, fun hm => ?_⟩
          rcases hj.runs r hm with h' | ⟨h1, h2, _, _⟩
          · exact hnot h'
          · have := Nat.lt_of_lt_of_le (hb r hr (by rw [h1, ih.id])) ih.nseq
            omega
        · exact .inr hx
      · obtain ⟨x, rfl, hx⟩ := hj.evs e he
        refine ⟨x, rfl, ?_⟩
        rcases hx with ⟨r, hr, hrx, hrj, hnot⟩ | ⟨c, hc, hcx⟩
        · rcases ih.runs r hr with h' | ⟨_, _, _, g4⟩
          · exact .inl ⟨r, h', hrx, hnot⟩
          · omega
        · exact .inr ⟨n, c, hc, hcx⟩
    · intro r hr hbl hsg
      rcases ih.live r hr hbl hsg with h | h
      · rcases hj.live r h hbl hsg with h' | h'
        · exact .inl h'
        · exact .inr (List.mem_append_right _ h')
      · exact .inr (List.mem_append_left _ h)

theorem revalB_rbA (A : App V) (st : St V) (b : Batch V)
    (hnd : (b.runs.map (·.rid.expr)).Nodup) (hb : ∀ r ∈ b.runs, r.rid.bid = b.id → r.rid.seq < b.nseq) :
    RB A st b A.nA (revalB A st b) :=
  revalB_rb A st _ _ b hnd hb A.nA

/-- What the validation of the held runs of the expressions `0 .. n - 1` does to run identities
  (sec-createboundarycontent step 5, sec-annex-d-async-ext-abort). -/
structure RH (A : App V) (h0 : List (Run V)) (s0 : Nat) (n : Nat) (acc : List (Run V) × Nat × List Ev) : Prop where
  seq : s0 ≤ acc.2.1
  runs : ∀ r ∈ acc.1, r ∈ h0 ∨ (r.rid.bid = 0 ∧ s0 ≤ r.rid.seq ∧ r.rid.seq < acc.2.1 ∧ r.rid.expr < n)
  nd : (acc.1.map (·.rid.expr)).Nodup
  evs : ∀ e ∈ acc.2.2, (∃ x, e = .abort x ∧ ∃ r ∈ h0, r.rid = x ∧ r ∉ acc.1) ∨ ∃ x, e = .start x
  live : ∀ r ∈ h0, r.blk = false → A.sig r.rid.expr = true → r ∈ acc.1 ∨ Ev.abort r.rid ∈ acc.2.2

theorem revalH_rh (A : App V) (st : St V) (h0 : List (Run V)) (s0 : Nat)
    (hnd : (h0.map (·.rid.expr)).Nodup) (hb : ∀ r ∈ h0, r.rid.bid = 0 ∧ r.rid.seq < s0) :
    ∀ n, RH A h0 s0 n ((List.range n).foldl (revalHJ A st) (h0, s0, []))
  | 0 => ⟨Nat.le_refl _, fun r hr => .inl hr, hnd, by simp, fun r hr _ _ => .inl hr⟩
  | n + 1 => by
    have ih := revalH_rh A st h0 s0 hnd hb n
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl (revalHJ A st) (h0, s0, []) = acc at ih ⊢
    -- a run of `acc` that is not in `h0` is a run of an earlier expression
    have hold : ∀ r ∈ acc.1, r.rid.expr = n → r ∈ h0 := by
      intro r hr hrn
      rcases ih.runs r hr with h | ⟨_, _, _, h⟩
      · exact h
      · omega
    have hfresh : ∀ r ∈ acc.1, r.rid ≠ ⟨0, n, acc.2.1⟩ := by
      intro r hr he
      have h3 : r.rid.seq = acc.2.1 := by rw [he]
      have h2 := ih.seq
      rcases ih.runs r hr with h | ⟨_, _, h, _⟩
      · have := (hb r h).2; omega
      · omega
    -- replacing the run of `n` by a new held run
    have hnew : ∀ (nr : Run V) (rest : List Ev) (l : List (Run V)), nr.rid = ⟨0, n, acc.2.1⟩ →
        l = acc.1.filter (fun x => decide (x.rid.expr ≠ n)) ∨ l = acc.1 →
        ownRun l n = none → (∀ r ∈ acc.1, r ∉ l → r.rid.expr = n ∧ ((r.blk = false → A.sig n = true → Ev.abort r.rid ∈ rest))) →
        (∀ e ∈ rest, (∃ x, e = .abort x ∧ ∃ r ∈ acc.1, r.rid = x ∧ r.rid.expr = n) ∨ ∃ x, e = .start x) →
        RH A h0 s0 (n + 1) (l ++ [nr], acc.2.1 + 1, acc.2.2 ++ rest) := by
      intro nr rest l hnrid hl hn hgone hrest
      have hsub : ∀ r ∈ l, r ∈ acc.1 := by
        intro r hr
        rcases hl with rfl | rfl
        · exact (List.mem_filter.1 hr).1
        · exact hr
      have hndl : (l.map (·.rid.expr)).Nodup := by
        rcases hl with rfl | rfl
        · exact nodup_filter_map ih.nd _
        · exact ih.nd
      refine ⟨Nat.le_succ_of_le ih.seq, ?_, nodup_append_none hndl _ hn (by rw [hnrid]), ?_, ?_⟩
      · intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · rcases ih.runs r (hsub r hr) with h | ⟨g1, g2, g3, g4⟩
          · exact .inl h
          · exact .inr ⟨g1, g2, Nat.lt_succ_of_lt g3, Nat.lt_succ_of_lt g4⟩
        · rw [hnrid]; exact .inr ⟨rfl, ih.seq, Nat.lt_succ_self _, Nat.lt_succ_self _⟩
      · have hnot : ∀ r ∈ h0, r ∉ acc.1 → r ∉ l ++ [nr] := by
          intro r hr hn' hm
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact hn' (hsub r hm)
          · have := (hb r hr).2
            have h1 : r.rid.seq = acc.2.1 := by rw [hm, hnrid]
            have := ih.seq
            omega
        intro e he
        simp only [List.mem_append] at he
        rcases he with he | he
        · rcases ih.evs e he with ⟨x, rfl, r, hr, hrx, hn'⟩ | h
          · exact .inl ⟨x, rfl, r, hr, hrx, hnot r hr hn'⟩
          · exact .inr h
        · rcases hrest e he with ⟨x, rfl, r, hr, hrx, hrn⟩ | h
          · refine .inl ⟨x, rfl, r, hold r hr hrn, hrx, ?_⟩
            intro hm
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | hm
            · rcases hl with rfl | rfl
              · exact absurd hrn (by simpa using (List.mem_filter.1 hm).2)
              · have := (ownRun_eq_none.1 hn) r hm; exact this hrn
            · exact hfresh r hr (by rw [hm, hnrid])
          · exact .inr h
      · intro r hr hbl hsg
        rcases ih.live r hr hbl hsg with h | h
        · by_cases hl' : r ∈ l
          · exact .inl (List.mem_append_left _ hl')
          · obtain ⟨hrn, hab⟩ := hgone r h hl'
            exact .inr (List.mem_append_right _ (hab hbl (hrn ▸ hsg)))
        · exact .inr (List.mem_append_left _ h)
    have hkeep : RH A h0 s0 (n + 1) acc :=
      ⟨ih.seq, fun r hr => by
        rcases ih.runs r hr with h | ⟨g1, g2, g3, g4⟩
        · exact .inl h
        · exact .inr ⟨g1, g2, g3, by omega⟩, ih.nd, ih.evs, ih.live⟩
    unfold revalHJ
    split
    · exact hkeep
    · cases hr : ownRun acc.1 n with
      | some r =>
        have ⟨hrm, hrn⟩ := ownRun_mem hr
        simp only
        split
        · exact hkeep
        · have := hnew (mkHeld A (hO A st acc.1) ⟨0, n, acc.2.1⟩) ((if A.sig n && !r.blk then [Ev.abort r.rid] else []) ++
              (if (mkHeld A (hO A st acc.1) ⟨0, n, acc.2.1⟩).blk then [] else [Ev.start ⟨0, n, acc.2.1⟩]))
            (acc.1.filter (fun x => decide (x.rid.expr ≠ n))) (mkHeld_rid _ _ _) (.inl rfl) (ownRun_filter_self _ _) ?_ ?_
          · simpa [List.append_assoc, mkHeld_rid] using this
          · intro r' hr' hn'
            have hrn' : r'.rid.expr = n := Classical.byContradiction fun hne =>
              hn' (List.mem_filter.2 ⟨hr', by simpa using hne⟩)
            refine ⟨hrn', fun hbl hsg => ?_⟩
            have : r' = r := by
              have := ownRun_of_nodup ih.nd hr'
              rw [hrn', hr] at this
              exact (Option.some.inj this).symm
            subst this
            simp [hbl, hsg]
          · intro e he
            simp only [List.mem_append] at he
            rcases he with he | he
            · split at he
              · simp only [List.mem_singleton] at he
                exact .inl ⟨r.rid, he, r, hrm, rfl, hrn⟩
              · simp at he
            · split at he
              · simp at he
              · simp only [List.mem_singleton] at he
                exact .inr ⟨_, he⟩
      | none =>
        simp only
        have := hnew (mkHeld A (hO A st acc.1) ⟨0, n, acc.2.1⟩) (if (mkHeld A (hO A st acc.1) ⟨0, n, acc.2.1⟩).blk then [] else [Ev.start ⟨0, n, acc.2.1⟩])
          acc.1 (mkHeld_rid _ _ _) (.inr rfl) hr (fun r hr hn => absurd hr hn) ?_
        · simpa [mkHeld_rid] using this
        · intro e he
          split at he
          · simp at he
          · simp only [List.mem_singleton] at he
            exact .inr ⟨_, he⟩

/-! ## Validation of everything -/

theorem eq_of_rid {rs : List (Run V)} (h : (rs.map (·.rid.expr)).Nodup) {x y : Run V} (hx : x ∈ rs) (hy : y ∈ rs)
    (he : x.rid = y.rid) : x = y := by
  have h1 := ownRun_of_nodup h hx
  have h2 := ownRun_of_nodup h hy
  rw [← he] at h2
  rw [h1] at h2
  exact Option.some.inj h2

theorem eq_of_id {bs : List (Batch V)} (h : (bs.map (·.id)).Nodup) {a b : Batch V} (ha : a ∈ bs) (hb : b ∈ bs)
    (he : a.id = b.id) : a = b := by
  induction bs with
  | nil => simp at ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd ⟨b, hb, he.symm⟩ h.1
    · exact absurd ⟨a, ha, he⟩ h.1
    · exact ih h.2 ha hb

theorem revalAll_held (A : App V) (st : St V) : (revalAll A st).held = (revalH A st).1 := rfl
theorem revalAll_hseq (A : App V) (st : St V) : (revalAll A st).hseq = (revalH A st).2.1 := rfl

theorem revalAll_log (A : App V) (st : St V) :
    (revalAll A st).log = st.log ++ ((st.bs.map (revalB A st)).map Prod.snd).flatten ++ (revalH A st).2.2 := rfl

/-- The identities of the runs of a batch after validation (sec-annex-d-async-ext-abort). -/
theorem rb_of {A : App V} {st : St V} (h : Base A st) (I : AInv st) {b : Batch V} (hb : b ∈ st.bs) :
    RB A st b A.nA (revalB A st b) :=
  revalB_rbA A st b (h.nd b hb) (fun r hr hbid => (I.bat b hb r hr).2.2.1 hbid)

theorem rh_of {A : App V} {st : St V} (h : Base A st) (I : AInv st) : RH A st.held st.hseq A.nA (revalH A st) :=
  revalH_rh A st st.held st.hseq h.hnd I.hel A.nA

theorem revalB_idx (A : App V) (st : St V) (b : Batch V) : (revalB A st b).1.id = b.id := by
  have := revalB_skel A st b
  exact this.1

/-- An identity that is neither current nor going to be given stays so through validation
  (sec-annex-d-async-ext-abort). -/
theorem persist_revalAll {A : App V} {st : St V} (h : Base A st) (I : AInv st) {x : Rid}
    (hx : NotLive st x ∧ Fresh st x) : NotLive (revalAll A st) x ∧ Fresh (revalAll A st) x := by
  obtain ⟨⟨hnb, hnh⟩, hf0, hf1⟩ := hx
  have RH' := rh_of h I
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro b' hb' r hr
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have R := rb_of h I hb
    rcases R.runs r hr with h1 | ⟨h1, h2, _, _⟩
    · exact hnb b hb r h1
    · intro he
      rw [he] at h1 h2
      have := (hf1 (by rw [h1]; exact Nat.ne_of_gt (h.fresh b hb).1)).2 b hb h1.symm
      omega
  · intro r hr
    rw [revalAll_held] at hr
    rcases RH'.runs r hr with h1 | ⟨h1, h2, _, _⟩
    · exact hnh r h1
    · intro he
      rw [he] at h1 h2
      have := hf0 h1
      omega
  · intro h0
    have := hf0 h0
    have := RH'.seq
    rw [revalAll_hseq]; omega
  · intro h0
    refine ⟨(hf1 h0).1, ?_⟩
    intro b' hb' hid
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have R := rb_of h I hb
    rw [R.id] at hid
    exact Nat.lt_of_lt_of_le ((hf1 h0).2 b hb hid) R.nseq

theorem ainv_revalAll {A : App V} {st : St V} (h : Base A st) (I : AInv st) : AInv (revalAll A st) := by
  have RH' := rh_of h I
  -- runs of the validated batches
  have hruns : ∀ b ∈ st.bs, ∀ r ∈ (revalB A st b).1.runs, r ∈ b.runs ∨
      (r.rid.bid = b.id ∧ b.nseq ≤ r.rid.seq ∧ r.rid.seq < (revalB A st b).1.nseq) := by
    intro b hb r hr
    rcases (rb_of h I hb).runs r hr with h1 | ⟨h1, h2, h3, _⟩
    · exact .inl h1
    · exact .inr ⟨h1, h2, h3⟩
  have hbid : ∀ b ∈ st.bs, ∀ r ∈ (revalB A st b).1.runs, 0 < r.rid.bid := by
    intro b hb r hr
    rcases hruns b hb r hr with h1 | ⟨h1, _, _⟩
    · exact (I.bat b hb r h1).1
    · rw [h1]; exact (h.fresh b hb).1
  -- the identities of the aborted runs of a batch are those of runs of the batch that are gone
  have hdeadB : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r ∉ (revalB A st b).1.runs →
      NotLive (revalAll A st) r.rid ∧ Fresh (revalAll A st) r.rid := by
    intro b hb r hr hgone
    have R := rb_of h I hb
    obtain ⟨hb0, hbc, hbs, hbo⟩ := I.bat b hb r hr
    refine ⟨⟨?_, ?_⟩, fun h0 => absurd h0 (Nat.ne_of_gt hb0), fun _ => ⟨hbc, ?_⟩⟩
    · intro a' ha' r' hr' he
      rw [revalAll_bs] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      by_cases hab : a.id = b.id
      · obtain rfl := eq_of_id h.ids ha hb hab
        rcases hruns a ha r' hr' with h1 | ⟨h1, h2, _⟩
        · exact hgone (eq_of_rid (h.nd a ha) hr h1 he.symm ▸ hr')
        · rw [he] at h1 h2
          have := hbs h1
          omega
      · rcases hruns a ha r' hr' with h1 | ⟨h1, _, _⟩
        · exact hab (I.part a ha b hb r' h1 r hr (by rw [he]))
        · rw [he] at h1
          by_cases hrb : r.rid.bid = b.id
          · exact hab (h1.symm.trans hrb)
          · exact hbo hrb a ha h1.symm
    · intro r' hr' he
      rw [revalAll_held] at hr'
      have : r'.rid.bid = 0 := by
        rcases RH'.runs r' hr' with h1 | ⟨h1, _⟩
        · exact (I.hel r' h1).1
        · exact h1
      rw [he] at this
      omega
    · intro b' hb' hid
      rw [revalAll_bs] at hb'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb'
      rw [revalB_idx A st a] at hid
      by_cases hrb : r.rid.bid = b.id
      · obtain rfl := eq_of_id h.ids ha hb (hid.trans hrb)
        exact Nat.lt_of_lt_of_le (hbs hrb) R.nseq
      · exact absurd hid (hbo hrb a ha)
  have hdeadH : ∀ r ∈ st.held, r ∉ (revalH A st).1 →
      NotLive (revalAll A st) r.rid ∧ Fresh (revalAll A st) r.rid := by
    intro r hr hgone
    obtain ⟨hr0, hrs⟩ := I.hel r hr
    refine ⟨⟨?_, ?_⟩, fun _ => ?_, fun h0 => absurd hr0 h0⟩
    · intro b' hb' r' hr' he
      rw [revalAll_bs] at hb'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
      have := hbid b hb r' hr'
      rw [he] at this
      omega
    · intro r' hr' he
      rw [revalAll_held] at hr'
      rcases RH'.runs r' hr' with h1 | ⟨_, h2, _⟩
      · exact hgone (eq_of_rid h.hnd hr h1 he.symm ▸ hr')
      · rw [he] at h2
        omega
    · rw [revalAll_hseq]
      exact Nat.lt_of_lt_of_le hrs RH'.seq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b' hb' r hr
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [revalB_idx A st b]
    rcases hruns b hb r hr with h1 | ⟨h1, _, h3⟩
    · obtain ⟨g0, g1, g2, g3⟩ := I.bat b hb r h1
      refine ⟨g0, g1, fun he => Nat.lt_of_lt_of_le (g2 he) (rb_of h I hb).nseq, fun hne a' ha' => ?_⟩
      rw [revalAll_bs] at ha'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 ha'
      rw [revalB_idx A st a]
      exact g3 hne a ha
    · refine ⟨by rw [h1]; exact (h.fresh b hb).1, by rw [h1]; exact (h.fresh b hb).2, fun _ => h3, fun hne => absurd h1 hne⟩
  · intro b1' hb1' b2' hb2' r1 hr1 r2 hr2 he
    rw [revalAll_bs] at hb1' hb2'
    obtain ⟨b1, hb1, rfl⟩ := List.mem_map.1 hb1'
    obtain ⟨b2, hb2, rfl⟩ := List.mem_map.1 hb2'
    rw [revalB_idx A st b1, revalB_idx A st b2]
    rcases hruns b1 hb1 r1 hr1 with h1 | ⟨h1, _, _⟩ <;> rcases hruns b2 hb2 r2 hr2 with h2 | ⟨h2, _, _⟩
    · exact I.part b1 hb1 b2 hb2 r1 h1 r2 h2 he
    · by_cases hrb : r1.rid.bid = b1.id
      · exact hrb.symm.trans (he.trans h2)
      · exact absurd (he.trans h2).symm ((I.bat b1 hb1 r1 h1).2.2.2 hrb b2 hb2)
    · by_cases hrb : r2.rid.bid = b2.id
      · exact h1.symm.trans (he.trans hrb)
      · exact absurd (he.symm.trans h1).symm ((I.bat b2 hb2 r2 h2).2.2.2 hrb b1 hb1)
    · exact h1.symm.trans (he.trans h2)
  · intro r hr
    rw [revalAll_held] at hr
    rw [revalAll_hseq]
    rcases RH'.runs r hr with h1 | ⟨h1, _, h3, _⟩
    · exact ⟨(I.hel r h1).1, Nat.lt_of_lt_of_le (I.hel r h1).2 RH'.seq⟩
    · exact ⟨h1, h3⟩
  · intro x hx
    rw [revalAll_log] at hx
    simp only [List.mem_append, List.mem_flatten, List.mem_map] at hx
    rcases hx with (hx | ⟨l, ⟨p, ⟨b, hb, rfl⟩, rfl⟩, hx⟩) | hx
    · exact persist_revalAll h I (I.dead x hx)
    · obtain ⟨y, hy, hxy⟩ := (rb_of h I hb).evs _ hx
      cases hy
      rcases hxy with ⟨r, hr, rfl, hgone⟩ | ⟨j, c, hc, rfl⟩
      · exact hdeadB b hb r hr hgone
      · exact persist_revalAll h I (I.shown j c hc)
    · rcases RH'.evs _ hx with ⟨y, hy, r, hr, rfl, hgone⟩ | ⟨y, hy⟩
      · cases hy
        exact hdeadH r hr hgone
      · cases hy
  · intro j c hc
    exact persist_revalAll h I (I.shown j c hc)

/-- Validation keeps every current evaluation that requested a signal, or aborts it
  (async.abort.rerun, sec-annex-d-async-ext-abort). -/
theorem cur_revalAll {A : App V} {st : St V} (h : Base A st) (I : AInv st) {r : Run V} (hc : Cur st r)
    (hb : r.blk = false) (hs : A.sig r.rid.expr = true) :
    Cur (revalAll A st) r ∨ Ev.abort r.rid ∈ (revalAll A st).log := by
  rw [revalAll_log]
  rcases hc with ⟨b, hbm, hr⟩ | hr
  · rcases (rb_of h I hbm).live r hr hb hs with h1 | h1
    · refine .inl (.inl ⟨(revalB A st b).1, ?_, h1⟩)
      rw [revalAll_bs]
      exact List.mem_map_of_mem hbm
    · refine .inr (List.mem_append_left _ (List.mem_append_right _ ?_))
      exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map_of_mem hbm, rfl⟩, h1⟩
  · rcases (rh_of h I).live r hr hb hs with h1 | h1
    · exact .inl (.inr h1)
    · exact .inr (List.mem_append_right _ h1)

/-! ## Merges, commits, reveals and inputs -/

theorem log_sub {st st' : St V} (hf : Follows st st') {e : Ev} (he : e ∈ st.log) : e ∈ st'.log := by
  obtain ⟨⟨ext, hl, _⟩, _⟩ := hf
  rw [hl]; exact List.mem_append_left _ he

/-- Where a run of a batch after a merge comes from (sec-mergebatch, sec-annex-d-async-ext-abort). -/
theorem mergeSt_origin {A : App V} {st : St V} {a c b' : Batch V} (ha : a ∈ st.bs) (hc : c ∈ st.bs)
    (hb' : b' ∈ (mergeSt A st a c).bs) {r : Run V} (hr : r ∈ b'.runs) :
    b'.id ≠ c.id ∧ ∃ x ∈ st.bs, r ∈ x.runs ∧ (x.id = b'.id ∨ (x = c ∧ b'.id = a.id)) := by
  rcases mem_mergeSt hb' with ⟨hm, hne, _⟩ | ⟨rfl, hac⟩
  · exact ⟨hne, b', hm, hr, .inl rfl⟩
  · refine ⟨hac, ?_⟩
    simp only [mergeInto, List.mem_append, List.mem_filter] at hr
    rcases hr with hr | ⟨hr, _⟩
    · exact ⟨c, hc, hr, .inr ⟨rfl, rfl⟩⟩
    · exact ⟨a, ha, hr, .inl rfl⟩

theorem mergeSt_ids {A : App V} {st : St V} {a c b' : Batch V} (ha : a ∈ st.bs) (hb' : b' ∈ (mergeSt A st a c).bs) :
    ∃ x ∈ st.bs, x.id = b'.id ∧ x.nseq = b'.nseq := by
  rcases mem_mergeSt hb' with ⟨hm, _, _⟩ | ⟨rfl, _⟩
  · exact ⟨b', hm, rfl, rfl⟩
  · exact ⟨a, ha, rfl, rfl⟩

theorem persist_sub {st st' : St V} (hb : ∀ b' ∈ st'.bs, ∀ r ∈ b'.runs, ∃ x ∈ st.bs, r ∈ x.runs)
    (hh : ∀ r ∈ st'.held, r ∈ st.held) (hseq : st'.hseq = st.hseq) (hclk : st'.clock = st.clock)
    (hn : ∀ b' ∈ st'.bs, ∃ x ∈ st.bs, x.id = b'.id ∧ x.nseq = b'.nseq)
    {x : Rid} (hx : NotLive st x ∧ Fresh st x) : NotLive st' x ∧ Fresh st' x := by
  obtain ⟨⟨hnb, hnh⟩, hf0, hf1⟩ := hx
  refine ⟨⟨fun b' hb' r hr => ?_, fun r hr => hnh r (hh r hr)⟩, fun h0 => hseq ▸ hf0 h0, fun h0 => ⟨hclk ▸ (hf1 h0).1, ?_⟩⟩
  · obtain ⟨y, hy, hry⟩ := hb b' hb' r hr
    exact hnb y hy r hry
  · intro b' hb' hid
    obtain ⟨y, hy, hyi, hyn⟩ := hn b' hb'
    rw [← hyn]
    exact (hf1 h0).2 y hy (hyi.trans hid)

theorem ainv_mergeSt {A : App V} {st : St V} (h : Base A st) (I : AInv st) {a c : Batch V} (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (hac : a.id ≠ c.id) : AInv (mergeSt A st a c) := by
  have hsub : ∀ b' ∈ (mergeSt A st a c).bs, ∀ r ∈ b'.runs, ∃ x ∈ st.bs, r ∈ x.runs := by
    intro b' hb' r hr
    obtain ⟨_, x, hx, hrx, _⟩ := mergeSt_origin ha hc hb' hr
    exact ⟨x, hx, hrx⟩
  have hp : ∀ {x : Rid}, NotLive st x ∧ Fresh st x → NotLive (mergeSt A st a c) x ∧ Fresh (mergeSt A st a c) x :=
    fun hx => persist_sub hsub (fun _ h => h) rfl rfl (fun _ hb' => mergeSt_ids ha hb') hx
  -- a batch after the merge has the id of a batch before it
  have hidof : ∀ b' ∈ (mergeSt A st a c).bs, ∃ x ∈ st.bs, x.id = b'.id := by
    intro b' hb'
    obtain ⟨x, hx, hxi, _⟩ := mergeSt_ids ha hb'
    exact ⟨x, hx, hxi⟩
  have hnotc : ∀ b' ∈ (mergeSt A st a c).bs, b'.id ≠ c.id := fun b' hb' => by
    rcases mem_mergeSt hb' with ⟨_, hne', _⟩ | ⟨rfl, hac'⟩
    · exact hne'
    · exact hac'
  -- the bid of a run of `c` is not the id of `a`
  have hcbid : ∀ r ∈ c.runs, r.rid.bid ≠ a.id := by
    intro r hr he
    by_cases hrc : r.rid.bid = c.id
    · exact hac (he.symm.trans hrc)
    · exact (I.bat c hc r hr).2.2.2 hrc a ha he.symm
  refine ⟨?_, ?_, I.hel, ?_, fun j c' hc' => hp (I.shown j c' hc')⟩
  · intro b' hb' r hr
    obtain ⟨hbc, x, hx, hrx, hxo⟩ := mergeSt_origin ha hc hb' hr
    obtain ⟨g0, g1, g2, g3⟩ := I.bat x hx r hrx
    obtain ⟨y, hy, hyi, hyn⟩ := mergeSt_ids ha hb'
    refine ⟨g0, g1, ?_, ?_⟩
    · intro hid
      rcases hxo with hxo | ⟨rfl, hba⟩
      · rw [← hxo] at hid
        rw [← hyn]
        obtain rfl := eq_of_id h.ids hx hy (hxo.trans hyi.symm)
        exact g2 hid
      · exact absurd (hid.trans hba) (hcbid r hrx)
    · intro hne a' ha'
      obtain ⟨z, hz, hzi⟩ := hidof a' ha'
      rcases hxo with hxo | ⟨rfl, hba⟩
      · rw [← hzi]; exact g3 (hxo ▸ hne) z hz
      · by_cases hrc : r.rid.bid = x.id
        · rw [hrc]; exact hnotc a' ha'
        · rw [← hzi]; exact g3 hrc z hz
  · intro b1' hb1' b2' hb2' r1 hr1 r2 hr2 he
    obtain ⟨h1c, x1, hx1, hr1x, ho1⟩ := mergeSt_origin ha hc hb1' hr1
    obtain ⟨h2c, x2, hx2, hr2x, ho2⟩ := mergeSt_origin ha hc hb2' hr2
    have hx := I.part x1 hx1 x2 hx2 r1 hr1x r2 hr2x he
    rcases ho1 with ho1 | ⟨rfl, hb1⟩ <;> rcases ho2 with ho2 | ⟨rfl, hb2⟩
    · exact ho1.symm.trans (hx.trans ho2)
    · exact absurd (ho1.symm.trans hx) h1c
    · exact absurd (ho2.symm.trans hx.symm) h2c
    · exact hb1.trans hb2.symm
  · intro x hx
    simp only [mergeSt, List.mem_append, List.mem_map] at hx
    rcases hx with hx | ⟨r, hr, hrx⟩
    · exact hp (I.dead x hx)
    · cases hrx
      simp only [dropped, List.mem_filter, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hra, ⟨⟨r', hr'c, hr'e⟩, _⟩, _⟩ := hr
      obtain ⟨g0, g1, g2, g3⟩ := I.bat a ha r hra
      refine ⟨⟨?_, fun r'' hr'' he => ?_⟩, fun h0 => absurd h0 (Nat.ne_of_gt g0), fun _ => ⟨g1, ?_⟩⟩
      · intro b' hb' r'' hr'' he
        obtain ⟨_, x, hx, hrx, hxo⟩ := mergeSt_origin ha hc hb' hr''
        have hxa := I.part x hx a ha r'' hrx r hra (by rw [he])
        obtain rfl := eq_of_id h.ids hx ha hxa
        obtain rfl := eq_of_rid (h.nd x hx) hrx hra he
        rcases mem_mergeSt hb' with ⟨_, _, hne⟩ | ⟨rfl, _⟩
        · rcases hxo with hxo | ⟨rfl, _⟩
          · exact hne hxo.symm
          · exact hac rfl
        · simp only [mergeInto, List.mem_append, List.mem_filter] at hr''
          rcases hr'' with hr'' | ⟨_, hnot⟩
          · exact hac (I.part _ hx c hc _ hrx _ hr'' rfl)
          · simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq] at hnot
            exact hnot r' hr'c hr'e
      · have := (I.hel r'' hr'').1
        rw [he] at this
        omega
      · intro b' hb' hid
        obtain ⟨y, hy, hyi, hyn⟩ := mergeSt_ids ha hb'
        rw [← hyn]
        by_cases hra' : r.rid.bid = a.id
        · obtain rfl := eq_of_id h.ids hy ha (hyi.trans (hid.trans hra'))
          exact g2 hra'
        · exact absurd (hyi.trans hid) (g3 hra' y hy)

/-- A merge keeps every current evaluation that requested a signal, or aborts it (sec-mergebatch
  step 2, async.abort.rerun; sec-annex-d-async-ext-abort). -/
theorem cur_mergeSt {A : App V} {st : St V} (h : Base A st) {a c : Batch V} (ha : a ∈ st.bs)
    (hc : c ∈ st.bs) (hac : a.id ≠ c.id) {r : Run V} (hcur : Cur st r) (hb : r.blk = false)
    (hs : A.sig r.rid.expr = true) :
    Cur (mergeSt A st a c) r ∨ Ev.abort r.rid ∈ (mergeSt A st a c).log := by
  have hma : mergeInto a c ∈ (mergeSt A st a c).bs := by
    simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨a, ⟨ha, hac⟩, by simp⟩
  rcases hcur with ⟨y, hy, hr⟩ | hr
  · by_cases hyc : y.id = c.id
    · obtain rfl := eq_of_id h.ids hy hc hyc
      exact .inl (.inl ⟨_, hma, by simp [mergeInto, hr]⟩)
    · by_cases hya : y.id = a.id
      · obtain rfl := eq_of_id h.ids hy ha hya
        by_cases hd : c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)) = true
        · refine .inr ?_
          simp only [mergeSt, List.mem_append, List.mem_map]
          refine .inr ⟨r, ?_, rfl⟩
          simp [dropped, hr, hs, hb, hd]
        · refine .inl (.inl ⟨_, hma, ?_⟩)
          simp only [mergeInto, List.mem_append, List.mem_filter]
          exact .inr ⟨hr, by simpa using hd⟩
      · refine .inl (.inl ⟨y, ?_, hr⟩)
        simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
        exact ⟨y, ⟨hy, hyc⟩, by simp [hya]⟩
  · exact .inl (.inr hr)

theorem ainv_commitB {st : St V} (I : AInv st) {c : Batch V} (hc : c ∈ st.bs) :
    AInv (commitB st c) := by
  have hmem : ∀ b ∈ (commitB st c).bs, b ∈ st.bs ∧ b.id ≠ c.id := by
    intro b hb
    simp only [commitB, List.mem_filter, decide_eq_true_eq] at hb
    exact hb
  have hp : ∀ {x : Rid}, NotLive st x ∧ Fresh st x → NotLive (commitB st c) x ∧ Fresh (commitB st c) x :=
    fun hx => persist_sub (fun b hb r hr => ⟨b, (hmem b hb).1, hr⟩) (fun _ h => h) rfl rfl
      (fun b hb => ⟨b, (hmem b hb).1, rfl, rfl⟩) hx
  refine ⟨fun b hb r hr => ?_, fun b hb a ha => I.part b (hmem b hb).1 a (hmem a ha).1, I.hel, ?_, ?_⟩
  · obtain ⟨g0, g1, g2, g3⟩ := I.bat b (hmem b hb).1 r hr
    exact ⟨g0, g1, g2, fun hne a ha => g3 hne a (hmem a ha).1⟩
  · intro x hx
    simp only [commitB, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hp (I.dead x hx)
    · cases hx
  · intro j c' hc'
    simp only [commitB, commitShown] at hc'
    split at hc'
    · rename_i r hr
      have ⟨hrm, _⟩ := ownRun_mem hr
      split at hc'
      · cases hc'
        obtain ⟨g0, g1, g2, g3⟩ := I.bat c hc r hrm
        refine ⟨⟨fun b hb r' hr' he => ?_, fun r' hr' he => ?_⟩, fun h0 => absurd h0 (Nat.ne_of_gt g0), fun _ => ⟨g1, ?_⟩⟩
        · exact (hmem b hb).2 (I.part b (hmem b hb).1 c hc r' hr' r hrm (by rw [he]))
        · have := (I.hel r' hr').1
          rw [he] at this
          simp only at this
          omega
        · intro b hb hid
          by_cases hrc : r.rid.bid = c.id
          · exact absurd (hid.trans hrc) (hmem b hb).2
          · exact absurd hid (g3 hrc b (hmem b hb).1)
      · exact hp (I.shown j c' hc')
    · exact hp (I.shown j c' hc')

theorem cur_commitB {A : App V} {st : St V} (h : Base A st) {c : Batch V} (hc : c ∈ st.bs) (hrd : ready c = true)
    {r : Run V} (hcur : Cur st r) (ho : r.out = none) : Cur (commitB st c) r := by
  rcases hcur with ⟨y, hy, hr⟩ | hr
  · refine .inl ⟨y, ?_, hr⟩
    simp only [commitB, List.mem_filter, decide_eq_true_eq]
    refine ⟨hy, fun hyc => ?_⟩
    obtain rfl := eq_of_id h.ids hy hc hyc
    simp only [ready, List.all_eq_true] at hrd
    have := hrd r hr
    rw [ho] at this
    cases this
  · exact .inr hr

theorem ainv_revealB {A : App V} {st : St V} (h : Base A st) (I : AInv st) (B : Nat) : AInv (revealB A st B) := by
  have hp : ∀ {x : Rid}, NotLive st x ∧ Fresh st x → NotLive (revealB A st B) x ∧ Fresh (revealB A st B) x :=
    fun hx => persist_sub (st := st) (st' := revealB A st B) (fun b hb r hr => ⟨b, hb, hr⟩)
      (fun r hr => by simp only [revealB, List.mem_filter] at hr; exact hr.1) rfl rfl
      (fun b hb => ⟨b, hb, rfl, rfl⟩) hx
  refine ⟨I.bat, I.part, fun r hr => I.hel r (by simp only [revealB, List.mem_filter] at hr; exact hr.1), ?_, ?_⟩
  · intro x hx
    simp only [revealB, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact hp (I.dead x hx)
    · cases hx
  · intro j c' hc'
    simp only [revealB, revealShown] at hc'
    split at hc'
    · rename_i hpb
      split at hc'
      · rename_i r hr
        have ⟨hrm, hrj⟩ := ownRun_mem hr
        split at hc'
        · cases hc'
          obtain ⟨g0, g1⟩ := I.hel r hrm
          refine ⟨⟨fun b hb r' hr' he => ?_, fun r' hr' he => ?_⟩, fun _ => g1, fun h0 => absurd g0 h0⟩
          · have := (I.bat b hb r' hr').1
            simp only at he
            rw [he] at this
            omega
          · have hm := List.mem_filter.1 hr'
            obtain rfl := eq_of_rid h.hnd hm.1 hrm he
            simp only [decide_eq_true_eq] at hm
            exact hm.2 (hrj ▸ hpb)
        · exact hp (I.shown j c' hc')
      · exact hp (I.shown j c' hc')
    · exact hp (I.shown j c' hc')

theorem cur_revealB {A : App V} {st : St V} (h : Base A st) {B : Nat} (hrd : readyB A st B = true)
    {r : Run V} (hcur : Cur st r) (ho : r.out = none) : Cur (revealB A st B) r := by
  rcases hcur with hr | hr
  · exact .inl hr
  · refine .inr (List.mem_filter.2 ⟨hr, ?_⟩)
    simp only [decide_eq_true_eq]
    intro hpb
    obtain ⟨_, _, _, _, hall⟩ := readyB_spec hrd
    obtain ⟨r', hr', ho'⟩ := hall r.rid.expr (h.hact r hr).1 hpb
    rw [ownRun_of_nodup h.hnd hr] at hr'
    cases hr'
    rw [ho] at ho'
    cases ho'

/-- The state after the settlement of a pending run (sec-settlerun steps 1 to 4;
  sec-annex-d-async-ext-abort). -/
def resolveSt (st : St V) (x : Rid) (v : V) : St V :=
  { st with bs := st.bs.map (fun b => { b with runs := b.runs.map (resolveRun x v) }),
            held := st.held.map (resolveRun x v), log := st.log ++ [.settle x] }

theorem pre_resolve (st : St V) (x : Rid) (v : V) :
    pre st (.resolve x v) = if pendingRid st x then resolveSt st x v else st := rfl

theorem ainv_pre {st : St V} (I : AInv st) (e : Event V) : AInv (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · rename_i hle
      have hmem : ∀ b ∈ (addBatch st t ws).bs, b ∈ st.bs ∨ b = newBatch t ws := by
        intro b hb
        simpa [addBatch] using hb
      have hfr : ∀ {x : Rid}, NotLive st x ∧ Fresh st x → NotLive (addBatch st t ws) x ∧ Fresh (addBatch st t ws) x := by
        intro x hx
        obtain ⟨⟨hnb, hnh⟩, hf0, hf1⟩ := hx
        refine ⟨⟨fun b hb r hr => ?_, hnh⟩, hf0, fun h0 => ⟨?_, fun b hb hid => ?_⟩⟩
        · rcases hmem b hb with hb | rfl
          · exact hnb b hb r hr
          · simp [newBatch] at hr
        · have := (hf1 h0).1; simp only [addBatch]; omega
        · rcases hmem b hb with hb | rfl
          · exact (hf1 h0).2 b hb hid
          · have := (hf1 h0).1
            simp only [newBatch] at hid
            omega
      refine ⟨fun b hb r hr => ?_, fun b hb a ha r hr r' hr' he => ?_, I.hel, fun x hx => hfr (I.dead x hx),
        fun j c hc => hfr (I.shown j c hc)⟩
      · rcases hmem b hb with hb | rfl
        · obtain ⟨g0, g1, g2, g3⟩ := I.bat b hb r hr
          refine ⟨g0, by simp only [addBatch]; omega, g2, fun hne a ha => ?_⟩
          rcases hmem a ha with ha | rfl
          · exact g3 hne a ha
          · simp only [newBatch]; omega
        · simp [newBatch] at hr
      · rcases hmem b hb with hb | rfl
        · rcases hmem a ha with ha | rfl
          · exact I.part b hb a ha r hr r' hr' he
          · simp [newBatch] at hr'
        · simp [newBatch] at hr
    · exact I
  | resolve x v =>
    rw [pre_resolve]
    split
    · have hmb : ∀ b ∈ st.bs, ∀ r ∈ b.runs, resolveRun x v r ∈ (b.runs.map (resolveRun x v)) :=
        fun b _ r hr => List.mem_map_of_mem hr
      have hback : ∀ b' ∈ (st.bs.map (fun b => { b with runs := b.runs.map (resolveRun x v) })),
          ∃ b ∈ st.bs, b' = { b with runs := b.runs.map (resolveRun x v) } := by
        intro b' hb'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
        exact ⟨b, hb, rfl⟩
      have hfr : ∀ {y : Rid}, NotLive st y ∧ Fresh st y →
          NotLive (resolveSt st x v) y ∧ Fresh (resolveSt st x v) y := by
        intro y hy
        obtain ⟨⟨hnb, hnh⟩, hf0, hf1⟩ := hy
        refine ⟨⟨fun b' hb' r hr => ?_, fun r hr => ?_⟩, hf0, fun h0 => ⟨(hf1 h0).1, fun b' hb' hid => ?_⟩⟩
        · obtain ⟨b, hb, rfl⟩ := hback b' hb'
          obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
          rw [resolveRun_rid]; exact hnb b hb r0 hr0
        · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
          rw [resolveRun_rid]; exact hnh r0 hr0
        · obtain ⟨b, hb, rfl⟩ := hback b' hb'
          exact (hf1 h0).2 b hb hid
      refine ⟨fun b' hb' r hr => ?_, fun b' hb' a' ha' r hr r' hr' he => ?_, fun r hr => ?_, fun y hy => ?_,
        fun j c hc => hfr (I.shown j c hc)⟩
      · obtain ⟨b, hb, rfl⟩ := hback b' hb'
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
        obtain ⟨g0, g1, g2, g3⟩ := I.bat b hb r0 hr0
        rw [resolveRun_rid]
        refine ⟨g0, g1, g2, fun hne a' ha' => ?_⟩
        obtain ⟨a, ha, rfl⟩ := hback a' ha'
        exact g3 hne a ha
      · obtain ⟨b, hb, rfl⟩ := hback b' hb'
        obtain ⟨a, ha, rfl⟩ := hback a' ha'
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
        obtain ⟨r1, hr1, rfl⟩ := List.mem_map.1 hr'
        rw [resolveRun_rid, resolveRun_rid] at he
        exact I.part b hb a ha r0 hr0 r1 hr1 he
      · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr
        rw [resolveRun_rid]; exact I.hel r0 hr0
      · simp only [resolveSt, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact hfr (I.dead y hy)
        · cases hy
    · exact I

theorem cur_pre {st : St V} (e : Event V) {r : Run V} (hcur : Cur st r) :
    Cur (pre st e) r ∨ ∃ v, e = .resolve r.rid v := by
  cases e with
  | update t ws =>
    left
    simp only [pre]
    split
    · rcases hcur with ⟨b, hb, hr⟩ | hr
      · exact .inl ⟨b, by simp [addBatch, hb], hr⟩
      · exact .inr hr
    · exact hcur
  | resolve x v =>
    by_cases hx : x = r.rid
    · exact .inr ⟨v, by rw [hx]⟩
    · left
      have hfix : resolveRun x v r = r := by
        simp only [resolveRun]
        split
        · rename_i hc; exact absurd hc.1.symm hx
        · rfl
      simp only [pre]
      split
      · rcases hcur with ⟨b, hb, hr⟩ | hr
        · refine .inl ⟨_, List.mem_map_of_mem hb, ?_⟩
          simp only
          rw [← hfix]
          exact List.mem_map_of_mem hr
        · refine .inr ?_
          rw [← hfix]
          exact List.mem_map_of_mem hr
      · exact hcur

/-! ## Settlement, inputs and reachable states -/

/-- The facts about `advance` used below: which operation it performs, with the facts that the
  operation needs (sec-annex-d-async-ext-abort). -/
theorem advance_cases {A : App V} {st st' : St V} (he : advance A st = some st') :
    (∃ a c, a ∈ st.bs ∧ c ∈ st.bs ∧ a.id < c.id ∧ st' = revalAll A (mergeSt A st a c)) ∨
    (∃ c, c ∈ st.bs ∧ ready c = true ∧ folded st c = [] ∧ st' = revalAll A (commitB st c)) ∨
    (∃ B, readyB A st B = true ∧ st' = revalAll A (revealB A st B)) := by
  unfold advance at he
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    simp only [hfc, Option.some.injEq] at he
    obtain ⟨hb, ha, hcf⟩ := findConflict_spec hfc
    have hlt : a.id < b.id := by
      simp only [conflict, earlier, Bool.and_eq_true, decide_eq_true_eq] at hcf
      exact hcf.1.1
    exact .inl ⟨a, b, ha, hb, hlt, he.symm⟩
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c =>
      simp only [hrd, Option.some.injEq] at he
      have hc := List.mem_of_find?_eq_some hrd
      have hcr := List.find?_some hrd
      cases hn : nearest st.bs c with
      | some a =>
        simp only [hn] at he
        have hm := List.mem_filter.1 (List.mem_of_getLast? hn)
        have hlt : a.id < c.id := by
          have := hm.2
          simp only [earlier, Bool.and_eq_true, decide_eq_true_eq] at this
          exact this.1
        exact .inl ⟨a, c, hm.1, hc, hlt, he.symm⟩
      | none =>
        simp only [hn] at he
        have hf : folded st c = [] := by
          unfold nearest at hn
          rw [List.getLast?_eq_none_iff] at hn
          simp [folded, hn]
        exact .inr (.inl ⟨c, hc, hcr, hf, he.symm⟩)
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => simp [hrv] at he
      | some B =>
        simp only [hrv, Option.some.injEq] at he
        exact .inr (.inr ⟨B, List.find?_some hrv, he.symm⟩)

theorem ainv_advance {A : App V} (hA : A.WF) {st st' : St V} (h : Base A st) (hV : Valid A st) (hH : ValidH A st)
    (I : AInv st) (he : advance A st = some st') : AInv st' := by
  rcases advance_cases he with ⟨a, c, ha, hc, hlt, rfl⟩ | ⟨c, hc, hcr, hf, rfl⟩ | ⟨B, hB, rfl⟩
  · exact ainv_revalAll (mergeSt_base A st a c h ha hc) (ainv_mergeSt h I ha hc (Nat.ne_of_lt hlt))
  · exact ainv_revalAll (commitB_base A st c h hV hc hcr hf) (ainv_commitB I hc)
  · exact ainv_revalAll (revealB_base A hA st B h hH hB) (ainv_revealB h I B)

theorem cur_advance {A : App V} (hA : A.WF) {st st' : St V} (h : Base A st) (hV : Valid A st) (hH : ValidH A st)
    (I : AInv st) (he : advance A st = some st') {r : Run V} (hcur : Cur st r) (hb : r.blk = false)
    (ho : r.out = none) (hs : A.sig r.rid.expr = true) : Cur st' r ∨ Ev.abort r.rid ∈ st'.log := by
  rcases advance_cases he with ⟨a, c, ha, hc, hlt, rfl⟩ | ⟨c, hc, hcr, hf, rfl⟩ | ⟨B, hB, rfl⟩
  · rcases cur_mergeSt h ha hc (Nat.ne_of_lt hlt) hcur hb hs with h1 | h1
    · exact cur_revalAll (mergeSt_base A st a c h ha hc) (ainv_mergeSt h I ha hc (Nat.ne_of_lt hlt)) h1 hb hs
    · exact .inr (log_sub (follows_revalAll A _) h1)
  · exact cur_revalAll (commitB_base A st c h hV hc hcr hf) (ainv_commitB I hc) (cur_commitB h hc hcr hcur ho) hb hs
  · exact cur_revalAll (revealB_base A hA st B h hH hB) (ainv_revealB h I B) (cur_revealB h hB hcur ho) hb hs

theorem ainv_stab {A : App V} (hA : A.WF) : ∀ (n : Nat) (st : St V), Base A st → Valid A st → ValidH A st →
    AInv st → AInv (stab A n st)
  | 0, _, _, _, _, I => I
  | n + 1, st, h, hV, hH, I => by
    simp only [stab]
    cases he : advance A st with
    | none => exact I
    | some st' =>
      obtain ⟨h', hV', hH', _⟩ := advance_some hA h hV hH he
      exact ainv_stab hA n st' h' hV' hH' (ainv_advance hA h hV hH I he)

theorem cur_stab {A : App V} (hA : A.WF) {r : Run V} (hb : r.blk = false) (ho : r.out = none)
    (hs : A.sig r.rid.expr = true) : ∀ (n : Nat) (st : St V), Base A st → Valid A st → ValidH A st →
    AInv st → Cur st r → Cur (stab A n st) r ∨ Ev.abort r.rid ∈ (stab A n st).log
  | 0, _, _, _, _, _, hc => .inl hc
  | n + 1, st, h, hV, hH, I, hc => by
    simp only [stab]
    cases he : advance A st with
    | none => exact .inl hc
    | some st' =>
      obtain ⟨h', hV', hH', _⟩ := advance_some hA h hV hH he
      rcases cur_advance hA h hV hH I he hc hb ho hs with h1 | h1
      · exact cur_stab hA hb ho hs n st' h' hV' hH' (ainv_advance hA h hV hH I he) h1
      · exact .inr (log_sub (follows_stab A n st') h1)

theorem ainv_step {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (I : AInv st) (e : Event V) :
    AInv (step A st e) := by
  have hp := pre_base A st e h
  exact ainv_stab hA _ _ (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1 (revalAll_valid A hA _ hp).2
    (ainv_revalAll hp (ainv_pre I e))

theorem ainv_empty : AInv (St.empty : St V) :=
  ⟨by simp [St.empty], by simp [St.empty], by simp [St.empty], by simp [St.empty], by simp [St.empty]⟩

/-- Every reachable state satisfies the invariant of run identities (sec-annex-d-async-ext-abort). -/
theorem reach_ainv {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) : AInv st := by
  induction h with
  | init =>
    have hb := empty_base (V := V) A
    exact ainv_stab hA _ _ (revalAll_base A hA _ hb) (revalAll_valid A hA _ hb).1 (revalAll_valid A hA _ hb).2
      (ainv_revalAll hb ainv_empty)
  | step e hR ih => exact ainv_step hA (reach_inv hA hR).base ih e

/-! ## The theorems -/

/-- **An aborted evaluation is never current again** (async.abort.rerun, async.abort.discard-outcome):
  in every reachable state, the run whose signal an abort event names is neither a run of an open
  batch nor a held run, and therefore not pending. -/
theorem ext_abort_dead {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {x : Rid}
    (hx : Ev.abort x ∈ st.log) : NotLive st x ∧ pendingRid st x = false := by
  have hd := ((reach_ainv hA h).dead x hx).1
  refine ⟨hd, ?_⟩
  unfold pendingRid
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro b hb hany
    obtain ⟨r, hr, hrx⟩ := List.any_eq_true.1 hany
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrx
    exact hd.1 b hb r hr hrx.1.1
  · rw [List.any_eq_false]
    intro r hr hrx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrx
    exact hd.2 r hr hrx.1.1

/-- **The outcome of an aborted evaluation is ignored** (async.abort.discard-outcome,
  sec-settlerun step 2): when the promise of a run whose signal has been aborted settles, with any
  outcome (a fulfillment value, or, for `V` a type of outcomes, a rejection), the state does not
  change: the value is never shown and the batch does not wait for it. -/
theorem ext_abort_ignored {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {x : Rid}
    (hx : Ev.abort x ∈ st.log) (v : V) : step A st (.resolve x v) = st :=
  full_obsolete_ignored hA h x v (ext_abort_dead hA h hx).2

/-- **A replaced evaluation is aborted** (async.abort.rerun, sec-mergebatch step 2,
  sec-createboundarycontent): in every reachable state, a started run of an expression that calls
  `getAbortSignal()`, whose promise is pending and which is current (a run of an open batch or a
  held run), is after any input still current, or its signal has been aborted, or the input is the
  settlement of its own promise. An evaluation therefore never stops being current, by a new
  evaluation in its batch or in the real world, by the merge of a later batch, or otherwise, without
  its signal being aborted. -/
theorem ext_abort_on_replace {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) (e : Event V) {r : Run V}
    (hc : Cur st r) (hb : r.blk = false) (ho : r.out = none) (hs : A.sig r.rid.expr = true) :
    Cur (step A st e) r ∨ Ev.abort r.rid ∈ (step A st e).log ∨ ∃ v, e = .resolve r.rid v := by
  have I := (reach_inv hA h).base
  have AI := reach_ainv hA h
  rcases cur_pre e hc with h1 | h1
  · have hp := pre_base A st e I
    have AIp := ainv_pre AI e
    rcases cur_revalAll hp AIp h1 hb hs with h2 | h2
    · rcases cur_stab hA hb ho hs _ _ (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1
        (revalAll_valid A hA _ hp).2 (ainv_revalAll hp AIp) h2 with h3 | h3
      · exact .inl h3
      · exact .inr (.inl h3)
    · exact .inr (.inl (log_sub (follows_stab A _ _) h2))
  · exact .inr (.inr h1)

/-- **Abort events are of replaced evaluations, and stay so** (async.abort.rerun): the signal of a
  current evaluation is not aborted; together with `ext_abort_on_replace`, the signal of a started
  evaluation that requested one is aborted exactly when the evaluation stops being current without
  its promise having settled. -/
theorem ext_abort_not_current {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {r : Run V}
    (hc : Cur st r) : Ev.abort r.rid ∉ st.log := by
  intro hx
  have hd := (ext_abort_dead hA h hx).1
  rcases hc with ⟨b, hb, hr⟩ | hr
  · exact hd.1 b hb r hr rfl
  · exact hd.2 r hr rfl

end SvelteAsync.Full
