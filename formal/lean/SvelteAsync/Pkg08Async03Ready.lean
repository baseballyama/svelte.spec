/-
  Annex D.9 (SvelteAsync), work package 08-async-03: which batches have pending work after an
  operation (sec-commitbatch step 4, sec-settlerun step 5). A batch with a started pending run never
  loses its pending work by validation, so an input that settles the last run of a batch, or that
  creates a batch without async work, makes at most this batch ready.
-/
import SvelteAsync.Pkg08Async03Inv

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- `b` has blocking pending work that has started: a run whose promise has not settled
  (sec-async-terms, sec-commitbatch step 4). -/
def Waits (b : Batch V) : Prop := ∃ r ∈ b.runs, r.blk = false ∧ r.out = none

theorem Waits.not_ready {b : Batch V} (h : Waits b) : ready b = false := by
  obtain ⟨r, hr, _, ho⟩ := h
  cases hb : ready b
  · rfl
  · simp only [ready, List.all_eq_true] at hb
    have := hb r hr
    simp [ho] at this

theorem not_ready_iff {b : Batch V} : ready b = false ↔ ∃ r ∈ b.runs, r.out = none := by
  simp [ready]

/-- An evaluation in a batch that has no request waits for the pending run, in the batch, of an
  earlier async signal (sec-async-derived). -/
theorem blocked_on {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {b : Batch V} {s : Nat → V} {j : Nat}
    (hj : j < A.nA) (hact : A.pb j ∈ st.rev) (hn : (A.req j).run (bO A st s b) = none) :
    ∃ k < j, ∃ r, ownRun b.runs k = some r ∧ r.out = none := by
  obtain ⟨key, hP, hk⟩ := KProg.run_none (hA.reads j) hn
  cases key with
  | sig x => simp [bO] at hk
  | asy k =>
    obtain ⟨hkj, hanc⟩ := hP k rfl
    refine ⟨k, hkj, ?_⟩
    simp only [bO] at hk
    cases hr : ownRun b.runs k with
    | some r => rw [hr] at hk; exact ⟨r, rfl, hk⟩
    | none =>
      rw [hr] at hk
      obtain ⟨c, hc, _⟩ := h.coh k (by omega) (anc_in_rev h.revTop hanc hact)
      simp [hc] at hk

/-- A valid batch with pending work has a started pending run: the evaluations that wait for others
  lead to one that has started. -/
theorem waits_of_not_ready {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {b : Batch V} {s sOwn : Nat → V}
    (hact : ∀ r ∈ b.runs, r.rid.expr < A.nA ∧ A.pb r.rid.expr ∈ st.rev) (hnd : (b.runs.map (·.rid.expr)).Nodup)
    (hV : ∀ j < A.nA, okJ A st s sOwn b j) (hr : ready b = false) : Waits b := by
  obtain ⟨r, hrm, ho⟩ := not_ready_iff.1 hr
  suffices h' : ∀ n, ∀ r ∈ b.runs, r.out = none → r.rid.expr = n → Waits b from h' _ r hrm ho rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro r hrm ho hn
    cases hb : r.blk with
    | false => exact ⟨r, hrm, hb, ho⟩
    | true =>
      obtain ⟨h1, h2⟩ := hact r hrm
      have hok := hV _ h1 h2
      rw [ownRun_of_nodup hnd hrm] at hok
      have hrn := hok.1
      simp only [okRun, hb, ↓reduceIte, Option.isNone_iff_eq_none] at hrn
      obtain ⟨k, hk, r', hr', ho'⟩ := blocked_on hA h h1 h2 hrn
      obtain ⟨hm, he⟩ := ownRun_mem hr'
      exact ih k (hn ▸ hk) r' hm ho' he

/-- What the validation of the expressions `0 .. n - 1` does to a started pending run `r` of the batch:
  before its expression, nothing; from then on, the batch has a pending run of this expression or of an
  earlier one (sec-async-batch-view). -/
theorem waits_fold {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (s sOwn : Nat → V) (b : Batch V)
    (hwf : ∀ r ∈ b.runs, RunWF A r) (hnd : (b.runs.map (·.rid.expr)).Nodup) {r : Run V} (hr : r ∈ b.runs)
    (hb : r.blk = false) (ho : r.out = none) (hact : r.rid.expr < A.nA ∧ A.pb r.rid.expr ∈ st.rev) :
    ∀ n, let p := (List.range n).foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, [])
      (n ≤ r.rid.expr → ownRun p.1.runs r.rid.expr = some r) ∧
        (r.rid.expr < n → ∃ k ≤ r.rid.expr, ∃ r', ownRun p.1.runs k = some r' ∧ r'.out = none)
  | 0 => ⟨fun _ => ownRun_of_nodup hnd hr, fun h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    have ih := waits_fold hA h s sOwn b hwf hnd hr hb ho hact n
    have hB := revalB_fold A hA st s sOwn h.shownWF n b hwf hnd
    simp only at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl
      (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, []) = p at ih hB ⊢
    have hj := revalJ_spec A hA st s sOwn p.1 n (h.shownWF n) hB.wf hB.nd
    refine ⟨fun hn => ?_, fun hn => ?_⟩
    · rw [hj.other _ (by omega)]; exact ih.1 (by omega)
    · by_cases hlt : r.rid.expr < n
      · obtain ⟨k, hk, r', hr', ho'⟩ := ih.2 hlt
        exact ⟨k, hk, r', by rw [hj.other k (by omega)]; exact hr', ho'⟩
      · have hen : r.rid.expr = n := by omega
        have hown := ih.1 (by omega)
        rw [hen] at hown hact ⊢
        by_cases hok : okRun A (bO A st s p.1) r = true
        · refine ⟨n, Nat.le_refl _, r, ?_, ho⟩
          simp only [revalJ, hact.2, ↓reduceIte, hown, hb, Bool.false_and, Bool.false_eq_true, hok]
        · by_cases hd : ((mkRun A (bO A st s p.1) ⟨p.1.id, n, p.1.nseq⟩).blk && cokJ A st sOwn p.1 n) = true
          · have hnb : (mkRun A (bO A st s p.1) ⟨p.1.id, n, p.1.nseq⟩).blk = true := by
              simp only [Bool.and_eq_true] at hd; exact hd.1
            have hrn : (A.req n).run (bO A st s p.1) = none := by
              unfold mkRun at hnb
              simp only at hnb
              cases hx : (A.req n).run (bO A st s p.1) with
              | none => rfl
              | some q => rw [hx] at hnb; cases hnb
            obtain ⟨k, hk, r', hr', ho'⟩ := blocked_on hA h hact.1 hact.2 hrn
            exact ⟨k, by omega, r', by rw [hj.other k (by omega)]; exact hr', ho'⟩
          · refine ⟨n, Nat.le_refl _, mkRun A (bO A st s p.1) ⟨p.1.id, n, p.1.nseq⟩, ?_, mkRun_out A _ _⟩
            simp only [revalJ, hact.2, ↓reduceIte, hown, hb, Bool.false_and, Bool.false_eq_true, hok, hd]
            exact ownRun_append_self (ownRun_filter_self _ _) (by rw [mkRun_rid])

/-- **Validation does not end the pending work of a batch** (sec-async-batch-view, async.batch.rebase):
  a batch with a started pending run has pending work after it is validated in any view. -/
theorem waits_revalB {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {b : Batch V}
    (hact : ∀ r ∈ b.runs, r.rid.expr < A.nA ∧ A.pb r.rid.expr ∈ st.rev)
    (hwf : ∀ r ∈ b.runs, RunWF A r) (hnd : (b.runs.map (·.rid.expr)).Nodup) (hw : Waits b) :
    Waits (revalB A st b).1 := by
  obtain ⟨r, hr, hb, ho⟩ := hw
  have S := revalB_spec A hA st h.shownWF b hwf hnd
  obtain ⟨_, _, r', hr', ho'⟩ := (waits_fold hA h (view A st b) (ownView A st b) b hwf hnd hr hb ho (hact r hr) A.nA).2 (hact r hr).1
  refine waits_of_not_ready hA h ?_ S.nd S.ok (not_ready_iff.2 ⟨r', (ownRun_mem hr').1, ho'⟩)
  intro x hx
  rcases S.runs x hx with h1 | ⟨_, h2, _, h3⟩
  · exact hact x h1
  · exact ⟨h3, h2⟩

/-! ## At most one batch is ready -/

/-- Every open batch other than the one with id `x` has pending work. -/
def Others (st : St V) (x : Nat) : Prop := ∀ b ∈ st.bs, b.id ≠ x → Waits b

/-- Every open batch has pending work. -/
def AllWait (st : St V) : Prop := ∀ b ∈ st.bs, Waits b

theorem others_revalAll {A : App V} (hA : A.WF) {st : St V} (h : Base A st) {x : Nat} (o : Others st x) :
    Others (revalAll A st) x := by
  intro b' hb' hne
  rw [revalAll_bs] at hb'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  rw [(revalB_skel A st b).1] at hne
  exact waits_revalB hA h (h.act b hb) (h.runs b hb) (h.nd b hb) (o b hb hne)

theorem allWait_revalAll {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (o : AllWait st) :
    AllWait (revalAll A st) := by
  intro b' hb'
  rw [revalAll_bs] at hb'
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
  exact waits_revalB hA h (h.act b hb) (h.runs b hb) (h.nd b hb) (o b hb)

theorem allWait_of_others {st : St V} {x : Nat} (o : Others st x) (h : ∀ b ∈ st.bs, b.id = x → Waits b) : AllWait st := by
  intro b hb
  by_cases hx : b.id = x
  · exact h b hb hx
  · exact o b hb hx

/-- In a state where nothing is left to do, every open batch has a started pending run
  (async.batch.commit). -/
theorem allWait_of_noReady {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hV : Valid A st) (hr : ∀ b ∈ st.bs, ready b = false) :
    AllWait st := fun b hb => waits_of_not_ready hA h (h.act b hb) (h.nd b hb) (hV b hb) (hr b hb)

/-- The batches after a merge of `c` into `a` that are not the merged one had pending work before. -/
theorem others_mergeSt {A : App V} {st : St V} {a c : Batch V} (o : Others st c.id) : Others (mergeSt A st a c) a.id := by
  intro b hb hne
  rcases mem_mergeSt hb with ⟨h, h1, _⟩ | ⟨rfl, _⟩
  · exact o b h h1
  · exact absurd rfl hne

theorem allWait_mergeSt {A : App V} {st : St V} {a c : Batch V} (hc : c ∈ st.bs) (o : AllWait st) :
    AllWait (mergeSt A st a c) := by
  intro b hb
  rcases mem_mergeSt hb with ⟨h, _, _⟩ | ⟨rfl, _⟩
  · exact o b h
  · obtain ⟨r, hr, h1, h2⟩ := o c hc
    exact ⟨r, by simp [mergeInto, hr], h1, h2⟩

theorem allWait_commitB {st : St V} {c : Batch V} (o : Others st c.id) : AllWait (commitB st c) :=
  fun b hb => o b (mem_commitB.1 hb).1 (mem_commitB.1 hb).2

/-- The commits of a log, in order (sec-commitbatch step 6). -/
def commitsOf (l : List Ev) : List (List Nat) :=
  l.filterMap (fun e => match e with
    | .commit ids => some ids
    | _ => none)

theorem commitsOf_append (l l' : List Ev) : commitsOf (l ++ l') = commitsOf l ++ commitsOf l' := by
  simp [commitsOf]

theorem commitsOf_none {l : List Ev} (h : ∀ ids, Ev.commit ids ∉ l) : commitsOf l = [] := by
  unfold commitsOf
  rw [List.filterMap_eq_nil_iff]
  intro e he
  cases e with
  | commit ids => exact absurd he (h ids)
  | _ => rfl

theorem mem_commitsOf {l : List Ev} {ids : List Nat} : ids ∈ commitsOf l ↔ Ev.commit ids ∈ l := by
  unfold commitsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    cases e with
    | commit x => simp only [Option.some.injEq] at h; exact h ▸ he
    | _ => cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem commits_revalAll (A : App V) (st : St V) : commitsOf (revalAll A st).log = commitsOf st.log := by
  obtain ⟨ext, hl, hn⟩ := Conn.revalAll_log A st
  rw [hl, commitsOf_append, commitsOf_none hn, List.append_nil]

theorem commits_mergeSt (A : App V) (st : St V) (a c : Batch V) : commitsOf (mergeSt A st a c).log = commitsOf st.log := by
  have h : commitsOf ((dropped A a c).map (fun r => Ev.abort r.rid)) = [] := commitsOf_none (by simp)
  simp only [mergeSt]
  rw [commitsOf_append, h, List.append_nil]

theorem commits_commitB (st : St V) (c : Batch V) : commitsOf (commitB st c).log = commitsOf st.log ++ [c.ids] := by
  simp only [commitB]
  rw [commitsOf_append]
  rfl

theorem commits_revealB (A : App V) (st : St V) (B : Nat) : commitsOf (revealB A st B).log = commitsOf st.log := by
  have h : commitsOf [Ev.reveal B] = [] := rfl
  simp only [revealB]
  rw [commitsOf_append, h, List.append_nil]

/-- `st'` follows `st` without a commit: no batch is committed, the committed writes are unchanged, and
  so are the committed values of the content that `st` shows (async.batch.wait). -/
structure Quiet (A : App V) (st st' : St V) : Prop where
  commits : commitsOf st'.log = commitsOf st.log
  done : st'.done = st.done
  shown : ∀ j, A.pb j ∈ st.rev → st'.shown j = st.shown j
  rev : ∀ B ∈ st.rev, B ∈ st'.rev

theorem Quiet.trans {A : App V} {a b c : St V} (h1 : Quiet A a b) (h2 : Quiet A b c) : Quiet A a c :=
  ⟨h2.commits.trans h1.commits, h2.done.trans h1.done, fun j hj => (h2.shown j (h1.rev _ hj)).trans (h1.shown j hj),
    fun B hB => h2.rev B (h1.rev B hB)⟩

theorem quiet_revalAll (A : App V) (st : St V) : Quiet A st (revalAll A st) :=
  ⟨commits_revalAll A st, rfl, fun _ _ => rfl, fun _ h => h⟩

theorem quiet_revealB (A : App V) {st : St V} {B : Nat} (hB : B ∉ st.rev) : Quiet A st (revealB A st B) :=
  ⟨commits_revealB A st B, rfl, fun j hj => by
    have : A.pb j ≠ B := fun h => hB (h ▸ hj)
    simp [revealB, revealShown, this], fun _ h => List.mem_cons_of_mem _ h⟩

theorem quiet_mergeSt (A : App V) (st : St V) (a c : Batch V) : Quiet A st (mergeSt A st a c) :=
  ⟨commits_mergeSt A st a c, rfl, fun _ _ => rfl, fun _ h => h⟩

/-- When every open batch has pending work, a step of settlement commits nothing, and every open batch
  still has pending work: only the merges of step 3 of CommitBatch and boundaries that show their
  content are left (sec-commitbatch steps 3 and 4). -/
theorem advance_allWait {A : App V} (hA : A.WF) {st st' : St V} (i : Inv6 A st) (hV : Valid A st) (hH : ValidH A st)
    (o : AllWait st) (he : advance A st = some st') : AllWait st' ∧ Quiet A st st' := by
  obtain ⟨s0, op, rfl⟩ := advance_op he
  have i0 := op_inv hA i hV hH op
  suffices h : AllWait s0 ∧ Quiet A st s0 from ⟨allWait_revalAll hA i0.base h.1, h.2.trans (quiet_revalAll A s0)⟩
  cases op with
  | merge ha hc _ => exact ⟨allWait_mergeSt hc o, quiet_mergeSt A _ _ _⟩
  | commit hc hr _ => rw [(o _ hc).not_ready] at hr; cases hr
  | reveal hB => exact ⟨o, quiet_revealB A (readyB_spec hB).2.2.1⟩

theorem fstab_allWait {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → AllWait s.st →
    AllWait (fstab P n s).st ∧ Quiet P.A s.st (fstab P n s).st
  | 0, _, _, o => ⟨o, rfl, rfl, fun _ _ => rfl, fun _ h => h⟩
  | n + 1, s, i, o => by
    simp only [fstab]
    split
    · exact ⟨o, rfl, rfl, fun _ _ => rfl, fun _ h => h⟩
    · rename_i s' he
      obtain ⟨ha, _⟩ := fadvance_st he
      obtain ⟨o', q⟩ := advance_allWait hP.app i.inv i.valid i.validH o ha
      obtain ⟨o'', q'⟩ := fstab_allWait hP n (fadvance_inv hP i he) o'
      exact ⟨o'', q.trans q'⟩

/-! ## The ids of a batch stay together -/

theorem fstab_tr {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → Tr s.st (fstab P n s).st := by
  intro n s i
  rw [fstab_st]
  exact (stab_si hP.app n s.st i.inv.base i.valid i.validH i.inv.si).2

/-- Settlement with enough fuel does the step that is possible. -/
theorem fstab_step {P : Comp V} (hP : P.WF) {s s' : FSt V} (i : FInv P s) (he : fadvance P s = some s') :
    ∃ n, fstab P (measure P.A s.st) s = fstab P n s' ∧ measure P.A s'.st ≤ n := by
  obtain ⟨ha, _⟩ := fadvance_st he
  have hm := (advance_some hP.app i.inv.base i.valid i.validH ha).2.2.2
  cases hn : measure P.A s.st with
  | zero => omega
  | succ n => exact ⟨n, by simp only [fstab, he], by omega⟩

end SvelteAsync.Full.Pkg08Async03
