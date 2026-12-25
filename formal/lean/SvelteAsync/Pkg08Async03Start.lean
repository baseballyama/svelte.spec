/-
  Annex D.9 (SvelteAsync), work package 08-async-03: what an input does before and at its first commit
  or merge (sec-commitbatch, sec-settlerun step 5). An input makes at most one batch ready: the batch
  of the update, the batch of the settled run, or the committed fork; and CommitBatch for this batch is
  the first operation of settlement.
-/
import SvelteAsync.Pkg08Async03View

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Validation of a valid batch -/

/-- The validation of a batch that is valid in its view changes nothing (sec-async-batch-view). -/
theorem revalB_same {A : App V} {st : St V} {b : Batch V}
    (hok : ∀ j < A.nA, okJ A st (view A st b) (ownView A st b) b j) : revalB A st b = (b, []) := by
  unfold revalB
  generalize view A st b = s at hok ⊢
  generalize ownView A st b = sOwn at hok ⊢
  suffices hgen : ∀ (l : List Nat), (∀ j ∈ l, j < A.nA) → ∀ e : List Ev,
      l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, e) = (b, e) by
    exact hgen _ (fun j hj => List.mem_range.1 hj) []
  intro l
  induction l with
  | nil => intro _ e; rfl
  | cons j l ih =>
    intro hl e
    simp only [List.foldl]
    have hj : revalJ A st s sOwn b j = (b, []) := by
      have hokj := hok j (hl j (by simp))
      unfold revalJ
      by_cases hact : A.pb j ∈ st.rev
      · have hokj := hokj hact
        simp only [hact, ↓reduceIte]
        cases hr : ownRun b.runs j with
        | some r =>
          rw [hr] at hokj
          obtain ⟨h1, h2⟩ := hokj
          cases hbk : r.blk
          · simp [h1, hbk]
          · simp [h1, hbk, h2 hbk]
        | none => rw [hr] at hokj; simp [hokj]
      · simp [hact]
    rw [hj, List.append_nil]
    exact ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) e

/-- A batch that is valid in `st`, and whose view is the same in `st0`, is unchanged by the validation
  of `st0`. -/
theorem same_after {A : App V} {st st0 : St V} {b : Batch V} (hb : b ∈ st0.bs) (hrev : st0.rev = st.rev)
    (hsh : st0.shown = st.shown) (hv : view A st0 b = view A st b) (ho : ownView A st0 b = ownView A st b)
    (hok : ∀ j < A.nA, okJ A st (view A st b) (ownView A st b) b j) : b ∈ (revalAll A st0).bs := by
  rw [revalAll_bs]
  refine List.mem_map.2 ⟨b, hb, ?_⟩
  rw [revalB_same (fun j hj => by rw [hv, ho, okJ_st hrev hsh]; exact hok j hj)]

/-! ## Conflicts of step 3 -/

theorem findConflict_eq_none {A : App V} {st : St V} (h : ∀ b ∈ st.bs, ∀ a ∈ st.bs, conflict A b a = false) :
    findConflict A st = none := by
  unfold findConflict
  rw [List.findSome?_eq_none_iff]
  intro b hb
  have : conflictWith A st b = none := by
    unfold conflictWith
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff]
    intro a ha; simp [h b hb a ha]
  rw [this]; rfl

/-- `c'` is `c` with at most the started runs of `c` (for step 3 of CommitBatch). -/
def LessStarted (c' c : Batch V) : Prop :=
  c'.id = c.id ∧ c'.ws = c.ws ∧ ∀ j, startedIn c'.runs j = true → startedIn c.runs j = true

theorem LessStarted.refl (c : Batch V) : LessStarted c c := ⟨rfl, rfl, fun _ h => h⟩

theorem conflict_mono {A : App V} {b a b' a' : Batch V} (hb : LessStarted b' b) (ha : LessStarted a' a)
    (h : conflict A b a = false) : conflict A b' a' = false := by
  cases hc : conflict A b' a' with
  | false => rfl
  | true =>
    simp only [conflict, Bool.and_eq_true, List.any_eq_true] at hc
    obtain ⟨he, j, hj, ⟨hs, h1⟩, h2⟩ := hc
    rw [earlier_skel ha.1 ha.2.1 hb.1 hb.2.1] at he
    have : conflict A b a = true := by
      simp only [conflict, Bool.and_eq_true, List.any_eq_true]
      exact ⟨he, j, hj, ⟨hs, ha.2.2 j h1⟩, hb.2.2 j h2⟩
    rw [h] at this; cases this

/-! ## Quiet operations and effects -/

theorem effs_id {P : Comp V} (hP : P.WF) {st : St V} (h : Base P.A st) {e : Nat → Option (List (Key × V))}
    {l : List (Nat × V)} (ho : 0 ∈ st.rev → ∀ i < P.nE, EffOk P st (e i)) : effs P st (e, l) = (e, l) := by
  by_cases h0 : 0 ∈ st.rev
  · have p := effs_post hP h h0 e l
    obtain ⟨ext, hx, hm⟩ := p.log
    have hnil : ext = [] := by
      apply List.eq_nil_iff_forall_not_mem.2
      rintro ⟨i, v⟩ hi
      obtain ⟨h1, h2, _⟩ := (hm i v).1 hi
      exact h2 (ho h0 i h1)
    have h1 : (effs P st (e, l)).1 = e := by
      funext i
      by_cases hi : i < P.nE
      · exact p.keep i (ho h0 i hi)
      · exact p.rest i (by omega)
    have h2 : (effs P st (e, l)).2 = l := by rw [hx, hnil, List.append_nil]
    exact Prod.ext h1 h2
  · simp [effs, h0]

/-- The real world of content that shows is unchanged by an operation without a commit. -/
theorem quiet_PK {A : App V} {st st' : St V} (q : Quiet A st st') {key : Key} {v : V}
    (hk : ∀ k, key = .asy k → A.pb k ∈ st.rev) (h : PK A st key = some v) : PK A st' key = some v := by
  cases key with
  | sig x => simp only [PK, sigma, q.done] at h ⊢; exact h
  | asy k => simp only [PK] at h ⊢; rw [q.shown k (hk k rfl)]; exact h

/-- The recorded dependencies of the effects are keys of the root content. -/
def EffKeys (P : Comp V) (s : FSt V) : Prop :=
  ∀ i d, s.eff i = some d → ∀ q ∈ d, ∀ k, q.1 = .asy k → k < P.A.nA ∧ P.A.pb k = 0

theorem follow_effKeys {P : Comp V} (hP : P.WF) {s : FSt V} (h : EffKeys P s) (st' : St V) : EffKeys P (follow P s st') := by
  unfold EffKeys follow effs
  simp only
  split
  · suffices hg : ∀ (l : List Nat) (acc : (Nat → Option (List (Key × V))) × List (Nat × V)),
        (∀ i d, acc.1 i = some d → ∀ q ∈ d, ∀ k, q.1 = .asy k → k < P.A.nA ∧ P.A.pb k = 0) →
        ∀ i d, (l.foldl (runEff P st') acc).1 i = some d → ∀ q ∈ d, ∀ k, q.1 = .asy k → k < P.A.nA ∧ P.A.pb k = 0 from
      hg _ _ h
    intro l
    induction l with
    | nil => intro acc h; exact h
    | cons j l ih =>
      intro acc h
      apply ih
      have hgo : ∀ i d, (match (P.ep j).run (PK P.A st') with
          | some (d, v) => ((fun k => if k = j then some d else acc.1 k), acc.2 ++ [(j, v)])
          | none => acc).1 i = some d → ∀ q ∈ d, ∀ k, q.1 = .asy k → k < P.A.nA ∧ P.A.pb k = 0 := by
        intro i d hd
        cases hr : (P.ep j).run (PK P.A st') with
        | none => rw [hr] at hd; exact h i d hd
        | some p =>
          obtain ⟨d0, v0⟩ := p
          rw [hr] at hd
          simp only at hd
          split at hd
          · cases hd; exact KProg.run_reads (hP.eff j) hr
          · exact h i d hd
      intro i d hd
      unfold runEff at hd
      cases ha : acc.1 j with
      | none => rw [ha] at hd; exact hgo i d hd
      | some d0 =>
        rw [ha] at hd
        simp only at hd
        split at hd
        · exact h i d hd
        · exact hgo i d hd
  · exact h

theorem fpre_eff (P : Comp V) (s : FSt V) (e : FEvent V) : (fpre P s e).eff = s.eff ∧ (fpre P s e).elog = s.elog := by
  cases e with
  | input e => cases e <;> exact ⟨rfl, rfl⟩
  | fork t ws => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩
  | commitFork t => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩
  | discard t => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩

theorem fpre_effKeys {P : Comp V} {s : FSt V} (h : EffKeys P s) (e : FEvent V) : EffKeys P (fpre P s e) := by
  unfold EffKeys; rw [(fpre_eff P s e).1]; exact h

theorem ffirst_effKeys {P : Comp V} (hP : P.WF) {s : FSt V} (h : EffKeys P s) (e : FEvent V) : EffKeys P (ffirst P s e) := by
  have h1 : EffKeys P (fstart P s e) := follow_effKeys hP (fpre_effKeys h e) _
  unfold ffirst
  split
  · exact follow_effKeys hP h1 _
  · exact h1

theorem fstab_effKeys {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, EffKeys P s → EffKeys P (fstab P n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [fstab]
    split
    · exact h
    · rename_i s' he
      rw [(fadvance_st he).2]
      exact fstab_effKeys hP n (follow_effKeys hP h _)

theorem freach_effKeys {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) : EffKeys P s := by
  induction h with
  | init => exact fstab_effKeys hP _ (follow_effKeys hP (by intro i d hd; cases hd) _)
  | step e _ ih => exact fstab_effKeys hP _ (ffirst_effKeys hP ih e)

/-- **Without a commit, no effect runs** (async.batch.wait, async.batch.independent, sec-commitbatch
  step 7): an operation that commits nothing runs no effect, once the root content shows. -/
theorem follow_quiet {P : Comp V} (hP : P.WF) {s : FSt V} {st' : St V} (hK : EffKeys P s) (hB : Base P.A st')
    (q : Quiet P.A s.st st') (h0 : 0 ∈ s.st.rev) (ho : ∀ i < P.nE, EffOk P s.st (s.eff i)) :
    (follow P s st').eff = s.eff ∧ (follow P s st').elog = s.elog := by
  have : effs P st' (s.eff, s.elog) = (s.eff, s.elog) := by
    refine effs_id hP hB (fun _ i hi => ?_)
    obtain ⟨d, hd, hc⟩ := ho i hi
    refine ⟨d, hd, ?_⟩
    rw [cons_iff] at hc ⊢
    exact fun x hx => quiet_PK q (fun k hk => (hK i d hd x hx k hk).2 ▸ h0) (hc x hx)
  exact ⟨by simp only [follow, this], by simp only [follow, this]⟩

theorem fstab_quiet_eff {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → EffKeys P s → AllWait s.st →
    0 ∈ s.st.rev → (fstab P n s).eff = s.eff ∧ (fstab P n s).elog = s.elog
  | 0, _, _, _, _, _ => ⟨rfl, rfl⟩
  | n + 1, s, i, hK, o, h0 => by
    simp only [fstab]
    split
    · exact ⟨rfl, rfl⟩
    · rename_i s' he
      obtain ⟨ha, hf⟩ := fadvance_st he
      obtain ⟨o', q⟩ := advance_allWait hP.app i.inv i.valid i.validH o ha
      have i' := fadvance_inv hP i he
      have hq := follow_quiet hP hK i'.inv.base q h0 (i.eff h0)
      rw [← hf] at hq
      have hK' : EffKeys P s' := by rw [hf]; exact follow_effKeys hP hK _
      have h2 := fstab_quiet_eff hP n i' hK' o' (q.rev 0 h0)
      exact ⟨h2.1.trans hq.1, h2.2.trans hq.2⟩

/-! ## The settlement of a run -/

/-- Batch `b` with the outcome `v` of the run `r` (sec-settlerun step 4). -/
def res (r : Rid) (v : V) (b : Batch V) : Batch V := { b with runs := b.runs.map (resolveRun r v) }

theorem res_same {r : Rid} {v : V} {b : Batch V} (h : ∀ x ∈ b.runs, x.rid ≠ r) : res r v b = b := by
  have : b.runs.map (resolveRun r v) = b.runs := by
    conv => rhs; rw [← List.map_id b.runs]
    refine List.map_congr_left (fun x hx => ?_)
    simp [resolveRun, h x hx]
  simp [res, this]

theorem startedIn_map (r : Rid) (v : V) (rs : List (Run V)) (j : Nat) :
    startedIn (rs.map (resolveRun r v)) j = startedIn rs j := by
  simp only [startedIn, List.any_map]
  congr 1
  funext x
  have : (resolveRun r v x).blk = x.blk := by unfold resolveRun; split <;> rfl
  simp [resolveRun_rid, this]

theorem ownRun_map (r : Rid) (v : V) : ∀ (rs : List (Run V)) (j : Nat),
    ownRun (rs.map (resolveRun r v)) j = (ownRun rs j).map (resolveRun r v)
  | [], _ => rfl
  | x :: rs, j => by
    unfold ownRun
    simp only [List.map_cons, List.find?_cons, resolveRun_rid]
    split
    · rfl
    · exact ownRun_map r v rs j

/-- When the last pending run of a batch settles, the batch is still valid in its view: no other
  evaluation in the batch waits for the outcome, and the values that they read are the same
  (async.batch.commit). -/
theorem res_valid {A : App V} {st : St V} {b : Batch V} {s sOwn : Nat → V} {r0 : Run V} {v : V}
    (hwf : ∀ r ∈ b.runs, RunWF A r) (hnd : (b.runs.map (·.rid.expr)).Nodup) (hr : r0 ∈ b.runs) (hb0 : r0.blk = false)
    (hlast : ∀ x ∈ b.runs, x.rid ≠ r0.rid → x.out.isSome = true) {j : Nat} (hok : okJ A st s sOwn b j) :
    okJ A st s sOwn (res r0.rid v b) j := by
  have hmono : ∀ (σ : Nat → V) (key : Key) (x : V), bO A st σ b key = some x → bO A st σ (res r0.rid v b) key = some x := by
    intro σ key x h
    cases key with
    | sig y => exact h
    | asy k =>
      simp only [bO, res, ownRun_map] at h ⊢
      cases ho : ownRun b.runs k with
      | none => rw [ho] at h; exact h
      | some y =>
        rw [ho] at h
        simp only at h
        simp [resolveRun, h]
  have hcok : cokJ A st sOwn b j = true → cokJ A st sOwn (res r0.rid v b) j = true := by
    intro h
    obtain ⟨c, hc, hcc⟩ := (cokJ_iff A st sOwn b j).1 h
    refine (cokJ_iff A st sOwn _ j).2 ⟨c, hc, ?_⟩
    rw [cons_iff] at hcc ⊢
    exact fun q hq => hmono _ _ _ (hcc q hq)
  intro hact
  have hok := hok hact
  show match ownRun (b.runs.map (resolveRun r0.rid v)) j with
    | some r => _
    | none => _
  rw [ownRun_map]
  cases ho : ownRun b.runs j with
  | none => rw [ho] at hok; exact hcok hok
  | some y =>
    rw [ho] at hok
    obtain ⟨hy, hyj⟩ := ownRun_mem ho
    have hyb : y.blk = false := by
      cases hyb : y.blk with
      | false => rfl
      | true =>
        have hno := (hwf y hy).1 hyb
        by_cases he : y.rid = r0.rid
        · rw [eq_of_rid hnd hy hr he, hb0] at hyb; cases hyb
        · have := hlast y hy he; rw [hno] at this; cases this
    have hyb' : (resolveRun r0.rid v y).blk = false := by unfold resolveRun; split <;> exact hyb
    have hyd' : (resolveRun r0.rid v y).deps = y.deps := by unfold resolveRun; split <;> rfl
    simp only [Option.map_some]
    refine ⟨?_, fun h => by rw [hyb'] at h; cases h⟩
    have h1 := hok.1
    simp only [okRun, hyb, Bool.false_eq_true, ↓reduceIte] at h1
    simp only [okRun, hyb', Bool.false_eq_true, ↓reduceIte, hyd']
    rw [cons_iff] at h1 ⊢
    exact fun q hq => hmono _ _ _ (h1 q hq)

/-- The state after the validation that follows an input, compared with the reachable state `s` before
  the input: `x` is the id of the batch of the input; the other open batches (those earlier than `x`,
  if the input commits a fork) are unchanged, and those that remain have pending work; and a batch
  that is ready is the batch `x`. -/
structure Started (P : Comp V) (s : FSt V) (e : FEvent V) (x : Nat) : Prop where
  others : Others (fstart P s e).st x
  old : ∀ a ∈ s.st.bs, a.id < x → a ∈ (fstart P s e).st.bs
  conf : (∀ t, e ≠ .commitFork t) → ∀ b ∈ (fstart P s e).st.bs, ready b = true → findConflict P.A (fstart P s e).st = none
  fork : ∀ t, e = .commitFork t → ∀ b ∈ (fstart P s e).st.bs, ready b = true → b.id = t
  quiet : Quiet P.A s.st (fstart P s e).st

theorem start_same {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V}
    (hbs : (fpre P s e).st.bs = s.st.bs) (hd : (fpre P s e).st.done = s.st.done) (hs : (fpre P s e).st.shown = s.st.shown)
    (hr : (fpre P s e).st.rev = s.st.rev) (hl : commitsOf (fpre P s e).st.log = commitsOf s.st.log) (x : Nat) :
    (fstart P s e).st.bs = s.st.bs ∧ Started P s e x := by
  have i := freach_inv hP h
  have o := allWait_of_noReady hP.app i.inv.base i.valid (freach_noReady hP h).2.1
  have hsame : ∀ b ∈ s.st.bs, revalB P.A (fpre P s e).st b = (b, []) := by
    intro b hb
    refine revalB_same (fun j hj => ?_)
    have hv : view P.A (fpre P s e).st b = view P.A s.st b := by simp [view, folded, hbs, hd]
    have ho : ownView P.A (fpre P s e).st b = ownView P.A s.st b := by simp [ownView, hd]
    rw [hv, ho, okJ_st hr hs]
    exact i.valid b hb j hj
  have hb : (fstart P s e).st.bs = s.st.bs := by
    show (revalAll P.A (fpre P s e).st).bs = _
    rw [revalAll_bs, hbs]
    conv => rhs; rw [← List.map_id s.st.bs]
    exact List.map_congr_left (fun b hb => by rw [hsame b hb]; rfl)
  refine ⟨hb, fun b hbm _ => o b (hb ▸ hbm), fun a ha _ => hb ▸ ha, fun _ b hbm hrd => ?_, fun t _ b hbm hrd => ?_, ?_⟩
  · rw [(o b (hb ▸ hbm)).not_ready] at hrd; cases hrd
  · rw [(o b (hb ▸ hbm)).not_ready] at hrd; cases hrd
  · have q : Quiet P.A s.st (fpre P s e).st := ⟨hl, hd, fun j _ => by rw [hs], fun B hB => by rw [hr]; exact hB⟩
    exact q.trans (quiet_revalAll P.A _)

/-- After the settlement of a run. -/
theorem start_resolve {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (r : Rid) (v : V) :
    ∃ x, Started P s (.input (.resolve r v)) x ∧ (∀ b ∈ s.st.bs, r.bid ∈ b.ids → b.id = x) := by
  have i := freach_inv hP h
  have o := allWait_of_noReady hP.app i.inv.base i.valid (freach_noReady hP h).2.1
  have hnc := findConflict_none (freach_noReady hP h).1
  -- the batch of the run
  have hx : ∃ x, ∀ b ∈ s.st.bs, r.bid ∈ b.ids → b.id = x := by
    by_cases hex : ∃ b ∈ s.st.bs, r.bid ∈ b.ids
    · obtain ⟨b, hb, hm⟩ := hex
      refine ⟨b.id, fun a ha hma => ?_⟩
      by_cases he : a.id = b.id
      · exact he
      · exact absurd hm (i.inv.si.disj a ha b hb he _ hma)
    · exact ⟨0, fun b hb hm => absurd ⟨b, hb, hm⟩ hex⟩
  obtain ⟨x, hx⟩ := hx
  refine ⟨x, ?_, hx⟩
  by_cases hp : pendingRid s.st r = true
  · have hst : (fpre P s (.input (.resolve r v))).st =
        { s.st with bs := s.st.bs.map (res r v), held := s.st.held.map (resolveRun r v), log := s.st.log ++ [.settle r] } := by
      simp only [fpre, pre, hp, ↓reduceIte]; rfl
    have hres : ∀ a ∈ s.st.bs, a.id ≠ x → res r v a = a := by
      intro a ha hne
      exact res_same (fun y hy he => hne (hx a ha (he ▸ i.inv.ci.own a ha y hy)))
    generalize hs0 : (fpre P s (.input (.resolve r v))).st = s0 at hst
    have hB : Base P.A s0 := by rw [← hs0]; exact (fpre_inv i (.input (.resolve r v))).1.base
    have hS : (fstart P s (.input (.resolve r v))).st = revalAll P.A s0 := by rw [← hs0]; rfl
    have hview : ∀ a, view P.A s0 (res r v a) = view P.A s.st a := by
      intro a
      have hf : folded s0 (res r v a) = folded s.st a :=
        folded_map s.st s0 (res r v) (by rw [hst]) (fun b => ⟨rfl, rfl⟩) a
      unfold view; rw [hf, hst]; rfl
    have hsame : ∀ a ∈ s.st.bs, a.id ≠ x → revalB P.A s0 (res r v a) = (a, []) := by
      intro a ha hne
      have he := hres a ha hne
      have hv := hview a
      rw [he] at hv ⊢
      refine revalB_same (fun j hj => ?_)
      have ho : ownView P.A s0 a = ownView P.A s.st a := by rw [hst]; rfl
      rw [hv, ho, okJ_st (by rw [hst]) (by rw [hst])]
      exact i.valid a ha j hj
    have hall : ∀ b ∈ (revalAll P.A s0).bs, ∃ a ∈ s.st.bs, b = (revalB P.A s0 (res r v a)).1 := by
      intro b hb
      rw [revalAll_bs, hst] at hb
      simp only [List.map_map] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact ⟨a, ha, by rw [hst]; rfl⟩
    have hidx : ∀ a, (revalB P.A s0 (res r v a)).1.id = a.id := fun a => (revalB_skel P.A s0 (res r v a)).1
    refine ⟨?_, ?_, fun _ b hb hrd => ?_, (by simp), ?_⟩
    · rw [hS]
      refine others_revalAll hP.app hB (fun b hb hne => ?_)
      rw [hst] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      rw [hres a ha hne]
      exact o a ha
    · intro a ha hlt
      rw [hS, revalAll_bs, hst]
      simp only [List.map_map]
      refine List.mem_map.2 ⟨a, ha, ?_⟩
      have := hsame a ha (by omega)
      rw [hst] at this
      simp [this]
    · rw [hS] at hb ⊢
      obtain ⟨b0, hb0, rfl⟩ := hall b hb
      have hb0x : b0.id = x := by
        refine Classical.byContradiction (fun hne => ?_)
        rw [hsame b0 hb0 hne, (o b0 hb0).not_ready] at hrd; cases hrd
      have hless : ∀ c ∈ (revalAll P.A s0).bs, ∃ a ∈ s.st.bs, LessStarted c a := by
        intro c hc
        obtain ⟨a, ha, rfl⟩ := hall c hc
        refine ⟨a, ha, ?_⟩
        by_cases hax : a.id = x
        · obtain rfl := eq_of_id i.inv.base.ids ha hb0 (hax.trans hb0x.symm)
          obtain ⟨e1, _, e3⟩ := revalB_skel P.A s0 (res r v a)
          refine ⟨e1, e3, fun j hj => ?_⟩
          simp only [startedIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hj
          obtain ⟨y, hy, hyj, hyb⟩ := hj
          have hin : y ∈ (res r v a).runs := by
            have hm : res r v a ∈ s0.bs := by rw [hst]; exact List.mem_map_of_mem ha
            rcases (revalB_spec P.A hP.app s0 hB.shownWF (res r v a) (hB.runs _ hm) (hB.nd _ hm)).runs y hy with h1 | ⟨_, _, h1, _⟩
            · exact h1
            · have := hrd
              simp only [ready, List.all_eq_true] at this
              have := this y hy
              rw [h1] at this; cases this
          have : startedIn (res r v a).runs j = true := by
            simp only [startedIn, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨y, hin, hyj, hyb⟩
          rwa [show (res r v a).runs = a.runs.map (resolveRun r v) from rfl, startedIn_map] at this
        · rw [hsame a ha hax]; exact .refl a
      refine findConflict_eq_none (fun c hc d hd => ?_)
      obtain ⟨c0, hc0, hcl⟩ := hless c hc
      obtain ⟨d0, hd0, hdl⟩ := hless d hd
      exact conflict_mono hcl hdl (hnc c0 hc0 d0 hd0)
    · rw [hS]
      have hcm : commitsOf (s.st.log ++ [Ev.settle r]) = commitsOf s.st.log := by
        have h1 : commitsOf [Ev.settle r] = [] := rfl
        rw [commitsOf_append, h1, List.append_nil]
      have q : Quiet P.A s.st s0 := by rw [hst]; exact ⟨hcm, rfl, fun _ _ => rfl, fun _ h => h⟩
      exact q.trans (quiet_revalAll P.A _)
  · have he : (fpre P s (.input (.resolve r v))).st = s.st := by simp [fpre, pre, hp]
    exact (start_same hP h (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) x).2

/-- After an update. -/
theorem start_update {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (t : Nat) (ws : List (Nat × V)) :
    Started P s (.input (.update t ws)) t := by
  have i := freach_inv hP h
  have o := allWait_of_noReady hP.app i.inv.base i.valid (freach_noReady hP h).2.1
  have hnc := findConflict_none (freach_noReady hP h).1
  by_cases ht : s.st.clock ≤ t
  · have hs0 : (fpre P s (.input (.update t ws))).st = addBatch s.st t ws := by simp [fpre, pre, ht]
    have hB : Base P.A (addBatch s.st t ws) := by rw [← hs0]; exact (fpre_inv i (.input (.update t ws))).1.base
    have hS : (fstart P s (.input (.update t ws))).st = revalAll P.A (addBatch s.st t ws) := by rw [← hs0]; rfl
    have hsame : ∀ a ∈ s.st.bs, revalB P.A (addBatch s.st t ws) a = (a, []) := by
      intro a ha
      refine revalB_same (fun j hj => ?_)
      have hne : earlier a (newBatch t ws) = false := by
        have := (i.inv.base.fresh a ha).2
        have h2 : ¬ t < a.id := by omega
        simp [earlier, newBatch, h2]
      have hv : view P.A (addBatch s.st t ws) a = view P.A s.st a := by
        simp [view, folded, addBatch, List.filter_append, hne]
      have ho : ownView P.A (addBatch s.st t ws) a = ownView P.A s.st a := rfl
      rw [hv, ho, okJ_st (st := s.st) (st' := addBatch s.st t ws) rfl rfl]
      exact i.valid a ha j hj
    have hall : ∀ b ∈ (revalAll P.A (addBatch s.st t ws)).bs, b ∈ s.st.bs ∨ b = (revalB P.A (addBatch s.st t ws) (newBatch t ws)).1 := by
      intro b hb
      rw [revalAll_bs] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      simp only [addBatch, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · rw [hsame a ha]; exact .inl ha
      · exact .inr rfl
    refine ⟨?_, fun a ha _ => ?_, fun _ b hb hrd => ?_, by simp, ?_⟩
    · rw [hS]
      refine others_revalAll hP.app hB (fun b hb hne => ?_)
      simp only [addBatch, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact o b hb
      · exact absurd rfl hne
    · rw [hS, revalAll_bs]
      exact List.mem_map.2 ⟨a, by simp [addBatch, ha], by rw [hsame a ha]⟩
    · rw [hS] at hb ⊢
      rcases hall b hb with hb' | rfl
      · rw [(o b hb').not_ready] at hrd; cases hrd
      · have hnr : ∀ j, startedIn (revalB P.A (addBatch s.st t ws) (newBatch t ws)).1.runs j = false := by
          intro j
          simp only [startedIn, List.any_eq_false]
          intro y hy
          exfalso
          have hm : newBatch t ws ∈ (addBatch s.st t ws).bs := by simp [addBatch]
          rcases (revalB_spec P.A hP.app _ hB.shownWF (newBatch t ws) (hB.runs _ hm) (hB.nd _ hm)).runs y hy with h1 | ⟨_, _, h1, _⟩
          · simp [newBatch] at h1
          · simp only [ready, List.all_eq_true] at hrd
            have := hrd y hy
            rw [h1] at this; cases this
        refine findConflict_eq_none (fun c hc d hd => ?_)
        rcases hall c hc with hc | rfl
        · rcases hall d hd with hd | rfl
          · exact hnc c hc d hd
          · simp [conflict, hnr]
        · simp [conflict, hnr]
    · rw [hS]
      have q : Quiet P.A s.st (addBatch s.st t ws) := ⟨rfl, rfl, fun _ _ => rfl, fun _ h => h⟩
      exact q.trans (quiet_revalAll P.A _)
  · have he : (fpre P s (.input (.update t ws))).st = s.st := by simp [fpre, pre, ht]
    exact (start_same hP h (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) t).2

/-- After `commit()` of a fork. -/
theorem start_commitFork {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (t : Nat) :
    Started P s (.commitFork t) t := by
  have i := freach_inv hP h
  have o := allWait_of_noReady hP.app i.inv.base i.valid (freach_noReady hP h).2.1
  cases hf : findFork s t with
  | none =>
    have he : (fpre P s (.commitFork t)).st = s.st := by simp [fpre, hf]
    exact (start_same hP h (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) (by rw [he]) t).2
  | some f =>
    obtain ⟨hfm, hft⟩ := findFork_spec hf
    have hs0 : (fpre P s (.commitFork t)).st = { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws } := by
      simp [fpre, hf]
    generalize hs1 : ({ s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws } : St V) = s1 at hs0
    have hB : Base P.A s1 := by rw [← hs0]; exact (fpre_inv i (.commitFork t)).1.base
    have hS : (fstart P s (.commitFork t)).st = revalAll P.A s1 := by rw [← hs0]; rfl
    have hoth : Others s1 t := by
      intro b hb hne
      rw [← hs1] at hb
      rcases mem_insertB hb with hb | rfl
      · exact o b hb
      · exact absurd hft hne
    refine ⟨hS ▸ others_revalAll hP.app hB hoth, fun a ha hlt => ?_, fun hn => absurd rfl (hn t), fun t' he b hb hrd => ?_, ?_⟩
    · rw [hS]
      have hfold : folded s1 a = folded s.st a := by
        rw [← hs1]
        unfold folded insertB
        simp only [List.filter_append, List.filter_cons]
        have h1 : earlier a f = false := by
          have : ¬ f.id < a.id := by omega
          simp [earlier, this]
        have h2 : (s.st.bs.filter (fun b => decide (f.id < b.id))).filter (earlier a) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b hb he
          have h3 := (List.mem_filter.1 hb).2
          have h4 := (earlier_iff.1 he).1
          simp only [decide_eq_true_eq] at h3
          omega
        have h5 : (s.st.bs.filter (fun b => decide (b.id < f.id))).filter (earlier a) = s.st.bs.filter (earlier a) := by
          rw [List.filter_filter]
          refine List.filter_congr (fun b _ => ?_)
          cases he : earlier a b with
          | false => rfl
          | true =>
            have h4 := (earlier_iff.1 he).1
            have : b.id < f.id := by omega
            simp [this]
        rw [h1, h2, h5]
        simp
      refine same_after (st := s.st) ?_ (by rw [← hs1]) (by rw [← hs1]) ?_ (by rw [← hs1]; rfl) (i.valid a ha)
      · rw [← hs1]; exact insertB_old ha (by omega)
      · unfold view; rw [hfold, ← hs1]
    · cases he
      refine Classical.byContradiction (fun hne => ?_)
      rw [hS] at hb
      rw [(others_revalAll hP.app hB hoth b hb hne).not_ready] at hrd; cases hrd
    · rw [hS]
      have q : Quiet P.A s.st s1 := by rw [← hs1]; exact ⟨rfl, rfl, fun _ _ => rfl, fun _ h => h⟩
      exact q.trans (quiet_revalAll P.A _)

/-- After any input: `x` is the id of its batch. -/
theorem started {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (e : FEvent V) : ∃ x, Started P s e x := by
  cases e with
  | input e =>
    cases e with
    | update t ws => exact ⟨t, start_update hP h t ws⟩
    | resolve r v => obtain ⟨x, hx, _⟩ := start_resolve hP h r v; exact ⟨x, hx⟩
  | fork t ws =>
    refine ⟨0, (start_same hP h ?_ ?_ ?_ ?_ ?_ 0).2⟩ <;> (simp only [fpre]; split <;> rfl)
  | commitFork t => exact ⟨t, start_commitFork hP h t⟩
  | discard t =>
    refine ⟨0, (start_same hP h ?_ ?_ ?_ ?_ ?_ 0).2⟩ <;> (simp only [fpre]; split <;> rfl)

/-! ## The first operation -/

/-- What an input does when it makes the batch `b` ready (sec-commitbatch, sec-settlerun step 5). -/
structure FirstOp (P : Comp V) (s : FSt V) (e : FEvent V) (b : Batch V) : Prop where
  /-- the operation is CommitBatch for `b` -/
  op : OpStep P (fstart P s e) (follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st b))
  /-- the input continues with settlement -/
  rest : ∃ n, fstep P s e = fstab P n (follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st b)) ∧
    measure P.A (follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st b)).st ≤ n
  /-- every other open batch has pending work -/
  others : Others (fstart P s e).st b.id
  /-- the earlier open batches, with their runs, are unchanged by the evaluations of `b` -/
  old : ∀ a ∈ s.st.bs, a.id < b.id → a ∈ (fstart P s e).st.bs
  /-- nothing has been committed before -/
  quiet : Quiet P.A s.st (fstart P s e).st

/-- **CommitBatch for a batch whose work is done comes first** (async.batch.commit,
  async.batch.independent, sec-settlerun step 5): if a batch has no pending work after the evaluations
  that an input starts, the first operation of the input commits or merges this batch, and every other
  open batch has pending work. -/
theorem first_op {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V} {b : Batch V}
    (hb : b ∈ (fstart P s e).st.bs) (hr : ready b = true) : FirstOp P s e b := by
  obtain ⟨x, S⟩ := started hP h e
  have i1 := fstart_inv hP (freach_inv hP h) e
  have hbx : b.id = x := by
    refine Classical.byContradiction (fun hne => ?_)
    rw [(S.others b hb hne).not_ready] at hr; cases hr
  subst hbx
  have huniq : ∀ c ∈ (fstart P s e).st.bs, ready c = true → c = b := by
    intro c hc hcr
    refine eq_of_id i1.inv.base.ids hc hb (Classical.byContradiction (fun hne => ?_))
    rw [(S.others c hc hne).not_ready] at hcr; cases hcr
  by_cases hfk : ∃ t, e = .commitFork t
  · obtain ⟨t, rfl⟩ := hfk
    have hid := S.fork t rfl b hb hr
    have hfr : forkReady (fstart P s (.commitFork t)) (.commitFork t) = some b := by
      cases hx : forkReady (fstart P s (.commitFork t)) (.commitFork t) with
      | none =>
        have := List.find?_eq_none.1 hx b hb
        simp [hid, hr] at this
      | some c =>
        obtain ⟨h1, h2, _⟩ := forkReady_spec hx
        rw [huniq c h1 h2]
    have hff : ffirst P s (.commitFork t) = follow P (fstart P s (.commitFork t)) (commitOrMerge P.A (fstart P s (.commitFork t)).st b) := by
      unfold ffirst; rw [hfr]
    refine ⟨?_, ⟨_, by unfold fstep; rw [hff], Nat.le_refl _⟩, S.others, S.old, S.quiet⟩
    rw [← hff]
    exact .fork h hfr
  · have hnf : ∀ t, e ≠ .commitFork t := fun t he => hfk ⟨t, he⟩
    have hff : ffirst P s e = fstart P s e := by
      unfold ffirst
      cases e with
      | commitFork t => exact absurd rfl (hnf t)
      | _ => rfl
    have hadv : fadvance P (fstart P s e) = some (follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st b)) := by
      have hfd : (fstart P s e).st.bs.find? ready = some b := by
        cases hx : (fstart P s e).st.bs.find? ready with
        | none => have := List.find?_eq_none.1 hx b hb; exact absurd hr this
        | some c => rw [huniq c (List.mem_of_find?_eq_some hx) (List.find?_some hx)]
      unfold fadvance advance
      rw [S.conf hnf b hb hr, hfd]
      rfl
    refine ⟨.adv hadv, ?_, S.others, S.old, S.quiet⟩
    unfold fstep
    rw [hff]
    exact fstab_step hP i1 hadv

/-- An input after which every open batch has pending work commits nothing (async.batch.wait). -/
theorem no_ready_quiet {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V}
    (hn : ∀ b ∈ (fstart P s e).st.bs, ready b = false) : Quiet P.A s.st (fstep P s e).st := by
  obtain ⟨x, S⟩ := started hP h e
  have i1 := fstart_inv hP (freach_inv hP h) e
  have o := allWait_of_noReady hP.app i1.inv.base i1.valid hn
  have hff : ffirst P s e = fstart P s e := by
    unfold ffirst
    cases hx : forkReady (fstart P s e) e with
    | none => rfl
    | some c =>
      obtain ⟨h1, h2, _⟩ := forkReady_spec hx
      rw [hn c h1] at h2; cases h2
  unfold fstep
  rw [hff]
  exact S.quiet.trans (fstab_allWait hP _ i1 o).2

/-- The settlement of the last pending run of `b`: the batch is unchanged otherwise, and ready
  (async.batch.commit). -/
theorem last_ready {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {b : Batch V} (hb : b ∈ s.st.bs) {r : Run V}
    (hr : r ∈ b.runs) (hbl : r.blk = false) (ho : r.out = none) (hlast : ∀ x ∈ b.runs, x.rid ≠ r.rid → x.out.isSome = true)
    (v : V) : res r.rid v b ∈ (fstart P s (.input (.resolve r.rid v))).st.bs ∧ ready (res r.rid v b) = true := by
  have i := freach_inv hP h
  have hp : pendingRid s.st r.rid = true := by
    simp only [pendingRid, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    exact .inl ⟨b, hb, r, hr, ⟨rfl, by simp [ho]⟩, by simp [hbl]⟩
  have hst : (fpre P s (.input (.resolve r.rid v))).st =
      { s.st with bs := s.st.bs.map (res r.rid v), held := s.st.held.map (resolveRun r.rid v), log := s.st.log ++ [.settle r.rid] } := by
    simp only [fpre, pre, hp, ↓reduceIte]; rfl
  constructor
  · show _ ∈ (revalAll P.A (fpre P s (.input (.resolve r.rid v))).st).bs
    generalize (fpre P s (.input (.resolve r.rid v))).st = s0 at hst
    have hf : folded s0 (res r.rid v b) = folded s.st b :=
      folded_map s.st s0 (res r.rid v) (by rw [hst]) (fun b => ⟨rfl, rfl⟩) b
    have hv : view P.A s0 (res r.rid v b) = view P.A s.st b := by unfold view; rw [hf, hst]; rfl
    have hov : ownView P.A s0 (res r.rid v b) = ownView P.A s.st b := by rw [hst]; rfl
    rw [revalAll_bs]
    refine List.mem_map.2 ⟨res r.rid v b, by rw [hst]; exact List.mem_map_of_mem hb, ?_⟩
    rw [revalB_same (fun j hj => ?_)]
    rw [hv, hov, okJ_st (st := s.st) (by rw [hst]) (by rw [hst])]
    exact res_valid (i.inv.base.runs b hb) (i.inv.base.nd b hb) hr hbl hlast (i.valid b hb j hj)
  · simp only [ready, res, List.all_eq_true]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    unfold resolveRun
    split
    · rfl
    · rename_i hc
      by_cases he : y.rid = r.rid
      · obtain rfl := eq_of_rid (i.inv.base.nd b hb) hy hr he
        exact absurd ⟨rfl, ho, hbl⟩ hc
      · exact hlast y hy he

end SvelteAsync.Full.Pkg08Async03
