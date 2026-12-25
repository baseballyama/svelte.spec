/-
  Annex D.9 (SvelteAsync), work package 08-async-03: the commit of a batch whose work is done
  (async.batch.commit, async.batch.independent), and the merge into an earlier batch
  (async.batch.merge).
-/
import SvelteAsync.Pkg08Async03Start

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup latest_spec latest_none)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Effects after quiet operations -/

theorem effOk_quiet {P : Comp V} {s : FSt V} {st st' : St V} (hK : EffKeys P s) (q : Quiet P.A st st') (h0 : 0 ∈ st.rev)
    {i : Nat} (h : EffOk P st (s.eff i)) : EffOk P st' (s.eff i) := by
  obtain ⟨d, hd, hc⟩ := h
  refine ⟨d, hd, ?_⟩
  rw [cons_iff] at hc ⊢
  exact fun x hx => quiet_PK q (fun k hk => (hK i d hd x hx k hk).2 ▸ h0) (hc x hx)

theorem eval_quiet {P : Comp V} (hP : P.WF) {st st' : St V} (h : Base P.A st) (h' : Base P.A st') (q : Quiet P.A st st')
    (h0 : 0 ∈ st.rev) (i : Nat) : (P.ep i).eval (K P.A st') = (P.ep i).eval (K P.A st) := by
  obtain ⟨d, hd, hc⟩ := eff_run hP h h0 i
  obtain ⟨d', hd', _⟩ := eff_run hP h' (q.rev 0 h0) i
  rw [cons_iff] at hc
  have hr := KProg.run_reads (hP.eff i) hd
  have := KProg.run_cons hd (fun x hx => quiet_PK q (fun k hk => (hr x hx k hk).2 ▸ h0) (hc x hx))
  rw [hd'] at this
  exact (Prod.mk.inj (Option.some.inj this)).2

/-! ## The commit -/

/-- What an input does that commits the batch `b`, whose work is done (sec-commitbatch steps 6 to 9):
  * `step`: the first operation after the validation is the commit of `b`;
  * `commits`: the input commits exactly this batch;
  * `done`, `value`: the committed writes are those of the batch over the earlier ones, and every source
    has the value of the latest of them;
  * `runs`: the committed value of every expression that the batch evaluated is the outcome of its run,
    and (`rest`) those of the other expressions whose content shows are unchanged;
  * `dom`: the DOM is the template evaluated in this state;
  * `effects`: once the root content shows, the effects that run are those that read a value which is
    now another one, and they compute their values in this state;
  * `waiting`: every earlier open batch has pending work, stays uncommitted, and none of its writes is
    committed; the evaluations of `b` have replaced none of its runs, and it keeps them after the commit
    if they are still valid. -/
structure CommitNow (P : Comp V) (s : FSt V) (e : FEvent V) (b : Batch V) : Prop where
  step : ∃ s2, OpStep P (fstart P s e) s2 ∧ CommitStep P (fstart P s e) s2 b
  commits : commitsOf (fstep P s e).st.log = commitsOf s.st.log ++ [b.ids]
  done : (fstep P s e).st.done = b.ws ++ s.st.done
  value : ∀ i, LastWrite P.A (fun w => w ∈ b.ws ∨ w ∈ s.st.done) i (sigma P.A (fstep P s e).st i)
  runs : ∀ r ∈ b.runs, ∃ c, (fstep P s e).st.shown r.rid.expr = some c ∧ r.out = some c.val ∧ c.rid = r.rid
  rest : ∀ j, P.A.pb j ∈ s.st.rev → (∀ r ∈ b.runs, r.rid.expr ≠ j) → (fstep P s e).st.shown j = s.st.shown j
  dom : 0 ∈ s.st.rev → dom P.A (fstep P s e).st =
    some (renderO P.A.snip (PK P.A (fstep P s e).st) (fun B => decide (B ∈ (fstep P s e).st.rev)) P.A.tmpl 0)
  effects : 0 ∈ s.st.rev → ∃ ext, (fstep P s e).elog = s.elog ++ ext ∧ ∀ i v, (i, v) ∈ ext ↔
    i < P.nE ∧ (∃ d, s.eff i = some d ∧ ∃ q ∈ d, PK P.A (fstep P s e).st q.1 ≠ some q.2) ∧
      v = (P.ep i).eval (K P.A (fstep P s e).st)
  waiting : ∀ a ∈ s.st.bs, a.id < b.id → a ∈ (fstart P s e).st.bs ∧ Waits a ∧ ¬ Cmtd (fstep P s e).st a.id ∧
    (∀ w ∈ a.ws, w ∉ (fstep P s e).st.done) ∧
    ((∀ j < P.A.nA, okJ P.A (commitB (fstart P s e).st b) (view P.A (commitB (fstart P s e).st b) a)
        (ownView P.A (commitB (fstart P s e).st b) a) a j) →
      a ∈ (revalAll P.A (commitB (fstart P s e).st b)).bs)

/-- **A batch whose work is done is committed at once if no earlier open batch overlaps it**
  (async.batch.commit, async.batch.independent). For every reachable state and every input: if the batch
  `b` has no pending work after the evaluations that the input starts, and no earlier open batch that is
  not a fork overlaps it, then the same input commits it (`CommitNow`), although the earlier batches have
  pending work, and also when `b` has evaluated an async expression that has a pending run in one of
  them. -/
theorem commit_now {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V} {b : Batch V}
    (hb : b ∈ (fstart P s e).st.bs) (hr : ready b = true)
    (hn : ∀ a ∈ (fstart P s e).st.bs, a.id < b.id → ¬ Overlap a b) : CommitNow P s e b := by
  have i := freach_inv hP h
  have hk := freach_effKeys hP h
  have i1 := fstart_inv hP i e
  have F := first_op hP h hb hr
  have hnear : nearest (fstart P s e).st.bs b = none := by
    rw [nearest_none_iff]
    intro a ha
    cases hc : earlier b a with
    | false => rfl
    | true => obtain ⟨h1, h2⟩ := earlier_iff.1 hc; exact absurd h2 (hn a ha h1)
  have hcm : commitOrMerge P.A (fstart P s e).st b = revalAll P.A (commitB (fstart P s e).st b) := by
    unfold commitOrMerge; rw [hnear]
  obtain ⟨hop, ⟨n, hn1, _⟩, hoth, hold, hq⟩ := F
  rw [hcm] at hop hn1
  have iraw := op_inv hP.app i1.inv i1.valid i1.validH (.commit hb hr hnear)
  -- the state after the commit
  generalize hs2 : follow P (fstart P s e) (revalAll P.A (commitB (fstart P s e).st b)) = s2 at hop hn1
  have hcs : CommitStep P (fstart P s e) s2 b := ⟨hb, hr, hnear, hs2.symm⟩
  have hl1 : FLoop P (fstart P s e) := .start e h
  have hl2 := commitStep_loop hl1 hop
  have i2 := floop_inv hP hl2
  have hst2 : s2.st = revalAll P.A (commitB (fstart P s e).st b) := by rw [← hs2]; rfl
  have o2 : AllWait s2.st := by rw [hst2]; exact allWait_revalAll hP.app iraw.base (allWait_commitB hoth)
  obtain ⟨_, q2⟩ := fstab_allWait hP n i2 o2
  rw [← hn1] at q2
  have hd1 : (fstart P s e).st.done = s.st.done := hq.done
  have hd2 : s2.st.done = b.ws ++ s.st.done := by rw [hst2, ← hd1]; rfl
  have hdF : (fstep P s e).st.done = b.ws ++ s.st.done := q2.done.trans hd2
  have hcF : commitsOf (fstep P s e).st.log = commitsOf s.st.log ++ [b.ids] := by
    rw [q2.commits, hst2, commits_revalAll, commits_commitB, hq.commits]
  have hrev2 : ∀ B ∈ (fstart P s e).st.rev, B ∈ s2.st.rev := by rw [hst2]; exact fun _ h => h
  have hsh2 : ∀ j, s2.st.shown j = commitShown (fstart P s e).st b j := by intro j; rw [hst2]; rfl
  have iF := freach_inv hP (FReach.step e h)
  refine ⟨⟨s2, hop, hcs⟩, hcF, hdF, fun x => ?_, fun r hrm => ?_, fun j hj hnj => ?_, fun h0 => ?_, fun h0 => ?_, fun a ha hlt => ?_⟩
  · refine lastWrite_srcVal P.A (fun w => ?_) x
    rw [hdF, List.mem_append]
  · obtain ⟨c, hc, h1, h2, _⟩ := (commit_in_view hP hl1 hop hcs).2 r hrm
    refine ⟨c, ?_, h1, h2⟩
    rw [q2.shown _ (hrev2 _ (i1.inv.base.act b hb r hrm).2)]
    exact hc
  · rw [q2.shown j (hrev2 _ (hq.rev _ hj)), hsh2]
    have : ownRun b.runs j = none := ownRun_eq_none.2 hnj
    simp only [commitShown, this]
    exact hq.shown j hj
  · exact ((never_torn hP (freach_loop (FReach.step e h))).2 (q2.rev 0 (hrev2 0 (hq.rev 0 h0)))).1
  · have h01 := hq.rev 0 h0
    have h02 := hrev2 0 h01
    -- no effect runs before the commit
    have e1 : (fstart P s e).eff = s.eff ∧ (fstart P s e).elog = s.elog := by
      have hid : effs P (revalAll P.A (fpre P s e).st) (s.eff, s.elog) = (s.eff, s.elog) :=
        effs_id hP i1.inv.base (fun _ j hj => effOk_quiet hk hq h0 (i.eff h0 j hj))
      constructor
      · show (effs P _ ((fpre P s e).eff, (fpre P s e).elog)).1 = _
        rw [(fpre_eff P s e).1, (fpre_eff P s e).2, hid]
      · show (effs P _ ((fpre P s e).eff, (fpre P s e).elog)).2 = _
        rw [(fpre_eff P s e).1, (fpre_eff P s e).2, hid]
    have hk2 : EffKeys P s2 := by
      rw [← hs2]
      refine follow_effKeys hP ?_ _
      unfold EffKeys; rw [e1.1]; exact hk
    -- the effects of the commit
    have hp := effs_post hP i2.inv.base h02 (fstart P s e).eff (fstart P s e).elog
    have he2 : s2.elog = (effs P s2.st ((fstart P s e).eff, (fstart P s e).elog)).2 := by rw [← hs2]; rfl
    obtain ⟨ext, hx, hm⟩ := hp.log
    rw [← he2, e1.2] at hx
    rw [e1.1] at hm
    have heF : (fstep P s e).elog = s2.elog := by rw [hn1]; exact (fstab_quiet_eff hP n i2 hk2 o2 h02).2
    refine ⟨ext, heF.trans hx, fun j v => ?_⟩
    rw [hm]
    have hev := eval_quiet hP i2.inv.base iF.inv.base q2 h02 j
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, ?_, h3.trans hev.symm⟩
      obtain ⟨d, hd, _⟩ := i.eff h0 j h1
      refine ⟨d, hd, Classical.byContradiction (fun hno => h2 ⟨d, hd, (cons_iff _ _).2 (fun q hq' => ?_)⟩)⟩
      refine Classical.byContradiction (fun hne => hno ⟨q, hq', fun hF => hne ?_⟩)
      have hkey := hk j d hd q hq'
      rw [PK_total i2.inv.base h02 (fun k hk' => hkey k hk')] at hne ⊢
      have := quiet_PK q2 (fun k hk' => (hkey k hk').2 ▸ h02) (PK_total i2.inv.base h02 (fun k hk' => hkey k hk'))
      rw [← this]; exact hF
    · rintro ⟨h1, ⟨d, hd, q, hq', hne⟩, h3⟩
      refine ⟨h1, ?_, h3.trans hev⟩
      rintro ⟨d', hd', hc⟩
      rw [hd] at hd'; cases hd'
      rw [cons_iff] at hc
      exact hne (quiet_PK q2 (fun k hk' => (hk j d hd q hq' k hk').2 ▸ h02) (hc q hq'))
  · have hal := hold a ha hlt
    have hWa := hoth a hal (by omega)
    have hnid : ∀ y ∈ a.ids, y ∉ b.ids := i1.inv.si.disj a hal b hb (by omega)
    have hncm : ∀ y ∈ a.ids, ¬ Cmtd (fstep P s e).st y := by
      rintro y hy ⟨ids, h1, h2⟩
      rw [← mem_commitsOf, hcF, List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1 | rfl
      · exact ((live_ids i (.inl ha)).2.1 y hy).2 ⟨ids, mem_commitsOf.1 h1, h2⟩
      · exact hnid y hy h2
    refine ⟨hal, hWa, hncm _ (i.inv.si.own a ha), fun w hw hd => ?_, fun hok => ?_⟩
    · exact hncm _ (i.inv.si.wsIds a ha w hw) (iF.inv.ci.doneC w hd)
    · rw [revalAll_bs]
      exact List.mem_map.2 ⟨a, mem_commitB.2 ⟨hal, by omega⟩, by rw [revalB_same hok]⟩

/-! ## The merge -/

/-- `st'` follows `st`: the committed writes stay committed, and every open batch of `st` is carried,
  with all its ids and writes, by one open batch of `st'` that is not later, or has been committed as a
  whole (sec-mergebatch, sec-commitbatch). -/
def Keep (st st' : St V) : Prop :=
  (∀ w ∈ st.done, w ∈ st'.done) ∧ ∃ ext, st'.log = st.log ++ ext ∧
    ∀ b ∈ st.bs, (∃ b' ∈ st'.bs, b'.id ≤ b.id ∧ (∀ i ∈ b.ids, i ∈ b'.ids) ∧ ∀ w ∈ b.ws, w ∈ b'.ws) ∨
      ∃ ids, Ev.commit ids ∈ ext ∧ (∀ i ∈ b.ids, i ∈ ids) ∧ ∀ w ∈ b.ws, w ∈ st'.done

theorem Keep.refl (st : St V) : Keep st st :=
  ⟨fun _ h => h, [], by simp, fun b hb => .inl ⟨b, hb, Nat.le_refl _, fun _ h => h, fun _ h => h⟩⟩

theorem Keep.trans {s1 s2 s3 : St V} (h1 : Keep s1 s2) (h2 : Keep s2 s3) : Keep s1 s3 := by
  obtain ⟨d1, e1, l1, b1⟩ := h1
  obtain ⟨d2, e2, l2, b2⟩ := h2
  refine ⟨fun w hw => d2 w (d1 w hw), e1 ++ e2, by rw [l2, l1, List.append_assoc], fun b hb => ?_⟩
  rcases b1 b hb with ⟨x, hx, h3, h4, h5⟩ | ⟨ids, h3, h4, h5⟩
  · rcases b2 x hx with ⟨y, hy, h6, h7, h8⟩ | ⟨ids, h6, h7, h8⟩
    · exact .inl ⟨y, hy, by omega, fun j hj => h7 j (h4 j hj), fun w hw => h8 w (h5 w hw)⟩
    · exact .inr ⟨ids, List.mem_append_right _ h6, fun j hj => h7 j (h4 j hj), fun w hw => h8 w (h5 w hw)⟩
  · exact .inr ⟨ids, List.mem_append_left _ h3, h4, fun w hw => d2 w (h5 w hw)⟩

theorem keep_revalAll (A : App V) (st : St V) : Keep st (revalAll A st) := by
  obtain ⟨ext, hl, _⟩ := Conn.revalAll_log A st
  refine ⟨fun _ h => h, ext, hl, fun b hb => .inl ⟨(revalB A st b).1, by rw [revalAll_bs]; exact List.mem_map_of_mem hb, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := revalB_skel A st b
  rw [h1, h2, h3]
  exact ⟨Nat.le_refl _, fun _ h => h, fun _ h => h⟩

theorem mem_merged {A : App V} {st : St V} {a c : Batch V} (ha : a ∈ st.bs) (hne : a.id ≠ c.id) :
    mergeInto a c ∈ (mergeSt A st a c).bs := by
  simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨a, ⟨ha, hne⟩, by simp⟩

theorem mem_kept {A : App V} {st : St V} {a c b : Batch V} (hb : b ∈ st.bs) (h1 : b.id ≠ c.id) (h2 : b.id ≠ a.id) :
    b ∈ (mergeSt A st a c).bs := by
  simp only [mergeSt, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨b, ⟨hb, h1⟩, by simp [h2]⟩

theorem keep_op {A : App V} {st st' : St V} (i : Inv6 A st) (o : Op A st st') : Keep st st' := by
  cases o with
  | merge ha hc he =>
    rename_i a c
    have hlt := (earlier_iff.1 he).1
    refine ⟨fun _ h => h, _, rfl, fun b hb => .inl ?_⟩
    by_cases hbc : b.id = c.id
    · obtain rfl := eq_of_id i.base.ids hb hc hbc
      exact ⟨_, mem_merged ha (by omega), Nat.le_of_lt hlt, fun j hj => by simp [mergeInto, hj], fun w hw => by simp [mergeInto, hw]⟩
    · by_cases hba : b.id = a.id
      · obtain rfl := eq_of_id i.base.ids hb ha hba
        exact ⟨_, mem_merged ha (by omega), Nat.le_refl _, fun j hj => by simp [mergeInto, hj], fun w hw => by simp [mergeInto, hw]⟩
      · exact ⟨b, mem_kept hb hbc hba, Nat.le_refl _, fun _ h => h, fun _ h => h⟩
  | @commit c hc _ _ =>
    refine ⟨fun w hw => List.mem_append_right _ hw, _, rfl, fun b hb => ?_⟩
    by_cases hbc : b.id = c.id
    · obtain rfl := eq_of_id i.base.ids hb hc hbc
      exact .inr ⟨b.ids, by simp, fun _ h => h, fun w hw => List.mem_append_left _ hw⟩
    · exact .inl ⟨b, mem_commitB.2 ⟨hb, hbc⟩, Nat.le_refl _, fun _ h => h, fun _ h => h⟩
  | reveal _ => exact ⟨fun _ h => h, _, rfl, fun b hb => .inl ⟨b, hb, Nat.le_refl _, fun _ h => h, fun _ h => h⟩⟩

theorem keep_fstab {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → Keep s.st (fstab P n s).st
  | 0, s, _ => .refl s.st
  | n + 1, s, i => by
    simp only [fstab]
    split
    · exact .refl s.st
    · rename_i s' he
      obtain ⟨s0, o, hs0⟩ := advance_op (fadvance_st he).1
      have k1 : Keep s.st s'.st := by rw [hs0]; exact (keep_op i.inv o).trans (keep_revalAll P.A s0)
      exact k1.trans (keep_fstab hP n (fadvance_inv hP i he))

theorem keep_fpre {P : Comp V} {s : FSt V} (i : FInv P s) (e : FEvent V) : Keep s.st (fpre P s e).st := by
  have triv : ∀ {st' : St V}, st'.done = s.st.done → st'.log = s.st.log → (∀ b ∈ s.st.bs, b ∈ st'.bs) → Keep s.st st' :=
    fun h1 h2 h3 => ⟨fun w hw => h1 ▸ hw, [], by simp [h2], fun b hb => .inl ⟨b, h3 b hb, Nat.le_refl _, fun _ h => h, fun _ h => h⟩⟩
  cases e with
  | input e =>
    cases e with
    | update t ws =>
      simp only [fpre, pre]
      split
      · exact triv rfl rfl (fun b hb => by simp [addBatch, hb])
      · exact .refl _
    | resolve r v =>
      simp only [fpre, pre]
      split
      · exact ⟨fun _ h => h, [.settle r], rfl, fun b hb => .inl ⟨{ b with runs := b.runs.map (resolveRun r v) },
          List.mem_map_of_mem (f := fun b : Batch V => { b with runs := b.runs.map (resolveRun r v) }) hb, Nat.le_refl _, fun _ h => h, fun _ h => h⟩⟩
      · exact .refl _
  | fork t ws => simp only [fpre]; split <;> exact triv rfl rfl (fun _ h => h)
  | commitFork t =>
    simp only [fpre]
    cases hf : findFork s t with
    | none => exact .refl _
    | some f =>
      refine triv rfl rfl (fun b hb => insertB_old hb (fun he => ?_))
      have k := (i.forks f (findFork_spec hf).1).1
      exact k.open' b hb (he ▸ i.inv.si.own b hb)
  | discard t => simp only [fpre]; split <;> exact .refl _

theorem keep_fstart {P : Comp V} {s : FSt V} (i : FInv P s) (e : FEvent V) : Keep s.st (fstart P s e).st :=
  (keep_fpre i e).trans (keep_revalAll P.A _)

theorem keep_fstep {P : Comp V} (hP : P.WF) {s : FSt V} (i : FInv P s) (e : FEvent V) : Keep s.st (fstep P s e).st := by
  have i1 := fstart_inv hP i e
  have k1 : Keep s.st (ffirst P s e).st := by
    unfold ffirst
    split
    · rename_i c hc
      obtain ⟨h1, h2, _⟩ := forkReady_spec hc
      obtain ⟨s0, o, he⟩ := commitOrMerge_op (A := P.A) h1 h2
      refine (keep_fstart i e).trans ?_
      show Keep _ (commitOrMerge P.A _ c)
      rw [he]
      exact (keep_op i1.inv o).trans (keep_revalAll P.A s0)
    · exact keep_fstart i e
  exact k1.trans (keep_fstab hP _ (ffirst_inv hP i e))

theorem keep_fexec {P : Comp V} (hP : P.WF) : ∀ (es : List (FEvent V)) {s : FSt V}, FReach P s → Keep s.st (fexec P s es).st
  | [], s, _ => .refl s.st
  | e :: es, _, h => (keep_fstep hP (freach_inv hP h) e).trans (keep_fexec hP es (.step e h))

/-- **The batches of a batch stay together** (async.batch.merge, sec-mergebatch step 4): once two batches
  have been merged, after any inputs they are carried by one open batch, and then none of their writes is
  visible, or one commit has committed both, with all their writes. -/
theorem merged_together {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {b : Batch V} (hb : b ∈ s.st.bs)
    (es : List (FEvent V)) :
    (∃ b' ∈ (fexec P s es).st.bs, (∀ i ∈ b.ids, i ∈ b'.ids) ∧ ∀ w ∈ b.ws, w ∈ b'.ws ∧ w ∉ (fexec P s es).st.done) ∨
      ∃ ext ids, (fexec P s es).st.log = s.st.log ++ ext ∧ Ev.commit ids ∈ ext ∧ (∀ i ∈ b.ids, i ∈ ids) ∧
        ∀ w ∈ b.ws, w ∈ (fexec P s es).st.done := by
  obtain ⟨_, ext, hl, hk⟩ := keep_fexec hP es h
  rcases hk b hb with ⟨b', hb', _, h1, h2⟩ | ⟨ids, h1, h2, h3⟩
  · exact .inl ⟨b', hb', h1, fun w hw => ⟨h2 w hw,
      (batch_wait hP (freach_loop (fexec_reach es h)) (.inl hb')).1 w (h2 w hw)⟩⟩
  · exact .inr ⟨ext, ids, hl, h1, h2, h3⟩

/-- The latest earlier open batch that `c` overlaps (sec-commitbatch step 5.a). -/
theorem nearest_latest {bs : List (Batch V)} (hs : bs.Pairwise (fun a b => a.id < b.id)) {c a : Batch V}
    (h : nearest bs c = some a) :
    a ∈ bs ∧ a.id < c.id ∧ Overlap a c ∧ ∀ a' ∈ bs, a'.id < c.id → Overlap a' c → a'.id ≤ a.id := by
  obtain ⟨h1, h2⟩ := nearest_some h
  obtain ⟨h3, h4⟩ := earlier_iff.1 h2
  refine ⟨h1, h3, h4, fun a' ha' hlt hov => ?_⟩
  have hm : a' ∈ bs.filter (earlier c) := List.mem_filter.2 ⟨ha', earlier_iff.2 ⟨hlt, hov⟩⟩
  unfold nearest at h
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 h
  have hp := hs.filter (earlier c)
  rw [hl] at hm hp
  rcases List.mem_append.1 hm with hm | hm
  · exact Nat.le_of_lt ((List.pairwise_append.1 hp).2.2 a' hm a (by simp))
  · rw [List.mem_singleton.1 hm]; exact Nat.le_refl _

theorem nearest_exists {bs : List (Batch V)} {c a : Batch V} (ha : a ∈ bs) (hlt : a.id < c.id) (ho : Overlap a c) :
    ∃ a', nearest bs c = some a' := by
  cases h : nearest bs c with
  | some a' => exact ⟨a', rfl⟩
  | none => have := nearest_none_iff.1 h a ha; rw [earlier_iff.2 ⟨hlt, ho⟩] at this; cases this

/-- What an input does that merges the batch `b`, whose work is done, into the earlier open batch `a`
  (sec-commitbatch step 5, sec-mergebatch):
  * `latest`: `a` is the latest earlier open batch that overlaps `b`;
  * `step`: the first operation after the validation is this merge, and it makes nothing visible;
  * `together`: after the input, one open batch that is not later than `a` carries both batches, and none
    of their writes is committed, or one commit of the input has committed both. -/
structure MergeNow (P : Comp V) (s : FSt V) (e : FEvent V) (b a : Batch V) : Prop where
  latest : a ∈ (fstart P s e).st.bs ∧ a.id < b.id ∧ Overlap a b ∧
    ∀ a' ∈ (fstart P s e).st.bs, a'.id < b.id → Overlap a' b → a'.id ≤ a.id
  step : ∃ s2, OpStep P (fstart P s e) s2 ∧ s2.st = revalAll P.A (mergeSt P.A (fstart P s e).st a b) ∧
    Quiet P.A s.st s2.st
  together : (∃ m ∈ (fstep P s e).st.bs, m.id ≤ a.id ∧ (∀ i, i ∈ a.ids ∨ i ∈ b.ids → i ∈ m.ids) ∧
      ∀ w, w ∈ a.ws ∨ w ∈ b.ws → w ∈ m.ws ∧ w ∉ (fstep P s e).st.done) ∨
    ∃ ext ids, (fstep P s e).st.log = s.st.log ++ ext ∧ Ev.commit ids ∈ ext ∧ (∀ i, i ∈ a.ids ∨ i ∈ b.ids → i ∈ ids) ∧
      ∀ w, w ∈ a.ws ∨ w ∈ b.ws → w ∈ (fstep P s e).st.done

/-- **A batch whose work is done is merged into the latest earlier open batch that it overlaps**
  (async.batch.merge). For every reachable state and every input: if the batch `b` has no pending work
  after the evaluations that the input starts (it may have no async work at all), and an earlier open batch
  that is not a fork overlaps it, then the same input merges it (`MergeNow`): its changes become visible
  only with a commit of both batches. -/
theorem merge_now {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V} {b : Batch V}
    (hb : b ∈ (fstart P s e).st.bs) (hr : ready b = true)
    (hn : ∃ a ∈ (fstart P s e).st.bs, a.id < b.id ∧ Overlap a b) : ∃ a, MergeNow P s e b a := by
  have i := freach_inv hP h
  have i1 := fstart_inv hP i e
  obtain ⟨a0, ha0, hlt0, hov0⟩ := hn
  obtain ⟨a, ha⟩ := nearest_exists ha0 hlt0 hov0
  have hlat := nearest_latest i1.inv.sorted ha
  have hcm : commitOrMerge P.A (fstart P s e).st b = revalAll P.A (mergeSt P.A (fstart P s e).st a b) := by
    unfold commitOrMerge; rw [ha]
  obtain ⟨hop, ⟨n, hn1, _⟩, _, _, hq⟩ := first_op hP h hb hr
  rw [hcm] at hop hn1
  generalize hs2 : follow P (fstart P s e) (revalAll P.A (mergeSt P.A (fstart P s e).st a b)) = s2 at hop hn1
  have hst2 : s2.st = revalAll P.A (mergeSt P.A (fstart P s e).st a b) := by rw [← hs2]; rfl
  have i2 := floop_inv hP (commitStep_loop (.start e h) hop)
  have q2 : Quiet P.A s.st s2.st := by
    rw [hst2]; exact (hq.trans (quiet_mergeSt P.A _ a b)).trans (quiet_revalAll P.A _)
  refine ⟨a, hlat, ⟨s2, hop, hst2, q2⟩, ?_⟩
  -- the merged batch
  have hm0 : mergeInto a b ∈ (mergeSt P.A (fstart P s e).st a b).bs := mem_merged hlat.1 (by have := hlat.2.1; omega)
  obtain ⟨_, _, _, hk1⟩ := keep_revalAll P.A (mergeSt P.A (fstart P s e).st a b)
  have hm1 : (revalB P.A (mergeSt P.A (fstart P s e).st a b) (mergeInto a b)).1 ∈ s2.st.bs := by
    rw [hst2, revalAll_bs]; exact List.mem_map_of_mem hm0
  obtain ⟨g1, g2, g3⟩ := revalB_skel P.A (mergeSt P.A (fstart P s e).st a b) (mergeInto a b)
  obtain ⟨_, ext2, hl2, hk2⟩ := keep_fstab hP n i2
  rw [← hn1] at hl2 hk2
  have hF := freach_loop (FReach.step e h)
  have hids : ∀ x, x ∈ a.ids ∨ x ∈ b.ids → x ∈ (revalB P.A (mergeSt P.A (fstart P s e).st a b) (mergeInto a b)).1.ids := by
    intro x hx; rw [g2]; simpa [mergeInto] using hx
  have hws : ∀ w, w ∈ a.ws ∨ w ∈ b.ws → w ∈ (revalB P.A (mergeSt P.A (fstart P s e).st a b) (mergeInto a b)).1.ws := by
    intro w hw; rw [g3]; simpa [mergeInto, or_comm] using hw
  rcases hk2 _ hm1 with ⟨m, hm, h1, h2, h3⟩ | ⟨ids, h1, h2, h3⟩
  · refine .inl ⟨m, hm, by rw [g1] at h1; exact h1, fun x hx => h2 x (hids x hx), fun w hw => ⟨h3 w (hws w hw), ?_⟩⟩
    exact (batch_wait hP hF (.inl hm)).1 w (h3 w (hws w hw))
  · obtain ⟨_, ext1, hl1, _⟩ := keep_fstart i e
    obtain ⟨extv, hlv, _⟩ := Conn.revalAll_log P.A (mergeSt P.A (fstart P s e).st a b)
    refine .inr ⟨ext1 ++ ((dropped P.A a b).map (fun r => Ev.abort r.rid) ++ extv ++ ext2), ids, ?_, ?_,
      fun x hx => h2 x (hids x hx), fun w hw => h3 w (hws w hw)⟩
    · rw [hl2, hst2, hlv]
      simp only [mergeSt, hl1, List.append_assoc]
    · exact List.mem_append_right _ (List.mem_append_right _ h1)

/-- **No operation commits a batch before an earlier open batch that it overlaps** (async.batch.merge):
  when an operation commits the batch `c`, no earlier open batch that is not a fork overlaps `c`. -/
theorem commit_order {P : Comp V} {s s' : FSt V} {c : Batch V} (hc : CommitStep P s s' c) :
    ∀ a ∈ s.st.bs, a.id < c.id → ¬ Overlap a c := by
  intro a ha hlt hov
  have := nearest_none_iff.1 hc.first a ha
  rw [earlier_iff.2 ⟨hlt, hov⟩] at this; cases this

/-! ## async.batch.commit -/

theorem start_resolve_back {P : Comp V} {s : FSt V} {r : Rid} {v : V} {a : Batch V}
    (h : a ∈ (fstart P s (.input (.resolve r v))).st.bs) : ∃ a0 ∈ s.st.bs, a0.id = a.id ∧ a0.ws = a.ws := by
  change a ∈ (revalAll P.A (pre s.st (.resolve r v))).bs at h
  rw [revalAll_bs] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  obtain ⟨e1, _, e3⟩ := revalB_skel P.A (pre s.st (.resolve r v)) x
  simp only [pre] at hx
  split at hx
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact ⟨y, hy, e1.symm, e3.symm⟩
  · exact ⟨x, hx, e1.symm, e3.symm⟩

/-- **The settlement of the last pending run commits the batch, unless it is merged**
  (async.batch.commit). For every reachable state, every open batch `b`, and a started pending run `r` of
  `b` such that every other run of `b` has settled: the settlement of `r` with any value `v` commits `b`
  if no earlier open batch overlaps it, and then (`CommitNow`) the DOM shows the state with the writes of
  `b` and the values of its runs, that of `r` being `v`; otherwise it merges `b` into the latest earlier
  open batch that overlaps it. -/
theorem last_run {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {b : Batch V} (hb : b ∈ s.st.bs) {r : Run V}
    (hr : r ∈ b.runs) (hbl : r.blk = false) (ho : r.out = none) (hlast : ∀ x ∈ b.runs, x.rid ≠ r.rid → x.out.isSome = true)
    (v : V) :
    ((∀ a ∈ s.st.bs, a.id < b.id → ¬ Overlap a b) →
      CommitNow P s (.input (.resolve r.rid v)) (res r.rid v b) ∧
        ∃ c, (fstep P s (.input (.resolve r.rid v))).st.shown r.rid.expr = some c ∧ c.val = v ∧ c.rid = r.rid) ∧
    ((∃ a ∈ s.st.bs, a.id < b.id ∧ Overlap a b) → ∃ a ∈ s.st.bs, MergeNow P s (.input (.resolve r.rid v)) (res r.rid v b) a) := by
  obtain ⟨h1, h2⟩ := last_ready hP h hb hr hbl ho hlast v
  have i1 := fstart_inv hP (freach_inv hP h) (.input (.resolve r.rid v))
  have hold := (first_op hP h h1 h2).old
  refine ⟨fun hn => ?_, fun ⟨a, ha, hlt, hov⟩ => ?_⟩
  · have C : CommitNow P s (.input (.resolve r.rid v)) (res r.rid v b) := by
      refine commit_now hP h h1 h2 (fun a ha hlt hov => ?_)
      obtain ⟨a0, ha0, e1, e2⟩ := start_resolve_back ha
      exact hn a0 ha0 (e1 ▸ hlt) (by unfold Overlap at hov ⊢; rw [e2]; exact hov)
    refine ⟨C, ?_⟩
    have hm : resolveRun r.rid v r ∈ (res r.rid v b).runs := List.mem_map_of_mem hr
    obtain ⟨c, hc, h3, h4⟩ := C.runs _ hm
    have he : resolveRun r.rid v r = { r with out := some v } := by simp [resolveRun, ho, hbl]
    rw [he] at hc h3 h4
    exact ⟨c, hc, (Option.some.inj h3).symm, h4⟩
  · obtain ⟨a', M⟩ := merge_now hP h h1 h2 ⟨a, hold a ha hlt, hlt, hov⟩
    refine ⟨a', ?_, M⟩
    obtain ⟨x, hx, e1, _⟩ := start_resolve_back M.latest.1
    have := hold x hx (by rw [e1]; exact M.latest.2.1)
    rwa [eq_of_id i1.inv.base.ids this M.latest.1 e1] at hx

/-- **No batch without pending work is left open** (async.batch.commit): in every reachable state, every
  open batch waits for a run that has started and whose promise has not settled. -/
theorem open_waits {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) : ∀ b ∈ s.st.bs, Waits b := by
  have i := freach_inv hP h
  exact allWait_of_noReady hP.app i.inv.base i.valid (freach_noReady hP h).2.1

end SvelteAsync.Full.Pkg08Async03
