/-
  Annex D.9 (SvelteAsync), work package 08-async-03: a run of an earlier batch that is replaced by the
  run of a later batch when this batch is merged into it (async.batch.supersede). The replaced run is
  dead: it never comes back, its settlement changes nothing, and no value that is shown is its outcome.
-/
import SvelteAsync.Pkg08Async03Order

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The run `r` of a batch is obsolete for ever: no open batch has it, no committed value is its outcome,
  and its identity is not given to another run (sec-mergebatch step 2, sec-settlerun step 2). -/
structure Dead (st : St V) (r : Rid) : Prop where
  pos : 0 < r.bid
  clock : r.bid < st.clock
  runs : ∀ b ∈ st.bs, ∀ x ∈ b.runs, x.rid ≠ r
  seq : ∀ b ∈ st.bs, b.id = r.bid → r.seq < b.nseq
  shown : ∀ j c, st.shown j = some c → c.rid ≠ r

/-- No fork is the batch of the run. -/
def NoFork (s : FSt V) (r : Rid) : Prop := ∀ f ∈ s.forks, f.id ≠ r.bid

theorem dead_revalAll {A : App V} {st : St V} (h : Base A st) (c : CI st) {r : Rid} (d : Dead st r) :
    Dead (revalAll A st) r := by
  refine ⟨d.pos, d.clock, fun b' hb' x hx he => ?_, fun b' hb' hid => ?_, d.shown⟩
  · rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rcases (revalB_rbA A st b (h.nd b hb) (c.seq b hb)).runs x hx with h1 | ⟨h1, h2, _, _⟩
    · exact d.runs b hb x h1 he
    · rw [he] at h1 h2
      have := d.seq b hb h1.symm; omega
  · rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    have R := revalB_rbA A st b (h.nd b hb) (c.seq b hb)
    rw [R.id] at hid
    exact Nat.lt_of_lt_of_le (d.seq b hb hid) R.nseq

theorem dead_op {A : App V} {st st' : St V} (i : Inv6 A st) {r : Rid} (d : Dead st r) (o : Op A st st') : Dead st' r := by
  cases o with
  | @merge a c ha hc he =>
    refine ⟨d.pos, d.clock, fun b hb x hx => ?_, fun b hb hid => ?_, d.shown⟩
    · rcases mem_mergeSt hb with ⟨h, _, _⟩ | ⟨rfl, _⟩
      · exact d.runs b h x hx
      · rcases mergeInto_runs hx with h | h
        · exact d.runs c hc x h
        · exact d.runs a ha x h
    · rcases mem_mergeSt hb with ⟨h, _, _⟩ | ⟨rfl, _⟩
      · exact d.seq b h hid
      · exact d.seq a ha hid
  | @commit c hc _ _ =>
    refine ⟨d.pos, d.clock, fun b hb => d.runs b (mem_commitB.1 hb).1, fun b hb => d.seq b (mem_commitB.1 hb).1, fun j x hx he => ?_⟩
    change commitShown st c j = some x at hx
    unfold commitShown at hx
    split at hx
    · rename_i y hy
      split at hx
      · cases hx; exact d.runs c hc y (ownRun_mem hy).1 he
      · exact d.shown j x hx he
    · exact d.shown j x hx he
  | @reveal B hB =>
    refine ⟨d.pos, d.clock, d.runs, d.seq, fun j x hx he => ?_⟩
    change revealShown A st B j = some x at hx
    unfold revealShown at hx
    split at hx
    · split at hx
      · rename_i y hy
        split at hx
        · cases hx
          have := i.ci.held y (ownRun_mem hy).1
          have h2 := d.pos
          simp only at he
          rw [he] at this; omega
        · exact d.shown j x hx he
      · exact d.shown j x hx he
    · exact d.shown j x hx he

theorem noFork_follow {P : Comp V} {s : FSt V} {r : Rid} (h : NoFork s r) (st' : St V) : NoFork (follow P s st') r := by
  intro f hf
  rw [follow_forks] at hf
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
  rw [(revalB_skel P.A st' g).1]
  exact h g hg

theorem dead_fstab {P : Comp V} (hP : P.WF) {r : Rid} : ∀ (n : Nat) {s : FSt V}, FInv P s → Dead s.st r → NoFork s r →
    Dead (fstab P n s).st r ∧ NoFork (fstab P n s) r
  | 0, _, _, d, f => ⟨d, f⟩
  | n + 1, s, i, d, f => by
    simp only [fstab]
    split
    · exact ⟨d, f⟩
    · rename_i s' he
      obtain ⟨ha, hf⟩ := fadvance_st he
      obtain ⟨s0, o, hs0⟩ := advance_op ha
      have i0 := op_inv hP.app i.inv i.valid i.validH o
      refine dead_fstab hP n (fadvance_inv hP i he) ?_ (by rw [hf]; exact noFork_follow f _)
      rw [hs0]
      exact dead_revalAll i0.base i0.ci (dead_op i.inv d o)

theorem dead_fpre {P : Comp V} {s : FSt V} (i : FInv P s) {r : Rid} (d : Dead s.st r) (hf : NoFork s r) (e : FEvent V) :
    Dead (fpre P s e).st r ∧ NoFork (fpre P s e) r := by
  cases e with
  | input e =>
    cases e with
    | update t ws =>
      simp only [fpre, pre]
      split
      · rename_i ht
        refine ⟨⟨d.pos, ?_, ?_, ?_, d.shown⟩, hf⟩
        · have := d.clock; simp only [addBatch]; omega
        · intro b hb x hx
          simp only [addBatch, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact d.runs b hb x hx
          · simp [newBatch] at hx
        · intro b hb hid
          simp only [addBatch, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact d.seq b hb hid
          · have := d.clock; simp only [newBatch] at hid; omega
      · exact ⟨d, hf⟩
    | resolve q v =>
      constructor
      · simp only [fpre, pre]
        split
        · refine ⟨d.pos, d.clock, fun b hb x hx => ?_, fun b hb hid => ?_, d.shown⟩
          · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
            obtain ⟨x0, hx0, rfl⟩ := List.mem_map.1 hx
            rw [resolveRun_rid]; exact d.runs b0 hb0 x0 hx0
          · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
            exact d.seq b0 hb0 hid
        · exact d
      · intro f h
        simp only [fpre] at h
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h
        exact hf g hg
  | fork t ws =>
    simp only [fpre]
    split
    · refine ⟨⟨d.pos, by have := d.clock; simp only; omega, d.runs, d.seq, d.shown⟩, fun f h => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | rfl
      · exact hf f h
      · have := d.clock; simp only [newBatch]; omega
    · exact ⟨d, hf⟩
  | commitFork t =>
    simp only [fpre]
    cases hx : findFork s t with
    | none => exact ⟨d, hf⟩
    | some f =>
      have hfm := (findFork_spec hx).1
      refine ⟨⟨d.pos, d.clock, fun b hb x hxr => ?_, fun b hb hid => ?_, d.shown⟩, fun g hg => hf g (List.mem_filter.1 hg).1⟩
      · rcases mem_insertB hb with hb | rfl
        · exact d.runs b hb x hxr
        · intro he
          exact hf b hfm (by rw [← ((i.forks b hfm).1.own x hxr).1, he])
      · rcases mem_insertB hb with hb | rfl
        · exact d.seq b hb hid
        · exact absurd hid (hf b hfm)
  | discard t =>
    simp only [fpre]
    split
    · exact ⟨d, fun g hg => hf g (List.mem_filter.1 hg).1⟩
    · exact ⟨d, hf⟩

theorem dead_fstep {P : Comp V} (hP : P.WF) {s : FSt V} (i : FInv P s) {r : Rid} (d : Dead s.st r) (hf : NoFork s r)
    (e : FEvent V) : Dead (fstep P s e).st r ∧ NoFork (fstep P s e) r := by
  obtain ⟨d0, f0⟩ := dead_fpre i d hf e
  have i0 := (fpre_inv i e).1
  have i1 := fstart_inv hP i e
  have d1 : Dead (fstart P s e).st r := dead_revalAll i0.base i0.ci d0
  have f1 : NoFork (fstart P s e) r := noFork_follow f0 _
  refine dead_fstab hP _ (ffirst_inv hP i e) ?_ ?_
  · unfold ffirst
    split
    · rename_i c hc
      obtain ⟨h1, h2, _⟩ := forkReady_spec hc
      obtain ⟨s0, o, he⟩ := commitOrMerge_op (A := P.A) h1 h2
      have i2 := op_inv hP.app i1.inv i1.valid i1.validH o
      show Dead (commitOrMerge P.A _ c) r
      rw [he]
      exact dead_revalAll i2.base i2.ci (dead_op i1.inv d1 o)
    · exact d1
  · unfold ffirst
    split
    · exact noFork_follow f1 _
    · exact f1

theorem dead_fexec {P : Comp V} (hP : P.WF) {r : Rid} : ∀ (es : List (FEvent V)) {s : FSt V}, FReach P s → Dead s.st r →
    NoFork s r → Dead (fexec P s es).st r ∧ NoFork (fexec P s es) r
  | [], _, _, d, f => ⟨d, f⟩
  | e :: es, _, h, d, f => by
    obtain ⟨d', f'⟩ := dead_fstep hP (freach_inv hP h) d f e
    exact dead_fexec hP es (.step e h) d' f'

/-- **The settlement of an obsolete run changes nothing** (async.batch.supersede, sec-settlerun step 2):
  neither the batches, the forks, the committed state, nor the effects. -/
theorem dead_ignored {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {r : Rid} (d : Dead s.st r) (hf : NoFork s r)
    (v : V) : fstep P s (.input (.resolve r v)) = s := by
  have i := freach_inv hP h
  have hp : pendingRid s.st r = false := by
    cases hc : pendingRid s.st r with
    | false => rfl
    | true =>
      exfalso
      simp only [pendingRid, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
      rcases hc with ⟨b, hb, x, hx, ⟨he, _⟩, _⟩ | ⟨x, hx, ⟨he, _⟩, _⟩
      · exact d.runs b hb x hx he
      · have := i.inv.ci.held x hx
        have h2 := d.pos
        rw [he] at this; omega
  have hpre : fpre P s (.input (.resolve r v)) = s := by
    have h1 : s.forks.map (fun f => { f with runs := f.runs.map (resolveRun r v) }) = s.forks := by
      conv => rhs; rw [← List.map_id s.forks]
      refine List.map_congr_left (fun f hfm => ?_)
      exact res_same (r := r) (v := v) (b := f) (fun x hx he => hf f hfm (by rw [← ((i.forks f hfm).1.own x hx).1, he]))
    simp only [fpre, h1]
    have h2 : pre s.st (.resolve r v) = s.st := by simp [pre, hp]
    rw [h2]
  have hfol : follow P s s.st = s := by
    have h1 : ∀ f ∈ s.forks, revalB P.A s.st f = (f, []) := fun f hfm => revalB_same (i.forks f hfm).2
    have h2 : s.forks.map (fun f => (f, revalB P.A s.st f)) = s.forks.map (fun f => (f, f, [])) :=
      List.map_congr_left (fun f hfm => by rw [h1 f hfm])
    have h3 : effs P s.st (s.eff, s.elog) = (s.eff, s.elog) := effs_id hP i.inv.base i.eff
    have h4 : (s.forks.map (fun f => forkAborts f [])).flatten = [] := by
      simp [forkAborts]
    unfold follow
    simp only [h2, h3, List.map_map, Function.comp_def, List.map_id']
    rw [h4, List.append_nil]
  have hst : fstart P s (.input (.resolve r v)) = s := by
    unfold fstart
    rw [hpre, revalAll_id i.valid i.validH, hfol]
  have hff : ffirst P s (.input (.resolve r v)) = s := by
    show fstart P s _ = s
    exact hst
  have hstab : ∀ n, fstab P n s = s := by
    intro n
    cases n with
    | zero => rfl
    | succ n =>
      simp only [fstab]
      split
      · rfl
      · rename_i s' he
        exfalso
        have ha := (fadvance_st he).1
        obtain ⟨n1, n2, n3⟩ := freach_noReady hP h
        rcases advance_noConflict n1 ha with ⟨c, hc, hr, _⟩ | ⟨B, hB, _⟩
        · rw [n2 c hc] at hr; cases hr
        · rw [n3 B (readyB_spec hB).1] at hB; cases hB
  unfold fstep
  rw [hff, hstab]

/-- A merge of the later batch `b` into `a` makes the run `r` of `a` obsolete for ever when `b` has a run
  `r'` of the same expression, and the merged batch has `r'` instead (sec-mergebatch step 2). -/
theorem dead_merge {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {a b : Batch V} (ha : a ∈ s.st.bs)
    (hb : b ∈ s.st.bs) (hne : a.id ≠ b.id) {r r' : Run V} (hra : r ∈ a.runs) (hrb : r' ∈ b.runs)
    (hj : r'.rid.expr = r.rid.expr) :
    ownRun (mergeInto a b).runs r.rid.expr = some r' ∧ r ∉ (mergeInto a b).runs ∧
      Dead (mergeSt P.A s.st a b) r.rid ∧ NoFork s r.rid := by
  have i1 := floop_inv hP h
  have hbid : r.rid.bid ∈ a.ids := i1.inv.ci.own a ha r hra
  have hndm := mergeInto_nd (i1.inv.base.nd a ha) (i1.inv.base.nd b hb)
  have hrm : r' ∈ (mergeInto a b).runs := by simp [mergeInto, hrb]
  have hown : ownRun (mergeInto a b).runs r.rid.expr = some r' := by rw [← hj]; exact ownRun_of_nodup hndm hrm
  have hbr : ∀ x ∈ b.runs, x.rid ≠ r.rid := fun x hx he =>
    i1.inv.si.disj a ha b hb hne _ hbid (he ▸ i1.inv.ci.own b hb x hx)
  have hgone : ∀ x ∈ (mergeInto a b).runs, x.rid ≠ r.rid := by
    intro x hx he
    have h1 := ownRun_of_nodup hndm hx
    rw [he, hown] at h1
    cases h1
    exact hbr _ hrb he
  refine ⟨hown, fun hm => hgone r hm rfl, ?_, fun f hf he => (i1.forks f hf).1.open' a ha (he ▸ hbid)⟩
  refine ⟨i1.inv.ci.pos a ha _ hbid, i1.inv.si.lt a ha _ hbid, fun x hx y hy he => ?_, fun x hx hid => ?_, fun j c hc he => ?_⟩
  · rcases mem_mergeSt hx with ⟨h1, _, h3⟩ | ⟨rfl, _⟩
    · exact i1.inv.si.disj a ha x h1 (fun h => h3 h.symm) _ hbid (he ▸ i1.inv.ci.own x h1 y hy)
    · exact hgone y hy he
  · rcases mem_mergeSt hx with ⟨h1, _, h3⟩ | ⟨rfl, _⟩
    · exact absurd (hid ▸ i1.inv.si.own x h1) (i1.inv.si.disj a ha x h1 (fun h => h3 h.symm) _ hbid)
    · exact i1.inv.ci.seq a ha r hra hid.symm
  · exact (batch_wait hP h (.inl ha)).2.1 j c hc r hra he.symm

/-- `s'` comes after `s`: by steps of settlement and by inputs. -/
inductive After (P : Comp V) (s : FSt V) : FSt V → Prop where
  | refl : After P s s
  | adv {s' s'' : FSt V} : After P s s' → fadvance P s' = some s'' → After P s s''
  | input {s' : FSt V} (e : FEvent V) : After P s s' → FReach P s' → After P s (fstep P s' e)

/-- **Every merge discards the replaced runs** (async.batch.supersede, sec-mergebatch step 2): for the
  merges of the first operation of an input and for the later ones alike. When an operation merges the
  batch `b` into the earlier batch `a` and both have a run of the same expression, the run `r` of `a` is
  not a run of any open batch in any state from then on, no value that is shown is its outcome, and its
  settlement changes nothing. -/
theorem supersede_op {P : Comp V} (hP : P.WF) {s s1 : FSt V} (h : FLoop P s) (o : OpStep P s s1) {a b : Batch V}
    (ha : a ∈ s.st.bs) (hb : b ∈ s.st.bs) (he : earlier b a = true) (hs : s1.st = revalAll P.A (mergeSt P.A s.st a b))
    (hf : s1 = follow P s s1.st) {r r' : Run V} (hra : r ∈ a.runs) (hrb : r' ∈ b.runs) (hj : r'.rid.expr = r.rid.expr)
    {s' : FSt V} (haf : After P s1 s') :
    (∀ x ∈ s'.st.bs, ∀ y ∈ x.runs, y.rid ≠ r.rid) ∧ (∀ j c, s'.st.shown j = some c → c.rid ≠ r.rid) ∧
      (FReach P s' → ∀ v, fstep P s' (.input (.resolve r.rid v)) = s') := by
  have i := floop_inv hP h
  have hne : a.id ≠ b.id := by have := (earlier_iff.1 he).1; omega
  obtain ⟨_, _, hd, hn⟩ := dead_merge hP h ha hb hne hra hrb hj
  have iraw := op_inv hP.app i.inv i.valid i.validH (.merge ha hb he)
  have hall : FInv P s' ∧ Dead s'.st r.rid ∧ NoFork s' r.rid := by
    induction haf with
    | refl =>
      refine ⟨floop_inv hP (commitStep_loop h o), ?_, by rw [hf]; exact noFork_follow hn _⟩
      rw [hs]; exact dead_revalAll iraw.base iraw.ci hd
    | @adv s2 s3 _ hadv ih =>
      obtain ⟨i2, d2, n2⟩ := ih
      obtain ⟨ha2, hf2⟩ := fadvance_st hadv
      obtain ⟨s0, o2, hs0⟩ := advance_op ha2
      have i0 := op_inv hP.app i2.inv i2.valid i2.validH o2
      refine ⟨fadvance_inv hP i2 hadv, ?_, by rw [hf2]; exact noFork_follow n2 _⟩
      rw [hs0]
      exact dead_revalAll i0.base i0.ci (dead_op i2.inv d2 o2)
    | input e _ hr ih =>
      exact ⟨freach_inv hP (.step e hr), dead_fstep hP ih.1 ih.2.1 ih.2.2 e⟩
  exact ⟨hall.2.1.runs, hall.2.1.shown, fun hr v => dead_ignored hP hr hall.2.1 hall.2.2 v⟩

/-- What replaces the run `r` of the earlier batch `a` when the later batch `b` is merged into it
  (async.batch.supersede):
  * `latest`, `carried`: see `MergeNow`;
  * `replaced`: the merged batch has the run of `b` of this expression, and not `r`;
  * `dead`: after the input and after any later inputs `es`, `r` is in no open batch, no committed value
    is its outcome, and its settlement with any value leaves the whole state unchanged;
  * `waits`: every batch that is still open then, also the merged one, waits for a started run other than
    `r` that has not settled; the merged batch is therefore committed (or merged on) as soon as it has no
    other pending work. -/
structure Superseded (P : Comp V) (s : FSt V) (e : FEvent V) (b a : Batch V) (r r' : Run V) : Prop where
  merge : MergeNow P s e b a
  replaced : ownRun (mergeInto a b).runs r.rid.expr = some r' ∧ r ∉ (mergeInto a b).runs
  dead : ∀ es : List (FEvent V), (∀ x ∈ (fexec P (fstep P s e) es).st.bs, ∀ y ∈ x.runs, y.rid ≠ r.rid) ∧
    (∀ j c, (fexec P (fstep P s e) es).st.shown j = some c → c.rid ≠ r.rid) ∧
    ∀ v, fstep P (fexec P (fstep P s e) es) (.input (.resolve r.rid v)) = fexec P (fstep P s e) es
  waits : ∀ es : List (FEvent V), ∀ x ∈ (fexec P (fstep P s e) es).st.bs,
    ∃ y ∈ x.runs, y.blk = false ∧ y.out = none ∧ y.rid ≠ r.rid

/-- **The run of the later batch replaces the run of the earlier one** (async.batch.supersede). For every
  reachable state and every input: let the later batch `b` have a run `r'` of an async expression and no
  pending work after the evaluations that the input starts, and let `a` be the latest earlier open batch
  that overlaps `b` (so it is in the view of `b`), with a run `r` of the same expression, pending or not.
  Then the same input merges `b` into `a`, `r` is obsolete for ever, and the merged batch waits only for
  the other work (`Superseded`). -/
theorem supersede {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V} {a b : Batch V}
    (hb : b ∈ (fstart P s e).st.bs) (hr : ready b = true) (hn : nearest (fstart P s e).st.bs b = some a)
    {r r' : Run V} (hra : r ∈ a.runs) (hrb : r' ∈ b.runs) (hj : r'.rid.expr = r.rid.expr) :
    Superseded P s e b a r r' := by
  have i := freach_inv hP h
  have i1 := fstart_inv hP i e
  have hlat := nearest_latest i1.inv.sorted hn
  have hne : a.id ≠ b.id := by have := hlat.2.1; omega
  obtain ⟨a2, M⟩ := merge_now hP h hb hr ⟨a, hlat.1, hlat.2.1, hlat.2.2.1⟩
  have haa : a2 = a := by
    have h1 := hlat.2.2.2 a2 M.latest.1 M.latest.2.1 M.latest.2.2.1
    have h2 := M.latest.2.2.2 a hlat.1 hlat.2.1 hlat.2.2.1
    exact eq_of_id i1.inv.base.ids M.latest.1 hlat.1 (by omega)
  subst haa
  obtain ⟨hown, hgone, hd0, hf0⟩ := dead_merge hP (.start e h) hlat.1 hb hne hra hrb hj
  obtain ⟨hop, ⟨n, hn1, _⟩, _, _, _⟩ := first_op hP h hb hr
  have i2 := floop_inv hP (commitStep_loop (.start e h) hop)
  have iraw := op_inv hP.app i1.inv i1.valid i1.validH (.merge hlat.1 hb (earlier_iff.2 ⟨hlat.2.1, hlat.2.2.1⟩))
  have hd1 : Dead (fstep P s e).st r.rid ∧ NoFork (fstep P s e) r.rid := by
    rw [hn1]
    refine dead_fstab hP n i2 ?_ (noFork_follow hf0 _)
    show Dead (commitOrMerge P.A _ b) r.rid
    unfold commitOrMerge
    rw [hn]
    exact dead_revalAll iraw.base iraw.ci hd0
  refine ⟨M, ⟨hown, hgone⟩, fun es => ?_, fun es x hx => ?_⟩
  · obtain ⟨d, f⟩ := dead_fexec hP es (FReach.step e h) hd1.1 hd1.2
    exact ⟨d.runs, d.shown, dead_ignored hP (fexec_reach es (.step e h)) d f⟩
  · obtain ⟨d, _⟩ := dead_fexec hP es (FReach.step e h) hd1.1 hd1.2
    obtain ⟨y, hy, h1, h2⟩ := open_waits hP (fexec_reach es (FReach.step e h)) x hx
    exact ⟨y, hy, h1, h2, d.runs x hx y hy⟩

end SvelteAsync.Full.Pkg08Async03
