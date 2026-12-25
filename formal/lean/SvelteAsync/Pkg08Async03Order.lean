/-
  Annex D.9 (SvelteAsync), work package 08-async-03: the order of commits over many inputs. An
  overlapping batch is never committed before the earlier one (async.batch.merge); batches whose work is
  done in their order are committed in turn (async.batch.overlap).
-/
import SvelteAsync.Pkg08Async03Commit

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Step 3 of CommitBatch -/

/-- The states of the settlement that starts in `s` (sec-settlerun step 5). -/
inductive Visit (P : Comp V) (s : FSt V) : FSt V → Prop where
  | refl : Visit P s s
  | next {s' s'' : FSt V} : Visit P s s' → fadvance P s' = some s'' → Visit P s s''

/-- During the settlement of the input `e`, no evaluation of an earlier open batch that requested an abort
  signal is replaced by an evaluation of a later batch: step 3 of CommitBatch finds nothing
  (sec-commitbatch, async.abort.rerun). -/
def Unreplaced (P : Comp V) (s : FSt V) (e : FEvent V) : Prop :=
  ∀ s', Visit P (ffirst P s e) s' → findConflict P.A s'.st = none

/-- `Unreplaced` for every input of a list. -/
def UnreplacedAll (P : Comp V) : FSt V → List (FEvent V) → Prop
  | _, [] => True
  | s, e :: es => Unreplaced P s e ∧ UnreplacedAll P (fstep P s e) es

/-- If no async expression calls `getAbortSignal()`, step 3 of CommitBatch never finds anything. -/
theorem unreplaced_of_noSig {P : Comp V} (h : ∀ j < P.A.nA, P.A.sig j = false) :
    ∀ (es : List (FEvent V)) (s : FSt V), UnreplacedAll P s es
  | [], _ => trivial
  | e :: es, s => ⟨fun s' _ => findConflict_eq_none (fun b _ a _ => by
      cases hc : conflict P.A b a with
      | false => rfl
      | true =>
        simp only [conflict, Bool.and_eq_true, List.any_eq_true, List.mem_range] at hc
        obtain ⟨_, j, hj, ⟨hs, _⟩, _⟩ := hc
        rw [h j hj] at hs; cases hs), unreplaced_of_noSig h es _⟩

theorem visit_step {P : Comp V} {s s' s'' : FSt V} (h : fadvance P s = some s') (hv : Visit P s' s'') : Visit P s s'' := by
  induction hv with
  | refl => exact .next .refl h
  | next _ he ih => exact .next ih he

/-! ## async.batch.merge: the order of overlapping batches -/

/-- The earlier batch `a` has been committed, or `a` and `b` are both open, each carried by an open
  batch, and the one that carries `b` is not the earlier one (sec-async-commit). -/
def Behind (st : St V) (a b : Batch V) : Prop :=
  Cmtd st a.id ∨ ∃ a' ∈ st.bs, ∃ b' ∈ st.bs, (a.id ∈ a'.ids ∧ ∀ w ∈ a.ws, w ∈ a'.ws) ∧
    (b.id ∈ b'.ids ∧ ∀ w ∈ b.ws, w ∈ b'.ws) ∧ a'.id ≤ b'.id

/-- `st'` has the open batches of `st`, with their ids and writes, and its log extends that of `st`. -/
def Same (st st' : St V) : Prop :=
  (∃ ext, st'.log = st.log ++ ext) ∧ ∀ b ∈ st.bs, ∃ b' ∈ st'.bs, b'.id = b.id ∧ b'.ids = b.ids ∧ b'.ws = b.ws

theorem same_revalAll (A : App V) (st : St V) : Same st (revalAll A st) := by
  obtain ⟨ext, hl, _⟩ := Conn.revalAll_log A st
  exact ⟨⟨ext, hl⟩, fun b hb => ⟨(revalB A st b).1, by rw [revalAll_bs]; exact List.mem_map_of_mem hb, revalB_skel A st b⟩⟩

theorem same_fpre {P : Comp V} {s : FSt V} (i : FInv P s) (e : FEvent V) : Same s.st (fpre P s e).st := by
  have triv : ∀ {st' : St V}, st'.log = s.st.log → (∀ b ∈ s.st.bs, b ∈ st'.bs) → Same s.st st' :=
    fun h2 h3 => ⟨⟨[], by simp [h2]⟩, fun b hb => ⟨b, h3 b hb, rfl, rfl, rfl⟩⟩
  cases e with
  | input e =>
    cases e with
    | update t ws =>
      simp only [fpre, pre]
      split
      · exact triv rfl (fun b hb => by simp [addBatch, hb])
      · exact triv rfl (fun _ h => h)
    | resolve r v =>
      simp only [fpre, pre]
      split
      · exact ⟨⟨[.settle r], rfl⟩, fun b hb => ⟨{ b with runs := b.runs.map (resolveRun r v) },
          List.mem_map_of_mem (f := fun b : Batch V => { b with runs := b.runs.map (resolveRun r v) }) hb, rfl, rfl, rfl⟩⟩
      · exact triv rfl (fun _ h => h)
  | fork t ws => simp only [fpre]; split <;> exact triv rfl (fun _ h => h)
  | commitFork t =>
    simp only [fpre]
    cases hf : findFork s t with
    | none => exact triv rfl (fun _ h => h)
    | some f =>
      refine triv rfl (fun b hb => insertB_old hb (fun he => ?_))
      have k := (i.forks f (findFork_spec hf).1).1
      exact k.open' b hb (he ▸ i.inv.si.own b hb)
  | discard t => simp only [fpre]; split <;> exact triv rfl (fun _ h => h)

theorem behind_same {st st' : St V} (h : Same st st') {a b : Batch V} (hB : Behind st a b) : Behind st' a b := by
  obtain ⟨hl, hs⟩ := h
  rcases hB with hc | ⟨a', ha', b', hb', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · exact .inl (cmtd_log hl hc)
  · obtain ⟨x, hx, e1, e2, e3⟩ := hs a' ha'
    obtain ⟨y, hy, f1, f2, f3⟩ := hs b' hb'
    exact .inr ⟨x, hx, y, hy, ⟨e2 ▸ h1, e3 ▸ h2⟩, ⟨f2 ▸ h3, f3 ▸ h4⟩, by omega⟩

/-- The open batch that carries `x` after the merge of `c` into `t`. -/
theorem carried_merge {A : App V} {st : St V} (hid : (st.bs.map (·.id)).Nodup) {t c x : Batch V} (ht : t ∈ st.bs)
    (hc : c ∈ st.bs) (hne : t.id ≠ c.id) (hx : x ∈ st.bs) : ∃ x' ∈ (mergeSt A st t c).bs, (∀ i ∈ x.ids, i ∈ x'.ids) ∧
      (∀ w ∈ x.ws, w ∈ x'.ws) ∧ x'.id = if x.id = c.id then t.id else x.id := by
  by_cases h1 : x.id = c.id
  · obtain rfl := eq_of_id hid hx hc h1
    exact ⟨_, mem_merged ht hne, fun i hi => by simp [mergeInto, hi], fun w hw => by simp [mergeInto, hw], by simp [mergeInto]⟩
  · by_cases h2 : x.id = t.id
    · obtain rfl := eq_of_id hid hx ht h2
      exact ⟨_, mem_merged ht hne, fun i hi => by simp [mergeInto, hi], fun w hw => by simp [mergeInto, hw], by simp [mergeInto, h1]⟩
    · exact ⟨x, mem_kept hx h1 h2, fun _ h => h, fun _ h => h, by simp [h1]⟩

/-- CommitBatch for a batch without pending work keeps the order (sec-commitbatch steps 5 and 6). -/
theorem behind_com {A : App V} {st : St V} (i : Inv6 A st) {a b c : Batch V} (hov : Overlap a b) (hc : c ∈ st.bs)
    (hB : Behind st a b) : Behind (commitOrMerge A st c) a b := by
  unfold commitOrMerge
  refine behind_same (same_revalAll A _) ?_
  rcases hB with hcm | ⟨a', ha', b', hb', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
  · left
    split
    · exact cmtd_log ⟨_, rfl⟩ hcm
    · exact cmtd_log ⟨_, rfl⟩ hcm
  · have hov' : Overlap a' b' := by
      obtain ⟨w, hw, w', hw', he⟩ := hov
      exact ⟨w, h2 w hw, w', h4 w' hw', he⟩
    cases hn : nearest st.bs c with
    | none =>
      simp only
      by_cases hac : a'.id = c.id
      · obtain rfl := eq_of_id i.base.ids ha' hc hac
        exact .inl ⟨a'.ids, by simp [commitB], h1⟩
      · by_cases hbc : b'.id = c.id
        · obtain rfl := eq_of_id i.base.ids hb' hc hbc
          have := nearest_none_iff.1 hn a' ha'
          rw [earlier_iff.2 ⟨by omega, hov'⟩] at this; cases this
        · exact .inr ⟨a', mem_commitB.2 ⟨ha', hac⟩, b', mem_commitB.2 ⟨hb', hbc⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    | some t =>
      simp only
      obtain ⟨ht, hlt, _, hmax⟩ := nearest_latest i.sorted hn
      obtain ⟨x, hx, x1, x2, x3⟩ := carried_merge (A := A) i.base.ids ht hc (by omega) ha'
      obtain ⟨y, hy, y1, y2, y3⟩ := carried_merge (A := A) i.base.ids ht hc (by omega) hb'
      refine .inr ⟨x, hx, y, hy, ⟨x1 _ h1, fun w hw => x2 w (h2 w hw)⟩, ⟨y1 _ h3, fun w hw => y2 w (h4 w hw)⟩, ?_⟩
      rw [x3, y3]
      by_cases hbc : b'.id = c.id
      · obtain rfl := eq_of_id i.base.ids hb' hc hbc
        by_cases hac : a'.id = b'.id
        · simp [hac]
        · simp only [hac, ↓reduceIte]
          exact hmax a' ha' (by omega) hov'
      · simp only [hbc, ↓reduceIte]
        split <;> omega

/-- A step of settlement in which step 3 of CommitBatch finds nothing. -/
theorem advance_noConflict {A : App V} {st st' : St V} (hn : findConflict A st = none) (he : advance A st = some st') :
    (∃ c ∈ st.bs, ready c = true ∧ st' = commitOrMerge A st c) ∨ ∃ B, readyB A st B = true ∧ st' = revalAll A (revealB A st B) := by
  unfold advance at he
  rw [hn] at he
  simp only at he
  split at he
  · rename_i c hc
    cases he
    exact .inl ⟨c, List.mem_of_find?_eq_some hc, List.find?_some hc, rfl⟩
  · split at he
    · rename_i B hB
      cases he
      exact .inr ⟨B, List.find?_some hB, rfl⟩
    · cases he

theorem behind_fstab {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) : ∀ (n : Nat) {s : FSt V}, FInv P s →
    (∀ s', Visit P s s' → findConflict P.A s'.st = none) → Behind s.st a b → Behind (fstab P n s).st a b
  | 0, _, _, _, h => h
  | n + 1, s, i, hu, h => by
    simp only [fstab]
    split
    · exact h
    · rename_i s' he
      refine behind_fstab hP hov n (fadvance_inv hP i he) (fun s'' hv => hu s'' (visit_step he hv)) ?_
      rcases advance_noConflict (hu s .refl) (fadvance_st he).1 with ⟨c, hc, _, hs⟩ | ⟨B, _, hs⟩
      · rw [hs]; exact behind_com i.inv hov hc h
      · rw [hs]
        refine behind_same (same_revalAll P.A _) (behind_same ?_ h)
        exact ⟨⟨_, rfl⟩, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩

theorem behind_fstep {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) {s : FSt V} (i : FInv P s)
    {e : FEvent V} (hu : Unreplaced P s e) (h : Behind s.st a b) : Behind (fstep P s e).st a b := by
  have i1 := fstart_inv hP i e
  have h1 : Behind (fstart P s e).st a b := behind_same (same_revalAll P.A _) (behind_same (same_fpre i e) h)
  refine behind_fstab hP hov _ (ffirst_inv hP i e) hu ?_
  unfold ffirst
  split
  · rename_i c hc
    exact behind_com i1.inv hov (forkReady_spec hc).1 h1
  · exact h1

theorem behind_fexec {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) : ∀ (es : List (FEvent V)) {s : FSt V},
    FReach P s → UnreplacedAll P s es → Behind s.st a b → Behind (fexec P s es).st a b
  | [], _, _, _, h => h
  | e :: es, _, hr, hu, h => behind_fexec hP hov es (.step e hr) hu.2 (behind_fstep hP hov (freach_inv hP hr) hu.1 h)

/-- **A batch is not committed before an earlier batch that it overlaps** (async.batch.merge). Let the
  open batch `b` overlap the earlier open batch `a` in a reachable state. After any inputs, if `b` has
  been committed, or any write of `b` is visible, then `a` has been committed and all writes of `a` are
  committed too. (The hypothesis excludes step 3 of CommitBatch, which merges `b` at once into the batch
  whose signal it aborted, async.abort.discard-outcome.) -/
theorem merge_order {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {a b : Batch V} (ha : a ∈ s.st.bs)
    (hb : b ∈ s.st.bs) (hlt : a.id < b.id) (hov : Overlap a b) (es : List (FEvent V)) (hu : UnreplacedAll P s es)
    (hvis : Cmtd (fexec P s es).st b.id ∨ ∃ w ∈ b.ws, w ∈ (fexec P s es).st.done) :
    Cmtd (fexec P s es).st a.id ∧ ∀ w ∈ a.ws, w ∈ (fexec P s es).st.done := by
  have i := freach_inv hP h
  have iF := freach_inv hP (fexec_reach es h)
  have hclosed : ∀ x ∈ (fexec P s es).st.bs, ∀ y ∈ x.ids, ¬ Cmtd (fexec P s es).st y :=
    fun x hx y hy => ((live_ids iF (.inl hx)).2.1 y hy).2
  have hbC : Cmtd (fexec P s es).st b.id := by
    rcases hvis with h1 | ⟨w, hw, hd⟩
    · exact h1
    · rcases merged_together hP h hb es with ⟨b', _, _, h2⟩ | ⟨ext, ids, hl, h1, h2, _⟩
      · exact absurd hd (h2 w hw).2
      · exact ⟨ids, by rw [hl]; exact List.mem_append_right _ h1, h2 _ (i.inv.si.own b hb)⟩
  have hB := behind_fexec hP hov es h hu (.inr ⟨a, ha, b, hb, ⟨i.inv.si.own a ha, fun _ h => h⟩, ⟨i.inv.si.own b hb, fun _ h => h⟩, Nat.le_of_lt hlt⟩)
  have haC : Cmtd (fexec P s es).st a.id := by
    rcases hB with h1 | ⟨_, _, b', hb', _, ⟨h3, _⟩, _⟩
    · exact h1
    · exact absurd hbC (hclosed b' hb' _ h3)
  refine ⟨haC, ?_⟩
  rcases merged_together hP h ha es with ⟨a', ha', h1, _⟩ | ⟨_, _, _, _, _, h3⟩
  · exact absurd haC (hclosed a' ha' _ (h1 _ (i.inv.si.own a ha)))
  · exact h3

/-! ## async.batch.overlap -/

/-- The open batches in the order of their creation: ids and writes (sec-async-commit). -/
def outline (st : St V) : List (Nat × List Nat × List (W V)) := st.bs.map (fun b => (b.id, b.ids, b.ws))

theorem outline_revalAll (A : App V) (st : St V) : outline (revalAll A st) = outline st := by
  unfold outline
  rw [revalAll_bs, List.map_map]
  refine List.map_congr_left (fun b _ => ?_)
  obtain ⟨h1, h2, h3⟩ := revalB_skel A st b
  simp [h1, h2, h3]

theorem outline_pre_resolve (st : St V) (r : Rid) (v : V) : outline (pre st (.resolve r v)) = outline st := by
  simp only [pre]
  split
  · simp [outline, List.map_map, Function.comp_def]
  · rfl

/-- When every open batch waits and step 3 finds nothing, settlement leaves the open batches as they are. -/
theorem outline_fstab {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FInv P s → AllWait s.st →
    (∀ s', Visit P s s' → findConflict P.A s'.st = none) → outline (fstab P n s).st = outline s.st
  | 0, _, _, _, _ => rfl
  | n + 1, s, i, o, hu => by
    simp only [fstab]
    split
    · rfl
    · rename_i s' he
      have ha := (fadvance_st he).1
      rw [outline_fstab hP n (fadvance_inv hP i he) (advance_allWait hP.app i.inv i.valid i.validH o ha).1
        (fun s'' hv => hu s'' (visit_step he hv))]
      rcases advance_noConflict (hu s .refl) ha with ⟨c, hc, hr, _⟩ | ⟨B, _, hs⟩
      · rw [(o c hc).not_ready] at hr; cases hr
      · rw [hs, outline_revalAll]; rfl

/-- The input `e` settles a run, and it does not end the pending work of a batch while an earlier batch
  has pending work: the work of each batch is done before the work of the later ones
  (async.batch.overlap). -/
def InOrder (P : Comp V) (s : FSt V) (e : FEvent V) : Prop :=
  (∃ r v, e = .input (.resolve r v)) ∧
    ∀ b ∈ (fstart P s e).st.bs, ready b = true → ∀ a ∈ (fstart P s e).st.bs, b.id ≤ a.id

/-- `InOrder` for every input of a list. -/
def InOrderAll (P : Comp V) : FSt V → List (FEvent V) → Prop
  | _, [] => True
  | s, e :: es => InOrder P s e ∧ InOrderAll P (fstep P s e) es

/-- `first_op`, when step 3 of CommitBatch finds nothing: the operation is a step of settlement. -/
theorem first_adv {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V}
    (hc : findConflict P.A (fstart P s e).st = none) {b : Batch V} (hb : b ∈ (fstart P s e).st.bs) (hr : ready b = true) :
    fadvance P (fstart P s e) = some (follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st b)) := by
  have F := first_op hP h hb hr
  have i1 := fstart_inv hP (freach_inv hP h) e
  have hfd : (fstart P s e).st.bs.find? ready = some b := by
    cases hx : (fstart P s e).st.bs.find? ready with
    | none => have := List.find?_eq_none.1 hx b hb; exact absurd hr this
    | some c =>
      have hcm := List.mem_of_find?_eq_some hx
      have : c = b := by
        refine eq_of_id i1.inv.base.ids hcm hb (Classical.byContradiction (fun hne => ?_))
        have h2 : ready c = true := List.find?_some hx
        rw [(F.others c hcm hne).not_ready] at h2; cases h2
      rw [this]
  unfold fadvance advance
  rw [hc, hfd]
  rfl

/-- **One input of the sequence**: it leaves the open batches and the committed state as they are, or it
  commits exactly the first open batch, alone (async.batch.overlap). -/
theorem turn_step {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {e : FEvent V} (ho : InOrder P s e)
    (hu : Unreplaced P s e) :
    (outline (fstep P s e).st = outline s.st ∧ Quiet P.A s.st (fstep P s e).st) ∨
      ∃ b, CommitNow P s e b ∧ outline s.st = (b.id, b.ids, b.ws) :: outline (fstep P s e).st := by
  obtain ⟨⟨r, v, rfl⟩, hord⟩ := ho
  have hff : ffirst P s (.input (.resolve r v)) = fstart P s (.input (.resolve r v)) := rfl
  have hos : outline (fstart P s (.input (.resolve r v))).st = outline s.st := by
    show outline (revalAll P.A (pre s.st (.resolve r v))) = _
    rw [outline_revalAll, outline_pre_resolve]
  have i1 := fstart_inv hP (freach_inv hP h) (.input (.resolve r v))
  unfold Unreplaced at hu
  rw [hff] at hu
  by_cases hex : ∃ b ∈ (fstart P s (.input (.resolve r v))).st.bs, ready b = true
  · obtain ⟨b, hb, hr⟩ := hex
    have hmin := hord b hb hr
    have C : CommitNow P s (.input (.resolve r v)) b :=
      commit_now hP h hb hr (fun a ha hlt => by have := hmin a ha; omega)
    refine .inr ⟨b, C, ?_⟩
    have hadv := first_adv hP h (hu _ .refl) hb hr
    obtain ⟨n, hn, _⟩ := fstab_step hP i1 hadv
    have hnear : nearest (fstart P s (.input (.resolve r v))).st.bs b = none := by
      rw [nearest_none_iff]
      intro a ha
      cases hc : earlier b a with
      | false => rfl
      | true => have := (earlier_iff.1 hc).1; have := hmin a ha; omega
    have hcm : commitOrMerge P.A (fstart P s (.input (.resolve r v))).st b =
        revalAll P.A (commitB (fstart P s (.input (.resolve r v))).st b) := by
      unfold commitOrMerge; rw [hnear]
    have i2 := fadvance_inv hP i1 hadv
    have iraw := op_inv hP.app i1.inv i1.valid i1.validH (.commit hb hr hnear)
    have hst : (fstep P s (.input (.resolve r v))) = fstab P n (follow P (fstart P s (.input (.resolve r v)))
        (commitOrMerge P.A (fstart P s (.input (.resolve r v))).st b)) := by
      unfold fstep; rw [hff]; exact hn
    have hout : outline (fstep P s (.input (.resolve r v))).st = outline (commitB (fstart P s (.input (.resolve r v))).st b) := by
      rw [hst, outline_fstab hP n i2 ?_ (fun s'' hv => hu s'' (visit_step hadv hv))]
      · show outline (commitOrMerge P.A _ b) = _
        rw [hcm, outline_revalAll]
      · show AllWait (commitOrMerge P.A _ b)
        rw [hcm]
        exact allWait_revalAll hP.app iraw.base (allWait_commitB (first_op hP h hb hr).others)
    rw [hout, ← hos]
    -- the first open batch is `b`
    have hsrt := i1.inv.sorted
    generalize (fstart P s (.input (.resolve r v))).st = st1 at hb hmin hsrt
    unfold Row08.Sorted at hsrt
    unfold outline commitB
    simp only
    generalize st1.bs = l at hb hmin hsrt
    cases l with
    | nil => cases hb
    | cons x l =>
      rw [List.pairwise_cons] at hsrt
      have hxb : x = b := by
        rcases List.mem_cons.1 hb with hb | hb
        · exact hb.symm
        · have h1 := hsrt.1 b hb; have h2 := hmin x (by simp); omega
      subst hxb
      have hfl : (x :: l).filter (fun a => decide (a.id ≠ x.id)) = l := by
        rw [List.filter_cons]
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact List.filter_eq_self.2 (fun a ha => by have := hsrt.1 a ha; simp; omega)
      rw [hfl]; rfl
  · have hn : ∀ b ∈ (fstart P s (.input (.resolve r v))).st.bs, ready b = false := by
      intro b hb
      cases hr : ready b with
      | false => rfl
      | true => exact absurd ⟨b, hb, hr⟩ hex
    refine .inl ⟨?_, no_ready_quiet hP h hn⟩
    unfold fstep
    rw [hff, outline_fstab hP _ i1 (allWait_of_noReady hP.app i1.inv.base i1.valid hn) hu, hos]

/-- The writes of the batches of an outline, those of the latest batch first (sec-commitbatch step 6). -/
def writesOf (o : List (Nat × List Nat × List (W V))) : List (W V) := (o.map (fun x => x.2.2)).reverse.flatten

/-- After `k` turns, from a state with the open batches `o`, the commits `c` and the committed writes `d`:
  the first `k` batches of `o` have been committed, one after the other, and nothing else; the others are
  open. -/
def Turn (o : List (Nat × List Nat × List (W V))) (c : List (List Nat)) (d : List (W V)) (k : Nat) (st : St V) : Prop :=
  outline st = o.drop k ∧ commitsOf st.log = c ++ (o.take k).map (fun x => x.2.1) ∧ st.done = writesOf (o.take k) ++ d

theorem turns {P : Comp V} (hP : P.WF) : ∀ (es : List (FEvent V)) {s : FSt V}, FReach P s → InOrderAll P s es →
    UnreplacedAll P s es → ∃ n ≤ (outline s.st).length,
      Turn (outline s.st) (commitsOf s.st.log) s.st.done n (fexec P s es).st ∧
      ∀ k ≤ n, ∃ es1 es2, es = es1 ++ es2 ∧ Turn (outline s.st) (commitsOf s.st.log) s.st.done k (fexec P s es1).st
  | [], s, _, _, _ => by
    have T : Turn (outline s.st) (commitsOf s.st.log) s.st.done 0 s.st := ⟨by simp, by simp, by simp [writesOf]⟩
    refine ⟨0, Nat.zero_le _, T, fun k hk => ⟨[], [], rfl, ?_⟩⟩
    obtain rfl : k = 0 := by omega
    exact T
  | e :: es, s, h, ho, hu => by
    obtain ⟨n, hn, T, hk⟩ := turns hP es (FReach.step e h) ho.2 hu.2
    rcases turn_step hP h ho.1 hu.1 with ⟨h1, q⟩ | ⟨b, C, h1⟩
    · rw [h1, q.commits, q.done] at T hk
      rw [h1] at hn
      refine ⟨n, hn, T, fun k hkn => ?_⟩
      obtain ⟨es1, es2, he, T1⟩ := hk k hkn
      exact ⟨e :: es1, es2, by rw [he]; rfl, T1⟩
    · have shift : ∀ {k : Nat} {st : St V}, Turn (outline (fstep P s e).st) (commitsOf (fstep P s e).st.log) (fstep P s e).st.done k st →
          Turn (outline s.st) (commitsOf s.st.log) s.st.done (k + 1) st := by
        rintro k st ⟨t1, t2, t3⟩
        refine ⟨by rw [h1]; exact t1, by rw [t2, C.commits, h1]; simp, by rw [t3, C.done, h1]; simp [writesOf]⟩
      refine ⟨n + 1, by rw [h1]; simpa using hn, shift T, fun k hkn => ?_⟩
      cases k with
      | zero => exact ⟨[], e :: es, rfl, by simp [fexec], by simp [fexec], by simp [writesOf, fexec]⟩
      | succ k =>
        obtain ⟨es1, es2, he, T1⟩ := hk k (by omega)
        exact ⟨e :: es1, es2, by rw [he]; rfl, shift T1⟩

/-- **Batches that change the same state are committed in turn** (async.batch.overlap). From any reachable
  state (with any open batches, in particular several that write the same sources), let inputs settle runs
  so that the work of each batch is done before the work of the later ones, and let no evaluation that
  requested an abort signal be replaced by a later batch. Then some number `n` of the first open batches
  has been committed, each alone and in the order of creation, the others are open, and `n` is the number
  of all of them once no batch is open. For every `k ≤ n` there was a moment, after a prefix of the
  inputs, at which exactly the first `k` batches had been committed; then every source had the value of the
  latest write of these batches and of the earlier commits, and the DOM showed this state. -/
theorem overlap_in_turn {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (es : List (FEvent V))
    (ho : InOrderAll P s es) (hu : UnreplacedAll P s es) :
    ∃ n ≤ s.st.bs.length, Turn (outline s.st) (commitsOf s.st.log) s.st.done n (fexec P s es).st ∧
      ((fexec P s es).st.bs = [] → n = s.st.bs.length) ∧
      ∀ k ≤ n, ∃ es1 es2, es = es1 ++ es2 ∧ Turn (outline s.st) (commitsOf s.st.log) s.st.done k (fexec P s es1).st ∧
        (∀ i, LastWrite P.A (fun w => (∃ b ∈ s.st.bs.take k, w ∈ b.ws) ∨ w ∈ s.st.done) i (sigma P.A (fexec P s es1).st i)) ∧
        (0 ∈ (fexec P s es1).st.rev → dom P.A (fexec P s es1).st = some (renderO P.A.snip (PK P.A (fexec P s es1).st)
          (fun B => decide (B ∈ (fexec P s es1).st.rev)) P.A.tmpl 0)) := by
  obtain ⟨n, hn, T, hk⟩ := turns hP es h ho hu
  have hlen : (outline s.st).length = s.st.bs.length := by simp [outline]
  refine ⟨n, hlen ▸ hn, T, fun he => ?_, fun k hkn => ?_⟩
  · have := T.1
    unfold outline at this
    rw [he, List.map_nil] at this
    have := List.drop_eq_nil_iff.1 this.symm
    simp only [List.length_map] at this
    omega
  · obtain ⟨es1, es2, he, T1⟩ := hk k hkn
    refine ⟨es1, es2, he, T1, fun i => lastWrite_srcVal P.A (fun w => ?_) i, fun h0 => ?_⟩
    · rw [T1.2.2]
      simp only [writesOf, outline, ← List.map_take, List.map_map, List.mem_append, List.mem_flatten, List.mem_reverse,
        List.mem_map, Function.comp]
      constructor
      · rintro (⟨_, ⟨b, hb, rfl⟩, hw⟩ | hw)
        · exact .inl ⟨b, hb, hw⟩
        · exact .inr hw
      · rintro (⟨b, hb, hw⟩ | hw)
        · exact .inl ⟨_, ⟨b, hb, rfl⟩, hw⟩
        · exact .inr hw
    · exact ((never_torn hP (freach_loop (fexec_reach es1 h))).2 h0).1

end SvelteAsync.Full.Pkg08Async03
