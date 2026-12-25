/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the signals of the evaluations that a batch includes
  in its view (async.abort.rerun), and forks (async.abort.fork-speculative, async.abort.fork-commit).
-/
import SvelteAsync.Pkg08Async05Abort

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## An evaluation of a later batch that includes the run -/

/-- The started run `x` of an open batch and a started run of the same expression in a later open batch
  that includes that batch in its view (sec-commitbatch step 3). -/
def Conf (st : St V) (x : Rid) : Prop :=
  ∃ a ∈ st.bs, ∃ r ∈ a.runs, r.rid = x ∧ r.blk = false ∧
    ∃ b ∈ st.bs, a.id < b.id ∧ Overlap a b ∧ startedIn b.runs x.expr = true

theorem overlap_mono {a a' b b' : Batch V} (h : Overlap a b) (ha : ∀ w ∈ a.ws, w ∈ a'.ws) (hb : ∀ w ∈ b.ws, w ∈ b'.ws) : Overlap a' b' := by
  obtain ⟨w, hw, w', hw', he⟩ := h
  exact ⟨w, ha w hw, w', hb w' hw', he⟩

/-- A merge of `c` into `d`, the latest batch that `c` includes (among those with a run of the
  expression), keeps the conflict or aborts the run. -/
theorem conf_merge {P : Comp V} {st : St V} (i : Inv6 P.A st) (hn : ∀ b ∈ st.bs, NBr P b.runs) {d c : Batch V}
    (hd : d ∈ st.bs) (hc : c ∈ st.bs) (he : earlier c d = true) {x : Rid} (hsg : P.A.sig x.expr = true)
    (hl : ∀ a ∈ st.bs, a.id < c.id → Overlap a c → startedIn a.runs x.expr = true → startedIn c.runs x.expr = true → a.id ≤ d.id)
    (h : Conf st x) : Conf (mergeSt P.A st d c) x ∨ Ev.abort x ∈ (mergeSt P.A st d c).log := by
  obtain ⟨a, ha, r, hr, rfl, hrb, b, hb, hab, hov, hst⟩ := h
  have hdc := (earlier_iff.1 he).1
  have hdc' : d.id ≠ c.id := Nat.ne_of_lt hdc
  have hm := mem_merged (A := P.A) hd hdc'
  have hwd : ∀ w ∈ d.ws, w ∈ (mergeInto d c).ws := fun w hw => by simp [mergeInto, hw]
  have hwc : ∀ w ∈ c.ws, w ∈ (mergeInto d c).ws := fun w hw => by simp [mergeInto, hw]
  have hsa : startedIn a.runs r.rid.expr = true := startedIn_iff.2 ⟨r, hr, rfl, hrb⟩
  by_cases hac : a.id = c.id
  · -- the batch of the run is merged into an earlier one
    obtain rfl := eq_of_id i.base.ids ha hc hac
    refine .inl ⟨_, hm, r, by simp [mergeInto, hr], rfl, hrb, b, mem_kept hb (by omega) (by omega), ?_, overlap_mono hov hwc (fun _ h => h), hst⟩
    show d.id < b.id; omega
  · by_cases had : a.id = d.id
    · obtain rfl := eq_of_id i.base.ids ha hd had
      by_cases hcr : c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)) = true
      · refine .inr ?_
        simp only [mergeSt, List.mem_append, List.mem_map]
        exact .inr ⟨r, List.mem_filter.2 ⟨hr, by simp [hcr, hsg, hrb]⟩, rfl⟩
      · have hbc : b.id ≠ c.id := by
          intro hbc
          obtain rfl := eq_of_id i.base.ids hb hc hbc
          obtain ⟨r', h1, h2, _⟩ := startedIn_iff.1 hst
          exact hcr (List.any_eq_true.2 ⟨r', h1, by simpa using h2⟩)
        refine .inl ⟨_, hm, r, ?_, rfl, hrb, b, mem_kept hb hbc (by omega), hab, overlap_mono hov hwd (fun _ h => h), hst⟩
        simp only [mergeInto, List.mem_append, List.mem_filter]
        exact .inr ⟨hr, by simpa using hcr⟩
    · have hka := mem_kept (A := P.A) (a := d) (c := c) ha hac had
      by_cases hbc : b.id = c.id
      · obtain rfl := eq_of_id i.base.ids hb hc hbc
        have h1 := hl a ha hab hov hsa hst
        exact .inl ⟨a, hka, r, hr, rfl, hrb, _, hm, by show a.id < d.id; omega, overlap_mono hov (fun _ h => h) hwc,
          started_merge (hn b hb) hsg (.inr hst)⟩
      · by_cases hbd : b.id = d.id
        · obtain rfl := eq_of_id i.base.ids hb hd hbd
          exact .inl ⟨a, hka, r, hr, rfl, hrb, _, hm, hab, overlap_mono hov (fun _ h => h) hwd, started_merge (hn c hc) hsg (.inl hst)⟩
        · exact .inl ⟨a, hka, r, hr, rfl, hrb, b, mem_kept hb hbc hbd, hab, hov, hst⟩

theorem conf_reval {P : Comp V} (hs : SigSync P) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm)
    (hn : ∀ b ∈ s.st.bs, NBr P b.runs) {x : Rid} (hsg : P.A.sig x.expr = true) (hx : Conf s.st x) :
    Conf (follow P s (revalAll P.A s.st)).st x ∨ AbS (follow P s (revalAll P.A s.st)) cm x := by
  obtain ⟨a, ha, r, hr, rfl, hrb, b, hb, hab, hov, hst⟩ := hx
  obtain ⟨a1, _, a3⟩ := revalB_skel P.A s.st a
  obtain ⟨b1, _, b3⟩ := revalB_skel P.A s.st b
  rcases (rb_of i.inv.base h.ainv ha).live r hr hrb hsg with h1 | h1
  · exact .inl ⟨_, revalAll_mem ha, r, h1, rfl, hrb, _, revalAll_mem hb, by rw [a1, b1]; exact hab,
      overlap_mono hov (by rw [a3]; exact fun _ h => h) (by rw [b3]; exact fun _ h => h),
      (revalB_rs hs i.inv.base.shownWF (hn b hb)).st _ hsg hst⟩
  · refine .inr (.inl ?_)
    change _ ∈ (revalAll P.A s.st).log
    rw [Full.revalAll_log]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨_, List.mem_map_of_mem ha, rfl⟩, h1⟩))

theorem conflict_latest {A : App V} {st : St V} (hs : st.bs.Pairwise (fun a b => a.id < b.id)) {b a : Batch V} (h : findConflict A st = some (b, a)) :
    ∀ a' ∈ st.bs, conflict A b a' = true → a'.id ≤ a.id := by
  intro a' ha' hc
  obtain ⟨y, _, hfx⟩ := List.exists_of_findSome?_eq_some h
  cases hw : conflictWith A st y with
  | none => rw [hw] at hfx; cases hfx
  | some a0 =>
    rw [hw] at hfx; cases hfx
    have hm : a' ∈ st.bs.filter (conflict A b) := List.mem_filter.2 ⟨ha', hc⟩
    unfold conflictWith at hw
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.1 hw
    have hp := List.Pairwise.filter (conflict A b) hs
    rw [hl] at hm hp
    rcases List.mem_append.1 hm with hm | hm
    · exact Nat.le_of_lt ((List.pairwise_append.1 hp).2.2 a' hm a (by simp))
    · rw [List.mem_singleton.1 hm]; exact Nat.le_refl _

theorem conf_conflict {P : Comp V} {st : St V} (i : Inv6 P.A st) {x : Rid} (hsg : P.A.sig x.expr = true) (h : Conf st x) :
    ∃ b ∈ st.bs, ∃ a ∈ st.bs, conflict P.A b a = true := by
  obtain ⟨a, ha, r, hr, rfl, hrb, b, hb, hab, hov, hst⟩ := h
  refine ⟨b, hb, a, ha, ?_⟩
  simp only [conflict, Bool.and_eq_true, List.any_eq_true, List.mem_range]
  exact ⟨earlier_iff.2 ⟨hab, hov⟩, r.rid.expr, (i.base.act a ha r hr).1, ⟨hsg, startedIn_iff.2 ⟨r, hr, rfl, hrb⟩⟩, hst⟩

/-- A step of settlement keeps the conflict or aborts the run (sec-commitbatch step 3). -/
theorem conf_next {P : Comp V} (hP : P.WF) (hs : SigSync P) {t : TSt V} (h : TLoop P t) {s' : Pkg08Async03.FSt V}
    (he : fadvance P t.s = some s') {x : Rid} (hsg : P.A.sig x.expr = true) (hx : Conf t.s.st x) :
    Conf s'.st x ∨ Ab (mark P s' t.cm) x := by
  have i := floop_inv hP (tloop_floop h)
  have q := exi_loop hP hs h
  have hn : ∀ b ∈ t.s.st.bs, NBr P b.runs := fun b hb => q.nb b (.inl hb)
  obtain ⟨h1, h2⟩ := fadvance_st he
  cases hf : findConflict P.A t.s.st with
  | none =>
    obtain ⟨b, hb, a, ha, hc⟩ := conf_conflict i.inv hsg hx
    rw [findConflict_none hf b hb a ha] at hc; cases hc
  | some p =>
    obtain ⟨c, d⟩ := p
    obtain ⟨hc, hd, hcd⟩ := findConflict_spec hf
    have hed : earlier c d = true := by
      simp only [conflict, Bool.and_eq_true] at hcd; exact hcd.1
    have hst : s'.st = revalAll P.A (mergeSt P.A t.s.st d c) := by
      unfold advance at h1; rw [hf] at h1; exact (Option.some.inj h1).symm
    have o : Op P.A t.s.st (mergeSt P.A t.s.st d c) := .merge hd hc hed
    have hl : ∀ a ∈ t.s.st.bs, a.id < c.id → Overlap a c → startedIn a.runs x.expr = true → startedIn c.runs x.expr = true → a.id ≤ d.id := by
      intro a ha g1 g2 g3 g4
      refine conflict_latest i.inv.sorted hf a ha ?_
      simp only [conflict, Bool.and_eq_true, List.any_eq_true, List.mem_range]
      obtain ⟨r, hr, hrj, _⟩ := startedIn_iff.1 g3
      exact ⟨earlier_iff.2 ⟨g1, g2⟩, x.expr, hrj ▸ (i.inv.base.act a ha r hr).1, ⟨hsg, g3⟩, g4⟩
    have h2' : s' = follow P t.s (revalAll P.A (mergeSt P.A t.s.st d c)) := by rw [← hst]; exact h2
    rw [h2']
    have qo := exi_op i (bi_loop hP h) q o
    rcases conf_merge i.inv hn hd hc hed hsg hl hx with h3 | h3
    · rcases conf_reval (s := { t.s with st := mergeSt P.A t.s.st d c }) hs (raw_op hP i o) (bi_op (raw_of i) (bi_loop hP h) o)
        (fun b hb => qo.nb b (.inl hb)) hsg h3 with h4 | h4
      · exact .inl h4
      · exact .inr (ab_mark h4)
    · exact .inr (ab_mark (ab_follow (s := { t.s with st := mergeSt P.A t.s.st d c }) (.inl h3)))

theorem conf_tstab {P : Comp V} (hP : P.WF) (hs : SigSync P) {x : Rid} (hsg : P.A.sig x.expr = true) :
    ∀ (n : Nat) {t : TSt V}, TLoop P t → (Conf t.s.st x ∨ Ab t x) → Conf (tstab P n t).s.st x ∨ Ab (tstab P n t) x
  | 0, _, _, hx => hx
  | n + 1, t, h, hx => by
    simp only [tstab]
    split
    · exact hx
    · rename_i s' he
      refine conf_tstab hP hs hsg n (.next h he) ?_
      rcases hx with hx | hx
      · exact conf_next hP hs h he hsg hx
      · exact .inr (ab_later hP (.step .refl (.next h he)) hx)

/-- CommitBatch for a committed fork keeps the conflict or aborts the run. -/
theorem conf_first {P : Comp V} (hP : P.WF) (hs : SigSync P) {t : TSt V} (h : TReach P t) (e : FEvent V) {x : Rid}
    (hsg : P.A.sig x.expr = true) (hx : Conf (fstart P t.s e).st x) :
    Conf (ffirst P t.s e).st x ∨ Ab (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm) x := by
  have h1 := TLoop.start e h
  have i : FInv P (fstart P t.s e) := floop_inv hP (tloop_floop h1)
  have q := exi_loop hP hs h1
  have b1 := bi_loop hP h1
  have hn : ∀ b ∈ (fstart P t.s e).st.bs, NBr P b.runs := fun b hb => q.nb b (.inl hb)
  unfold ffirst
  split
  · rename_i c hc
    obtain ⟨hcm, hrd, _⟩ := forkReady_spec hc
    unfold commitOrMerge
    cases hnr : nearest (fstart P t.s e).st.bs c with
    | some d =>
      obtain ⟨hd, hdc, hdo, hlat⟩ := nearest_latest i.inv.sorted hnr
      have o : Op P.A (fstart P t.s e).st (mergeSt P.A (fstart P t.s e).st d c) := .merge hd hcm (earlier_iff.2 ⟨hdc, hdo⟩)
      have qo := exi_op i b1 q o
      simp only
      rcases conf_merge i.inv hn hd hcm (earlier_iff.2 ⟨hdc, hdo⟩) hsg (fun a ha g1 g2 _ _ => hlat a ha g1 g2) hx with h3 | h3
      · rcases conf_reval (s := { fstart P t.s e with st := mergeSt P.A (fstart P t.s e).st d c }) hs (raw_op hP i o) (bi_op (raw_of i) b1 o)
          (fun b hb => qo.nb b (.inl hb)) hsg h3 with h4 | h4
        · exact .inl h4
        · exact .inr (ab_mark h4)
      · exact .inr (ab_mark (ab_follow (s := { fstart P t.s e with st := mergeSt P.A (fstart P t.s e).st d c }) (.inl h3)))
    | none =>
      have o : Op P.A (fstart P t.s e).st (commitB (fstart P t.s e).st c) := .commit hcm hrd hnr
      have qo := exi_op i b1 q o
      have ro := raw_op hP i o
      obtain ⟨a, ha, r, hr, rfl, hrb, b, hb, hab, hov, hst⟩ := hx
      have hbc : b.id ≠ c.id := by
        intro hbc
        obtain rfl := eq_of_id i.inv.base.ids hb hcm hbc
        have := nearest_none_iff.1 hnr a ha
        rw [earlier_iff.2 ⟨hab, hov⟩] at this; cases this
      have hbk : b ∈ (commitB (fstart P t.s e).st c).bs := mem_commitB.2 ⟨hb, hbc⟩
      simp only
      by_cases hac : a.id = c.id
      · -- the run is committed, and `b` has evaluated the expression again
        obtain rfl := eq_of_id i.inv.base.ids ha hcm hac
        have ho : r.out.isSome = true := by
          simp only [ready, List.all_eq_true] at hrd; exact hrd r hr
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ho
        have hag : Again (revalAll P.A (commitB (fstart P t.s e).st a)) r.rid.expr :=
          again_revalAll (s := { fstart P t.s e with st := commitB (fstart P t.s e).st a }) hs ro (fun b hb => qo.nb b (.inl hb)) hsg ⟨b, hbk, hst⟩
        refine .inr (.inr (.inr (mem_mark.2 (.inr (mem_cmNow.2 ⟨r.rid.expr, (i.inv.base.act a ha r hr).1, hsg, hag,
          ⟨r.rid, r.req, v, r.deps⟩, ?_, rfl⟩)))))
        show commitShown (fstart P t.s e).st a r.rid.expr = _
        simp [commitShown, ownRun_of_nodup (i.inv.base.nd a ha) hr, hv]
      · rcases conf_reval (s := { fstart P t.s e with st := commitB (fstart P t.s e).st c }) hs ro (bi_op (raw_of i) b1 o)
          (fun b hb => qo.nb b (.inl hb)) hsg ⟨a, mem_commitB.2 ⟨ha, hac⟩, r, hr, rfl, hrb, b, hbk, hab, hov, hst⟩ with h4 | h4
        · exact .inl h4
        · exact .inr (ab_mark h4)
  · exact .inl hx

/-- **The runs that a new evaluation includes in its view are aborted in the same flush**
  (async.abort.rerun, "also when the replaced run belongs to an earlier batch that is included in the view
  of the batch"). If the evaluations that an input starts include one of the open batch `b`, and an earlier
  open batch that is included in the view of `b` has the run `x` of the same expression, the signal of `x`
  is aborted at the end of the input, whatever the settlement of the input merges and commits. -/
theorem included_aborts {P : Comp V} (hP : P.WF) (hs : SigSync P) {t : TSt V} (h : TReach P t) (e : FEvent V) {x : Rid}
    (hsg : P.A.sig x.expr = true) (hx : Conf (fstart P t.s e).st x) : Ab (tstep P t e) x := by
  have hend : Conf (tstep P t e).s.st x ∨ Ab (tstep P t e) x := by
    refine conf_tstab hP hs hsg _ (.first e h) ?_
    exact conf_first hP hs h e hsg hx
  rcases hend with h1 | h1
  · exfalso
    have hr := treach_freach (TReach.step e h)
    obtain ⟨b, hb, a, ha, hc⟩ := conf_conflict (freach_inv hP hr).inv hsg h1
    rw [findConflict_none (freach_noReady hP hr).1 b hb a ha] at hc; cases hc
  · exact h1

/-! ## async.abort.fork-commit -/

/-- **`commit()` aborts the committed evaluations that the evaluations of the fork replace**
  (async.abort.fork-commit). For every component, every reachable state and every fork `f` that has
  evaluated an expression that calls `getAbortSignal()` (the run `y`): when `commit()` returns, the signal of
  the committed evaluation of the expression, the one whose value the real world held, is aborted. -/
theorem commit_aborts_committed {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) {n : Nat} {f : Batch V}
    (hf : Pkg08Async03.findFork t.s n = some f) {y : Run V} (hy : y ∈ f.runs) (hsg : P.A.sig y.rid.expr = true) {x : Rid}
    (hj : x.expr = y.rid.expr) (hx : Cmt t.s.st x) : Ab (tstep P t (.commitFork n)) x := by
  obtain ⟨c, hc, he⟩ := hx
  have h1 : AbS (fpre P t.s (.commitFork n)) t.cm x := by
    simp only [fpre, hf]
    refine .inr (.inl (List.mem_append_right _ (List.mem_filterMap.2 ⟨y, hy, ?_⟩)))
    rw [ite_eq_left hsg, ← hj, hc]; exact congrArg some he
  have h2 : Ab (mark P (fstart P t.s (.commitFork n)) t.cm) x := ab_mark (ab_follow h1)
  exact ab_later hP ((TLater.step .refl (.first _ h)).trans (tstab_later _ (.first _ h))) h2

/-- **`commit()` aborts the other evaluations in the view of the batch that has the evaluation of the fork**
  (async.abort.fork-commit). For every component and every reachable state: if, when `commit()` returns, an
  open batch `b` has the run `y` (the fork's own batch, or the one into which it was merged), the signal of
  every other evaluation of the expression in the view of `b` is aborted, whichever batch started it. If no
  open batch has `y`, it has been committed, and `commit_aborts_committed` applies, or replaced. -/
theorem commit_aborts_view {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) {n : Nat} {x : Rid} (hx : Evl t.s x)
    (hsg : P.A.sig x.expr = true) {b : Batch V} (hb : b ∈ (tstep P t (.commitFork n)).s.st.bs) {y : Run V} (hy : y ∈ b.runs)
    (hyb : y.blk = false) (hj : y.rid.expr = x.expr) (hyx : y.rid ≠ x) (hv : InViewOf (tstep P t (.commitFork n)).s.st b x) :
    Ab (tstep P t (.commitFork n)) x :=
  rerun_aborts hP (treach_loop h) hx hsg
    ((TLater.step (.step .refl (.start _ h)) (.first _ h)).trans (tstab_later _ (.first _ h))) (.step _ h) hb hy hyb hj hyx hv

/-- **`commit()` aborts the evaluations that the evaluations of the fork replace** (async.abort.fork-commit).
  For every reachable state and every fork `f` that has evaluated an expression that calls
  `getAbortSignal()` (the run `y`): when `commit()` returns, the signals of the evaluations of the same
  expression in the view of `f` are aborted: that of the committed evaluation, and those of the runs of the
  earlier open batches that are included in the view of `f`. -/
theorem commit_aborts {P : Comp V} (hP : P.WF) (hs : SigSync P) {t : TSt V} (h : TReach P t) {n : Nat} {f : Batch V}
    (hf : Pkg08Async03.findFork t.s n = some f) {y : Run V} (hy : y ∈ f.runs) (hsg : P.A.sig y.rid.expr = true) {x : Rid}
    (hj : x.expr = y.rid.expr)
    (hx : Cmt t.s.st x ∨ ∃ a ∈ t.s.st.bs, a.id < f.id ∧ Overlap a f ∧ ∃ r ∈ a.runs, r.rid = x ∧ r.blk = false) :
    Ab (tstep P t (.commitFork n)) x := by
  have i := freach_inv hP (treach_freach h)
  have q := exi_loop hP hs (treach_loop h)
  obtain ⟨hfm, _⟩ := findFork_spec hf
  have hsx : P.A.sig x.expr = true := by rw [hj]; exact hsg
  have hpre : fpre P t.s (.commitFork n) = { t.s with
      st := { t.s.st with bs := Pkg08Async03.insertB f t.s.st.bs, hist := t.s.st.hist ++ f.ws },
      forks := t.s.forks.filter (fun g => decide (g.id ≠ n)),
      flog := t.s.flog ++ f.runs.filterMap (fun r => if P.A.sig r.rid.expr then (t.s.st.shown r.rid.expr).map (·.rid) else none) } := by
    simp only [fpre, hf]
  rcases hx with hx | ⟨a, ha, hlt, hov, r, hr, he, hb⟩
  · exact commit_aborts_committed hP h hf hy hsg hj hx
  · have hcf : Conf (fpre P t.s (.commitFork n)).st x := by
      rw [hpre]
      refine ⟨a, mem_insertB' ha (Nat.ne_of_lt hlt), r, hr, he, hb, f, mem_insertB_self, hlt, hov, ?_⟩
      exact startedIn_iff.2 ⟨y, hy, hj.symm, q.nb f (.inr hfm) y hy hsg⟩
    have qp := exi_fpre i (bi_loop hP (treach_loop h)) q (.commitFork n)
    rcases conf_reval hs (fpre_raw i (.commitFork n)) (bi_fpre i (bi_loop hP (treach_loop h)) (.commitFork n))
        (fun b hb => qp.nb b (.inl hb)) hsx hcf with h1 | h1
    · exact included_aborts hP hs h _ hsx h1
    · exact ab_later hP ((TLater.step .refl (.first _ h)).trans (tstab_later _ (.first _ h))) (ab_mark h1)

/-! ## async.abort.fork-speculative -/

/-- The id `n` was given to a batch that is neither open nor committed: a fork, or a discarded one. -/
structure Never (st : St V) (n : Nat) : Prop where
  pos : 0 < n
  lt : n < st.clock
  cmt : ¬ Cmtd st n
  ids : ∀ b ∈ st.bs, n ∉ b.ids

theorem never_old {st : St V} {x : Rid} (h : Never st x.bid) (ho : Old st x) : False := by
  rcases ho with ho | ho | ⟨b, hb, ho⟩
  · have := h.pos; omega
  · exact h.cmt ho
  · exact h.ids b hb ho

theorem never_sub {st st' : St V} (s : Sub st st') {n : Nat} (h : Never st n) : Never st' n := by
  refine ⟨h.pos, by rw [s.1]; exact h.lt, fun hc => ?_, fun b hb hi => ?_⟩
  · rcases s.2.2 n hc with h1 | ⟨b, hb, h1⟩
    · exact h.cmt h1
    · exact h.ids b hb h1
  · obtain ⟨b', hb', h1⟩ := s.2.1 b hb n hi
    exact h.ids b' hb' h1

theorem never_fork {A : App V} {st : St V} {f : Batch V} (k : FkInv A st f) : Never st f.id := ⟨k.pos, k.lt, k.cmt, k.open'⟩

theorem never_fpre {P : Comp V} {s : Pkg08Async03.FSt V} {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) {n : Nat} (h : Never s.st n) :
    Never (fpre P s e).st n := by
  cases e with
  | input e =>
    have hc : ¬ Cmtd (pre s.st e) n := fun hc => h.cmt (cmtd_pre _ hc)
    cases e with
    | update t ws =>
      refine ⟨h.pos, ?_, hc, fun b hb hi => ?_⟩
      · have := h.lt; simp only [fpre, pre]; split
        · simp only [addBatch]; omega
        · exact this
      · simp only [fpre, pre] at hb
        split at hb
        · simp only [addBatch, List.mem_append, List.mem_singleton] at hb
          rcases hb with hb | rfl
          · exact h.ids b hb hi
          · simp only [newBatch, List.mem_singleton] at hi; have := h.lt; omega
        · exact h.ids b hb hi
    | resolve r v =>
      refine ⟨h.pos, ?_, hc, fun b hb hi => ?_⟩
      · simp only [fpre, pre]; split <;> exact h.lt
      · obtain ⟨b0, hb0, he⟩ := pre_resolve_ids r v b hb
        exact h.ids b0 hb0 (he ▸ hi)
  | fork t ws =>
    simp only [fpre]; split
    · exact ⟨h.pos, by have := h.lt; simp only; omega, h.cmt, h.ids⟩
    · exact h
  | commitFork t => exact absurd rfl (he t)
  | discard t => simp only [fpre]; split <;> exact h

/-- `fork(fn)` with a function that writes nothing: such a fork evaluates nothing (`blank_idle`). -/
def blank : FEvent V → FEvent V
  | .fork n _ => .fork n []
  | e => e

theorem fpre_blank {P : Comp V} {s u : Pkg08Async03.FSt V} {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) (h : s.st = u.st) :
    (fpre P s e).st = (fpre P u (blank e)).st := by
  cases e with
  | input e => cases e <;> simp only [blank, fpre, h]
  | fork t ws => simp only [blank, fpre, h]; split <;> simp only [h]
  | commitFork t => exact absurd rfl (he t)
  | discard t =>
    simp only [blank, fpre]
    split <;> split <;> exact h

theorem ffirst_plain {P : Comp V} {s : Pkg08Async03.FSt V} {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) : ffirst P s e = fstart P s e := by
  cases e with
  | commitFork t => exact absurd rfl (he t)
  | _ => rfl

theorem blank_plain {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) : ∀ n, blank e ≠ .commitFork n := by
  intro n h
  cases e with
  | commitFork t => exact he t rfl
  | _ => cases h

theorem tstab_same {P : Comp V} : ∀ (n : Nat) {t u : TSt V}, t.s.st = u.s.st → t.cm = u.cm →
    (tstab P n t).s.st = (tstab P n u).s.st ∧ (tstab P n t).cm = (tstab P n u).cm
  | 0, _, _, h1, h2 => ⟨h1, h2⟩
  | n + 1, t, u, h1, h2 => by
    simp only [tstab, fadvance, h1]
    cases advance P.A u.s.st with
    | none => exact ⟨h1, h2⟩
    | some st' => exact tstab_same n rfl (by simp only [mark, h2]; rfl)

/-- The open batches, the committed state and the signals of the evaluations outside forks do not depend on
  what the functions of the forks write. -/
theorem tstep_same {P : Comp V} {t u : TSt V} (h1 : t.s.st = u.s.st) (h2 : t.cm = u.cm) {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) :
    (tstep P t e).s.st = (tstep P u (blank e)).s.st ∧ (tstep P t e).cm = (tstep P u (blank e)).cm := by
  have hst : (fstart P t.s e).st = (fstart P u.s (blank e)).st := by
    show revalAll P.A _ = revalAll P.A _
    rw [fpre_blank he h1]
  have hm : (mark P (fstart P t.s e) t.cm).cm = (mark P (fstart P u.s (blank e)) u.cm).cm := by
    simp only [mark, hst, h2]
  unfold tstep
  simp only
  rw [ffirst_plain he, ffirst_plain (blank_plain he), mark_mark, mark_mark]
  have hme : measure P.A (mark P (fstart P t.s e) t.cm).s.st = measure P.A (mark P (fstart P u.s (blank e)) u.cm).s.st := by
    show measure P.A (fstart P t.s e).st = _; rw [hst]; rfl
  rw [hme]
  exact tstab_same _ hst hm

/-- What an input that is not `commit()` aborts through the forks: only evaluations of forks. -/
theorem flog_tstep {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) :
    (∀ x ∈ (tstep P t e).s.flog, x ∈ t.s.flog ∨ Never (tstep P t e).s.st x.bid) ∧
      ∀ n, Never t.s.st n → Never (tstep P t e).s.st n := by
  have i := freach_inv hP (treach_freach h)
  have hstab : ∀ (n : Nat) {u : TSt V}, FInv P u.s →
      (∀ x ∈ (tstab P n u).s.flog, x ∈ u.s.flog ∨ Never (tstab P n u).s.st x.bid) ∧
        ∀ m, Never u.s.st m → Never (tstab P n u).s.st m := by
    intro n
    induction n with
    | zero => intro u _; exact ⟨fun x hx => .inl hx, fun _ h => h⟩
    | succ n ih =>
      intro u iu
      simp only [tstab]
      split
      · exact ⟨fun x hx => .inl hx, fun _ h => h⟩
      · rename_i s' hadv
        have is' := fadvance_inv hP iu hadv
        obtain ⟨s0, o, hs⟩ := fadvance_cases hadv
        obtain ⟨g1, g2⟩ := ih (u := mark P s' u.cm) is'
        have hsub : Sub u.s.st s'.st := by rw [hs]; exact (sub_op o).trans (sub_revalAll P.A s0)
        refine ⟨fun x hx => ?_, fun m hm => g2 m (never_sub hsub hm)⟩
        rcases g1 x hx with h1 | h1
        · change x ∈ s'.flog at h1
          have h1' : x ∈ (follow P { u.s with st := s0 } (revalAll P.A s0)).flog := by rw [hs] at h1; exact h1
          rcases (mem_follow_flog (P := P) (s := { u.s with st := s0 })).1 h1' with h2 | ⟨f, hf, hb, _⟩
          · exact .inl h2
          · exact .inr (g2 _ (never_sub hsub (hb ▸ never_fork (iu.forks f hf).1)))
        · exact .inr h1
  have hst : (∀ x ∈ (fstart P t.s e).flog, x ∈ t.s.flog ∨ Never (fstart P t.s e).st x.bid) ∧
      ∀ n, Never t.s.st n → Never (fstart P t.s e).st n := by
    have r := fpre_raw i e
    have hsub : Sub (fpre P t.s e).st (fstart P t.s e).st := sub_revalAll P.A _
    refine ⟨fun x hx => ?_, fun n hn => never_sub hsub (never_fpre he hn)⟩
    rcases mem_follow_flog.1 hx with h1 | ⟨f, hf, hb, _⟩
    · cases e with
      | input e => cases e <;> exact .inl h1
      | fork n ws => simp only [fpre] at h1; split at h1 <;> exact .inl h1
      | commitFork n => exact absurd rfl (he n)
      | discard n =>
        have hnv : ∀ {m}, Never t.s.st m → Never (fstart P t.s (.discard n)).st m := fun hn => never_sub hsub (never_fpre he hn)
        simp only [fpre] at h1
        split at h1
        · rename_i f hff
          have hfm := (findFork_spec hff).1
          rcases List.mem_append.1 h1 with h1 | h1
          · exact .inl h1
          · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h1
            have k := (i.forks f hfm).1
            exact .inr (hnv ((k.own y (List.mem_filter.1 hy).1).1 ▸ never_fork k))
        · exact .inl h1
    · exact .inr (never_sub hsub (hb ▸ never_fork (r.fk f hf)))
  obtain ⟨g1, g2⟩ := hstab (measure P.A (fstart P t.s e).st) (u := mark P (fstart P t.s e) t.cm) (fstart_inv hP i e)
  have hts : tstep P t e = tstab P (measure P.A (fstart P t.s e).st) (mark P (fstart P t.s e) t.cm) := by
    unfold tstep; simp only; rw [ffirst_plain he, mark_mark]; rfl
  rw [hts]
  refine ⟨fun x hx => ?_, fun n hn => g2 n (hst.2 n hn)⟩
  rcases g1 x hx with h1 | h1
  · rcases hst.1 x h1 with h2 | h2
    · exact .inl h2
    · exact .inr (g2 _ h2)
  · exact .inr h1

theorem texec_same {P : Comp V} : ∀ (es : List (FEvent V)) {t u : TSt V}, (∀ e ∈ es, ∀ n, e ≠ .commitFork n) → t.s.st = u.s.st →
    t.cm = u.cm → (texec P t es).s.st = (texec P u (es.map blank)).s.st ∧ (texec P t es).cm = (texec P u (es.map blank)).cm
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | e :: es, _, _, he, h1, h2 => by
    obtain ⟨g1, g2⟩ := tstep_same (P := P) h1 h2 (he e (by simp))
    exact texec_same es (fun e' h' => he e' (List.mem_cons_of_mem _ h')) g1 g2

theorem flog_texec {P : Comp V} (hP : P.WF) : ∀ (es : List (FEvent V)) {t : TSt V}, TReach P t → (∀ e ∈ es, ∀ n, e ≠ .commitFork n) →
    (∀ x ∈ (texec P t es).s.flog, x ∈ t.s.flog ∨ Never (texec P t es).s.st x.bid) ∧
      ∀ n, Never t.s.st n → Never (texec P t es).s.st n
  | [], _, _, _ => ⟨fun x hx => .inl hx, fun _ h => h⟩
  | e :: es, t, h, he => by
    obtain ⟨g1, g2⟩ := flog_tstep hP h (he e (by simp))
    obtain ⟨g3, g4⟩ := flog_texec hP es (.step e h) (fun e' h' => he e' (List.mem_cons_of_mem _ h'))
    refine ⟨fun x hx => ?_, fun n hn => g4 n (g2 n hn)⟩
    rcases g3 x hx with h1 | h1
    · exact (g1 x h1).imp (fun h => h) (g4 _)
    · exact .inr h1

/-- **Forks do not abort the signals of the real world** (async.abort.fork-speculative). Take any inputs
  without a `commit()` of a fork: updates, settlements, calls of `fork()` and `discard()`. The signal of an
  evaluation outside forks (`Old`: of content that did not show yet, or of a batch that is open or
  committed) is aborted at the end if and only if it is when the functions of all the forks write nothing,
  so that the forks evaluate nothing (`blank_idle`). -/
theorem speculative {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) {es : List (FEvent V)}
    (he : ∀ e ∈ es, ∀ n, e ≠ .commitFork n) {x : Rid} (hx : Old (texec P t es).s.st x) :
    Ab (texec P t es) x ↔ Ab (texec P t (es.map blank)) x := by
  obtain ⟨h1, h2⟩ := texec_same (P := P) es he (t := t) (u := t) rfl rfl
  have he' : ∀ e ∈ es.map (blank (V := V)), ∀ n, e ≠ .commitFork n := by
    intro e hm
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 hm
    exact blank_plain (he e0 h0)
  constructor
  · rintro (h3 | h3 | h3)
    · exact .inl (h1 ▸ h3)
    · rcases (flog_texec hP es h he).1 x h3 with h4 | h4
      · exact ab_later hP (texec_later _ h) (.inr (.inl h4))
      · exact absurd hx (never_old h4)
    · exact .inr (.inr (h2 ▸ h3))
  · rintro (h3 | h3 | h3)
    · exact .inl (h1 ▸ h3)
    · rcases (flog_texec hP _ h he').1 x h3 with h4 | h4
      · exact ab_later hP (texec_later _ h) (.inr (.inl h4))
      · exact absurd hx (never_old (h1 ▸ h4))
    · exact .inr (.inr (h2 ▸ h3))

/-- The forks of a program whose fork functions write nothing evaluate nothing. -/
theorem blank_idle {P : Comp V} (hP : P.WF) (es : List (FEvent V)) :
    ∀ f ∈ (texec P (tinit P) (es.map blank)).s.forks, f.ws = [] ∧ f.runs = [] := by
  have hws : ∀ (es : List (FEvent V)) {t : TSt V}, (∀ f ∈ t.s.forks, f.ws = []) → ∀ f ∈ (texec P t (es.map blank)).s.forks, f.ws = [] := by
    intro es
    have hfol : ∀ {s : Pkg08Async03.FSt V} (st' : St V), (∀ f ∈ s.forks, f.ws = []) → ∀ f ∈ (follow P s st').forks, f.ws = [] := by
      intro s st' h f hf
      obtain ⟨g, hg, rfl⟩ := follow_mem.1 hf
      rw [(revalB_skel P.A st' g).2.2]; exact h g hg
    have hstab : ∀ (n : Nat) {t : TSt V}, (∀ f ∈ t.s.forks, f.ws = []) → ∀ f ∈ (tstab P n t).s.forks, f.ws = [] := by
      intro n
      induction n with
      | zero => intro t h; exact h
      | succ n ih =>
        intro t h
        simp only [tstab]
        split
        · exact h
        · rename_i s' he
          refine ih (t := mark P s' t.cm) ?_
          show ∀ f ∈ s'.forks, _
          rw [(fadvance_st he).2]; exact hfol _ h
    induction es with
    | nil => intro t h; exact h
    | cons e es ih =>
      intro t h
      refine ih (t := tstep P t (blank e)) (hstab _ (t := mark P _ _) ?_)
      have hp : ∀ f ∈ (fpre P t.s (blank e)).forks, f.ws = [] := by
        cases e with
        | input e =>
          cases e with
          | update n ws => exact h
          | resolve r v =>
            intro f hf
            obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
            exact h g hg
        | fork n ws =>
          simp only [blank, fpre]
          split
          · intro f hf
            rcases List.mem_append.1 hf with hf | hf
            · exact h f hf
            · rw [List.mem_singleton.1 hf]; rfl
          · exact h
        | commitFork n =>
          simp only [blank, fpre]; split
          · exact fun f hf => h f (List.mem_filter.1 hf).1
          · exact h
        | discard n =>
          simp only [blank, fpre]; split
          · exact fun f hf => h f (List.mem_filter.1 hf).1
          · exact h
      show ∀ f ∈ (ffirst P t.s (blank e)).forks, _
      unfold ffirst
      split
      · exact hfol _ (hfol _ hp)
      · exact hfol _ hp
  intro f hf
  have h0 : ∀ f ∈ (tinit P).s.forks, f.ws = [] := by
    rw [tinit_s]
    have hf : (Pkg08Async03.finit P).forks = [] := by
      have : ∀ (n : Nat) (s : Pkg08Async03.FSt V), s.forks = [] → (fstab P n s).forks = [] := by
        intro n
        induction n with
        | zero => intro s h; exact h
        | succ n ih =>
          intro s h
          simp only [fstab]
          split
          · exact h
          · rename_i s' he
            apply ih; rw [(fadvance_st he).2, follow_forks, h]; rfl
      exact this _ _ rfl
    rw [hf]; simp
  have h1 := hws es h0 f hf
  exact ⟨h1, ((freach_inv hP (treach_freach (texec_reach (es.map blank) .init))).forks f hf).1.empty h1⟩

/-! ## Inputs that change nothing -/

theorem advance_noReady {A : App V} {st : St V} (h : NoReady A st) : advance A st = none := by
  cases he : advance A st with
  | none => rfl
  | some st' =>
    exfalso
    obtain ⟨n1, n2, n3⟩ := h
    rcases advance_noConflict n1 he with ⟨c, hc, hr, _⟩ | ⟨B, hB, _⟩
    · rw [n2 c hc] at hr; cases hr
    · rw [n3 B (readyB_spec hB).1] at hB; cases hB

theorem mark_id {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (h : Mk P s cm) : mark P s cm = ⟨s, cm⟩ := by
  have : (cmNow P.A s.st).filter (fun x => !decide (x ∈ cm)) = [] := by
    rw [List.filter_eq_nil_iff]; intro x hx; simp [h x hx]
  simp only [mark, this, List.append_nil]

theorem tstab_id {P : Comp V} {t : TSt V} (h : NoReady P.A t.s.st) : ∀ n, tstab P n t = t
  | 0 => rfl
  | n + 1 => by simp [tstab, fadvance, advance_noReady h]

/-- An input that changes neither the batches nor the forks before the validation changes nothing. -/
theorem tstep_noop {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) {e : FEvent V} (hp : fpre P t.s e = t.s) : tstep P t e = t := by
  have i := freach_inv hP (treach_freach h)
  have hn := freach_noReady hP (treach_freach h)
  have hfol : follow P t.s t.s.st = t.s := by
    have h1 : t.s.forks.map (fun f => (f, revalB P.A t.s.st f)) = t.s.forks.map (fun f => (f, f, [])) :=
      List.map_congr_left (fun f hfm => by rw [revalB_same (i.forks f hfm).2])
    have h3 : effs P t.s.st (t.s.eff, t.s.elog) = (t.s.eff, t.s.elog) := effs_id hP i.inv.base i.eff
    have h4 : (t.s.forks.map (fun f => forkAborts f [])).flatten = [] := by simp [forkAborts]
    unfold follow
    simp only [h1, h3, List.map_map, Function.comp_def, List.map_id']
    rw [h4, List.append_nil]
  have hst : fstart P t.s e = t.s := by
    unfold fstart
    rw [hp, Full.revalAll_id i.valid i.validH, hfol]
  have hff : ffirst P t.s e = t.s := by
    unfold ffirst
    cases hc : forkReady (fstart P t.s e) e with
    | none => exact hst
    | some c =>
      obtain ⟨h1, h2, _⟩ := forkReady_spec hc
      rw [hst] at h1
      rw [hn.2.1 c h1] at h2; cases h2
  unfold tstep
  simp only
  have hm : mark P t.s t.cm = t := mark_id (mk_loop (treach_loop h))
  rw [hff, hst, hm, hm, tstab_id hn]

/-- **The call of `fork()` aborts no signal** (async.abort.fork-speculative): for every reachable state and
  all writes of the function, the runs of the new fork replace nothing outside it. The state outside the
  fork, including the runs of the open batches, is unchanged. -/
theorem fork_aborts_nothing {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (n : Nat) (ws : List (Nat × V)) :
    (∀ x, x.bid ≠ n → (Ab (tstep P t (.fork n ws)) x ↔ Ab t x)) ∧ (tstep P t (.fork n ws)).cm = t.cm ∧
      (tstep P t (.fork n ws)).s.st = { t.s.st with clock := if t.s.st.clock ≤ n then n + 1 else t.s.st.clock } := by
  by_cases hn : t.s.st.clock ≤ n
  · have i := freach_inv hP (treach_freach h)
    have hnr := freach_noReady hP (treach_freach h)
    have hp : fpre P t.s (.fork n ws) = { t.s with st := { t.s.st with clock := n + 1 }, forks := t.s.forks ++ [newBatch n ws] } := by
      simp only [fpre, hn, ↓reduceIte]
    have hv : Valid P.A { t.s.st with clock := n + 1 } := i.valid
    have hvh : ValidH P.A { t.s.st with clock := n + 1 } := i.validH
    have hr' : NoReady P.A { t.s.st with clock := n + 1 } := hnr
    have hst : (fstart P t.s (.fork n ws)).st = { t.s.st with clock := n + 1 } := by
      show revalAll P.A (fpre P t.s (.fork n ws)).st = _
      rw [hp]; exact Full.revalAll_id hv hvh
    have hmk : Mk P (fstart P t.s (.fork n ws)) t.cm := by
      intro x hx; rw [hst] at hx; exact mk_loop (treach_loop h) x hx
    have hts : tstep P t (.fork n ws) = ⟨fstart P t.s (.fork n ws), t.cm⟩ := by
      unfold tstep
      simp only
      rw [ffirst_plain (by intro m h; cases h), mark_mark, mark_id hmk, tstab_id (by rw [hst]; exact hr')]
    refine ⟨fun x hx => ?_, by rw [hts], by rw [hts]; simp only [hn, ↓reduceIte]; exact hst⟩
    rw [hts]
    constructor
    · rintro (h1 | h1 | h1)
      · change _ ∈ (fstart P t.s (.fork n ws)).st.log at h1
        rw [hst] at h1; exact .inl h1
      · rcases mem_follow_flog.1 h1 with h2 | ⟨f, hf, hb, h2⟩
        · rw [hp] at h2; exact .inr (.inl h2)
        · rw [hp] at hf h2
          simp only [List.mem_append, List.mem_singleton] at hf
          rcases hf with hf | rfl
          · have hid : revalB P.A { t.s.st with clock := n + 1 } f = (f, []) := revalB_same (i.forks f hf).2
            have hst' : revalAll P.A { t.s.st with clock := n + 1 } = { t.s.st with clock := n + 1 } := Full.revalAll_id hv hvh
            simp only [hst', hid] at h2; cases h2
          · exact absurd hb hx
      · exact .inr (.inr h1)
    · intro h1
      have := ab_later hP (tstep_later h (.fork n ws)) h1
      rw [hts] at this; exact this
  · have hp : fpre P t.s (.fork n ws) = t.s := by simp only [fpre, hn, ↓reduceIte]
    rw [tstep_noop hP h hp]
    exact ⟨fun _ _ => Iff.rfl, rfl, by simp only [hn, ↓reduceIte]⟩

end SvelteAsync.Full.Pkg08Async05
