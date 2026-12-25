/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the signals of `getAbortSignal()` across batches and
  forks (sec-getabortsignal).

  * async.abort.rerun: `aborted_iff` (aborted exactly when replaced), `rerun_aborts`,
    `included_aborts` (the evaluations in the view of the batch, including those of earlier batches, by the
    end of the flush), `abort_cause` (nothing else aborts a signal), `not_included_kept`;
  * async.abort.fork-speculative: `fork_aborts_nothing`, `speculative`;
  * async.abort.fork-commit: `commit_aborts`.
-/
import SvelteAsync.Pkg08Async05Sig

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Operations -/

/-- One operation of the machine: an input with the validation that follows it (`start`), CommitBatch for a
  committed fork (`first`), or a step of settlement (`next`) (sec-commitbatch, sec-settlerun step 5). -/
inductive TOp (P : Comp V) : TSt V → TSt V → Prop where
  | start {t : TSt V} (e : FEvent V) : TReach P t → TOp P t (mark P (fstart P t.s e) t.cm)
  | first {t : TSt V} (e : FEvent V) : TReach P t →
      TOp P (mark P (fstart P t.s e) t.cm) (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm)
  | next {t : TSt V} {s' : Pkg08Async03.FSt V} : TLoop P t → fadvance P t.s = some s' → TOp P t (mark P s' t.cm)

/-- `t'` is reached from `t` by operations. -/
inductive TLater (P : Comp V) (t : TSt V) : TSt V → Prop where
  | refl : TLater P t t
  | step {t' t'' : TSt V} : TLater P t t' → TOp P t' t'' → TLater P t t''

theorem TLater.trans {P : Comp V} {a b c : TSt V} (h1 : TLater P a b) (h2 : TLater P b c) : TLater P a c := by
  induction h2 with
  | refl => exact h1
  | step _ o ih => exact .step ih o

theorem top_loop {P : Comp V} {t t' : TSt V} (o : TOp P t t') : TLoop P t ∧ TLoop P t' := by
  cases o with
  | start e h => exact ⟨treach_loop h, .start e h⟩
  | first e h => exact ⟨.start e h, .first e h⟩
  | next h he => exact ⟨h, .next h he⟩

theorem tlater_loop {P : Comp V} {t t' : TSt V} (h : TLoop P t) (l : TLater P t t') : TLoop P t' := by
  cases l with
  | refl => exact h
  | step _ o => exact (top_loop o).2

theorem tstab_later {P : Comp V} : ∀ (n : Nat) {t : TSt V}, TLoop P t → TLater P t (tstab P n t)
  | 0, _, _ => .refl
  | n + 1, t, h => by
    simp only [tstab]
    split
    · exact .refl
    · rename_i s' he
      exact (TLater.step .refl (.next h he)).trans (tstab_later n (.next h he))

/-- An input is made of operations. -/
theorem tstep_later {P : Comp V} {t : TSt V} (h : TReach P t) (e : FEvent V) : TLater P t (tstep P t e) :=
  (TLater.step (.step .refl (.start e h)) (.first e h)).trans (tstab_later _ (.first e h))

/-- Run a list of inputs. -/
def texec (P : Comp V) (t : TSt V) (es : List (FEvent V)) : TSt V := es.foldl (tstep P) t

theorem texec_reach {P : Comp V} : ∀ (es : List (FEvent V)) {t : TSt V}, TReach P t → TReach P (texec P t es)
  | [], _, h => h
  | e :: es, _, h => texec_reach es (.step e h)

theorem texec_later {P : Comp V} : ∀ (es : List (FEvent V)) {t : TSt V}, TReach P t → TLater P t (texec P t es)
  | [], _, _ => .refl
  | e :: es, _, h => (tstep_later h e).trans (texec_later es (.step e h))

/-- The state before the validation of an operation. -/
theorem top_cases {P : Comp V} (hP : P.WF) {t t' : TSt V} (o : TOp P t t') :
    t' = t ∨ ∃ sp, t' = mark P (follow P sp (revalAll P.A sp.st)) t.cm ∧ Raw P sp ∧ BI P sp t.cm ∧
      ((∃ e, sp = fpre P t.s e) ∨ ∃ s0, Op P.A t.s.st s0 ∧ sp = { t.s with st := s0 }) := by
  have hop : ∀ {t : TSt V}, TLoop P t → ∀ {s0}, Op P.A t.s.st s0 → ∃ sp : Pkg08Async03.FSt V,
      mark P (follow P t.s (revalAll P.A s0)) t.cm = mark P (follow P sp (revalAll P.A sp.st)) t.cm ∧ Raw P sp ∧ BI P sp t.cm ∧
      ((∃ e, sp = fpre P t.s e) ∨ ∃ s0, Op P.A t.s.st s0 ∧ sp = { t.s with st := s0 }) := by
    intro t h s0 o
    have i := floop_inv hP (tloop_floop h)
    exact ⟨{ t.s with st := s0 }, rfl, raw_op hP i o, bi_op (raw_of i) (bi_loop hP h) o, .inr ⟨s0, o, rfl⟩⟩
  cases o with
  | start e h =>
    have i := freach_inv hP (treach_freach h)
    exact .inr ⟨fpre P t.s e, rfl, fpre_raw i e, bi_fpre i (bi_loop hP (treach_loop h)) e, .inl ⟨e, rfl⟩⟩
  | @first t0 e h =>
    rcases ffirst_cases (P := P) t0.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact .inr (hop (.start e h) o)
    · rw [he, mark_mark]; exact .inl rfl
  | next h he =>
    obtain ⟨s0, o, hs⟩ := fadvance_cases he
    subst hs
    exact .inr (hop h o)

/-! ## An evaluation stays, or is aborted -/

/-- `x` is a started run or a committed evaluation. -/
def Held (s : Pkg08Async03.FSt V) (x : Rid) : Prop := Evl s x ∨ Cmt s.st x

theorem held_follow {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm) {x : Rid}
    (hsg : P.A.sig x.expr = true) (hx : Held s x) :
    Held (follow P s (revalAll P.A s.st)) x ∨ AbS (follow P s (revalAll P.A s.st)) cm x := by
  rcases hx with ⟨r, rfl, hb, hr⟩ | hx
  · have hcur : ∀ hc : Cur s.st r, Held (follow P s (revalAll P.A s.st)) r.rid ∨ AbS (follow P s (revalAll P.A s.st)) cm r.rid := by
      intro hc
      rcases cur_revalAll i.inv.base h.ainv hc hb hsg with (h1 | h1) | h1
      · exact .inl (.inl ⟨r, rfl, hb, .inl h1⟩)
      · exact .inl (.inl ⟨r, rfl, hb, .inr (.inr h1)⟩)
      · exact .inr (.inl h1)
    rcases hr with h1 | ⟨f, hf, h1⟩ | h1
    · exact hcur (.inl h1)
    · have k := i.fk f hf
      have k' : FkInv P.A (revalAll P.A s.st) f := fk_sub k (sub_revalAll P.A s.st) (fun _ h => h)
      rcases (rb_fork k').live r h1 hb hsg with h2 | h2
      · exact .inl (.inl ⟨r, rfl, hb, .inr (.inl ⟨_, follow_mem.2 ⟨f, hf, rfl⟩, h2⟩)⟩)
      · exact .inr (.inr (.inl (mem_follow_flog.2 (.inr ⟨f, hf, (k.own r h1).1, h2⟩))))
    · exact hcur (.inr h1)
  · exact .inl (.inr hx)

theorem ownRun_get {rs : List (Run V)} (hn : (rs.map (·.rid.expr)).Nodup) {r : Run V} (h : r ∈ rs) {j : Nat} (hj : r.rid.expr = j) :
    ownRun rs j = some r := by rw [← hj]; exact ownRun_of_nodup hn h

theorem held_op {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm) (m : Mk P s cm)
    {s0 : St V} (o : Op P.A s.st s0) {x : Rid} (hsg : P.A.sig x.expr = true) (hx : Held s x) :
    Held { s with st := s0 } x ∨ AbS { s with st := s0 } cm x := by
  have hB := i.inv.base
  have hfk : ∀ {r : Run V}, r.blk = false → (∃ f ∈ s.forks, r ∈ f.runs) → Held { s with st := s0 } r.rid :=
    fun hb hf => .inl ⟨_, rfl, hb, .inr (.inl hf)⟩
  cases o with
  | @merge a c ha hc he =>
    rcases hx with ⟨r, rfl, hb, hr⟩ | hx
    · have hcur : Cur s.st r → Held { s with st := mergeSt P.A s.st a c } r.rid ∨ AbS { s with st := mergeSt P.A s.st a c } cm r.rid := by
        intro hc'
        rcases cur_mergeSt hB ha hc (Nat.ne_of_lt (earlier_iff.1 he).1) hc' hb hsg with (h1 | h1) | h1
        · exact .inl (.inl ⟨r, rfl, hb, .inl h1⟩)
        · exact .inl (.inl ⟨r, rfl, hb, .inr (.inr h1)⟩)
        · exact .inr (.inl h1)
      rcases hr with h1 | h1 | h1
      · exact hcur (.inl h1)
      · exact .inl (hfk hb h1)
      · exact hcur (.inr h1)
    · exact .inl (.inr hx)
  | @commit c hc hrd hn =>
    rcases hx with ⟨r, rfl, hb, hr⟩ | ⟨y, hy, rfl⟩
    · rcases hr with ⟨b, hbm, h1⟩ | h1 | h1
      · by_cases hbc : b.id = c.id
        · obtain rfl := eq_of_id hB.ids hbm hc hbc
          have ho : r.out.isSome = true := by
            simp only [ready, List.all_eq_true] at hrd; exact hrd r h1
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ho
          refine .inl (.inr ⟨⟨r.rid, r.req, v, r.deps⟩, ?_, rfl⟩)
          show commitShown s.st b r.rid.expr = _
          simp [commitShown, ownRun_of_nodup (hB.nd b hc) h1, hv]
        · exact .inl (.inl ⟨r, rfl, hb, .inl ⟨b, mem_commitB.2 ⟨hbm, hbc⟩, h1⟩⟩)
      · exact .inl (hfk hb h1)
      · exact .inl (.inl ⟨r, rfl, hb, .inr (.inr h1)⟩)
    · by_cases hst : startedIn c.runs y.rid.expr = true
      · obtain ⟨hj, _⟩ := hB.shownWF _ y hy
        exact .inr (.inr (.inr (m _ (mem_cmNow.2 ⟨_, hj, hsg, ⟨c, hc, hst⟩, y, hy, rfl⟩))))
      · refine .inl (.inr ⟨y, ?_, rfl⟩)
        show commitShown s.st c y.rid.expr = _
        have hrn : ownRun c.runs y.rid.expr = none := by
          cases hr : ownRun c.runs y.rid.expr with
          | none => rfl
          | some r =>
            exfalso
            obtain ⟨h1, h2⟩ := ownRun_mem hr
            refine hst (startedIn_iff.2 ⟨r, h1, h2, ?_⟩)
            have ho : r.out.isSome = true := by
              simp only [ready, List.all_eq_true] at hrd; exact hrd r h1
            cases hb : r.blk with
            | false => rfl
            | true => rw [(hB.runs c hc r h1).1 hb] at ho; cases ho
        simp only [commitShown, hrn]; exact hy
  | @reveal B hrB =>
    obtain ⟨_, _, hnB, _, hall⟩ := readyB_spec hrB
    rcases hx with ⟨r, rfl, hb, hr⟩ | ⟨y, hy, rfl⟩
    · rcases hr with h1 | h1 | h1
      · exact .inl (.inl ⟨r, rfl, hb, .inl h1⟩)
      · exact .inl (hfk hb h1)
      · by_cases hpb : P.A.pb r.rid.expr = B
        · obtain ⟨r', hr', ho⟩ := hall _ (hB.hact r h1).1 hpb
          have hown := ownRun_of_nodup hB.hnd h1
          rw [hown] at hr'; cases hr'
          obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ho
          refine .inl (.inr ⟨⟨r.rid, r.req, v, r.deps⟩, ?_, rfl⟩)
          show revealShown P.A s.st B r.rid.expr = _
          simp [revealShown, hpb, hown, hv]
        · exact .inl (.inl ⟨r, rfl, hb, .inr (.inr (List.mem_filter.2 ⟨h1, by simpa using hpb⟩))⟩)
    · refine .inl (.inr ⟨y, ?_, rfl⟩)
      show revealShown P.A s.st B y.rid.expr = _
      have : P.A.pb y.rid.expr ≠ B := fun he => hnB (he ▸ h.sh _ y hy)
      simp only [revealShown, this, ↓reduceIte]; exact hy

theorem blk_resolve (y : Rid) (v : V) (r : Run V) : (resolveRun y v r).blk = r.blk := by unfold resolveRun; split <;> rfl

theorem held_fpre {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (e : FEvent V) {x : Rid}
    (hsg : P.A.sig x.expr = true) (hx : Held s x) : Held (fpre P s e) x ∨ AbS (fpre P s e) cm x := by
  cases e with
  | input e =>
    left
    rcases hx with ⟨r, rfl, hb, hr⟩ | ⟨c, hc, he⟩
    · cases e with
      | update t ws =>
        rcases hr with ⟨b, hbm, h1⟩ | hr | h1
        · refine .inl ⟨r, rfl, hb, .inl ⟨b, ?_, h1⟩⟩
          simp only [fpre, pre]; split
          · simp [addBatch, hbm]
          · exact hbm
        · exact .inl ⟨r, rfl, hb, .inr (.inl hr)⟩
        · refine .inl ⟨r, rfl, hb, .inr (.inr ?_)⟩
          simp only [fpre, pre]; split <;> exact h1
      | resolve y v =>
        by_cases hp : pendingRid s.st y = true
        · refine .inl ⟨resolveRun y v r, resolveRun_rid _ _ _, by rw [blk_resolve]; exact hb, ?_⟩
          simp only [fpre, pre, hp, ↓reduceIte]
          rcases hr with ⟨b, hbm, h1⟩ | ⟨f, hf, h1⟩ | h1
          · exact .inl ⟨_, List.mem_map_of_mem hbm, List.mem_map_of_mem h1⟩
          · exact .inr (.inl ⟨_, List.mem_map_of_mem hf, List.mem_map_of_mem h1⟩)
          · exact .inr (.inr (List.mem_map_of_mem h1))
        · rcases hr with hr | ⟨f, hf, h1⟩ | hr
          · exact .inl ⟨r, rfl, hb, .inl (by simp only [fpre, pre, hp]; exact hr)⟩
          · exact .inl ⟨resolveRun y v r, resolveRun_rid _ _ _, by rw [blk_resolve]; exact hb,
              .inr (.inl ⟨_, List.mem_map_of_mem hf, List.mem_map_of_mem h1⟩)⟩
          · exact .inl ⟨r, rfl, hb, .inr (.inr (by simp only [fpre, pre, hp]; exact hr))⟩
    · refine .inr ⟨c, ?_, he⟩
      cases e <;> (change (pre s.st _).shown _ = _; rw [(pre_shown_rev s.st _).1]; exact hc)
  | fork t ws =>
    left
    simp only [fpre]
    split
    · refine hx.imp (fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, h3.imp (fun h => h) (Or.imp (fun ⟨f, hf, h⟩ => ⟨f, ?_, h⟩) (fun h => h))⟩) (fun h => h)
      simp [hf]
    · exact hx
  | commitFork t =>
    left
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact hx
    | some f =>
      obtain ⟨hfm, hfid⟩ := findFork_spec hff
      refine hx.imp (fun ⟨r, h1, h2, h3⟩ => ⟨r, h1, h2, ?_⟩) (fun h => h)
      rcases h3 with ⟨b, hb, h3⟩ | ⟨g, hg, h3⟩ | h3
      · exact .inl ⟨b, mem_insertB' hb (fun he => (i.forks f hfm).1.open' b hb (he ▸ i.inv.si.own b hb)), h3⟩
      · by_cases hgt : g.id = t
        · obtain rfl := eq_of_id i.fnd hg hfm (hgt.trans hfid.symm)
          exact .inl ⟨g, mem_insertB_self, h3⟩
        · exact .inr (.inl ⟨g, List.mem_filter.2 ⟨hg, by simpa using hgt⟩, h3⟩)
      · exact .inr (.inr h3)
  | discard t =>
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact .inl hx
    | some f =>
      obtain ⟨hfm, hfid⟩ := findFork_spec hff
      rcases hx with ⟨r, h1, h2, h3⟩ | hx
      · rcases h3 with h3 | ⟨g, hg, h3⟩ | h3
        · exact .inl (.inl ⟨r, h1, h2, .inl h3⟩)
        · by_cases hgt : g.id = t
          · obtain rfl := eq_of_id i.fnd hg hfm (hgt.trans hfid.symm)
            refine .inr (.inr (.inl (List.mem_append_right _ (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨h3, ?_⟩, h1⟩))))
            rw [h1, hsg, h2]; rfl
          · exact .inl (.inl ⟨r, h1, h2, .inr (.inl ⟨g, List.mem_filter.2 ⟨hg, by simpa using hgt⟩, h3⟩)⟩)
        · exact .inl (.inl ⟨r, h1, h2, .inr (.inr h3)⟩)
      · exact .inl (.inr hx)

/-! ## An aborted signal stays aborted -/

theorem log_mono {st st' : St V} (h : ∃ ext, st'.log = st.log ++ ext) {e : Ev} (he : e ∈ st.log) : e ∈ st'.log := by
  obtain ⟨ext, h⟩ := h; rw [h]; exact List.mem_append_left _ he

theorem ab_follow {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} {x : Rid} (h : AbS s cm x) :
    AbS (follow P s (revalAll P.A s.st)) cm x := by
  rcases h with h | h | h
  · refine .inl ?_
    change _ ∈ (revalAll P.A s.st).log
    rw [Full.revalAll_log]; exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact .inr (.inl (mem_follow_flog.2 (.inl h)))
  · exact .inr (.inr h)

theorem ab_mark {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} {x : Rid} (h : AbS s cm x) : Ab (mark P s cm) x :=
  h.imp (fun h => h) (Or.imp (fun h => h) (fun h => mem_mark.2 (.inl h)))

theorem ab_op {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} {x : Rid} {s0 : St V} (o : Op P.A s.st s0) (h : AbS s cm x) :
    AbS { s with st := s0 } cm x := by
  refine h.imp (fun h => ?_) (fun h => h)
  cases o <;> exact List.mem_append_left _ h

theorem ab_fpre {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} {x : Rid} (e : FEvent V) (h : AbS s cm x) :
    AbS (fpre P s e) cm x := by
  cases e with
  | input e => cases e <;> exact h.imp (fun h => (log_pre _).2 h) (fun h => h)
  | fork t ws => simp only [fpre]; split <;> exact h
  | commitFork t =>
    simp only [fpre]; split
    · exact h.imp (fun h => h) (Or.imp (List.mem_append_left _) (fun h => h))
    · exact h
  | discard t =>
    simp only [fpre]; split
    · exact h.imp (fun h => h) (Or.imp (List.mem_append_left _) (fun h => h))
    · exact h

/-- **A signal that is aborted stays aborted** (sec-getabortsignal). -/
theorem ab_later {P : Comp V} (hP : P.WF) {t t' : TSt V} (l : TLater P t t') {x : Rid} (h : Ab t x) : Ab t' x := by
  induction l with
  | refl => exact h
  | step _ o ih =>
    rcases top_cases hP o with he | ⟨sp, he, _, _, ⟨e, rfl⟩ | ⟨s0, o', rfl⟩⟩
    · rw [he]; exact ih
    · rw [he]; exact ab_mark (ab_follow (ab_fpre e ih))
    · rw [he]; exact ab_mark (ab_follow (ab_op o' ih))

/-- **An evaluation that requested its signal stays a run or the committed evaluation, or its signal is
  aborted** (async.abort.rerun): no operation drops it silently. -/
theorem held_later {P : Comp V} (hP : P.WF) {t t' : TSt V} (ht : TLoop P t) (l : TLater P t t') {x : Rid}
    (hsg : P.A.sig x.expr = true) (h : Held t.s x) : Held t'.s x ∨ Ab t' x := by
  induction l with
  | refl => exact .inl h
  | @step t1 t2 l o ih =>
    have h1 := tlater_loop ht l
    have i := floop_inv hP (tloop_floop h1)
    have b := bi_loop hP h1
    rcases ih with h2 | h2
    · rcases top_cases hP o with he | ⟨sp, he, r, bp, hsp⟩
      · rw [he]; exact .inl h2
      · have h3 : Held sp x ∨ AbS sp t1.cm x := by
          rcases hsp with ⟨e, rfl⟩ | ⟨s0, o', rfl⟩
          · exact held_fpre i e hsg h2
          · exact held_op i b (mk_loop h1) o' hsg h2
        rw [he]
        rcases h3 with h3 | h3
        · rcases held_follow r bp hsg h3 with h4 | h4
          · exact .inl h4
          · exact .inr (ab_mark h4)
        · exact .inr (ab_mark (ab_follow h3))
    · exact .inr (ab_later hP (.step .refl o) h2)

/-! ## async.abort.rerun -/

/-- **A signal is aborted exactly when its evaluation has been replaced** (async.abort.rerun,
  sec-getabortsignal). Let the evaluation `x` of an expression that calls `getAbortSignal()` be a started
  run in a state `t0`: a run of an open batch, of a fork, or of content that does not show yet. In every
  later state, between any two operations, the signal of `x` is aborted if and only if `x` is no longer
  such a run and, if it is the committed evaluation of its expression, an open batch that is not a fork has
  evaluated the expression again. -/
theorem aborted_iff {P : Comp V} (hP : P.WF) (hs : SigSync P) {t0 t : TSt V} (h0 : TLoop P t0) {x : Rid} (hx : Evl t0.s x)
    (hsg : P.A.sig x.expr = true) (l : TLater P t0 t) : Ab t x ↔ ¬ Current t.s x := by
  have ht := tlater_loop h0 l
  constructor
  · rintro ha (h1 | ⟨h1, h2⟩)
    · exact over_run (aborted_over hP ht ha) h1
    · exact h2 ((exi_loop hP hs ht).ex x ha h1 hsg)
  · intro hn
    rcases held_later hP h0 l hsg (.inl hx) with (h1 | h1) | h1
    · exact absurd (.inl h1) hn
    · have ha : Again t.s.st x.expr := Classical.byContradiction (fun h => hn (.inr ⟨h1, h⟩))
      obtain ⟨c, hc, hcx⟩ := h1
      have hj := ((floop_inv hP (tloop_floop ht)).inv.base.shownWF _ c hc).1
      exact .inr (.inr (mk_loop ht x (mem_cmNow.2 ⟨_, hj, hsg, ha, c, hc, hcx⟩)))
    · exact h1

/-- The evaluation `x` is part of the view of the open batch `b` (sec-getabortsignal,
  sec-async-batch-view): it is the committed evaluation of its expression, or an evaluation of `b` itself,
  or one of an earlier open batch that is included in the view of `b`. -/
def InViewOf (st : St V) (b : Batch V) (x : Rid) : Prop :=
  Cmt st x ∨ x.bid ∈ b.ids ∨ ∃ a ∈ st.bs, a.id < b.id ∧ Overlap a b ∧ x.bid ∈ a.ids

/-- **An evaluation of a batch aborts the evaluations that are part of its view** (async.abort.rerun). In
  every state after an input, for every component (also with chains of async deriveds): if the open batch `b`
  has the started evaluation `y` of an expression that calls `getAbortSignal()`, the signal of every other
  evaluation `x` of the expression that is part of the view of `b` is aborted: that of the committed
  evaluation, those of the batch, and those of the earlier open batches that are included in the view. -/
theorem rerun_aborts {P : Comp V} (hP : P.WF) {t0 t : TSt V} (h0 : TLoop P t0) {x : Rid} (hx : Evl t0.s x)
    (hsg : P.A.sig x.expr = true) (l : TLater P t0 t) (ht : TReach P t) {b : Batch V} (hb : b ∈ t.s.st.bs) {y : Run V}
    (hy : y ∈ b.runs) (hyb : y.blk = false) (hj : y.rid.expr = x.expr) (hyx : y.rid ≠ x) (hv : InViewOf t.s.st b x) : Ab t x := by
  have hl := treach_loop ht
  have i := freach_inv hP (treach_freach ht)
  have hst : startedIn b.runs x.expr = true := startedIn_iff.2 ⟨y, hy, hj, hyb⟩
  rcases held_later hP h0 l hsg (.inl hx) with (⟨r, rfl, hrb, hr⟩ | ⟨c, hc, hcx⟩) | h1
  · exfalso
    rcases hv with hv | hv
    · exact over_run (cmt_dd (raw_of i) (bi_loop hP hl).ainv hv) ⟨r, rfl, hrb, hr⟩
    · -- the batch that has `r`
      have hids : ∃ a ∈ t.s.st.bs, r.rid.bid ∈ a.ids ∧ (a = b ∨ (a.id < b.id ∧ Overlap a b)) := by
        rcases hv with hv | ⟨a, ha, h1, h2, h3⟩
        · exact ⟨b, hb, hv, .inl rfl⟩
        · exact ⟨a, ha, h3, .inr ⟨h1, h2⟩⟩
      obtain ⟨a, ha, h1, h2⟩ := hids
      have hra : r ∈ a.runs := by
        rcases hr with ⟨a', ha', h3⟩ | ⟨f, hf, h3⟩ | h3
        · have h4 := i.inv.ci.own a' ha' r h3
          by_cases hne : a'.id = a.id
          · rw [← eq_of_id i.inv.base.ids ha' ha hne]; exact h3
          · exact absurd h1 (i.inv.si.disj a' ha' a ha hne _ h4)
        · exact absurd (((i.forks f hf).1.own r h3).1 ▸ h1) ((i.forks f hf).1.open' a ha)
        · have := i.inv.ci.held r h3
          have := i.inv.ci.pos a ha _ h1; omega
      rcases h2 with rfl | ⟨h2, h3⟩
      · have e1 := ownRun_get (i.inv.base.nd a hb) hra (j := r.rid.expr) rfl
        have e2 := ownRun_get (i.inv.base.nd a hb) hy hj
        rw [e1] at e2; cases e2; exact hyx rfl
      · have hc := findConflict_none (freach_noReady hP (treach_freach ht)).1 b hb a ha
        have : conflict P.A b a = true := by
          simp only [conflict, Bool.and_eq_true, List.any_eq_true, List.mem_range]
          exact ⟨earlier_iff.2 ⟨h2, h3⟩, r.rid.expr, (i.inv.base.act a ha r hra).1, ⟨hsg, startedIn_iff.2 ⟨r, hra, rfl, hrb⟩⟩, hst⟩
        rw [this] at hc; cases hc
  · exact .inr (.inr (mk_loop hl x (mem_cmNow.2 ⟨_, (i.inv.base.shownWF _ c hc).1, hsg, ⟨b, hb, hst⟩, c, hc, hcx⟩)))
  · exact h1

/-- **A run of an open batch keeps its signal while it is its run** (async.abort.rerun, "MUST NOT be aborted
  then"): whatever later batches evaluate, a run of an open batch, of a fork or of content that does not
  show yet that has not been replaced there is not aborted. -/
theorem not_included_kept {P : Comp V} (hP : P.WF) {t : TSt V} (h : TLoop P t) {x : Rid} (hx : Evl t.s x) : ¬ Ab t x :=
  fun ha => over_run (aborted_over hP h ha) hx

/-! ### What aborts a signal -/

/-- An evaluation of the expression of `x` that replaces `x` (sec-getabortsignal): in an open batch that
  carries the batch of `x`, or in an open batch when `x` is the committed evaluation; in the content that
  does not show yet, when `x` is an evaluation of it; or in the fork of `x`. -/
def Repl (s : Pkg08Async03.FSt V) (x : Rid) : Prop :=
  (∃ b ∈ s.st.bs, startedIn b.runs x.expr = true ∧ (x.bid ∈ b.ids ∨ Cmt s.st x)) ∨
    (x.bid = 0 ∧ ∃ r ∈ s.st.held, r.rid.expr = x.expr) ∨
    ∃ f ∈ s.forks, f.id = x.bid ∧ startedIn f.runs x.expr = true

theorem repl_follow {P : Comp V} (hs : SigSync P) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm)
    (q : ExI P s cm) (hH : ValidH P.A (revalAll P.A s.st)) {x : Rid} (hsg : P.A.sig x.expr = true)
    (hx : AbS (follow P s (revalAll P.A s.st)) cm x) : AbS s cm x ∨ Repl (follow P s (revalAll P.A s.st)) x := by
  have hw := i.inv.base.shownWF
  rcases hx with hx | hx | hx
  · rcases log_follow i h.ainv hx with h1 | ⟨b, hb, h1⟩ | ⟨r, hr, rfl, _⟩
    · exact .inl (.inl h1)
    · have hst := ((revalB_rs hs hw (q.nb b (.inl hb))).ev x h1).2
      refine .inr (.inl ⟨_, revalAll_mem hb, hst, ?_⟩)
      obtain ⟨y, he, h2⟩ := (rb_of i.inv.base h.ainv hb).evs _ h1
      cases he
      rcases h2 with ⟨r, hr, rfl, _⟩ | ⟨j, c, hc, rfl⟩
      · rw [(revalB_skel P.A s.st b).2.1]; exact .inl (i.inv.ci.own b hb r hr)
      · exact .inr ⟨c, by rw [(hw j c hc).2.1]; exact hc, rfl⟩
    · obtain ⟨h1, h2⟩ := i.inv.base.hact r hr
      obtain ⟨r', h3, _⟩ := hH _ h1 h2
      obtain ⟨h4, h5⟩ := ownRun_mem h3
      exact .inr (.inr (.inl ⟨i.inv.ci.held r hr, r', h4, h5⟩))
  · rcases mem_follow_flog.1 hx with h1 | ⟨f, hf, hb, h1⟩
    · exact .inl (.inr (.inl h1))
    · refine .inr (.inr (.inr ⟨_, follow_mem.2 ⟨f, hf, rfl⟩, ?_, ((revalB_rs hs (st := revalAll P.A s.st) hw (q.nb f (.inr hf))).ev x h1).2⟩))
      rw [(revalB_skel P.A _ f).1]; exact hb.symm
  · exact .inl (.inr (.inr hx))

/-- **Nothing else aborts a signal** (async.abort.rerun, async.abort.fork-speculative). When an operation
  aborts the signal of the evaluation `x`, the new state has an evaluation of the same expression that
  replaces it (`Repl`; it is not `x`, `aborted_over`), or the operation is `discard()` of the fork in which
  `x` was evaluated. In particular an evaluation outside forks is aborted only by a run of an open batch
  that carries its batch, or, when it is committed, of any open batch, or by a run of the same content that
  does not show yet: never by an evaluation in a fork, nor by a run of a later batch that does not include
  it. -/
theorem abort_cause {P : Comp V} (hP : P.WF) (hs : SigSync P) {t t' : TSt V} (o : TOp P t t') {x : Rid}
    (hsg : P.A.sig x.expr = true) (hn : ¬ Ab t x) (hx : Ab t' x) :
    Repl t'.s x ∨ (∃ f ∈ t.s.forks, f.id = x.bid) ∧ ∀ f ∈ t'.s.forks, f.id ≠ x.bid := by
  obtain ⟨h1, h2⟩ := top_loop o
  have i := floop_inv hP (tloop_floop h1)
  have b := bi_loop hP h1
  have q := exi_loop hP hs h1
  rcases top_cases hP o with he | ⟨sp, he, r, bp, hsp⟩
  · rw [he] at hx; exact absurd hx hn
  · have i' := floop_inv hP (tloop_floop h2)
    have qp : ExI P sp t.cm := by
      rcases hsp with ⟨e, rfl⟩ | ⟨s0, o', rfl⟩
      · exact exi_fpre i b q e
      · exact exi_op i b q o'
    rw [he] at hx i' ⊢
    -- a batch or fork of `sp` with a run keeps one after the validation
    have hkeep : ∀ b ∈ sp.st.bs, startedIn b.runs x.expr = true → (x.bid ∈ b.ids ∨ Cmt sp.st x) →
        Repl (follow P sp (revalAll P.A sp.st)) x := fun b hb h3 h4 =>
      .inl ⟨_, revalAll_mem hb, (revalB_rs hs r.inv.base.shownWF (qp.nb b (.inl hb))).st _ hsg h3, by
        rw [(revalB_skel P.A sp.st b).2.1]; exact h4⟩
    have hx' : AbS (follow P sp (revalAll P.A sp.st)) t.cm x ∨ x ∈ cmNow P.A (revalAll P.A sp.st) := by
      rcases hx with hx | hx | hx
      · exact .inl (.inl hx)
      · exact .inl (.inr (.inl hx))
      · exact (mem_mark.1 hx).imp (fun h => .inr (.inr h)) (fun h => h)
    rcases hx' with hx' | hx'
    · rcases repl_follow hs r bp qp i'.validH hsg hx' with h3 | h3
      · -- aborted before the validation
        rcases hsp with ⟨e, rfl⟩ | ⟨s0, o', rfl⟩
        · cases e with
          | input e =>
            exfalso; apply hn
            cases e <;> exact h3.imp (fun h => (log_pre _).1 h) (fun h => h)
          | fork n ws =>
            exfalso; apply hn
            simp only [fpre] at h3
            split at h3 <;> exact h3
          | commitFork n =>
            simp only [fpre] at h3 hkeep ⊢
            cases hff : Pkg08Async03.findFork t.s n with
            | none => rw [hff] at h3; exact absurd h3 hn
            | some f =>
              simp only [hff] at h3 hkeep ⊢
              obtain ⟨hfm, _⟩ := findFork_spec hff
              rcases h3 with h3 | h3 | h3
              · exact absurd (.inl h3) hn
              · rcases List.mem_append.1 h3 with h3 | h3
                · exact absurd (.inr (.inl h3)) hn
                · obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 h3
                  split at hyx
                  · rename_i hsy
                    cases hc : t.s.st.shown y.rid.expr with
                    | none => rw [hc] at hyx; cases hyx
                    | some c =>
                      rw [hc] at hyx; cases hyx
                      have hce := (i.inv.base.shownWF _ c hc).2.1
                      exact .inl (hkeep f mem_insertB_self (startedIn_iff.2 ⟨y, hy, hce.symm, q.nb f (.inr hfm) y hy hsy⟩)
                        (.inr ⟨c, by rw [hce]; exact hc, rfl⟩))
                  · cases hyx
              · exact absurd (.inr (.inr h3)) hn
          | discard n =>
            simp only [fpre] at h3 ⊢
            cases hff : Pkg08Async03.findFork t.s n with
            | none => rw [hff] at h3; exact absurd h3 hn
            | some f =>
              simp only [hff] at h3 ⊢
              obtain ⟨hfm, hfid⟩ := findFork_spec hff
              rcases h3 with h3 | h3 | h3
              · exact absurd (.inl h3) hn
              · rcases List.mem_append.1 h3 with h3 | h3
                · exact absurd (.inr (.inl h3)) hn
                · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h3
                  have hyb := ((i.forks f hfm).1.own y (List.mem_filter.1 hy).1).1
                  refine .inr ⟨⟨f, hfm, hyb.symm⟩, fun g hg => ?_⟩
                  change g ∈ (follow P _ _).forks at hg
                  obtain ⟨g0, hg0, rfl⟩ := follow_mem.1 hg
                  rw [(revalB_skel P.A _ g0).1, hyb, hfid]
                  simpa using (List.mem_filter.1 hg0).2
              · exact absurd (.inr (.inr h3)) hn
        · rcases h3 with h3 | h3
          · rcases log_op o' h3 with h4 | ⟨a, c, ha, hc, he', hs0, y, hy, rfl⟩
            · exact absurd (.inl h4) hn
            · subst hs0
              obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
              simp only [Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hy2
              obtain ⟨⟨⟨y', hy', hye⟩, _⟩, _⟩ := hy2
              have hac := Nat.ne_of_lt (earlier_iff.1 he').1
              refine .inl (hkeep _ (mem_merged ha hac) (started_merge (P := P) (q.nb c (.inl hc)) hsg
                (.inr (startedIn_iff.2 ⟨y', hy', hye, q.nb c (.inl hc) y' hy' (by rw [hye]; exact hsg)⟩))) (.inl ?_))
              simp only [mergeInto, List.mem_append]
              exact .inl (i.inv.ci.own a ha y hy1)
          · exact absurd (.inr h3) hn
      · exact .inl h3
    · obtain ⟨j, _, _, ⟨b, hb, h3⟩, c, hc, rfl⟩ := mem_cmNow.1 hx'
      have hce := (r.inv.base.shownWF j c hc).2.1
      exact .inl (.inl ⟨b, hb, by rw [hce]; exact h3, .inr ⟨c, by rw [hce]; exact hc, rfl⟩⟩)

end SvelteAsync.Full.Pkg08Async05
