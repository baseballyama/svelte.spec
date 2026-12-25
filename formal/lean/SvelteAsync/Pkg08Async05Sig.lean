/-
  Annex D.9 (SvelteAsync), work package 08-async-05: which evaluations are aborted (sec-getabortsignal,
  async.abort.rerun, async.abort.fork-speculative, async.abort.fork-commit).

  An evaluation is *current* (`Current`) while it is a run of an open batch, of a fork or of content that
  does not show yet, or while it is the committed evaluation of its expression and no open batch has
  evaluated the expression again. `aborted_iff`: from the moment at which an evaluation that requested its
  signal starts, the signal is aborted in exactly the states in which the evaluation is not current.

  `SigSync` says that the expressions that call `getAbortSignal()` read signals but no async deriveds, so
  that every evaluation of them starts its run. (Chains of async deriveds with signals are the subject of
  `ExtSpec.lean`, for components without forks.)
-/
import SvelteAsync.Pkg08Async05Inv

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03
open SvelteAsync.Full.Conn (DSig openId Cmtd)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The expressions that call `getAbortSignal()` read no async derived (sec-async-derived): their
  evaluations are never blocked. -/
def SigSync (P : Comp V) : Prop := ∀ j, P.A.sig j = true → (P.A.req j).Reads (fun k => ∃ x, k = .sig x)

/-! ## The validation of one batch -/

theorem run_isSome {Q : Key → Prop} {po : Key → Option V} (hq : ∀ k, Q k → (po k).isSome = true) :
    ∀ {p : KProg V}, p.Reads Q → (p.run po).isSome = true
  | .pure _, _ => rfl
  | .read k c, h => by
    have h1 := hq k h.1
    simp only [KProg.run]
    cases hk : po k with
    | none => rw [hk] at h1; cases h1
    | some x =>
      simp only
      have h2 := run_isSome (po := po) hq (h.2 x)
      cases hr : (c x).run po with
      | none => rw [hr] at h2; cases h2
      | some p => rfl

theorem mkRun_started {P : Comp V} (hs : SigSync P) {st : St V} {s : Nat → V} {b : Batch V} {x : Rid}
    (hx : P.A.sig x.expr = true) : (mkRun P.A (bO P.A st s b) x).blk = false := by
  have h := run_isSome (po := bO P.A st s b) (by rintro k ⟨y, rfl⟩; rfl) (hs x.expr hx)
  unfold mkRun
  cases hr : (P.A.req x.expr).run (bO P.A st s b) with
  | none => rw [hr] at h; cases h
  | some p => rfl

theorem startedIn_iff {rs : List (Run V)} {j : Nat} : startedIn rs j = true ↔ ∃ r ∈ rs, r.rid.expr = j ∧ r.blk = false := by
  simp [startedIn]

/-- The runs of the expressions that call `getAbortSignal()` have started. -/
def NBr (P : Comp V) (rs : List (Run V)) : Prop := ∀ r ∈ rs, P.A.sig r.rid.expr = true → r.blk = false

/-- What a validation does to the expressions that call `getAbortSignal()`: a started run stays, or
  another one starts; and an evaluation is aborted only when a run of its expression has started
  (sec-async-batch-view, async.abort.rerun). -/
structure RS (P : Comp V) (b0 : Batch V) (p : Batch V × List Ev) : Prop where
  nb : NBr P p.1.runs
  st : ∀ j, P.A.sig j = true → startedIn b0.runs j = true → startedIn p.1.runs j = true
  ev : ∀ x, Ev.abort x ∈ p.2 → P.A.sig x.expr = true ∧ startedIn p.1.runs x.expr = true

theorem revalJ_rs {P : Comp V} (hs : SigSync P) {st : St V} (hsh : ∀ j c, st.shown j = some c → ShownWF P.A j c)
    (s sOwn : Nat → V) {b : Batch V} (hnb : NBr P b.runs) (j : Nat) : RS P b (revalJ P.A st s sOwn b j) := by
  have hid : RS P b (b, []) := ⟨hnb, fun _ _ h => h, by simp⟩
  have hdropNb : NBr P (dropJ b j).runs := fun r hr => hnb r (mem_dropJ.1 hr).1
  have hdropSt : ∀ k, k ≠ j → startedIn b.runs k = true → startedIn (dropJ b j).runs k = true := by
    intro k hk h
    obtain ⟨r, hr, he, hb⟩ := startedIn_iff.1 h
    exact startedIn_iff.2 ⟨r, mem_dropJ.2 ⟨hr, by rw [he]; exact hk⟩, he, hb⟩
  -- the batch with a new run of `j`
  have hadd : ∀ (b1 : Batch V) (e : List Ev), NBr P b1.runs → (∀ k, k ≠ j → startedIn b.runs k = true → startedIn b1.runs k = true) →
      (∀ x, Ev.abort x ∈ e → P.A.sig j = true ∧ x.expr = j) →
      RS P b (addRun b1 (mkRun P.A (bO P.A st s b) ⟨b.id, j, b.nseq⟩), e) := by
    intro b1 e h1 h2 h3
    have hnew : P.A.sig j = true → startedIn (addRun b1 (mkRun P.A (bO P.A st s b) ⟨b.id, j, b.nseq⟩)).runs j = true := fun hj =>
      startedIn_iff.2 ⟨mkRun P.A (bO P.A st s b) ⟨b.id, j, b.nseq⟩, by simp [addRun], by rw [mkRun_rid], mkRun_started hs hj⟩
    refine ⟨fun r hr hsg => ?_, fun k hk h => ?_, fun x hx => ?_⟩
    · simp only [addRun, List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact h1 r hr hsg
      · rw [mkRun_rid] at hsg; exact mkRun_started hs hsg
    · by_cases hkj : k = j
      · subst hkj; exact hnew hk
      · obtain ⟨r, hr, he, hb⟩ := startedIn_iff.1 (h2 k hkj h)
        exact startedIn_iff.2 ⟨r, by simp only [addRun, List.mem_append]; exact .inl hr, he, hb⟩
    · obtain ⟨g1, g2⟩ := h3 x hx
      rw [g2]; exact ⟨g1, hnew g1⟩
  unfold revalJ
  split
  · cases hr : ownRun b.runs j with
    | some r =>
      obtain ⟨hrm, hrj⟩ := ownRun_mem hr
      simp only
      have hdrop : P.A.sig j = false → RS P b (dropJ b j, []) := fun hj =>
        ⟨hdropNb, fun k hk h => hdropSt k (fun he => by rw [he, hj] at hk; cases hk) h, by simp⟩
      split
      · rename_i hc
        refine hdrop ?_
        cases hj : P.A.sig j with
        | false => rfl
        | true =>
          have := hnb r hrm (by rw [hrj]; exact hj)
          rw [this] at hc; cases hc
      · split
        · exact hid
        · split
          · rename_i hc
            cases hj : P.A.sig j with
            | false => simpa [hj] using hdrop hj
            | true => rw [mkRun_started hs hj] at hc; cases hc
          · refine hadd (dropJ b j) _ hdropNb hdropSt (fun x hx => ?_)
            split at hx
            · rename_i hc
              simp only [List.mem_singleton, Ev.abort.injEq] at hx
              rw [hx]
              simp only [Bool.and_eq_true] at hc
              exact ⟨hc.1, hrj⟩
            · cases hx
    | none =>
      simp only
      split
      · exact hid
      · refine hadd b _ hnb (fun _ _ h => h) (fun x hx => ?_)
        cases hc : st.shown j with
        | none => rw [hc] at hx; cases hx
        | some c =>
          rw [hc] at hx
          simp only at hx
          split at hx
          · rename_i hj
            simp only [List.mem_singleton, Ev.abort.injEq] at hx
            rw [hx]; exact ⟨hj, (hsh j c hc).2.1⟩
          · cases hx
  · exact hid

theorem revalB_rs {P : Comp V} (hs : SigSync P) {st : St V} (hsh : ∀ j c, st.shown j = some c → ShownWF P.A j c)
    {b : Batch V} (hnb : NBr P b.runs) : RS P b (revalB P.A st b) := by
  unfold revalB
  generalize view P.A st b = s
  generalize ownView P.A st b = sOwn
  suffices hg : ∀ (l : List Nat) (acc : Batch V × List Ev), RS P b acc →
      RS P b (l.foldl (fun acc j => let q := revalJ P.A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) acc) from
    hg _ _ ⟨hnb, fun _ _ h => h, by simp⟩
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons j l ih =>
    intro acc h
    have h1 := revalJ_rs hs hsh s sOwn h.nb j
    refine ih _ ⟨h1.nb, fun k hk hb => h1.st k hk (h.st k hk hb), fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨g1, g2⟩ := h.ev x hx
      exact ⟨g1, h1.st _ g1 g2⟩
    · exact h1.ev x hx

/-! ## Induction over the states of the machine -/

/-- The replaced committed evaluations are recorded. -/
def Mk (P : Comp V) (s : Pkg08Async03.FSt V) (cm : List Rid) : Prop := ∀ x ∈ cmNow P.A s.st, x ∈ cm

theorem mk_loop {P : Comp V} {t : TSt V} (h : TLoop P t) : Mk P t.s t.cm := by
  cases h with
  | init => exact fun x hx => mem_mark.2 (.inr hx)
  | start => exact fun x hx => mem_mark.2 (.inr hx)
  | first => exact fun x hx => mem_mark.2 (.inr hx)
  | next => exact fun x hx => mem_mark.2 (.inr hx)

/-- A property of the state and the replaced committed evaluations holds in every state between two
  operations if inputs, operations, validations and marks keep it. -/
theorem tloop_ind {P : Comp V} (hP : P.WF) {Q : Pkg08Async03.FSt V → List Rid → Prop}
    (h0 : Q Pkg08Async03.FSt.empty [])
    (hpre : ∀ {s cm}, FInv P s → BI P s cm → Q s cm → ∀ e, Q (fpre P s e) cm)
    (hfol : ∀ {s cm}, Raw P s → BI P s cm → Q s cm → Q (follow P s (revalAll P.A s.st)) cm)
    (hmark : ∀ {s cm}, Raw P s → BI P s cm → Q s cm → Q s (mark P s cm).cm)
    (hop : ∀ {s cm}, FInv P s → BI P s cm → Mk P s cm → Q s cm → ∀ {s0}, Op P.A s.st s0 → Q { s with st := s0 } cm)
    {t : TSt V} (h : TLoop P t) : Q t.s t.cm := by
  have hopf : ∀ {t : TSt V}, TLoop P t → Q t.s t.cm → ∀ {s0}, Op P.A t.s.st s0 →
      Q (mark P (follow P t.s (revalAll P.A s0)) t.cm).s (mark P (follow P t.s (revalAll P.A s0)) t.cm).cm := by
    intro t ht hq s0 o
    have i := floop_inv hP (tloop_floop ht)
    have b := bi_loop hP ht
    have b0 := bi_op (raw_of i) b o
    have r0 := raw_op hP i o
    exact hmark (raw_of (op_follow hP i o)) (bi_follow (s := { t.s with st := s0 }) hP r0 b0) (hfol r0 b0 (hop i b (mk_loop ht) hq o))
  have hstart : ∀ {t : TSt V}, TReach P t → Q t.s t.cm → ∀ e, Q (mark P (fstart P t.s e) t.cm).s (mark P (fstart P t.s e) t.cm).cm := by
    intro t ht hq e
    have i := freach_inv hP (treach_freach ht)
    have b := bi_loop hP (treach_loop ht)
    exact hmark (raw_of (fstart_inv hP i e)) (bi_follow hP (fpre_raw i e) (bi_fpre i b e)) (hfol (fpre_raw i e) (bi_fpre i b e) (hpre i b hq e))
  have hfirst : ∀ {t : TSt V}, TReach P t → Q t.s t.cm → ∀ e,
      Q (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm).s (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm).cm := by
    intro t ht hq e
    have h1 := hstart ht hq e
    rcases ffirst_cases (P := P) t.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact hopf (.start e ht) h1 o
    · rw [he, mark_mark]; exact h1
  have hstab : ∀ (n : Nat) {t : TSt V}, TLoop P t → Q t.s t.cm → Q (tstab P n t).s (tstab P n t).cm := by
    intro n
    induction n with
    | zero => intro t _ h; exact h
    | succ n ih =>
      intro t ht h
      simp only [tstab]
      split
      · exact h
      · rename_i s' he
        have hl := TLoop.next ht he
        obtain ⟨s0, o, hs⟩ := fadvance_cases he
        subst hs
        exact ih hl (hopf ht h o)
  have hinit : Q (mark P (finit0 P) []).s (mark P (finit0 P) []).cm := by
    have hr : Raw P (Pkg08Async03.FSt.empty : Pkg08Async03.FSt V) :=
      ⟨⟨empty_base P.A, Conn.empty_si, List.Pairwise.nil, ci_empty⟩, by simp [Pkg08Async03.FSt.empty], by simp [Pkg08Async03.FSt.empty]⟩
    have hb : BI P (Pkg08Async03.FSt.empty : Pkg08Async03.FSt V) [] := by
      refine ⟨ainv_empty, fun x hx => ?_, by simp [Pkg08Async03.FSt.empty, St.empty]⟩
      rcases hx with hx | hx | hx <;> simp [Pkg08Async03.FSt.empty, St.empty] at hx
    exact hmark (raw_of (finit0_inv hP)) (bi_follow hP hr hb) (hfol hr hb h0)
  have hreach : ∀ {t : TSt V}, TReach P t → Q t.s t.cm := by
    intro t h
    induction h with
    | init => exact hstab _ .init hinit
    | step e hr ih => exact hstab _ (.first e hr) (hfirst hr ih e)
  induction h with
  | init => exact hinit
  | start e hr => exact hstart hr (hreach hr) e
  | first e hr => exact hfirst hr (hreach hr) e
  | next hl he ih =>
    obtain ⟨s0, o, hs⟩ := fadvance_cases he
    subst hs
    exact hopf hl ih o

/-! ## Current evaluations -/

/-- `x` is a started run of an open batch, of a fork or of content that does not show yet
  (sec-async-terms). -/
def Evl (s : Pkg08Async03.FSt V) (x : Rid) : Prop :=
  ∃ r, r.rid = x ∧ r.blk = false ∧ ((∃ b ∈ s.st.bs, r ∈ b.runs) ∨ (∃ f ∈ s.forks, r ∈ f.runs) ∨ r ∈ s.st.held)

/-- `x` is the committed evaluation of its expression: the one whose value the real world holds
  (sec-getabortsignal). -/
def Cmt (st : St V) (x : Rid) : Prop := ∃ c, st.shown x.expr = some c ∧ c.rid = x

/-- An open batch, which is not a fork, has evaluated the expression `j` again. -/
def Again (st : St V) (j : Nat) : Prop := ∃ b ∈ st.bs, startedIn b.runs j = true

/-- The evaluation `x` has not been replaced (sec-getabortsignal). -/
def Current (s : Pkg08Async03.FSt V) (x : Rid) : Prop := Evl s x ∨ (Cmt s.st x ∧ ¬ Again s.st x.expr)

/-- The invariant of the committed evaluations: the runs that requested a signal have started, and a
  committed evaluation that is aborted has been evaluated again in an open batch (async.abort.rerun). -/
structure ExI (P : Comp V) (s : Pkg08Async03.FSt V) (cm : List Rid) : Prop where
  nb : ∀ b, Live s b → NBr P b.runs
  ex : ∀ x, AbS s cm x → Cmt s.st x → P.A.sig x.expr = true → Again s.st x.expr

theorem over_run {s : Pkg08Async03.FSt V} {x : Rid} (h : Dd s x) : ¬ Evl s x := by
  rintro ⟨r, hr, _, ⟨b, hb, h1⟩ | ⟨f, hf, h1⟩ | h1⟩
  · exact h.live.1.1 b hb r h1 hr
  · exact h.fk f hf r h1 hr
  · exact h.live.1.2 r h1 hr

theorem cmt_old {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) {x : Rid} (h : Cmt s.st x) : Old s.st x := by
  obtain ⟨c, hc, rfl⟩ := h; exact old_shown i hc

theorem cmt_dd {P : Comp V} {s : Pkg08Async03.FSt V} (i : Raw P s) (I : AInv s.st) {x : Rid} (h : Cmt s.st x) : Dd s x := by
  obtain ⟨c, hc, rfl⟩ := h; exact dd_shown i I hc

theorem mem_insertB' {f b : Batch V} {bs : List (Batch V)} (h : b ∈ bs) (hne : b.id ≠ f.id) : b ∈ Pkg08Async03.insertB f bs := by
  simp only [Pkg08Async03.insertB, List.mem_append, List.mem_cons, List.mem_filter, decide_eq_true_eq]
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact .inl ⟨h, h1⟩
  · exact .inr (.inr ⟨h, h1⟩)

theorem mem_insertB_self {f : Batch V} {bs : List (Batch V)} : f ∈ Pkg08Async03.insertB f bs := by
  simp [Pkg08Async03.insertB]

theorem revalAll_mem {A : App V} {st : St V} {b : Batch V} (h : b ∈ st.bs) : (revalB A st b).1 ∈ (revalAll A st).bs := by
  rw [revalAll_bs]; exact List.mem_map_of_mem h

theorem again_revalAll {P : Comp V} (hs : SigSync P) {s : Pkg08Async03.FSt V} (i : Raw P s) (h : ∀ b ∈ s.st.bs, NBr P b.runs)
    {j : Nat} (hj : P.A.sig j = true) (ha : Again s.st j) : Again (revalAll P.A s.st) j := by
  obtain ⟨b, hb, h1⟩ := ha
  exact ⟨_, revalAll_mem hb, (revalB_rs hs i.inv.base.shownWF (h b hb)).st j hj h1⟩

theorem exi_follow {P : Comp V} (hs : SigSync P) {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (h : BI P s cm)
    (q : ExI P s cm) : ExI P (follow P s (revalAll P.A s.st)) cm := by
  have hw := i.inv.base.shownWF
  refine ⟨fun b hb => ?_, fun x hx hc hsg => ?_⟩
  · rcases hb with hb | hb
    · change b ∈ (revalAll P.A s.st).bs at hb
      rw [revalAll_bs] at hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      exact (revalB_rs hs hw (q.nb a (.inl ha))).nb
    · obtain ⟨g, hg, rfl⟩ := follow_mem.1 hb
      exact (revalB_rs hs (st := revalAll P.A s.st) hw (q.nb g (.inr hg))).nb
  · change Cmt s.st x at hc
    change Again (revalAll P.A s.st) x.expr
    have hp : Again s.st x.expr → Again (revalAll P.A s.st) x.expr := again_revalAll hs i (fun b hb => q.nb b (.inl hb)) hsg
    have hd := cmt_dd i h.ainv hc
    rcases hx with hx | hx | hx
    · rcases log_follow i h.ainv hx with h1 | ⟨b, hb, h1⟩ | ⟨r, hr, he, _⟩
      · exact hp (q.ex x (.inl h1) hc hsg)
      · exact ⟨_, revalAll_mem hb, ((revalB_rs hs hw (q.nb b (.inl hb))).ev x h1).2⟩
      · exact absurd he (hd.live.1.2 r hr)
    · rcases mem_follow_flog.1 hx with h1 | ⟨f, hf, hb, _⟩
      · exact hp (q.ex x (.inr (.inl h1)) hc hsg)
      · exact absurd hb.symm (old_ne i (cmt_old i hc) hf)
    · exact hp (q.ex x (.inr (.inr hx)) hc hsg)

theorem exi_mark {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : Raw P s) (q : ExI P s cm) :
    ExI P s (mark P s cm).cm := by
  refine ⟨q.nb, fun x hx hc hsg => ?_⟩
  rcases hx with hx | hx | hx
  · exact q.ex x (.inl hx) hc hsg
  · exact q.ex x (.inr (.inl hx)) hc hsg
  · rcases mem_mark.1 hx with hx | hx
    · exact q.ex x (.inr (.inr hx)) hc hsg
    · obtain ⟨j, _, _, ha, c, hj, rfl⟩ := mem_cmNow.1 hx
      rw [(i.inv.base.shownWF j c hj).2.1]; exact ha

/-- Every run of a merged batch is a run of one of the two batches; those of the later one stay. -/
theorem started_merge {P : Comp V} {a c : Batch V} (hc : NBr P c.runs) {j : Nat} (hj : P.A.sig j = true)
    (h : startedIn a.runs j = true ∨ startedIn c.runs j = true) : startedIn (mergeInto a c).runs j = true := by
  by_cases hd : startedIn c.runs j = true
  · obtain ⟨r, hr, he, hb⟩ := startedIn_iff.1 hd
    exact startedIn_iff.2 ⟨r, by simp [mergeInto, hr], he, hb⟩
  · rcases h with h | h
    · obtain ⟨r, hr, he, hb⟩ := startedIn_iff.1 h
      refine startedIn_iff.2 ⟨r, ?_, he, hb⟩
      simp only [mergeInto, List.mem_append, List.mem_filter, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
      refine .inr ⟨hr, fun r' hr' he' => hd (startedIn_iff.2 ⟨r', hr', he'.trans he, hc r' hr' (by rw [he', he]; exact hj)⟩)⟩
    · exact absurd h hd

theorem again_merge {P : Comp V} {st : St V} {a c : Batch V} (ha : a ∈ st.bs) (hac : a.id ≠ c.id)
    (hid : (st.bs.map (·.id)).Nodup) (hc : c ∈ st.bs) (hn : NBr P c.runs) {j : Nat} (hj : P.A.sig j = true) (h : Again st j) :
    Again (mergeSt P.A st a c) j := by
  obtain ⟨b, hb, h1⟩ := h
  by_cases hbc : b.id = c.id
  · obtain rfl := eq_of_id hid hb hc hbc
    exact ⟨_, mem_merged ha hac, started_merge hn hj (.inr h1)⟩
  · by_cases hba : b.id = a.id
    · obtain rfl := eq_of_id hid hb ha hba
      exact ⟨_, mem_merged ha hac, started_merge hn hj (.inl h1)⟩
    · exact ⟨b, mem_kept hb hbc hba, h1⟩

/-- The committed evaluation after a commit: the run of the batch, or the one before if the batch has no
  run of the expression (sec-commitbatch step 6). -/
theorem cmt_commit {st : St V} {c : Batch V} (hr : ready c = true) {x : Rid} (h : Cmt (commitB st c) x) :
    (ownRun c.runs x.expr = none ∧ Cmt st x) ∨ ∃ r ∈ c.runs, r.rid = x := by
  obtain ⟨y, hy, hyx⟩ := h
  change commitShown st c x.expr = some y at hy
  unfold commitShown at hy
  split at hy
  · rename_i r hr'
    obtain ⟨hrm, _⟩ := ownRun_mem hr'
    have ho : r.out.isSome = true := by
      simp only [ready, List.all_eq_true] at hr; exact hr r hrm
    split at hy
    · cases hy; exact .inr ⟨r, hrm, hyx⟩
    · rename_i ho'; rw [ho'] at ho; cases ho
  · rename_i hn; exact .inl ⟨hn, y, hy, hyx⟩

theorem exi_op {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm)
    (q : ExI P s cm) {s0 : St V} (o : Op P.A s.st s0) : ExI P { s with st := s0 } cm := by
  have r := raw_of i
  cases o with
  | @merge a c ha hc he =>
    have hac := Nat.ne_of_lt (earlier_iff.1 he).1
    refine ⟨fun b hb => ?_, fun x hx hct hsg => ?_⟩
    · rcases hb with hb | hb
      · rcases mem_mergeSt hb with ⟨h1, _, _⟩ | ⟨rfl, _⟩
        · exact q.nb b (.inl h1)
        · intro y hy
          rcases mergeInto_runs hy with h1 | h1
          · exact q.nb c (.inl hc) y h1
          · exact q.nb a (.inl ha) y h1
      · exact q.nb b (.inr hb)
    · change Cmt s.st x at hct
      refine again_merge ha hac i.inv.base.ids hc (q.nb c (.inl hc)) hsg ?_
      rcases hx with hx | hx
      · rcases log_op (.merge ha hc he) hx with h1 | ⟨a', _, ha', _, _, _, y, hy, he'⟩
        · exact q.ex x (.inl h1) hct hsg
        · exact absurd he' ((cmt_dd r h.ainv hct).live.1.1 a' ha' y (List.mem_filter.1 hy).1)
      · exact q.ex x (.inr hx) hct hsg
  | @commit c hc hr hn =>
    refine ⟨fun b hb => q.nb b (hb.imp (fun h => (mem_commitB.1 h).1) (fun h => h)), fun x hx hct hsg => ?_⟩
    have hx' : AbS s cm x := hx.imp (fun h => by
      rcases log_op (.commit hc hr hn) h with h1 | ⟨_, _, ha, _, _, hs, _⟩
      · exact h1
      · exfalso
        have := congrArg (fun st : St V => st.log) hs
        simp only [commitB, mergeSt, List.append_cancel_left_eq] at this
        cases hd : (dropped P.A _ _) with
        | nil => rw [hd] at this; cases this
        | cons y l => rw [hd] at this; cases this) (fun h => h)
    rcases cmt_commit hr hct with ⟨h1, h2⟩ | ⟨y, hy, he⟩
    · obtain ⟨b, hb, hst⟩ := q.ex x hx' h2 hsg
      refine ⟨b, mem_commitB.2 ⟨hb, fun hbc => ?_⟩, hst⟩
      obtain rfl := eq_of_id i.inv.base.ids hb hc hbc
      obtain ⟨y, hy, he, _⟩ := startedIn_iff.1 hst
      exact ownRun_eq_none.1 h1 y hy he
    · exact absurd he ((h.dd x hx').live.1.1 c hc y hy)
  | @reveal B hB =>
    refine ⟨q.nb, fun x hx hct hsg => ?_⟩
    have hx' : AbS s cm x := hx.imp (fun h => by
      simp only [revealB, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact h
      · cases h) (fun h => h)
    obtain ⟨y, hy, hyx⟩ := hct
    rcases revealShown_cases hy with h1 | ⟨_, z, hz, _, he⟩
    · exact q.ex x hx' ⟨y, h1, hyx⟩ hsg
    · exact absurd (he.symm.trans hyx) ((h.dd x hx').live.1.2 z (ownRun_mem hz).1)

theorem nbr_map {P : Comp V} {rs : List (Run V)} (h : NBr P rs) (y : Rid) (v : V) : NBr P (rs.map (resolveRun y v)) := by
  intro r hr hsg
  obtain ⟨r0, h0, rfl⟩ := List.mem_map.1 hr
  rw [resolveRun_rid] at hsg
  have : (resolveRun y v r0).blk = r0.blk := by unfold resolveRun; split <;> rfl
  rw [this]; exact h r0 h0 hsg

theorem exi_fpre {P : Comp V} {s : Pkg08Async03.FSt V} {cm : List Rid} (i : FInv P s) (h : BI P s cm)
    (q : ExI P s cm) (e : FEvent V) : ExI P (fpre P s e) cm := by
  have r := raw_of i
  cases e with
  | input e =>
    have hx' : ∀ {x}, AbS (fpre P s (.input e)) cm x → AbS s cm x := fun {x} hx => by
      cases e <;> exact hx.imp (fun h => (log_pre _).1 h) (fun h => h)
    have hct' : ∀ {x}, Cmt (fpre P s (.input e)).st x → Cmt s.st x := fun {x} ⟨c, hc, he⟩ => by
      refine ⟨c, ?_, he⟩
      cases e <;> (change (pre s.st _).shown _ = _ at hc; rwa [(pre_shown_rev s.st _).1] at hc)
    cases e with
    | update t ws =>
      refine ⟨fun b hb => ?_, fun x hx hct hsg => ?_⟩
      · rcases hb with hb | hb
        · simp only [fpre, pre] at hb
          split at hb
          · simp only [addBatch, List.mem_append, List.mem_singleton] at hb
            rcases hb with hb | rfl
            · exact q.nb b (.inl hb)
            · intro y hy; simp [newBatch] at hy
          · exact q.nb b (.inl hb)
        · exact q.nb b (.inr hb)
      · obtain ⟨b, hb, h1⟩ := q.ex x (hx' hx) (hct' hct) hsg
        refine ⟨b, ?_, h1⟩
        simp only [fpre, pre]
        split
        · simp [addBatch, hb]
        · exact hb
    | resolve y v =>
      refine ⟨fun b hb => ?_, fun x hx hct hsg => ?_⟩
      · rcases hb with hb | hb
        · simp only [fpre, pre] at hb
          split at hb
          · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
            exact nbr_map (q.nb b0 (.inl hb0)) y v
          · exact q.nb b (.inl hb)
        · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
          exact nbr_map (q.nb b0 (.inr hb0)) y v
      · obtain ⟨b, hb, h1⟩ := q.ex x (hx' hx) (hct' hct) hsg
        change Again (pre s.st (.resolve y v)) x.expr
        simp only [pre]
        split
        · exact ⟨_, List.mem_map_of_mem hb, by simp only; rw [startedIn_map]; exact h1⟩
        · exact ⟨b, hb, h1⟩
  | fork t ws =>
    simp only [fpre]
    split
    · refine ⟨fun b hb => ?_, fun x hx hct hsg => q.ex x hx hct hsg⟩
      rcases hb with hb | hb
      · exact q.nb b (.inl hb)
      · simp only [List.mem_append, List.mem_singleton] at hb
        rcases hb with hb | rfl
        · exact q.nb b (.inr hb)
        · intro y hy; simp [newBatch] at hy
    · exact q
  | commitFork t =>
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact q
    | some f =>
      obtain ⟨hfm, _⟩ := findFork_spec hff
      refine ⟨fun b hb => ?_, fun x hx hct hsg => ?_⟩
      · rcases hb with hb | hb
        · rcases mem_insertB hb with hb | rfl
          · exact q.nb b (.inl hb)
          · exact q.nb b (.inr hfm)
        · exact q.nb b (.inr (List.mem_filter.1 hb).1)
      · change Cmt s.st x at hct
        have hold : AbS s cm x → Again { s.st with bs := Pkg08Async03.insertB f s.st.bs, hist := s.st.hist ++ f.ws } x.expr := by
          intro hx
          obtain ⟨b, hb, h1⟩ := q.ex x hx hct hsg
          exact ⟨b, mem_insertB' hb (fun he => (r.fk f hfm).open' b hb (he ▸ r.inv.si.own b hb)), h1⟩
        rcases hx with hx | hx | hx
        · exact hold (.inl hx)
        · rcases List.mem_append.1 hx with hx | hx
          · exact hold (.inr (.inl hx))
          · obtain ⟨y, hy, hyx⟩ := List.mem_filterMap.1 hx
            split at hyx
            · rename_i hsy
              cases hs : s.st.shown y.rid.expr with
              | none => rw [hs] at hyx; cases hyx
              | some c =>
                rw [hs] at hyx; cases hyx
                rw [(r.inv.base.shownWF _ c hs).2.1]
                exact ⟨f, mem_insertB_self, startedIn_iff.2 ⟨y, hy, rfl, q.nb f (.inr hfm) y hy hsy⟩⟩
            · cases hyx
        · exact hold (.inr (.inr hx))
  | discard t =>
    simp only [fpre]
    cases hff : Pkg08Async03.findFork s t with
    | none => exact q
    | some f =>
      obtain ⟨hfm, _⟩ := findFork_spec hff
      refine ⟨fun b hb => q.nb b (hb.imp (fun h => h) (fun h => (List.mem_filter.1 h).1)), fun x hx hct hsg => ?_⟩
      change Cmt s.st x at hct
      refine q.ex x ?_ hct hsg
      rcases hx with hx | hx | hx
      · exact .inl hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inr (.inl hx)
        · obtain ⟨y, hy, he⟩ := List.mem_map.1 hx
          exact absurd he ((cmt_dd r h.ainv hct).fk f hfm y (List.mem_filter.1 hy).1)
      · exact .inr (.inr hx)

theorem exi_loop {P : Comp V} (hP : P.WF) (hs : SigSync P) {t : TSt V} (h : TLoop P t) : ExI P t.s t.cm := by
  refine tloop_ind hP (Q := fun s cm => ExI P s cm) ?_ (fun i b q e => exi_fpre i b q e) (fun r b q => exi_follow hs r b q)
    (fun r _ q => exi_mark r q) (@fun _ _ i b _ q _ o => exi_op i b q o) h
  refine ⟨fun b hb => ?_, fun x hx => ?_⟩
  · rcases hb with hb | hb <;> simp [Pkg08Async03.FSt.empty, St.empty] at hb
  · rcases hx with hx | hx | hx <;> simp [Pkg08Async03.FSt.empty, St.empty] at hx

end SvelteAsync.Full.Pkg08Async05
