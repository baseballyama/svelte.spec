/-
  Annex D.9 (SvelteAsync), work package 08-async-05: what a program observes.

  * async.fork.commit-superseded, step 9.a of sec-commitbatch: `covered_gone` (a fork all of whose sources
    one later committed batch has written is discarded: no other state is reachable), and
    `commit_superseded_once`, which states `commit_superseded` with the condition of the specification
    instead of the mark `gone` of the fork object;
  * async.abort.rerun, async.abort.fork-speculative, async.abort.fork-commit for the `AbortSignal` objects of
    the world of a program: `rerun_signal`, `kept_signal`, `fork_signal`, `commit_signal`,
    `commit_signal_included`.
-/
import SvelteAsync.Pkg08Async05Main

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd openId_iff)
open SvelteAsync.Full.Row08 (ErrO)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-! ## Step 9.a of CommitBatch -/

/-- One committed batch that is later than the fork `n` has written every source that the fork writes, and
  the fork writes at least one (sec-commitbatch step 9.a). `ids` are the batch and those merged into it. -/
def CoveredBy (st : St V) (n : Nat) (ws : List (W V)) (ids : List Nat) : Prop :=
  Ev.commit ids ∈ st.log ∧ (∀ i ∈ ids.head?, n < i) ∧ ∀ x ∈ ws, ∃ d ∈ st.done, d.src = x.src ∧ d.bid ∈ ids ∧ n < d.bid

/-- A committed write is new only if it comes from a batch that was open. -/
def DoneFrom (st st' : St V) : Prop := ∀ d ∈ st'.done, d ∈ st.done ∨ ∃ b ∈ st.bs, d.bid ∈ b.ids

theorem DoneFrom.trans {a b c : St V} (h1 : DoneFrom a b) (s : Sub a b) (h2 : DoneFrom b c) : DoneFrom a c := by
  intro d hd
  rcases h2 d hd with h | ⟨x, hx, hi⟩
  · exact h1 d h
  · exact .inr (s.2.1 x hx _ hi)

theorem doneFrom_op {A : App V} {st s0 : St V} (i : Inv6 A st) (o : Op A st s0) : DoneFrom st (revalAll A s0) := by
  intro d hd
  change d ∈ s0.done at hd
  cases o with
  | merge _ _ _ => exact .inl hd
  | @commit c hc _ _ =>
    rcases List.mem_append.1 hd with hd | hd
    · exact .inr ⟨c, hc, i.si.wsIds c hc d hd⟩
    · exact .inl hd
  | reveal _ => exact .inl hd

theorem doneFrom_after {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (e : FEvent V) :
    DoneFrom (fpre P t.s e).st (tstep P t e).s.st := by
  have h0 : DoneFrom (fpre P t.s e).st (fstart P t.s e).st := fun d hd => .inl hd
  have s0 : Sub (fpre P t.s e).st (fstart P t.s e).st := sub_revalAll P.A _
  have i1 := floop_inv hP (tloop_floop (TLoop.start e h))
  have h1 : DoneFrom (fpre P t.s e).st (ffirst P t.s e).st ∧ Sub (fpre P t.s e).st (ffirst P t.s e).st := by
    rcases ffirst_cases (P := P) t.s e with ⟨s1, o, he⟩ | he
    · rw [he]
      exact ⟨h0.trans s0 (doneFrom_op i1.inv o), s0.trans ((sub_op o).trans (sub_revalAll P.A s1))⟩
    · rw [he]; exact ⟨h0, s0⟩
  have h2 : ∀ (n : Nat) {u : TSt V}, TLoop P u → DoneFrom u.s.st (tstab P n u).s.st := by
    intro n
    induction n with
    | zero => intro u _ d hd; exact .inl hd
    | succ n ih =>
      intro u hu
      simp only [tstab]
      split
      · intro d hd; exact .inl hd
      · rename_i s' he
        have hn := ih (TLoop.next hu he)
        obtain ⟨s1, o, hs⟩ := fadvance_cases he
        have iu := floop_inv hP (tloop_floop hu)
        have hd : DoneFrom u.s.st s'.st := by rw [hs]; exact doneFrom_op iu.inv o
        have hsb : Sub u.s.st s'.st := by rw [hs]; exact (sub_op o).trans (sub_revalAll P.A s1)
        exact hd.trans hsb hn
  exact h1.1.trans h1.2 (h2 _ (TLoop.first e h))

theorem commitsOf_app (l m : List Ev) : commitsOf (l ++ m) = commitsOf l ++ commitsOf m := by
  unfold commitsOf; exact List.filterMap_append

theorem mem_commits {l : List Ev} {ids : List Nat} : ids ∈ commitsOf l ↔ Ev.commit ids ∈ l := by
  unfold commitsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, h⟩
    cases e with
    | commit ids' => cases h; exact he
    | _ => cases h
  · intro h; exact ⟨_, h, rfl⟩

theorem fpre_done {P : Comp V} (s : Pkg08Async03.FSt V) (e : FEvent V) : (fpre P s e).st.done = s.st.done := by
  cases e with
  | input e => cases e <;> (simp only [fpre, pre]; split <;> rfl)
  | fork t ws => simp only [fpre]; split <;> rfl
  | commitFork t => simp only [fpre]; split <;> rfl
  | discard t => simp only [fpre]; split <;> rfl

/-- An input after which a later committed batch covers a fork that was not covered before discards it. -/
theorem covered_step {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (e : FEvent V) {n : Nat} {ws : List (W V)} (hne : ws ≠ [])
    (hf : (n, ws) ∈ fsk (tstep P t e).s) (hold : ∀ ids, ¬ CoveredBy t.s.st n ws ids) {ids : List Nat}
    (hc : CoveredBy (tstep P t e).s.st n ws ids) : n ∈ goneNow t.s.st (tstep P t e).s := by
  have i := freach_inv hP (treach_freach h)
  have k0 := keep_fpre i e
  have k1 := keep_after hP h e
  obtain ⟨_, ext, hl, _⟩ := k0.trans k1
  obtain ⟨_, ext0, hl0, _⟩ := k0
  obtain ⟨h1, h2, h3⟩ := hc
  rw [hl] at h1
  rcases List.mem_append.1 h1 with h1 | h1
  · -- an old commit has received no write
    refine absurd ⟨h1, h2, fun x hx => ?_⟩ (hold ids)
    obtain ⟨d, hd, g1, g2, g3⟩ := h3 x hx
    rcases doneFrom_after hP h e d hd with hd | ⟨b, hb, hi⟩
    · rw [fpre_done] at hd; exact ⟨d, hd, g1, g2, g3⟩
    · exact absurd hi (((fpre_raw i e).inv.si.cmt ids (by rw [hl0]; exact List.mem_append_left _ h1) _ g2).2 b hb)
  · obtain ⟨f, hfm, hfe⟩ := List.mem_map.1 hf
    simp only [Prod.mk.injEq] at hfe
    refine List.mem_map.2 ⟨f, List.mem_filter.2 ⟨hfm, ?_⟩, hfe.1⟩
    have hids : ids ≠ [] := by
      rintro rfl
      cases ws with
      | nil => exact hne rfl
      | cons x l => obtain ⟨d, _, _, g, _⟩ := h3 x (by simp); cases g
    simp only [obsolete, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff]
    refine ⟨by rw [hfe.2]; exact hne, ids, ?_, ⟨by rw [hfe.1]; exact h2, hids⟩, fun x hx => ?_⟩
    · rw [hl, commitsOf_app, List.drop_left]; exact mem_commits.2 h1
    · rw [hfe.2] at hx
      obtain ⟨d, hd, g1, g2, g3⟩ := h3 x hx
      exact ⟨d, hd, ⟨g1, g2⟩, by rw [hfe.1]; exact g3⟩

/-- Every fork object that is active and not marked is covered by no committed batch. -/
def CovInv (w : World V R) : Prop :=
  ∀ o ∈ w.objs, o.sta = .active → o.gone = false → o.ws ≠ [] → ∀ ids, ¬ CoveredBy w.t.s.st o.id o.ws ids

theorem cov_mstep {P : Comp V} (hP : P.WF) {J : ErrO R} {w w' : World V R} (i : PInv P J w) (c : CovInv w) (e : FEvent V)
    (i' : PInv P J w') (ht : w'.t = (mstep P J w e).t)
    (ho : ∀ o ∈ w'.objs, o.sta = .active → o.gone = false →
      ∃ o0 ∈ w.objs, o0.id = o.id ∧ o0.ws = o.ws ∧ o0.sta = .active ∧ o0.gone = false ∧ o.id ∉ goneNow w.t.s.st (tstep P w.t e).s) :
    CovInv w' := by
  intro o hom h1 h2 hne ids hc
  obtain ⟨o0, h0, g1, g2, g3, g4, g5⟩ := ho o hom h1 h2
  obtain ⟨_, d2, d3, _⟩ := discards hP (goneNow w.t.s.st (tstep P w.t e).s) (TReach.step e i.r)
  have ht' : w'.t = (goneNow w.t.s.st (tstep P w.t e).s).foldl (fun t i => tstep P t (.discard i)) (tstep P w.t e) := ht
  obtain ⟨f, hf, f1, f2⟩ := mem_live i'.ob hom h1 h2
  have hfs : (o.id, o.ws) ∈ fsk (tstep P w.t e).s := by
    have : (o.id, o.ws) ∈ fsk w'.t.s := List.mem_map.2 ⟨f, hf, by rw [f1, f2]⟩
    rw [ht', d3] at this
    exact (List.mem_filter.1 this).1
  rw [ht', d2] at hc
  refine g5 (covered_step hP i.r e hne hfs (fun ids' h => ?_) hc)
  rw [← g1, ← g2] at h
  exact c o0 h0 g3 g4 (by rw [g2]; exact hne) ids' h

theorem mark_back {G : List Nat} {l : List (FObj V)} {o : FObj V} (h : o ∈ l.map (FObj.markGone G)) (hg : o.gone = false) :
    ∃ o0 ∈ l, o0 = o ∧ o.id ∉ G := by
  obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 h
  by_cases hG : o0.id ∈ G
  · simp [FObj.markGone, hG] at hg
  · have : o0.markGone G = o0 := by simp [FObj.markGone, hG]
    exact ⟨o0, h0, this.symm, by rw [this]; exact hG⟩

theorem cov_same {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (c : CovInv w) (e : FEvent V)
    {w' : World V R} (i' : PInv P J w') (ht : w'.t = (mstep P J w e).t) (ho : w'.objs = (mstep P J w e).objs) : CovInv w' := by
  refine cov_mstep hP i c e i' ht (fun o hom h1 h2 => ?_)
  rw [ho] at hom
  obtain ⟨o0, h0, rfl, h3⟩ := mark_back (l := w.objs) hom h2
  exact ⟨o0, h0, rfl, rfl, h1, h2, h3⟩

theorem cov_flush {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (c : CovInv w) : CovInv (flushW P J w) := by
  have i' := pinv_flush hP i
  unfold flushW at i' ⊢
  split
  · exact c
  · rename_i h
    rw [ite_eq_right h] at i'
    exact cov_same hP i c _ i' rfl rfl

theorem become_active {n : Nat} {s : FSta} (hs : s ≠ .active) {o : FObj V} (h : (o.become n s).sta = .active) : o.become n s = o := by
  unfold FObj.become at h ⊢
  split at h
  · exact absurd h hs
  · rename_i h'; rw [ite_eq_right h']

/-- `commit()` and `discard()` keep the invariant. -/
theorem cov_become {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (c : CovInv w) (e : FEvent V) {n : Nat} {s : FSta}
    (hs : s ≠ .active) {w' : World V R} (i' : PInv P J w') (ht : w'.t = (mstep P J w e).t)
    (ho : w'.objs = (mstep P J w e).objs.map (FObj.become n s)) : CovInv w' := by
  refine cov_mstep hP i c e i' ht (fun o hom h1 h2 => ?_)
  rw [ho] at hom
  obtain ⟨o1, hm, rfl⟩ := List.mem_map.1 hom
  have hb := become_active hs h1
  rw [hb] at h1 h2 ⊢
  obtain ⟨o0, h0, rfl, h3⟩ := mark_back (l := w.objs) hm h2
  exact ⟨o0, h0, rfl, rfl, h1, h2, h3⟩

theorem cov_reach {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) : CovInv w := by
  induction h with
  | init => intro o ho; cases ho
  | write i v _ ih => exact ih
  | flush h ih => exact cov_flush hP (wreach_inv hP h) ih
  | @fork w eff fn h ih =>
    have i := wreach_inv hP h
    cases eff with
    | true => exact ih
    | false =>
      cases hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] with
      | mk ws res =>
        cases res with
        | error e => rw [forkW_error hP i fn hr]; exact cov_flush hP i ih
        | ok u =>
          have i1 := pinv_flush hP i
          have c1 := cov_flush hP i ih
          have hw := wreach_inv hP (WReach.fork (J := J) false fn h)
          rw [forkW_ok hr] at hw ⊢
          generalize flushW P J w = w1 at *
          intro o ho h1 h2 hne ids hc
          have hst : (mstep P J w1 (.fork w1.t.s.st.clock ws)).t.s.st = { w1.t.s.st with clock := w1.t.s.st.clock + 1 } := by
            rw [mstep_st hP i1.r, (fork_aborts_nothing hP i1.r _ _).2.2]; simp only [Nat.le_refl, ↓reduceIte]
          change CoveredBy (mstep P J w1 (.fork w1.t.s.st.clock ws)).t.s.st o.id o.ws ids at hc
          rw [hst] at hc
          rcases List.mem_append.1 ho with ho | ho
          · obtain ⟨o0, h0, rfl, _⟩ := mark_back (l := w1.objs) ho h2
            exact c1 o0 h0 h1 h2 hne ids hc
          · rw [List.mem_singleton.1 ho] at hc hne
            obtain ⟨g1, _, g3⟩ := hc
            cases hl : (newBatch w1.t.s.st.clock ws).ws with
            | nil => exact hne hl
            | cons x l =>
              obtain ⟨d, _, _, g4, g5⟩ := g3 x (by simp only [hl]; simp)
              have := ((freach_inv hP (treach_freach i1.r)).inv.si.cmt ids g1 _ g4).1
              simp only at g5
              omega
  | @commit w n h ih =>
    have i := wreach_inv hP h
    have i' := pinv_commit hP i n
    cases ho : w.obj n with
    | none => have : commitW P J w n = w := by unfold commitW; rw [ho]
              rw [this]; exact ih
    | some o =>
      exact cov_become hP i ih (.commitFork n) (n := n) (s := .committed) (by intro h; cases h) i'
        (by unfold commitW; rw [ho]) (by unfold commitW; rw [ho])
  | @discard w n h ih =>
    have i := wreach_inv hP h
    have i' := pinv_discard hP i n
    cases ho : w.obj n with
    | none => have : discardW P J w n = w := by unfold discardW; rw [ho]
              rw [this]; exact ih
    | some o =>
      exact cov_become hP i ih (.discard n) (n := n) (s := .discarded) (by intro h; cases h) i'
        (by unfold discardW; rw [ho]) (by unfold discardW; rw [ho])
  | settle r v h ih =>
    have i := wreach_inv hP h
    exact cov_same hP i ih _ (pinv_input hP i (.resolve r v) _) rfl rfl

/-- **Step 9.a of CommitBatch discards every fork that it has to** (sec-commitbatch,
  async.fork.commit-superseded): in every reachable world, if one committed batch later than the active fork
  `n` has written every source that the fork writes, the batch of the fork has been discarded. -/
theorem covered_gone {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .active) (hne : o.ws ≠ []) {ids : List Nat} (hc : CoveredBy w.t.s.st n o.ws ids) : o.gone = true := by
  obtain ⟨hom, hid⟩ := obj_spec ho
  cases hg : o.gone with
  | true => rfl
  | false => exact absurd (hid ▸ hc) (cov_reach hP h o hom hs hg hne ids)

/-- **`commit()` of a fork whose sources a later committed batch has all written**
  (async.fork.commit-superseded): in every reachable world, if one committed batch later than the active fork
  has written every source that the fork writes, `commit()` changes nothing but the state of the fork object,
  and the promise that it returns is resolved, also when the fork had pending work. -/
theorem commit_superseded_once {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .active) (hne : o.ws ≠ []) {ids : List Nat} (hc : CoveredBy w.t.s.st n o.ws ids) :
    commitW P J w n = { w with objs := w.objs.map (FObj.become n .committed), proms := w.proms ++ [(n, .resolved)] } :=
  (commit_superseded hP h ho (covered_gone hP h ho hs hne hc) (by rw [hs]; intro h; cases h)).2

/-! ## The signals of a program -/

theorem mstep_later {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (e : FEvent V) :
    TLater P w.t (mstep P J w e).t :=
  (tstep_later i.r e).trans (discards hP _ (TReach.step e i.r)).2.2.2

theorem flush_later {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) : TLater P w.t (flushW P J w).t := by
  unfold flushW; split
  · exact .refl
  · exact mstep_later hP i _

theorem wstep_later {P : Comp V} (hP : P.WF) {J : ErrO R} {w w' : World V R} (i : PInv P J w) (s : WStep P J w w') : TLater P w.t w'.t := by
  cases s with
  | write i v => exact .refl
  | flush => exact flush_later hP i
  | fork eff fn =>
    cases eff with
    | true => exact .refl
    | false =>
      cases hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] with
      | mk ws res =>
        cases res with
        | error e => rw [forkW_error hP i fn hr]; exact flush_later hP i
        | ok u => rw [forkW_ok hr]; exact (flush_later hP i).trans (mstep_later hP (pinv_flush hP i) _)
  | commit n =>
    unfold commitW; split
    · exact .refl
    · exact mstep_later hP i _
  | discard n =>
    unfold discardW; split
    · exact .refl
    · exact mstep_later hP i _
  | settle r v => exact mstep_later hP i _

theorem wlater_later {P : Comp V} (hP : P.WF) {J : ErrO R} {w w' : World V R} (h : WReach P J w) (l : WLater P J w w') : TLater P w.t w'.t := by
  induction l with
  | refl => exact .refl
  | step l1 s ih => exact ih.trans (wstep_later hP (wreach_inv hP (wlater_reach h l1)) s)

/-- The `AbortSignal` object of an evaluation is aborted exactly when the runtime has aborted it. -/
theorem signal_ab {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) (x : Rid) :
    (w.sigs x).aborted = true ↔ Ab w.t x := by
  rw [(wreach_inv hP h).sg x, ← mem_aborts]
  unfold sigOf
  by_cases hx : x ∈ aborts w.t
  · rw [ite_eq_left hx]; exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [ite_eq_right hx]; exact ⟨fun h => (by cases h), fun h => absurd h hx⟩

/-- **The signal of a replaced evaluation is aborted** (async.abort.rerun, async.abort.fork-commit), for every
  component and every program. Let `x` be a started run in a reachable world `w0`. In every later world, and
  so when the flush, the call of `commit()` or the settlement that led to it returns: if the open batch `b`
  has another started evaluation `y` of the expression, and `x` is part of the view of `b` (the committed
  evaluation, or one of `b`, or of an earlier open batch that is included in the view), the `AbortSignal` of
  `x` is aborted. -/
theorem rerun_signal {P : Comp V} (hP : P.WF) {J : ErrO R} {w0 w : World V R} (h : WReach P J w0) (l : WLater P J w0 w) {x : Rid}
    (hx : Evl w0.t.s x) (hsg : P.A.sig x.expr = true) {b : Batch V} (hb : b ∈ w.t.s.st.bs) {y : Run V} (hy : y ∈ b.runs)
    (hyb : y.blk = false) (hj : y.rid.expr = x.expr) (hyx : y.rid ≠ x) (hv : InViewOf w.t.s.st b x) : (w.sigs x).aborted = true :=
  (signal_ab hP (wlater_reach h l) x).2
    (rerun_aborts hP (treach_loop (wreach_inv hP h).r) hx hsg (wlater_later hP h l) (wreach_inv hP (wlater_reach h l)).r hb hy hyb hj hyx hv)

/-- **The signal of a run that is not replaced is not aborted** (async.abort.rerun, "MUST NOT be aborted
  then"), for every component and every program: in every reachable world, the `AbortSignal` of a run that an
  open batch, a fork or content that does not show yet still has is not aborted. -/
theorem kept_signal {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {x : Rid} (hx : Evl w.t.s x) :
    (w.sigs x).aborted = false := by
  cases ha : (w.sigs x).aborted with
  | false => rfl
  | true => exact absurd ((signal_ab hP h x).1 ha) (not_included_kept hP (treach_loop (wreach_inv hP h).r) hx)

/-- **The call of `fork()` aborts no signal** (async.abort.fork-speculative), for every component and every
  function: the signals of all evaluations that are not in the new fork are those after the flush of the
  changes that were pending. -/
theorem fork_signal {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) (eff : Bool) (fn : Fn V) {x : Rid}
    (hx : x.bid ≠ (flushW P J w).t.s.st.clock) (hc : eff = false ∨ w.cur = []) :
    ((forkW P J eff w fn).1.sigs x).aborted = ((flushW P J w).sigs x).aborted := by
  have i := wreach_inv hP h
  cases eff with
  | true =>
    have hw : flushW P J w = w := by
      rcases hc with hc | hc
      · cases hc
      · unfold flushW; rw [hc]; rfl
    rw [hw]; rfl
  | false =>
    have hiff : ((forkW P J false w fn).1.sigs x).aborted = true ↔ ((flushW P J w).sigs x).aborted = true := by
      rw [signal_ab hP (.fork false fn h), signal_ab hP (.flush h)]
      cases hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] with
      | mk ws res =>
        cases res with
        | error e => rw [forkW_error hP i fn hr]
        | ok u =>
          rw [forkW_ok hr]
          have i1 := pinv_flush hP i
          have hm : (mstep P J (flushW P J w) (.fork (flushW P J w).t.s.st.clock ws)).t =
              tstep P (flushW P J w).t (.fork (flushW P J w).t.s.st.clock ws) := by
            simp only [mstep, commits_fork hP i1.r, List.foldl_nil]
          show Ab (mstep P J (flushW P J w) _).t x ↔ _
          rw [hm]
          exact (fork_aborts_nothing hP i1.r _ ws).1 x hx
    cases h1 : ((forkW P J false w fn).1.sigs x).aborted <;> cases h2 : ((flushW P J w).sigs x).aborted
    · rfl
    · rw [hiff.2 h2] at h1; cases h1
    · rw [hiff.1 h1] at h2; cases h2
    · rfl

/-- A signal that the machine aborts in `commitFork` is aborted when the call of `commit()` returns. -/
theorem commit_ab {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V} (ho : w.obj n = some o) {x : Rid}
    (ha : Ab (tstep P w.t (.commitFork n)) x) : ((commitW P J w n).sigs x).aborted = true := by
  have i := wreach_inv hP h
  rw [signal_ab hP (.commit n h), (commitW_t ho).1]
  exact ab_later hP (discards hP _ (TReach.step (.commitFork n) i.r)).2.2.2 ha

/-- **`commit()` aborts the signal of the committed evaluation that the fork replaces**
  (async.abort.fork-commit), for every component and every program: when `commit()` returns, the `AbortSignal`
  of the committed evaluation of every expression that the fork has evaluated is aborted. -/
theorem commit_signal {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V} (ho : w.obj n = some o)
    {f : Batch V} (hf : Pkg08Async03.findFork w.t.s n = some f) {y : Run V} (hy : y ∈ f.runs) (hsg : P.A.sig y.rid.expr = true) {x : Rid}
    (hj : x.expr = y.rid.expr) (hx : Cmt w.t.s.st x) : ((commitW P J w n).sigs x).aborted = true :=
  commit_ab hP h ho (commit_aborts_committed hP (wreach_inv hP h).r hf hy hsg hj hx)

/-- **`commit()` aborts the signals of the runs that are included in the view of the fork**
  (async.abort.fork-commit): the same for the started runs of the earlier open batches that overlap the fork,
  for components in which the expressions that request signals read no async derived. -/
theorem commit_signal_included {P : Comp V} (hP : P.WF) (hs : SigSync P) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) {f : Batch V} (hf : Pkg08Async03.findFork w.t.s n = some f) {y : Run V} (hy : y ∈ f.runs)
    (hsg : P.A.sig y.rid.expr = true) {a : Batch V} (ha : a ∈ w.t.s.st.bs) (hlt : a.id < f.id) (hov : Overlap a f) {r : Run V} (hr : r ∈ a.runs)
    (hb : r.blk = false) (hj : r.rid.expr = y.rid.expr) : ((commitW P J w n).sigs r.rid).aborted = true :=
  commit_ab hP h ho (commit_aborts hP hs (wreach_inv hP h).r hf hy hsg hj (.inr ⟨a, ha, hlt, hov, r, hr, rfl, hb⟩))

end SvelteAsync.Full.Pkg08Async05
