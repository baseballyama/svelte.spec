/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the requirements of fork objects
  (sec-async-fork-client).

  * async.fork.commit: `commit_reads`, `commit_settled`, `commit_overlap`, `commit_unsettled`,
    `commit_later`, `commit_hidden`;
  * async.fork.commit-promise: `promise_fate`, `promise_resolves`, `promise_kept`;
  * async.fork.commit-superseded: `commit_superseded`, `commit_no_effect`, `superseded_later`;
  * async.fork.commit-again: `commit_again`;
  * async.fork.discard-after-commit: `discard_after_commit`;
  * async.fork.commit-discarded: `commit_discarded`, `promise_kept`;
  * async.fork.timing: `fork_timing`, `inner_fork_timing`, `effect_fork_timing`, `fork_flushes`;
  * async.fork.throws: `fork_throws`;
  * async.abort.reason: `abort_reason`, `abort_reason_destroy`.
-/
import SvelteAsync.Pkg08Async05Values

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup latest_spec latest_none)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd openId_iff)
open SvelteAsync.Full.Row08 (ErrO)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-! ## async.fork.commit-again, async.fork.discard-after-commit, async.fork.commit-discarded -/

theorem become_done {n : Nat} {s : FSta} {o : FObj V} (h : o.sta ≠ .active) : o.become n s = o := by
  unfold FObj.become; rw [ite_eq_right (fun h' => h h'.2)]

theorem become_all {n : Nat} {s : FSta} {objs : List (FObj V)} (hn : (objs.map (·.id)).Nodup) {o : FObj V} (ho : o ∈ objs) (hid : o.id = n)
    (h : o.sta ≠ .active) : objs.map (FObj.become n s) = objs := by
  conv => rhs; rw [← List.map_id objs]
  refine List.map_congr_left (fun x hx => ?_)
  by_cases he : x.id = n
  · rw [eq_of_oid hn hx ho (he.trans hid.symm)]; exact become_done h
  · unfold FObj.become; rw [ite_eq_right (fun h' => he h'.1)]; rfl

theorem fpre_nofork {P : Comp V} {s : Pkg08Async03.FSt V} {n : Nat} (h : Pkg08Async03.findFork s n = none) :
    fpre P s (.commitFork n) = s ∧ fpre P s (.discard n) = s := by simp only [fpre, h, and_self]

/-- `commit()` of a fork whose object is not active changes nothing but the list of promises. -/
theorem commit_inert {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta ≠ .active) :
    commitW P J w n = { w with proms := w.proms ++ [(n, if o.sta = .discarded then .rejected .discarded
        else if openId w.t.s.st n then .pending else .resolved)] } := by
  have i := wreach_inv hP h
  obtain ⟨hom, hid⟩ := obj_spec ho
  have hnf : Pkg08Async03.findFork w.t.s n = none := hid ▸ no_fork i.ob hom (by simp [FObj.live, hs])
  unfold commitW
  simp only [ho, mstep_noop hP i (fpre_nofork hnf).1, become_all i.ob.nd hom hid hs]

/-- **A second `commit()` applies nothing** (async.fork.commit-again). In every reachable world, `commit()`
  of a fork that has been committed leaves the batches, the committed state, the pending changes, the fork
  objects and the signals as they are, so every value that is read and the DOM are the same; it returns a
  new promise, which is pending while an open batch carries the batch of the fork and resolved otherwise
  (`promise_fate`), and never rejected. -/
theorem commit_again {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .committed) :
    commitW P J w n = { w with proms := w.proms ++ [(n, if openId w.t.s.st n then .pending else .resolved)] } := by
  rw [commit_inert hP h ho (by rw [hs]; intro h; cases h), hs]; rfl

/-- **`discard()` after `commit()` has no effect** (async.fork.discard-after-commit): in every reachable
  world, it changes nothing at all. -/
theorem discard_after_commit {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .committed) : discardW P J w n = w := by
  have i := wreach_inv hP h
  obtain ⟨hom, hid⟩ := obj_spec ho
  have hna : o.sta ≠ .active := by rw [hs]; intro h; cases h
  have hnf : Pkg08Async03.findFork w.t.s n = none := hid ▸ no_fork i.ob hom (by simp [FObj.live, hs])
  unfold discardW
  simp only [ho, mstep_noop hP i (fpre_nofork hnf).2, become_all i.ob.nd hom hid hna]

/-- **`commit()` of a discarded fork rejects** (async.fork.commit-discarded): in every reachable world, the
  returned promise is rejected with the error `fork_discarded`, and nothing else changes. -/
theorem commit_discarded {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .discarded) :
    commitW P J w n = { w with proms := w.proms ++ [(n, .rejected .discarded)] } := by
  rw [commit_inert hP h ho (by rw [hs]; intro h; cases h), hs]; rfl

theorem find_map_id {f : FObj V → FObj V} (hf : ∀ o, (f o).id = o.id) (n : Nat) : ∀ (l : List (FObj V)),
    (l.map f).find? (fun o => decide (o.id = n)) = (l.find? (fun o => decide (o.id = n))).map f
  | [] => rfl
  | o :: l => by
    simp only [List.map_cons, List.find?_cons, hf]
    split
    · rfl
    · exact find_map_id hf n l

theorem mstep_obj {P : Comp V} {J : ErrO R} (w : World V R) (e : FEvent V) (n : Nat) :
    (mstep P J w e).obj n = (w.obj n).map (FObj.markGone (goneNow w.t.s.st (tstep P w.t e).s)) :=
  find_map_id (fun o => (markGone_id _ o).1) n w.objs

/-- After `commit()` the fork is committed, and after `discard()` it is discarded, unless it was discarded
  or committed before (sec-async-fork-client). -/
theorem call_state {P : Comp V} {J : ErrO R} (w : World V R) {n : Nat} {o : FObj V} (ho : w.obj n = some o) :
    (∃ o', (commitW P J w n).obj n = some o' ∧ o'.sta = if o.sta = .active then .committed else o.sta) ∧
      ∃ o', (discardW P J w n).obj n = some o' ∧ o'.sta = if o.sta = .active then .discarded else o.sta := by
  have hid := (obj_spec ho).2
  have key : ∀ (s : FSta) (e : FEvent V), ∃ o', (((mstep P J w e).objs.map (FObj.become n s)).find? (fun o => decide (o.id = n))) = some o' ∧
      o'.sta = if o.sta = .active then s else o.sta := by
    intro s e
    rw [find_map_id (fun o => (become_id n s o).1)]
    have := mstep_obj (P := P) (J := J) w e n
    unfold World.obj at this ho
    rw [this, ho]
    refine ⟨_, rfl, ?_⟩
    obtain ⟨m1, _, m3⟩ := markGone_id (goneNow w.t.s.st (tstep P w.t e).s) o
    unfold FObj.become
    by_cases h : o.sta = .active
    · rw [ite_eq_left ⟨m1.trans hid, m3.trans h⟩, ite_eq_left h]
    · rw [ite_eq_right (fun h' => h (m3 ▸ h'.2)), ite_eq_right h]; exact m3
  constructor
  · unfold commitW World.obj
    unfold World.obj at ho
    simp only [ho]; exact key .committed _
  · unfold discardW World.obj
    unfold World.obj at ho
    simp only [ho]; exact key .discarded _

/-! ## async.fork.commit-promise -/

/-- **The promises of `commit()`** (async.fork.commit-promise, async.fork.commit-again,
  async.fork.commit-discarded, async.fork.commit-superseded). In every reachable world, for every promise
  that a call of `commit()` of the fork `n` returned:
  * it is pending exactly while an open batch carries the batch of the fork, which waits for a run whose
    promise has not settled, and the batch of the fork has not been committed;
  * if it has resolved, the batch of the fork has been committed with all its writes, or later batches
    had written all its sources before `commit()` was called;
  * it is rejected only with `fork_discarded`, and only when the fork is discarded. -/
theorem promise_fate {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {p : PSta V} (hp : (n, p) ∈ w.proms) :
    ∃ o, w.obj n = some o ∧
      (p = .pending → o.sta = .committed ∧ ¬ Cmtd w.t.s.st n ∧ ∃ b ∈ w.t.s.st.bs, n ∈ b.ids ∧ Waits b ∧ ∀ x ∈ o.ws, x ∈ b.ws) ∧
      (p = .resolved → o.sta = .committed ∧ ((Cmtd w.t.s.st n ∧ ∀ x ∈ o.ws, x ∈ w.t.s.st.done) ∨ Superseded w.t.s.st n o.ws)) ∧
      ∀ e, p = .rejected e → e = .discarded ∧ o.sta = .discarded := by
  have i := wreach_inv hP h
  have iv := freach_inv hP (treach_freach i.r)
  obtain ⟨o, hom, hid, hs⟩ := i.pr _ hp
  simp only at hid
  have hob : w.obj n = some o := by
    cases hf : w.obj n with
    | none =>
      have := List.find?_eq_none.1 hf o hom
      simp [hid] at this
    | some o' =>
      obtain ⟨h1, h2⟩ := obj_spec hf
      rw [eq_of_oid i.ob.nd h1 hom (h2.trans hid.symm)]
  refine ⟨o, hob, fun he => ?_, fun he => ?_, fun e he => ?_⟩
  · subst he
    have hop := i.pend _ hp rfl
    obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
    have hnc : ¬ Cmtd w.t.s.st n := by
      rintro ⟨ids, h1, h2⟩
      exact (iv.inv.si.cmt ids h1 n h2).2 b hb hi
    refine ⟨hs, hnc, b, hb, hi, open_waits hP (treach_freach i.r) b hb, ?_⟩
    have hg : o.gone = false := by
      cases hg : o.gone with
      | false => rfl
      | true => exact absurd (hid ▸ hi) ((i.ob.nv o hom (.inl hg)).ids b hb)
    rcases i.ob.co o hom hs hg with ⟨b', hb', h1, h2⟩ | ⟨h1, _⟩
    · have hbb : b' = b := by
        by_cases hne : b'.id = b.id
        · exact eq_of_id iv.inv.base.ids hb' hb hne
        · exact absurd (hid ▸ hi) (iv.inv.si.disj b' hb' b hb hne _ h1)
      rw [← hbb]; exact h2
    · exact absurd (hid ▸ h1) hnc
  · subst he
    refine ⟨hs.1, ?_⟩
    cases hg : o.gone with
    | true => exact .inr (hid ▸ i.ob.go o hom hg)
    | false =>
      rcases i.ob.co o hom hs.1 hg with ⟨b, hb, h1, _⟩ | h1
      · have := openId_iff.2 ⟨b, hb, h1⟩
        rw [hid] at this
        have h2 := hs.2
        simp only at h2
        rw [h2] at this; cases this
      · exact .inl (hid ▸ h1)
  · subst he; exact hs

/-- The operations of a program (sec-async-fork-client). -/
inductive WStep (P : Comp V) (J : ErrO R) (w : World V R) : World V R → Prop where
  | write (i : Nat) (v : V) : WStep P J w (writeW P w i v)
  | flush : WStep P J w (flushW P J w)
  | fork (eff : Bool) (fn : Fn V) : WStep P J w (forkW P J eff w fn).1
  | commit (n : Nat) : WStep P J w (commitW P J w n)
  | discard (n : Nat) : WStep P J w (discardW P J w n)
  | settle (r : Rid) (v : V) : WStep P J w (settleW P J w r v)

theorem wstep_reach {P : Comp V} {J : ErrO R} {w w' : World V R} (h : WReach P J w) (s : WStep P J w w') : WReach P J w' := by
  cases s with
  | write i v => exact .write i v h
  | flush => exact .flush h
  | fork eff fn => exact .fork eff fn h
  | commit n => exact .commit n h
  | discard n => exact .discard n h
  | settle r v => exact .settle r v h

/-- Later worlds. -/
inductive WLater (P : Comp V) (J : ErrO R) (w : World V R) : World V R → Prop where
  | refl : WLater P J w w
  | step {w1 w2 : World V R} : WLater P J w w1 → WStep P J w1 w2 → WLater P J w w2

theorem wlater_reach {P : Comp V} {J : ErrO R} {w w' : World V R} (h : WReach P J w) (l : WLater P J w w') : WReach P J w' := by
  induction l with
  | refl => exact h
  | step _ s ih => exact wstep_reach ih s

/-- The promises keep their places, and those that have settled keep their states. -/
def PromLe (a b : List (Nat × PSta V)) : Prop :=
  ∀ (k n : Nat) (p : PSta V), a[k]? = some (n, p) → ∃ q : PSta V, b[k]? = some (n, q) ∧ (p ≠ .pending → q = p)

theorem promLe_map {st : St V} (l m : List (Nat × PSta V)) : PromLe l (l.map (settleP st) ++ m) := by
  intro k n p h
  have hk : k < l.length := (List.getElem?_eq_some_iff.1 h).1
  rw [List.getElem?_append_left (by simpa using hk), List.getElem?_map, h]
  cases p with
  | pending => exact ⟨_, rfl, fun h => absurd rfl h⟩
  | resolved => exact ⟨_, rfl, fun _ => rfl⟩
  | rejected e => exact ⟨_, rfl, fun _ => rfl⟩

theorem promLe_refl (l : List (Nat × PSta V)) : PromLe l l := fun _ _ p h => ⟨p, h, fun _ => rfl⟩

theorem PromLe.trans {a b c : List (Nat × PSta V)} (h1 : PromLe a b) (h2 : PromLe b c) : PromLe a c := by
  intro k n p h
  obtain ⟨q, h3, h4⟩ := h1 k n p h
  obtain ⟨r, h5, h6⟩ := h2 k n q h3
  exact ⟨r, h5, fun hp => by have := h4 hp; subst this; exact h6 hp⟩

theorem promLe_mstep {P : Comp V} {J : ErrO R} (w : World V R) (e : FEvent V) : PromLe w.proms (mstep P J w e).proms := by
  have := promLe_map (st := (mstep P J w e).t.s.st) w.proms []
  rw [List.append_nil] at this; exact this

theorem promLe_flush {P : Comp V} {J : ErrO R} (w : World V R) : PromLe w.proms (flushW P J w).proms := by
  unfold flushW; split
  · exact promLe_refl _
  · exact promLe_mstep (J := J) w _

theorem promLe_step {P : Comp V} {J : ErrO R} {w w' : World V R} (s : WStep P J w w') : PromLe w.proms w'.proms := by
  cases s with
  | write i v => exact promLe_refl _
  | flush => exact promLe_flush w
  | fork eff fn =>
    unfold forkW
    split
    · exact promLe_refl _
    · simp only
      split
      · exact promLe_flush w
      · exact (promLe_flush (J := J) w).trans (promLe_mstep (J := J) _ _)
  | commit n =>
    unfold commitW; split
    · exact promLe_refl _
    · exact promLe_map _ _
  | discard n =>
    unfold discardW; split
    · exact promLe_refl _
    · exact promLe_mstep (J := J) w _
  | settle r v => exact promLe_mstep w _

/-- **A settled promise of `commit()` keeps its state** (async.fork.commit-promise,
  async.fork.commit-discarded): in every later world the promise of the `k`-th call of `commit()` is still
  there; a promise that has resolved stays resolved, and one that is rejected with `fork_discarded` stays so. -/
theorem promise_kept {P : Comp V} {J : ErrO R} {w w' : World V R} (l : WLater P J w w') : PromLe w.proms w'.proms := by
  induction l with
  | refl => exact promLe_refl _
  | step _ s ih => exact ih.trans (promLe_step s)

/-- **The promise resolves with the commit of the batch** (async.fork.commit-promise): let the `k`-th
  promise, of the fork `n`, be pending in a reachable world. In every later world it is resolved if and only
  if the batch of the fork has been committed (alone, or in the batch into which it was merged), and
  otherwise it is still pending. -/
theorem promise_resolves {P : Comp V} (hP : P.WF) {J : ErrO R} {w w' : World V R} (h : WReach P J w) (l : WLater P J w w') {k n : Nat}
    (hk : w.proms[k]? = some (n, .pending)) :
    (Cmtd w'.t.s.st n ∧ w'.proms[k]? = some (n, .resolved)) ∨ (¬ Cmtd w'.t.s.st n ∧ w'.proms[k]? = some (n, .pending)) := by
  -- a fork whose batch is open is not superseded in any later world
  have key : ∀ {w' : World V R}, WLater P J w w' → openId w'.t.s.st n = true ∨ Cmtd w'.t.s.st n := by
    intro w' l
    have hmk : ∀ {w : World V R} (e : FEvent V), PInv P J w → (openId w.t.s.st n = true ∨ Cmtd w.t.s.st n) →
        openId (mstep P J w e).t.s.st n = true ∨ Cmtd (mstep P J w e).t.s.st n := by
      intro w e i h1
      have hc : Carried w.t.s.st n [] := h1.imp (fun h => by obtain ⟨b, hb, hi⟩ := openId_iff.1 h; exact ⟨b, hb, hi, by simp⟩) (fun h => ⟨h, by simp⟩)
      have hk : Keep w.t.s.st (mstep P J w e).t.s.st := by
        rw [mstep_st hP i.r]
        exact (keep_fpre (freach_inv hP (treach_freach i.r)) e).trans (keep_after hP i.r e)
      exact (carried_keep hk hc).imp (fun ⟨b, hb, hi, _⟩ => openId_iff.2 ⟨b, hb, hi⟩) (fun h => h.1)
    have hfl : ∀ {w : World V R}, PInv P J w → (openId w.t.s.st n = true ∨ Cmtd w.t.s.st n) →
        openId (flushW P J w).t.s.st n = true ∨ Cmtd (flushW P J w).t.s.st n := by
      intro w i h1
      unfold flushW; split
      · exact h1
      · exact hmk _ i h1
    induction l with
    | refl => exact .inl ((wreach_inv hP h).pend _ (List.mem_of_getElem? hk) rfl)
    | @step w1 w2 l1 s ih =>
      have i := wreach_inv hP (wlater_reach h l1)
      cases s with
      | write i v => exact ih
      | flush => exact hfl i ih
      | fork eff fn =>
        unfold forkW
        split
        · exact ih
        · simp only
          split
          · exact hfl i ih
          · exact hmk _ (pinv_flush hP i) (hfl i ih)
      | commit m =>
        unfold commitW; split
        · exact ih
        · exact hmk _ i ih
      | discard m =>
        unfold discardW; split
        · exact ih
        · exact hmk _ i ih
      | settle r v => exact hmk _ i ih
  have hr' := wlater_reach h l
  obtain ⟨q, hq, _⟩ := promise_kept l k n _ hk
  have hqm := List.mem_of_getElem? hq
  have i' := wreach_inv hP hr'
  obtain ⟨o, _, h1, h2, h3⟩ := promise_fate hP hr' hqm
  obtain ⟨o0, _, g1, _⟩ := promise_fate hP h (List.mem_of_getElem? hk)
  have hex : Cmtd w'.t.s.st n → openId w'.t.s.st n = false := by
    rintro ⟨ids, h4, h5⟩
    cases ho : openId w'.t.s.st n with
    | false => rfl
    | true =>
      obtain ⟨b, hb, hi⟩ := openId_iff.1 ho
      exact absurd hi (((freach_inv hP (treach_freach i'.r)).inv.si.cmt ids h4 n h5).2 b hb)
  cases q with
  | pending => exact .inr ⟨(h1 rfl).2.1, hq⟩
  | resolved =>
    refine .inl ⟨?_, hq⟩
    obtain ⟨_, _, _, hno⟩ := i'.pr _ hqm
    rcases key l with h4 | h4
    · rw [show openId w'.t.s.st n = false from hno.2] at h4; cases h4
    · exact h4
  | rejected e =>
    exfalso
    -- a discarded fork is neither open nor committed
    obtain ⟨h4, h5⟩ := h3 e rfl
    obtain ⟨o', h6, h7, _, h8⟩ := i'.pr _ hqm
    have hnv := i'.ob.nv o' h6 (.inr h8)
    simp only at h7
    rcases key l with h9 | h9
    · obtain ⟨b, hb, hi⟩ := openId_iff.1 h9
      exact hnv.ids b hb (h7 ▸ hi)
    · exact hnv.cmt (h7 ▸ h9)

/-! ## async.fork.commit -/

/-- The batch of a fork object that is active and that no later batches have made obsolete. -/
theorem live_fork {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V} (ho : w.obj n = some o)
    (hl : o.live = true) : ∃ f, Pkg08Async03.findFork w.t.s n = some f ∧ f ∈ w.t.s.forks ∧ f.id = n ∧ f.ws = o.ws := by
  have i := wreach_inv hP h
  obtain ⟨hom, hid⟩ := obj_spec ho
  simp only [FObj.live, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
  obtain ⟨f, hf, h1, h2⟩ := mem_live i.ob hom hl.1 hl.2
  cases hff : Pkg08Async03.findFork w.t.s n with
  | none => exact absurd (h1.trans hid) (findFork_none hff f hf)
  | some g =>
    obtain ⟨h3, h4⟩ := findFork_spec hff
    have : g = f := eq_of_id (freach_inv hP (treach_freach i.r)).fnd h3 hf (h4.trans (h1.trans hid).symm)
    exact ⟨g, rfl, h3, h4, this ▸ h2⟩

theorem commitW_t {P : Comp V} {J : ErrO R} {w : World V R} {n : Nat} {o : FObj V} (ho : w.obj n = some o) :
    (commitW P J w n).t = (mstep P J w (.commitFork n)).t ∧ (commitW P J w n).cur = w.cur ∧
      (commitW P J w n).proms = (mstep P J w (.commitFork n)).proms ++ [(n, if o.sta = .discarded then .rejected .discarded
        else if openId (commitW P J w n).t.s.st n then .pending else .resolved)] := by
  unfold commitW; simp only [ho, true_and, and_true]; rfl

/-- **`commit()` applies the changes before it returns** (async.fork.commit, async.fork.commit-order). When
  `commit()` of an active fork returns, every source outside batches has the value of the latest write among
  the writes made so far and those of the fork, where a write of the fork counts as made when the fork was
  created; deriveds and event handlers read these values (`World.val`). -/
theorem commit_reads {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hl : o.live = true) (i : Nat) :
    LastWrite P.A (fun x => x ∈ (newBatch w.t.s.st.clock w.cur).ws ∨ x ∈ w.t.s.st.hist ∨ x ∈ o.ws) i ((commitW P J w n).val P i) ∧
      ∀ x ∈ o.ws, x.bid = n := by
  have iv := wreach_inv hP h
  obtain ⟨f, hff, hfm, hfid, hws⟩ := live_fork hP h ho hl
  have hst : (commitW P J w n).t.s.st = (tstep P w.t (.commitFork n)).s.st := by rw [(commitW_t ho).1]; exact mstep_st hP iv.r _
  have hp : (fpre P w.t.s (.commitFork n)).st = { w.t.s.st with bs := Pkg08Async03.insertB f w.t.s.st.bs, hist := w.t.s.st.hist ++ f.ws } := by
    simp only [fpre, hff]
  constructor
  · unfold World.val outside
    rw [(commitW_t ho).2.1, hst, hist_tstep, (sub_after hP iv.r _).1, hp, hws]
    refine lastWrite_srcVal P.A (fun x => ?_) i
    simp only [List.mem_append]
  · intro x hx
    rw [← hws] at hx
    exact (((freach_inv hP (treach_freach iv.r)).forks f hfm).1.ws x hx).trans hfid

/-- A committed fork is not evaluated again: its batch, with its runs, is the batch of the fork. -/
theorem commit_batch {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} (h : Pkg08Async03.FReach P s) {n : Nat} {f : Batch V}
    (hf : Pkg08Async03.findFork s n = some f) : f ∈ (fstart P s (.commitFork n)).st.bs := by
  have i := freach_inv hP h
  obtain ⟨hfm, hfid⟩ := findFork_spec hf
  have hs0 : (fpre P s (.commitFork n)).st = { s.st with bs := Pkg08Async03.insertB f s.st.bs, hist := s.st.hist ++ f.ws } := by
    simp only [fpre, hf]
  show f ∈ (revalAll P.A (fpre P s (.commitFork n)).st).bs
  rw [hs0]
  generalize hs1 : ({ s.st with bs := Pkg08Async03.insertB f s.st.bs, hist := s.st.hist ++ f.ws } : St V) = s1
  have hfold : folded s1 f = folded s.st f := by
    rw [← hs1]
    unfold folded Pkg08Async03.insertB
    simp only [List.filter_append, List.filter_cons]
    have h1 : earlier f f = false := by simp [earlier]
    have h2 : (s.st.bs.filter (fun b => decide (f.id < b.id))).filter (earlier f) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb he
      have h3 := (List.mem_filter.1 hb).2
      have h4 := (earlier_iff.1 he).1
      simp only [decide_eq_true_eq] at h3
      omega
    have h5 : (s.st.bs.filter (fun b => decide (b.id < f.id))).filter (earlier f) = s.st.bs.filter (earlier f) := by
      rw [List.filter_filter]
      refine List.filter_congr (fun b _ => ?_)
      cases he : earlier f b with
      | false => rfl
      | true => have h4 := (earlier_iff.1 he).1; simp [h4]
    rw [h1, h2, h5]
    simp
  refine same_after (st := s.st) (by rw [← hs1]; exact mem_insertB_self) (by rw [← hs1]) (by rw [← hs1]) ?_ (by rw [← hs1]; rfl) (i.forks f hfm).2
  unfold view; rw [hfold, ← hs1]

/-- **Settled work: the DOM is updated before `commit()` returns** (async.fork.commit). If the asynchronous
  work of the active fork has settled and it overlaps no earlier open batch other than forks, `commit()`
  commits its batch at once (`CommitNow`: its writes are committed, the committed values of its expressions
  are the outcomes of its runs, the DOM is rendered with them, and the effects run), and the returned
  promise is resolved. -/
theorem commit_settled {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hl : o.live = true) {f : Batch V} (hf : Pkg08Async03.findFork w.t.s n = some f) (hr : ready f = true)
    (hn : ∀ a ∈ w.t.s.st.bs, a.id < n → ¬ Overlap a f) :
    CommitNow P w.t.s (.commitFork n) f ∧ (commitW P J w n).t.s.st = (Pkg08Async03.fstep P w.t.s (.commitFork n)).st ∧
      ∃ l, (commitW P J w n).proms = l ++ [(n, .resolved)] := by
  have iv := wreach_inv hP h
  have hfr := treach_freach iv.r
  have hfid := (findFork_spec hf).2
  have hcn : CommitNow P w.t.s (.commitFork n) f := by
    refine commit_now hP hfr (commit_batch hP hfr hf) hr (fun a ha hlt hov => ?_)
    have : a ∈ (fpre P w.t.s (.commitFork n)).st.bs ∨ True := .inr trivial
    -- the open batches keep their writes in the validation
    change a ∈ (revalAll P.A (fpre P w.t.s (.commitFork n)).st).bs at ha
    rw [revalAll_bs] at ha
    obtain ⟨a0, ha0, rfl⟩ := List.mem_map.1 ha
    obtain ⟨h1, _, h3⟩ := revalB_skel P.A (fpre P w.t.s (.commitFork n)).st a0
    have hp : (fpre P w.t.s (.commitFork n)).st.bs = Pkg08Async03.insertB f w.t.s.st.bs := by simp only [fpre, hf]
    rw [hp] at ha0
    rw [h1] at hlt
    rcases mem_insertB ha0 with ha0 | ha0
    · refine hn a0 ha0 (by rw [← hfid]; exact hlt) ?_
      unfold Overlap at hov ⊢; rw [h3] at hov; exact hov
    · rw [ha0] at hlt; omega
  have hst : (commitW P J w n).t.s.st = (Pkg08Async03.fstep P w.t.s (.commitFork n)).st := by
    rw [(commitW_t ho).1, mstep_st hP iv.r, tstep_s]
  refine ⟨hcn, hst, (mstep P J w (.commitFork n)).proms, ?_⟩
  rw [(commitW_t ho).2.2]
  have hsta : o.sta = .active := by
    simp only [FObj.live, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
  have hcm : Cmtd (commitW P J w n).t.s.st n := by
    rw [hst]
    have h1 : f.ids ∈ commitsOf (Pkg08Async03.fstep P w.t.s (.commitFork n)).st.log := by rw [hcn.commits]; simp
    refine ⟨f.ids, ?_, ?_⟩
    · unfold commitsOf at h1
      obtain ⟨e, he, h2⟩ := List.mem_filterMap.1 h1
      cases e with
      | commit ids => cases h2; exact he
      | _ => cases h2
    · rw [((freach_inv hP hfr).forks f (findFork_spec hf).1).1.ids, hfid]; simp
  have hop : openId (commitW P J w n).t.s.st n = false := by
    cases hop : openId (commitW P J w n).t.s.st n with
    | false => rfl
    | true =>
      obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
      obtain ⟨ids, h1, h2⟩ := hcm
      exact absurd hi (((freach_inv hP (treach_freach (wreach_inv hP (.commit n h)).r)).inv.si.cmt ids h1 n h2).2 b hb)
  rw [hop, hsta]; rfl

/-- **An earlier open batch that overlaps the fork: `commit()` merges the fork into it** (async.fork.commit,
  async.batch.merge). If the asynchronous work of the active fork has settled and it overlaps an earlier open
  batch that is not a fork, `commit()` merges its batch into the latest such batch `a` (`MergeNow`): when it
  returns, one open batch has the writes of both and none of them is committed, or one commit has committed
  both. -/
theorem commit_overlap {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) {f : Batch V} (hf : Pkg08Async03.findFork w.t.s n = some f) (hr : ready f = true)
    (hn : ∃ a ∈ w.t.s.st.bs, a.id < n ∧ Overlap a f) :
    ∃ a, MergeNow P w.t.s (.commitFork n) f a ∧ (commitW P J w n).t.s.st = (Pkg08Async03.fstep P w.t.s (.commitFork n)).st := by
  have iv := wreach_inv hP h
  have hfr := treach_freach iv.r
  have hfid := (findFork_spec hf).2
  obtain ⟨a, ha, hlt, hov⟩ := hn
  obtain ⟨a', hm⟩ := merge_now hP hfr (commit_batch hP hfr hf) hr
    ⟨a, (start_commitFork hP hfr n).old a ha hlt, by omega, hov⟩
  exact ⟨a', hm, by rw [(commitW_t ho).1, mstep_st hP iv.r, tstep_s]⟩

/-- **Unsettled work: nothing is shown yet** (async.fork.commit). If the fork still waits for a run,
  `commit()` commits nothing: the committed writes and the committed values of the shown content are
  unchanged, and the returned promise is pending. The batch is then an open batch like any other
  (`promise_fate`), and `commit_later` says when it is committed. -/
theorem commit_unsettled {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hl : o.live = true) {f : Batch V} (hf : Pkg08Async03.findFork w.t.s n = some f) (hr : ready f = false) :
    Quiet P.A w.t.s.st (commitW P J w n).t.s.st ∧ ∃ l, (commitW P J w n).proms = l ++ [(n, .pending)] := by
  have iv := wreach_inv hP h
  have hfr := treach_freach iv.r
  have hfs := findFork_spec hf
  have i1 := fstart_inv hP (freach_inv hP hfr) (.commitFork n)
  have hq : Quiet P.A w.t.s.st (commitW P J w n).t.s.st := by
    rw [(commitW_t ho).1, mstep_st hP iv.r, tstep_s]
    refine no_ready_quiet hP hfr (fun b hb => ?_)
    cases hrb : ready b with
    | false => rfl
    | true =>
      have := (start_commitFork hP hfr n).fork n rfl b hb hrb
      rw [eq_of_id i1.inv.base.ids hb (commit_batch hP hfr hf) (this.trans hfs.2.symm), hr] at hrb; cases hrb
  refine ⟨hq, (mstep P J w (.commitFork n)).proms, ?_⟩
  have hsta : o.sta = .active := by
    simp only [FObj.live, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
  have hnc : ¬ Cmtd (commitW P J w n).t.s.st n := by
    rintro ⟨ids, h1, h2⟩
    have h3 : ids ∈ commitsOf (commitW P J w n).t.s.st.log := List.mem_filterMap.2 ⟨_, h1, rfl⟩
    rw [hq.commits] at h3
    obtain ⟨e, he, h4⟩ := List.mem_filterMap.1 h3
    cases e with
    | commit ids' => cases h4; exact ((freach_inv hP hfr).forks f hfs.1).1.cmt ⟨ids, he, by rw [hfs.2]; exact h2⟩
    | _ => cases h4
  have hop : openId (commitW P J w n).t.s.st n = true := by
    have hst : (commitW P J w n).t.s.st = (tstep P w.t (.commitFork n)).s.st := by rw [(commitW_t ho).1]; exact mstep_st hP iv.r _
    have hc : Carried (fpre P w.t.s (.commitFork n)).st n f.ws := by
      simp only [fpre, hf]
      exact .inl ⟨f, mem_insertB_self, by rw [((freach_inv hP hfr).forks f hfs.1).1.ids, hfs.2]; simp, fun _ h => h⟩
    rcases carried_keep (keep_after hP iv.r _) hc with ⟨b, hb, h1, _⟩ | ⟨h1, _⟩
    · rw [hst]; exact openId_iff.2 ⟨b, hb, h1⟩
    · rw [hst] at hnc; exact absurd h1 hnc
  rw [(commitW_t ho).2.2, hop, hsta]; rfl

/-- **The DOM does not show a committed fork before the batch that carries it is committed**
  (async.fork.commit, async.batch.wait). In every reachable world, while an open batch carries the batch of
  the fork `n`, no write of the fork is a committed write, and the DOM is the one without anything that the
  open batch has written or computed, whatever runs of the fork have settled. -/
theorem commit_hidden {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hs : o.sta = .committed) {b : Batch V} (hb : b ∈ w.t.s.st.bs) (hi : n ∈ b.ids) :
    (∀ x ∈ o.ws, x ∉ w.t.s.st.done) ∧ dom P.A (erase b.ids w.t.s.st) = dom P.A w.t.s.st := by
  have iv := wreach_inv hP h
  have i := freach_inv hP (treach_freach iv.r)
  obtain ⟨hom, hid⟩ := obj_spec ho
  obtain ⟨h1, _, h3⟩ := batch_wait hP (freach_loop (treach_freach iv.r)) (.inl hb)
  refine ⟨fun x hx => ?_, h3⟩
  have hg : o.gone = false := by
    cases hg : o.gone with
    | false => rfl
    | true => exact absurd (hid ▸ hi) ((iv.ob.nv o hom (.inl hg)).ids b hb)
  rcases iv.ob.co o hom hs hg with ⟨b', hb', h4, h5⟩ | ⟨⟨ids, h4, h5⟩, _⟩
  · have hbb : b' = b := by
      by_cases hne : b'.id = b.id
      · exact eq_of_id i.inv.base.ids hb' hb hne
      · exact absurd (hid ▸ hi) (i.inv.si.disj b' hb' b hb hne _ h4)
    exact h1 x (hbb ▸ h5 x hx)
  · exact absurd (hid ▸ hi) ((i.inv.si.cmt ids h4 _ h5).2 b hb)

/-- **The commit when the work settles** (async.fork.commit, async.fork.commit-promise). Let the open batch
  `b` carry the batch of the fork `n`, let `r` be its last run whose promise has not settled, and let no
  earlier open batch overlap `b`. When `r` settles, the batch is committed (`CommitNow`), and every pending
  promise of `n` resolves. -/
theorem commit_later {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {b : Batch V}
    (hb : b ∈ w.t.s.st.bs) (hi : n ∈ b.ids) {r : Run V} (hr : r ∈ b.runs) (hbl : r.blk = false) (hout : r.out = none)
    (hlast : ∀ x ∈ b.runs, x.rid ≠ r.rid → x.out.isSome = true) (hn : ∀ a ∈ w.t.s.st.bs, a.id < b.id → ¬ Overlap a b) (v : V) :
    CommitNow P w.t.s (.input (.resolve r.rid v)) (res r.rid v b) ∧
      ∀ k : Nat, w.proms[k]? = some (n, PSta.pending) → (settleW P J w r.rid v).proms[k]? = some (n, PSta.resolved) := by
  have iv := wreach_inv hP h
  have hc := ((last_run hP (treach_freach iv.r) hb hr hbl hout hlast v).1 hn).1
  refine ⟨hc, fun k hk => ?_⟩
  rcases promise_resolves hP h (.step .refl (.settle r.rid v)) hk with h1 | h1
  · exact h1.2
  · exfalso
    apply h1.1
    have hst : (settleW P J w r.rid v).t.s.st = (Pkg08Async03.fstep P w.t.s (.input (.resolve r.rid v))).st := by
      unfold settleW; rw [mstep_st hP iv.r, tstep_s]
    rw [hst]
    have h2 : (res r.rid v b).ids ∈ commitsOf (Pkg08Async03.fstep P w.t.s (.input (.resolve r.rid v))).st.log := by rw [hc.commits]; simp
    obtain ⟨e, he, h3⟩ := List.mem_filterMap.1 h2
    cases e with
    | commit ids => cases h3; exact ⟨_, he, hi⟩
    | _ => cases h3

/-! ## async.fork.commit-superseded -/

/-- **A fork whose sources a later committed batch has all written** (async.fork.commit-superseded,
  sec-commitbatch step 9.a): its batch has been discarded, so `commit()` changes nothing except the state of
  the object, and it returns a promise that is resolved. -/
theorem commit_superseded {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hg : o.gone = true) (hs : o.sta ≠ .discarded) :
    Superseded w.t.s.st n o.ws ∧
      commitW P J w n = { w with objs := w.objs.map (FObj.become n .committed), proms := w.proms ++ [(n, .resolved)] } := by
  have i := wreach_inv hP h
  obtain ⟨hom, hid⟩ := obj_spec ho
  have hnf : Pkg08Async03.findFork w.t.s n = none := hid ▸ no_fork i.ob hom (by simp [FObj.live, hg])
  have hop : openId w.t.s.st n = false := by
    cases hop : openId w.t.s.st n with
    | false => rfl
    | true =>
      obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
      exact absurd (hid ▸ hi) ((i.ob.nv o hom (.inl hg)).ids b hb)
  refine ⟨hid ▸ i.ob.go o hom hg, ?_⟩
  unfold commitW
  simp only [ho, mstep_noop hP i (fpre_nofork hnf).1, hop, hs, ↓reduceIte, Bool.false_eq_true]

/-- No write of the fork would take effect: every state that it wrote has been written by a later batch that
  is committed, or has the value that the fork wrote, in the real world and for code outside batches
  (async.fork.commit-superseded). -/
def NoEffect (P : Comp V) (w : World V R) (o : FObj V) : Prop :=
  ∀ x ∈ o.ws, (∃ d ∈ w.t.s.st.done, d.src = x.src ∧ o.id < d.bid) ∨ (x.val = sigma P.A w.t.s.st x.src ∧ x.val = w.val P x.src)

/-- **`commit()` applies nothing if no write of the fork would take effect**
  (async.fork.commit-superseded). For every active fork whose writes are all superseded by later committed
  writes (of any number of batches) or change no value: after `commit()`, every source has the value that it
  had, for code outside batches; the promise is not rejected; and if the fork overlaps no earlier open batch,
  the committed value of every source is also what it was, and every committed value that comes from a run of
  the fork, for a request that reads no async derived, is the outcome of the same request as before. The
  promise is resolved at once if the fork has no pending work, and otherwise with the commit of the batch
  (`promise_resolves`). -/
theorem commit_no_effect {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {n : Nat} {o : FObj V}
    (ho : w.obj n = some o) (hl : o.live = true) (hne : NoEffect P w o) :
    (∀ i, (commitW P J w n).val P i = w.val P i) ∧
      (∃ l q, (commitW P J w n).proms = l ++ [(n, q)] ∧ (q = .pending ∨ q = .resolved)) ∧
      ((∀ a ∈ w.t.s.st.bs, a.id < n → ∀ x ∈ a.ws, ∀ y ∈ o.ws, x.src ≠ y.src) →
        (∀ i, sigma P.A (commitW P J w n).t.s.st i = sigma P.A w.t.s.st i) ∧
        ∀ j c, w.t.s.st.shown j = some c → (P.A.req j).Reads (fun k => ∃ x, k = .sig x) →
          P.A.pb j ∈ w.t.s.st.rev → ∃ c', (commitW P J w n).t.s.st.shown j = some c' ∧ c'.req = c.req) := by
  have iv := wreach_inv hP h
  have hfr := treach_freach iv.r
  have fi := freach_inv hP hfr
  obtain ⟨hom, hid⟩ := obj_spec ho
  obtain ⟨f, hff, hfm, hfid, hws⟩ := live_fork hP h ho hl
  have hst : (commitW P J w n).t.s.st = (tstep P w.t (.commitFork n)).s.st := by rw [(commitW_t ho).1]; exact mstep_st hP iv.r _
  have hp : (fpre P w.t.s (.commitFork n)).st = { w.t.s.st with bs := Pkg08Async03.insertB f w.t.s.st.bs, hist := w.t.s.st.hist ++ f.ws } := by
    simp only [fpre, hff]
  have hbid : ∀ x ∈ o.ws, x.bid = n := (commit_reads hP h ho hl 0).2
  have hsta : o.sta = .active := by
    simp only [FObj.live, Bool.and_eq_true, decide_eq_true_eq] at hl; exact hl.1
  -- a committed write has been made
  have hdh : ∀ d ∈ w.t.s.st.done, d ∈ w.t.s.st.hist := by
    refine tloop_ind hP (Q := fun s _ => ∀ d ∈ s.st.done, d ∈ s.st.hist) (by simp [Pkg08Async03.FSt.empty, St.empty]) ?_ (fun _ _ q => q)
      (fun _ _ q => q) ?_ (treach_loop iv.r)
    · intro s cm _ _ q e
      cases e with
      | input e =>
        cases e with
        | update t ws => simp only [fpre, pre]; split
                         · intro d hd; exact List.mem_append_left _ (q d hd)
                         · exact q
        | resolve r v => simp only [fpre, pre]; split <;> exact q
      | fork t ws => simp only [fpre]; split <;> exact q
      | commitFork t => simp only [fpre]; split
                        · intro d hd; exact List.mem_append_left _ (q d hd)
                        · exact q
      | discard t => simp only [fpre]; split <;> exact q
    · intro s cm is _ _ q s0 op
      cases op with
      | merge _ _ _ => exact q
      | @commit c hc _ _ =>
        intro d hd
        rcases List.mem_append.1 hd with hd | hd
        · exact is.inv.si.wsHist c hc d hd
        · exact q d hd
      | reveal _ => exact q
  refine ⟨fun i => ?_, ⟨_, _, (commitW_t ho).2.2, ?_⟩, fun hov => ?_⟩
  · unfold World.val outside
    rw [(commitW_t ho).2.1, hst, hist_tstep, (sub_after hP iv.r _).1, hp, hws]
    show srcVal P.A.init ((newBatch w.t.s.st.clock w.cur).ws ++ (w.t.s.st.hist ++ o.ws)) i = _
    refine srcVal_noEffect P.A.init ((newBatch w.t.s.st.clock w.cur).ws ++ w.t.s.st.hist) o.ws i (.inl (List.append_assoc _ _ _).symm) (fun x hx => ?_)
    rcases hne x hx with ⟨d, hd, h1, h2⟩ | ⟨_, h2⟩
    · exact .inl ⟨d, List.mem_append_right _ (hdh d hd), h1, by rw [hbid x hx, ← hid]; exact h2⟩
    · exact .inr h2
  · rw [hsta]
    simp only [reduceCtorEq, ↓reduceIte]
    split
    · exact .inl rfl
    · exact .inr rfl
  · have hno : ∀ a ∈ w.t.s.st.bs, a.id < n → ¬ Overlap a f := by
      rintro a ha hlt ⟨x, hx, y, hy, he⟩
      exact hov a ha hlt x hx y (hws ▸ hy) he
    cases hr : ready f with
    | false =>
      have q := (commit_unsettled hP (J := J) h ho hl hff hr).1
      refine ⟨fun i => by unfold sigma; rw [q.done], fun j c hc _ hrv => ⟨c, ?_, rfl⟩⟩
      rw [q.shown j hrv]; exact hc
    | true =>
      obtain ⟨cn, hst', _⟩ := commit_settled hP (J := J) h ho hl hff hr hno
      have hsig : ∀ i, sigma P.A (commitW P J w n).t.s.st i = sigma P.A w.t.s.st i := by
        intro i
        unfold sigma
        rw [hst', cn.done, hws]
        refine srcVal_noEffect P.A.init w.t.s.st.done o.ws i (.inr rfl) (fun x hx => ?_)
        rcases hne x hx with ⟨d, hd, h1, h2⟩ | ⟨h2, _⟩
        · exact .inl ⟨d, hd, h1, by rw [hbid x hx, ← hid]; exact h2⟩
        · exact .inr h2
      refine ⟨hsig, fun j c hc hrd hrv => ?_⟩
      have i' := freach_inv hP (treach_freach (wreach_inv hP (WReach.commit (J := J) n h)).r)
      have hj := (fi.inv.base.shownWF j c hc).1
      have hrv' : P.A.pb j ∈ (commitW P J w n).t.s.st.rev := by
        have hsub : ∀ {st s0 : St V}, Op P.A st s0 → ∀ B ∈ st.rev, B ∈ s0.rev := fun o => op_rev o
        have : ∀ B ∈ (fpre P w.t.s (.commitFork n)).st.rev, B ∈ (tstep P w.t (.commitFork n)).s.st.rev := by
          have h1 : ∀ B ∈ (fpre P w.t.s (.commitFork n)).st.rev, B ∈ (ffirst P w.t.s (.commitFork n)).st.rev := by
            intro B hB
            rcases ffirst_cases (P := P) w.t.s (.commitFork n) with ⟨s0, op, he⟩ | he
            · rw [he]; exact hsub op B hB
            · rw [he]; exact hB
          have h2 : ∀ (m : Nat) (u : TSt V), ∀ B ∈ u.s.st.rev, B ∈ (tstab P m u).s.st.rev := by
            intro m
            induction m with
            | zero => intro u B hB; exact hB
            | succ m ih =>
              intro u B hB
              simp only [tstab]
              split
              · exact hB
              · rename_i s' he
                obtain ⟨s0, op, hs⟩ := fadvance_cases he
                refine ih (mark P s' u.cm) B ?_
                show B ∈ s'.st.rev
                rw [hs]; exact hsub op B hB
          exact fun B hB => h2 _ _ B (h1 B hB)
        rw [hst]; exact this _ (by rw [hp]; exact hrv)
      obtain ⟨c', hc', _⟩ := i'.inv.base.coh j hj hrv'
      refine ⟨c', hc', ?_⟩
      rw [shown_req i' hc' hrv', shown_req fi hc hrv]
      refine eval_reads (fun k hk => ?_) hrd
      obtain ⟨x, rfl⟩ := hk
      show ov P.A _ x = ov P.A _ x
      rw [show sigma P.A (commitW P J w n).t.s.st = sigma P.A w.t.s.st from funext hsig]

/-- **A superseded write is never applied later** (async.fork.commit-superseded,
  async.fork.commit-order): once a later committed batch has written a source of the fork `n`, in every later
  state the committed value of the source comes from a batch later than the fork. -/
theorem superseded_later {P : Comp V} (hP : P.WF) {s : Pkg08Async03.FSt V} (h : Pkg08Async03.FReach P s) {n i : Nat}
    (hd : ∃ d ∈ s.st.done, d.src = i ∧ n < d.bid) (es : List (FEvent V)) :
    ∃ x ∈ (Pkg08Async03.fexec P s es).st.done, x.src = i ∧ n < x.bid ∧ sigma P.A (Pkg08Async03.fexec P s es).st i = x.val := by
  obtain ⟨d, hd, h1, h2⟩ := hd
  have hd' := (keep_fexec hP es h).1 d hd
  unfold sigma srcVal
  cases hl : latest (Pkg08Async03.fexec P s es).st.done i with
  | none => exact absurd h1 (latest_none hl d hd')
  | some x =>
    obtain ⟨g1, g2, g3⟩ := latest_spec hl
    exact ⟨x, g1, g2, Nat.lt_of_lt_of_le h2 (g3 d hd' h1), rfl⟩

/-! ## async.fork.timing -/

/-- The function contains no call of `fork()` on any path. -/
def Fn.NoFork : Fn V → Prop
  | .done => True
  | .throw _ => True
  | .read _ k => ∀ v, (k v).NoFork
  | .write _ _ k => k.NoFork
  | .fork _ _ => False

/-- The function contains no call of `fork()`, and throws only exceptions of its own. -/
def Fn.Plain : Fn V → Prop
  | .done => True
  | .throw e => ∃ v, e = .user v
  | .read _ k => ∀ v, (k v).Plain
  | .write _ _ k => k.Plain
  | .fork _ _ => False

/-- The function with every call of `fork()` in it replaced by what follows when the call throws
  `fork_timing`. -/
def Fn.strip : Fn V → Fn V
  | .done => .done
  | .throw v => .throw v
  | .read x k => .read x (fun v => (k v).strip)
  | .write i v k => .write i v k.strip
  | .fork _ k => (k (.error .timing)).strip

theorem strip_noFork : ∀ (fn : Fn V), fn.strip.NoFork
  | .done => trivial
  | .throw _ => trivial
  | .read _ k => fun v => strip_noFork (k v)
  | .write _ _ k => strip_noFork k
  | .fork _ k => strip_noFork (k (.error .timing))

/-- **A call of `fork()` in the function of a fork throws `fork_timing`** (async.fork.timing). Whatever the
  function of a fork does, it runs exactly as if each call of `fork()` in it, at any depth, were replaced by
  an exception `fork_timing` at the place of the call, which it can catch: no inner fork is created, and the
  inner functions do not run. -/
theorem inner_fork_timing (A : App V) (hist : List (W V)) (t : Nat) : ∀ (fn : Fn V) (ws : List (Nat × V)),
    fn.run A hist t ws = fn.strip.run A hist t ws ∧ fn.strip.NoFork
  | .done, _ => ⟨rfl, trivial⟩
  | .throw _, _ => ⟨rfl, trivial⟩
  | .read _ k, ws => ⟨(inner_fork_timing A hist t (k _) ws).1, fun v => strip_noFork (k v)⟩
  | .write _ _ k, _ => ⟨(inner_fork_timing A hist t k _).1, strip_noFork k⟩
  | .fork _ k, ws => ⟨(inner_fork_timing A hist t (k (.error .timing)) ws).1, strip_noFork _⟩

theorem plain_run (A : App V) (hist : List (W V)) (t : Nat) (fn : Fn V) : ∀ (ws : List (Nat × V)), fn.Plain →
    ∀ e, (fn.run A hist t ws).2 = .error e → ∃ v, e = .user v := by
  induction fn with
  | done => intro ws _ e he; cases he
  | throw e0 => intro ws h e he; cases he; exact h
  | read x k ih => intro ws h e he; exact ih _ ws (h _) e he
  | write i v k ih => intro ws h e he; exact ih _ h e he
  | fork g k _ _ => intro ws h; exact h.elim

/-- **When `fork()` throws `fork_timing`** (async.fork.timing). While an effect is active, the call throws
  `fork_timing` and does nothing: no pending change is flushed, `fn` does not run and no fork is created.
  Otherwise the call itself never throws it: if `fn` calls no `fork()` (`Fn.Plain`), the result is a fork object or the
  exception of `fn`, whatever changes are pending. -/
theorem fork_timing {P : Comp V} {J : ErrO R} (w : World V R) (fn : Fn V) :
    forkW P J true w fn = (w, .error .timing) ∧
      (fn.Plain → (forkW P J false w fn).2 ≠ .error .timing) := by
  refine ⟨rfl, fun hn he => ?_⟩
  cases hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] with
  | mk ws r =>
    cases r with
    | error e =>
      obtain ⟨v, rfl⟩ := plain_run P.A _ _ fn [] hn e (by rw [hr])
      unfold forkW at he
      simp only [forkCheck, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hr] at he
      cases he
    | ok u => rw [forkW_ok hr] at he; cases he

/-- Code with every call of `fork()` replaced by what follows when it throws `fork_timing`. -/
def Code.strip : Code V → Code V
  | .done => .done
  | .throw v => .throw v
  | .read x k => .read x (fun v => (k v).strip)
  | .write i v k => .write i v k.strip
  | .flush k => .flush k.strip
  | .fork _ k => (k (.error .timing)).strip
  | .commit n k => .commit n k.strip
  | .discard n k => .discard n k.strip

/-- **Every call of `fork()` while an effect runs throws `fork_timing`** (async.fork.timing): the code of an
  effect, with calls of `fork()` anywhere in it, does exactly what it does with these exceptions in the
  places of the calls. -/
theorem effect_fork_timing {P : Comp V} {J : ErrO R} : ∀ (c : Code V) (w : World V R), c.run P J true w = c.strip.run P J true w
  | .done, _ => rfl
  | .throw _, _ => rfl
  | .read _ k, _ => effect_fork_timing (k _) _
  | .write _ _ k, _ => effect_fork_timing k _
  | .flush k, _ => effect_fork_timing k _
  | .fork _ k, _ => effect_fork_timing (k (.error .timing)) _
  | .commit _ k, _ => effect_fork_timing k _
  | .discard _ k, _ => effect_fork_timing k _

/-- **`fork()` after changes that have not been flushed** (async.fork.timing, sec-fork step 3). When changes
  are pending and no effect is active, a call of `fork()` whose function returns succeeds: the pending changes
  are a batch that is not a fork, earlier than the fork, which is open or committed when the call returns; no
  change is pending any more; the function read the values with these changes; and the result is an active
  fork object. -/
theorem fork_flushes {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) (hc : w.cur ≠ []) {fn : Fn V}
    {ws : List (Nat × V)} {u : Unit}
    (hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] = (ws, .ok u)) :
    ∃ n, (forkW P J false w fn).2 = .ok n ∧ w.t.s.st.clock < n ∧ (forkW P J false w fn).1.cur = [] ∧
      Carried (forkW P J false w fn).1.t.s.st w.t.s.st.clock (newBatch w.t.s.st.clock w.cur).ws ∧
      (∀ i, outside P.A (flushW P J w).t.s.st.hist n [] i = w.val P i) ∧
      ∃ o ∈ (forkW P J false w fn).1.objs, o.id = n ∧ o.live = true ∧ o.ws = (newBatch n ws).ws := by
  have i := wreach_inv hP h
  have i1 := pinv_flush hP i
  obtain ⟨h1, h2⟩ := flush_carried hP (J := J) i.r hc
  have h3 := flush_cur (P := P) (J := J) w
  have h4 := flush_val hP (J := J) i.r
  rw [forkW_ok hr]
  refine ⟨_, rfl, h2, h3, ?_, fun j => ?_, _, List.mem_append_right _ (List.mem_singleton.2 rfl), rfl, rfl, rfl⟩
  · show Carried (mstep P J (flushW P J w) _).t.s.st _ _
    rw [mstep_st hP i1.r, (fork_aborts_nothing hP i1.r _ _).2.2]
    exact h1
  · rw [← h4 j]
    unfold World.val; rw [h3]

/-! ## async.fork.throws -/

/-- **A function that throws** (async.fork.throws). If the function of a fork ends with an exception, `fork()`
  throws the same exception, and the world is the one after the flush of the pending changes: there is no new
  fork object, no batch of a fork, no evaluation, and no write of the function is applied, now or later; every
  value read outside is what it was before the call. -/
theorem fork_throws {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) {fn : Fn V} {ws : List (Nat × V)} {e : Err V}
    (hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] = (ws, .error e)) :
    forkW P J false w fn = (flushW P J w, .error e) ∧ ∀ i, (forkW P J false w fn).1.val P i = w.val P i := by
  have i := wreach_inv hP h
  have h1 := forkW_error hP i fn hr
  exact ⟨h1, fun j => by rw [h1]; exact flush_val hP i.r j⟩

/-! ## async.abort.reason -/

/-- **The abort reason is an `Error`** (async.abort.reason). For every ECMAScript in which `new Error()`
  gives an `Error` object, in every reachable world, for the signal of every evaluation: it is aborted
  exactly when the runtime has aborted the evaluation (`Ab`: replaced in its batch, by a merge, by a commit,
  or by `commit()` or `discard()` of a fork), and then its `reason`, which `throwIfAborted()` throws, is an
  `Error` object, and its abort steps have run once. -/
theorem abort_reason {P : Comp V} (hP : P.WF) {J : ErrO R} (hJ : J.Lawful) {w : World V R} (h : WReach P J w) (x : Rid) :
    ((w.sigs x).aborted = true ↔ Ab w.t x) ∧
      ((w.sigs x).aborted = true → ∃ r, (w.sigs x).reason = some r ∧ (w.sigs x).throwIfAborted = .error r ∧ J.isError r ∧ (w.sigs x).fired = 1) := by
  rw [(wreach_inv hP h).sg x, ← mem_aborts]
  unfold sigOf
  by_cases hx : x ∈ aborts w.t
  · rw [ite_eq_left hx]
    exact ⟨⟨fun _ => hx, fun _ => rfl⟩, fun _ => ⟨_, rfl, rfl, hJ _, rfl⟩⟩
  · rw [ite_eq_right hx]
    exact ⟨⟨fun h => (by cases h), fun h => absurd h hx⟩, fun h => (by cases h)⟩

/-- **The reason when content is destroyed is an `Error` too** (async.abort.reason, async.abort.destroy): the
  machine of `Row08Destroy.lean`, with the reason of the runtime (`staleMessage`) in the place of its
  parameter. -/
theorem abort_reason_destroy {A : App V} {P : Row08.FP V} {W' : Type} {D : Row08.Dom Rid W' R} {w0 : W'} (hL : D.Lawful) (hF : D.Fresh w0)
    {J : ErrO R} (hJ : J.Lawful) {s : Row08.YSt V W'} (h : Row08.YReach A P D (J.newError staleMessage) w0 s) (x : Rid)
    (hx : D.aborted s.w (.spec x) = true) :
    ∃ r, D.reason s.w (.spec x) = some r ∧ D.throwIfAborted s.w (.spec x) = .error r ∧ J.isError r :=
  (Row08.row08_destroy_reason_error hL hF hJ h).1 x hx

end SvelteAsync.Full.Pkg08Async05
