/-
  Annex D.9 (SvelteAsync), work package 08-async-03: statements that complete the ones of the other files.

  * `view_evaluated`: a batch does evaluate, in its view, every expression that depends on a change of it
    (async.batch.view);
  * `wait_inputs`: until a batch is committed, no input changes the DOM or runs an effect
    (async.batch.wait, async.batch.effects);
  * `effects_once`: an operation runs every effect at most once, in the order of the component
    (async.batch.independent);
  * `merge_order_past`: the order of the commits of overlapping batches when step 3 of CommitBatch does
    merge batches: only a merge of the later batch past the earlier one can break it (async.batch.merge).
-/
import SvelteAsync.Pkg08Async03Super

namespace SvelteAsync.Full.Pkg08Async03

open SvelteAsync.Full.Conn
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## async.batch.view: the evaluations take place -/

/-- **Every expression that depends on a change of a batch is evaluated in the view of the batch**
  (async.batch.view, sec-async-batch-view). In every state between two operations, let `b` be an open
  batch or a fork, and let the committed value of the async expression `j`, whose content shows, have read
  a value that is another one with the changes of `b`. Then `b` has a run of `j`: a started one, that read
  the values of the view of `b` (`batch_view` says which writes these come from), or a blocked one, that
  reads an async signal without a value in this view and therefore holds up `b`. -/
theorem view_evaluated {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {b : Batch V} (hb : Live s b)
    {j : Nat} (hj : j < P.A.nA) (hact : P.A.pb j ∈ s.st.rev) (hdep : Depends P.A s.st b j) :
    ∃ r, ownRun b.runs j = some r ∧ (r.blk = false → Current P.A s.st b r) ∧
      (r.blk = true → ((P.A.req j).run (bO P.A s.st (view P.A s.st b) b)) = none) := by
  have hok := (live_spec (floop_inv hP h) hb).1 j hj hact
  have hcok : cokJ P.A s.st (ownView P.A s.st b) b j = false := by
    obtain ⟨x, hx, q, hq, hne'⟩ := hdep
    cases hck : cokJ P.A s.st (ownView P.A s.st b) b j with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hcons⟩ := (cokJ_iff P.A s.st _ b j).1 hck
      rw [hx] at hy; cases hy
      exact absurd ((cons_iff _ _).1 hcons q hq) hne'
  cases hr : ownRun b.runs j with
  | none => rw [hr] at hok; rw [hcok] at hok; cases hok
  | some r =>
    rw [hr] at hok
    have h1 := hok.1
    refine ⟨r, rfl, fun hbl => ?_, fun hbl => ?_⟩
    · simp only [okRun, hbl, Bool.false_eq_true, ↓reduceIte] at h1
      exact (cons_iff _ _).1 h1
    · simp only [okRun, hbl, ↓reduceIte, (ownRun_mem hr).2, Option.isNone_iff_eq_none] at h1
      exact h1

/-! ## async.batch.wait: over any inputs -/

/-- Nothing has become visible from `s` to `s'`: no commit, and the effects have not run. If no boundary
  has shown its content either, the committed state is the same. -/
structure Still (P : Comp V) (s s' : FSt V) : Prop where
  quiet : Quiet P.A s.st s'.st
  eff : 0 ∈ s.st.rev → s'.eff = s.eff ∧ s'.elog = s.elog
  shown : (s'.st.rev = s.st.rev ∧ s'.st.shown = s.st.shown) ∨ s.st.rev.length < s'.st.rev.length

theorem Still.refl (P : Comp V) (s : FSt V) : Still P s s :=
  ⟨⟨rfl, rfl, fun _ _ => rfl, fun _ h => h⟩, fun _ => ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩

theorem Still.trans {P : Comp V} {a b c : FSt V} (h1 : Still P a b) (h2 : Still P b c) : Still P a c := by
  refine ⟨h1.quiet.trans h2.quiet, fun h0 => ?_, ?_⟩
  · obtain ⟨e1, e2⟩ := h1.eff h0
    obtain ⟨e3, e4⟩ := h2.eff (h1.quiet.rev 0 h0)
    exact ⟨e3.trans e1, e4.trans e2⟩
  · rcases h1.shown with ⟨a1, a2⟩ | a1 <;> rcases h2.shown with ⟨b1, b2⟩ | b1
    · exact .inl ⟨b1.trans a1, b2.trans a2⟩
    · exact .inr (a1 ▸ b1)
    · exact .inr (b1 ▸ a1)
    · exact .inr (Nat.lt_trans a1 b1)

/-- Nothing has become visible, or there are more commits. -/
def StillOr (P : Comp V) (s s' : FSt V) : Prop :=
  Still P s s' ∨ (commitsOf s.st.log).length < (commitsOf s'.st.log).length

theorem StillOr.trans {P : Comp V} {a b c : FSt V} (h1 : StillOr P a b) (h2 : StillOr P b c) : StillOr P a c := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl (h1.trans h2)
  · exact .inr (h1.quiet.commits ▸ h2)
  · exact .inr (h2.quiet.commits ▸ h1)
  · exact .inr (Nat.lt_trans h1 h2)

/-- The recorded dependencies of the effects are keys of the root content between two operations, too. -/
theorem floop_effKeys {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) : EffKeys P s := by
  induction h with
  | init => exact follow_effKeys hP (by intro i d hd; cases hd) _
  | start e hr => exact follow_effKeys hP (fpre_effKeys (freach_effKeys hP hr) e) _
  | first e hr => exact ffirst_effKeys hP (freach_effKeys hP hr) e
  | next _ he ih => rw [(fadvance_st he).2]; exact follow_effKeys hP ih _

theorem still_follow {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {st' : St V} (hB : Base P.A st')
    (q : Quiet P.A s.st st') (hs : (st'.rev = s.st.rev ∧ st'.shown = s.st.shown) ∨ s.st.rev.length < st'.rev.length) :
    Still P s (follow P s st') :=
  ⟨q, fun h0 => follow_quiet hP (floop_effKeys hP h) hB q h0 ((floop_inv hP h).eff h0), hs⟩

/-- An operation commits a batch, or nothing becomes visible. -/
theorem opStep_still {P : Comp V} (hP : P.WF) {s s' : FSt V} (h : FLoop P s) (o : OpStep P s s') : StillOr P s s' := by
  have hB' := (floop_inv hP (commitStep_loop h o)).inv.base
  have hcom : ∀ c, CommitStep P s s' c → StillOr P s s' := by
    intro c hc
    refine .inr ?_
    rw [hc.eq]
    show _ < (commitsOf (revalAll P.A (commitB s.st c)).log).length
    rw [commits_revalAll, commits_commitB]
    simp
  cases o with
  | adv he =>
    obtain ⟨ha, hf⟩ := fadvance_st he
    obtain ⟨s0, op, hs0⟩ := advance_op ha
    cases op with
    | merge _ _ _ =>
      left
      rw [hf]
      refine still_follow hP h hB' ?_ (.inl ?_)
      · rw [hs0]; exact (quiet_mergeSt _ _ _ _).trans (quiet_revalAll _ _)
      · rw [hs0]; exact ⟨rfl, rfl⟩
    | commit hc hr hn => exact hcom _ ⟨hc, hr, hn, by rw [hf, hs0]⟩
    | reveal hB =>
      left
      rw [hf]
      refine still_follow hP h hB' ?_ (.inr ?_)
      · rw [hs0]; exact (quiet_revealB _ (readyB_spec hB).2.2.1).trans (quiet_revalAll _ _)
      · rw [hs0]; exact Nat.lt_succ_self _
  | fork hr hc =>
    rename_i s0 e c
    obtain ⟨h1, h2, _⟩ := forkReady_spec hc
    have hf : ffirst P s0 e = follow P (fstart P s0 e) (commitOrMerge P.A (fstart P s0 e).st c) := by
      unfold ffirst; rw [hc]
    rcases commitOrMerge_cases (P := P) h1 h2 with h3 | ⟨a, _, h3⟩
    · exact hcom c (by rw [hf]; exact h3)
    · left
      rw [hf] at hB' ⊢
      refine still_follow hP h hB' ?_ (.inl ?_)
      · rw [h3]; exact (quiet_mergeSt _ _ _ _).trans (quiet_revalAll _ _)
      · rw [h3]; exact ⟨rfl, rfl⟩

theorem fpre_shown (P : Comp V) (s : FSt V) (e : FEvent V) :
    (fpre P s e).st.rev = s.st.rev ∧ (fpre P s e).st.shown = s.st.shown := by
  cases e with
  | input e => cases e <;> simp only [fpre, pre] <;> split <;> exact ⟨rfl, rfl⟩
  | fork t ws => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩
  | commitFork t => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩
  | discard t => simp only [fpre]; split <;> exact ⟨rfl, rfl⟩

/-- The evaluations that an input starts make nothing visible. -/
theorem fstart_still {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (e : FEvent V) : Still P s (fstart P s e) := by
  obtain ⟨_, S⟩ := started hP h e
  have hk := freach_effKeys hP h
  refine ⟨S.quiet, fun h0 => ?_, .inl (fpre_shown P s e)⟩
  have hid : effs P (revalAll P.A (fpre P s e).st) (s.eff, s.elog) = (s.eff, s.elog) :=
    effs_id hP (fstart_inv hP (freach_inv hP h) e).inv.base
      (fun _ j hj => effOk_quiet hk S.quiet h0 ((freach_inv hP h).eff h0 j hj))
  constructor
  · show (effs P _ ((fpre P s e).eff, (fpre P s e).elog)).1 = _
    rw [(fpre_eff P s e).1, (fpre_eff P s e).2, hid]
  · show (effs P _ ((fpre P s e).eff, (fpre P s e).elog)).2 = _
    rw [(fpre_eff P s e).1, (fpre_eff P s e).2, hid]

theorem fstab_still {P : Comp V} (hP : P.WF) : ∀ (n : Nat) {s : FSt V}, FLoop P s → StillOr P s (fstab P n s)
  | 0, s, _ => .inl (.refl P s)
  | n + 1, s, h => by
    simp only [fstab]
    split
    · exact .inl (.refl P s)
    · rename_i s' he
      exact (opStep_still hP h (.adv he)).trans (fstab_still hP n (.next h he))

theorem fstep_still {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (e : FEvent V) : StillOr P s (fstep P s e) := by
  refine StillOr.trans (.inl (fstart_still hP h e)) (StillOr.trans (b := ffirst P s e) ?_ (fstab_still hP _ (.first e h)))
  cases hc : forkReady (fstart P s e) e with
  | none =>
    have : ffirst P s e = fstart P s e := by unfold ffirst; rw [hc]
    rw [this]; exact .inl (.refl P _)
  | some c => exact opStep_still hP (.start e h) (.fork h hc)

theorem fexec_still {P : Comp V} (hP : P.WF) : ∀ (es : List (FEvent V)) {s : FSt V}, FReach P s → StillOr P s (fexec P s es)
  | [], s, _ => .inl (.refl P s)
  | e :: es, _, h => (fstep_still hP h e).trans (fexec_still hP es (.step e h))

/-- **Until a batch is committed, the DOM keeps the values from before the batch, and no effect runs**
  (async.batch.wait, async.batch.effects). From any reachable state, let any inputs follow: an update
  that creates a batch, settlements of some of its runs, further updates, merges, forks. If no batch has
  been committed after them, then the committed writes and the committed values of the content that shows
  are those from before the inputs, no effect has run, and the DOM is the same, unless a boundary has
  shown its first content in the meantime. -/
theorem wait_inputs {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) (es : List (FEvent V))
    (hc : commitsOf (fexec P s es).st.log = commitsOf s.st.log) :
    Quiet P.A s.st (fexec P s es).st ∧ (0 ∈ s.st.rev → (fexec P s es).elog = s.elog) ∧
      ((fexec P s es).st.rev = s.st.rev → dom P.A (fexec P s es).st = dom P.A s.st) := by
  rcases fexec_still hP es h with q | q
  · refine ⟨q.quiet, fun h0 => (q.eff h0).2, fun hr => ?_⟩
    rcases q.shown with ⟨_, h2⟩ | h2
    · have hK : K P.A (fexec P s es).st = K P.A s.st := by
        funext k
        cases k with
        | sig x => simp only [K, sigma, q.quiet.done]
        | asy k => simp only [K, h2]
      simp only [dom, hr, hK, h2]
    · rw [hr] at h2; omega
  · rw [hc] at q; omega

/-! ## The effects of an operation -/

theorem effs_ext (P : Comp V) (st : St V) : ∀ (l : List Nat) (acc : (Nat → Option (List (Key × V))) × List (Nat × V)),
    ∃ ext, (l.foldl (runEff P st) acc).2 = acc.2 ++ ext ∧ (ext.map (·.1)).Sublist l
  | [], acc => ⟨[], by simp, .slnil⟩
  | i :: l, acc => by
    obtain ⟨ext, h1, h2⟩ := effs_ext P st l (runEff P st acc i)
    have hrun : (runEff P st acc i).2 = acc.2 ∨ ∃ v, (runEff P st acc i).2 = acc.2 ++ [(i, v)] := by
      unfold runEff
      simp only
      repeat' split
      all_goals first
        | exact .inl rfl
        | exact .inr ⟨_, rfl⟩
    simp only [List.foldl_cons]
    rcases hrun with hr | ⟨v, hr⟩
    · exact ⟨ext, by rw [h1, hr], h2.cons _⟩
    · exact ⟨(i, v) :: ext, by rw [h1, hr]; simp, by simpa using h2.cons_cons i⟩

/-- **A commit runs an effect at most once, and the effects in the order of the component**
  (async.batch.independent, sec-commitbatch step 7): the runs that an operation adds to the log of the
  effects have increasing indices. `CommitNow.effects` says which effects these are. -/
theorem effects_once {P : Comp V} {s s' : FSt V} (o : OpStep P s s') :
    ∃ ext, s'.elog = s.elog ++ ext ∧ (ext.map (·.1)).Pairwise (· < ·) := by
  have key : ∀ st', ∃ ext, (follow P s st').elog = s.elog ++ ext ∧ (ext.map (·.1)).Pairwise (· < ·) := by
    intro st'
    show ∃ ext, (effs P st' (s.eff, s.elog)).2 = _ ∧ _
    unfold effs
    split
    · obtain ⟨ext, h1, h2⟩ := effs_ext P st' (List.range P.nE) (s.eff, s.elog)
      exact ⟨ext, h1, List.Pairwise.sublist h2 List.pairwise_lt_range⟩
    · exact ⟨[], by simp, .nil⟩
  cases o with
  | adv he => rw [(fadvance_st he).2]; exact key _
  | fork _ hc => unfold ffirst; rw [hc]; exact key _

/-! ## async.batch.merge: with step 3 of CommitBatch -/

/-- In the state `st`, step 3 of CommitBatch merges the batch that carries `b` past the open batch that
  carries `a`: into a batch, one of whose evaluations it replaced, that is earlier than the one that
  carries `a` (sec-commitbatch step 3). -/
def Past (A : App V) (st : St V) (a b : Batch V) : Prop :=
  ∃ c x, findConflict A st = some (c, x) ∧ b.id ∈ c.ids ∧ a.id ∉ c.ids ∧ ∃ a' ∈ st.bs, a.id ∈ a'.ids ∧ x.id < a'.id

/-- During the input `e`, step 3 of CommitBatch does not merge `b` past `a`. -/
def NotPast (P : Comp V) (s : FSt V) (e : FEvent V) (a b : Batch V) : Prop :=
  ∀ s', Visit P (ffirst P s e) s' → ¬ Past P.A s'.st a b

/-- `NotPast` for every input of a list. -/
def NotPastAll (P : Comp V) (a b : Batch V) : FSt V → List (FEvent V) → Prop
  | _, [] => True
  | s, e :: es => NotPast P s e a b ∧ NotPastAll P a b (fstep P s e) es

/-- If step 3 finds nothing, it merges nothing past another batch. -/
theorem notPastAll_of_unreplaced {P : Comp V} (a b : Batch V) : ∀ (es : List (FEvent V)) {s : FSt V},
    UnreplacedAll P s es → NotPastAll P a b s es
  | [], _, _ => trivial
  | _ :: es, _, h => ⟨fun s' hv ⟨_, _, h1, _⟩ => (by rw [h.1 s' hv] at h1; cases h1), notPastAll_of_unreplaced a b es h.2⟩

/-- `Past` as a computation. -/
def pastB (A : App V) (st : St V) (a b : Batch V) : Bool :=
  match findConflict A st with
  | some (c, x) => decide (b.id ∈ c.ids) && !decide (a.id ∈ c.ids) &&
      st.bs.any (fun a' => decide (a.id ∈ a'.ids) && decide (x.id < a'.id))
  | none => false

theorem pastB_iff {A : App V} {st : St V} {a b : Batch V} : pastB A st a b = true ↔ Past A st a b := by
  unfold pastB Past
  cases findConflict A st with
  | none => simp
  | some p => obtain ⟨c, x⟩ := p; simp [and_assoc]

/-- The settlement from `s` ends within `n` steps, and in none of its states step 3 merges `b` past `a`. -/
def pastFree (P : Comp V) (a b : Batch V) : Nat → FSt V → Bool
  | 0, _ => false
  | n + 1, s => !pastB P.A s.st a b && match fadvance P s with
    | none => true
    | some s' => pastFree P a b n s'

theorem visit_cases {P : Comp V} {s s' : FSt V} (h : Visit P s s') : s' = s ∨ ∃ s1, fadvance P s = some s1 ∧ Visit P s1 s' := by
  induction h with
  | refl => exact .inl rfl
  | next hv he ih =>
    rcases ih with rfl | ⟨s1, h1, h2⟩
    · exact .inr ⟨_, he, .refl⟩
    · exact .inr ⟨s1, h1, .next h2 he⟩

theorem not_past_of_free {P : Comp V} {a b : Batch V} : ∀ (n : Nat) {s : FSt V}, pastFree P a b n s = true →
    ∀ s', Visit P s s' → ¬ Past P.A s'.st a b
  | 0, _, h => by cases h
  | n + 1, s, h => by
    intro s' hv
    simp only [pastFree, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases visit_cases hv with rfl | ⟨s1, h1, h2⟩
    · intro hp; rw [pastB_iff.2 hp] at h; cases h.1
    · have h3 := h.2; rw [h1] at h3; exact not_past_of_free n h3 s' h2

theorem behind_advance {A : App V} {st st' : St V} (i : Inv6 A st) {a b : Batch V} (hov : Overlap a b)
    (hp : ¬ Past A st a b) (he : advance A st = some st') (hB : Behind st a b) : Behind st' a b := by
  cases hf : findConflict A st with
  | none =>
    rcases advance_noConflict hf he with ⟨c, hc, _, hs⟩ | ⟨B, _, hs⟩
    · rw [hs]; exact behind_com i hov hc hB
    · rw [hs]
      refine behind_same (same_revalAll A _) (behind_same ?_ hB)
      exact ⟨⟨_, rfl⟩, fun b hb => ⟨b, hb, rfl, rfl, rfl⟩⟩
  | some p =>
    obtain ⟨c, x⟩ := p
    obtain ⟨hc, hx, hcf⟩ := findConflict_spec hf
    have hlt : x.id < c.id := by
      simp only [conflict, Bool.and_eq_true] at hcf
      exact (earlier_iff.1 hcf.1).1
    have hs : st' = revalAll A (mergeSt A st x c) := by
      unfold advance at he; rw [hf] at he; cases he; rfl
    rw [hs]
    refine behind_same (same_revalAll A _) ?_
    rcases hB with hcm | ⟨a', ha', b', hb', ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    · exact .inl (cmtd_log ⟨_, rfl⟩ hcm)
    · obtain ⟨y, hy, y1, y2, y3⟩ := carried_merge (A := A) i.base.ids hx hc (by omega) ha'
      obtain ⟨z, hz, z1, z2, z3⟩ := carried_merge (A := A) i.base.ids hx hc (by omega) hb'
      refine .inr ⟨y, hy, z, hz, ⟨y1 _ h1, fun w hw => y2 w (h2 w hw)⟩, ⟨z1 _ h3, fun w hw => z2 w (h4 w hw)⟩, ?_⟩
      rw [y3, z3]
      by_cases hbc : b'.id = c.id
      · obtain rfl := eq_of_id i.base.ids hb' hc hbc
        by_cases hac : a'.id = b'.id
        · simp [hac]
        · simp only [hac, ↓reduceIte]
          refine Classical.byContradiction (fun hn => hp ⟨b', x, hf, h3, fun hm => ?_, a', ha', h1, by omega⟩)
          exact i.si.disj a' ha' b' hb' hac _ h1 hm
      · simp only [hbc, ↓reduceIte]
        split <;> omega

theorem behind_past {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) : ∀ (n : Nat) {s : FSt V}, FInv P s →
    (∀ s', Visit P s s' → ¬ Past P.A s'.st a b) → Behind s.st a b → Behind (fstab P n s).st a b
  | 0, _, _, _, h => h
  | n + 1, s, i, hu, h => by
    simp only [fstab]
    split
    · exact h
    · rename_i s' he
      exact behind_past hP hov n (fadvance_inv hP i he) (fun s'' hv => hu s'' (visit_step he hv))
        (behind_advance i.inv hov (hu s .refl) (fadvance_st he).1 h)

theorem behind_past_fstep {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) {s : FSt V} (i : FInv P s)
    {e : FEvent V} (hu : NotPast P s e a b) (h : Behind s.st a b) : Behind (fstep P s e).st a b := by
  have i1 := fstart_inv hP i e
  have h1 : Behind (fstart P s e).st a b := behind_same (same_revalAll P.A _) (behind_same (same_fpre i e) h)
  refine behind_past hP hov _ (ffirst_inv hP i e) hu ?_
  unfold ffirst
  split
  · rename_i c hc
    exact behind_com i1.inv hov (forkReady_spec hc).1 h1
  · exact h1

theorem behind_past_fexec {P : Comp V} (hP : P.WF) {a b : Batch V} (hov : Overlap a b) : ∀ (es : List (FEvent V)) {s : FSt V},
    FReach P s → NotPastAll P a b s es → Behind s.st a b → Behind (fexec P s es).st a b
  | [], _, _, _, h => h
  | e :: es, _, hr, hu, h =>
    behind_past_fexec hP hov es (.step e hr) hu.2 (behind_past_fstep hP hov (freach_inv hP hr) hu.1 h)

/-- **A batch is not committed before an earlier batch that it overlaps, except through step 3 of
  CommitBatch** (async.batch.merge). Let the open batch `b` overlap the earlier open batch `a` in a
  reachable state, and let any inputs follow, during which evaluations that requested an abort signal may
  be replaced and batches may be merged by step 3, but step 3 does not merge `b` (or the batch into which
  it has been merged) into a batch earlier than the one that carries `a`. If then `b` has been committed,
  or any write of `b` is visible, `a` has been committed and all writes of `a` are committed. `merge_order`
  is the special case in which step 3 merges nothing; `Examples.jump` shows that the hypothesis is
  necessary. -/
theorem merge_order_past {P : Comp V} (hP : P.WF) {s : FSt V} (h : FReach P s) {a b : Batch V} (ha : a ∈ s.st.bs)
    (hb : b ∈ s.st.bs) (hlt : a.id < b.id) (hov : Overlap a b) (es : List (FEvent V)) (hu : NotPastAll P a b s es)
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
  have hB := behind_past_fexec hP hov es h hu
    (.inr ⟨a, ha, b, hb, ⟨i.inv.si.own a ha, fun _ h => h⟩, ⟨i.inv.si.own b hb, fun _ h => h⟩, Nat.le_of_lt hlt⟩)
  have haC : Cmtd (fexec P s es).st a.id := by
    rcases hB with h1 | ⟨_, _, b', hb', _, ⟨h3, _⟩, _⟩
    · exact h1
    · exact absurd hbC (hclosed b' hb' _ h3)
  refine ⟨haC, ?_⟩
  rcases merged_together hP h ha es with ⟨a', ha', h1, _⟩ | ⟨_, _, _, _, _, h3⟩
  · exact absurd haC (hclosed a' ha' _ (h1 _ (i.inv.si.own a ha)))
  · exact h3

/-- **A merge by step 3 of CommitBatch makes nothing visible, and the two batches stay together**
  (async.batch.merge, sec-commitbatch step 3): when an evaluation of the open batch `c` replaced an
  evaluation of the earlier open batch `x` that requested an abort signal, the operation merges `c` into
  `x`, also while `c` has pending work. The merged batch has the ids and the writes of both, none of
  which shows, and the rest of the settlement keeps it open as a whole or commits it as a whole (`Keep`);
  `merged_together` states the same for the later inputs. -/
theorem step3_merge {P : Comp V} (hP : P.WF) {s : FSt V} (h : FLoop P s) {c x : Batch V}
    (hf : findConflict P.A s.st = some (c, x)) :
    c ∈ s.st.bs ∧ x ∈ s.st.bs ∧ x.id < c.id ∧ Overlap x c ∧
      ∃ s', fadvance P s = some s' ∧ s'.st = revalAll P.A (mergeSt P.A s.st x c) ∧ Quiet P.A s.st s'.st ∧
        ∃ m ∈ s'.st.bs, m.id = x.id ∧ (∀ i, i ∈ x.ids ∨ i ∈ c.ids → i ∈ m.ids) ∧
          (∀ w, w ∈ x.ws ∨ w ∈ c.ws → w ∈ m.ws ∧ w ∉ s'.st.done) ∧
          ∀ n, Keep s'.st (fstab P n s').st := by
  obtain ⟨hc, hx, hcf⟩ := findConflict_spec hf
  have he : x.id < c.id ∧ Overlap x c := by
    simp only [conflict, Bool.and_eq_true] at hcf
    exact earlier_iff.1 hcf.1
  have hadv : fadvance P s = some (follow P s (revalAll P.A (mergeSt P.A s.st x c))) := by
    unfold fadvance advance; rw [hf]; rfl
  have i' := floop_inv hP (.next h hadv)
  have hm := mem_merged (A := P.A) (st := s.st) (a := x) (c := c) hx (by omega)
  obtain ⟨e1, e2, e3⟩ := revalB_skel P.A (mergeSt P.A s.st x c) (mergeInto x c)
  have hm' : (revalB P.A (mergeSt P.A s.st x c) (mergeInto x c)).1 ∈ (revalAll P.A (mergeSt P.A s.st x c)).bs := by
    rw [revalAll_bs]; exact List.mem_map_of_mem hm
  refine ⟨hc, hx, he.1, he.2, _, hadv, rfl, (quiet_mergeSt _ _ _ _).trans (quiet_revalAll _ _),
    _, hm', e1, fun i hi => ?_, fun w hw => ?_, fun n => keep_fstab hP n i'⟩
  · rw [e2]; simpa [mergeInto] using hi
  · have hw' : w ∈ (revalB P.A (mergeSt P.A s.st x c) (mergeInto x c)).1.ws := by
      rw [e3]; simpa [mergeInto, or_comm] using hw
    exact ⟨hw', fun hd => done_not_live i' (.inl hm') hd ((live_ids i' (.inl hm')).1 w hw')⟩

end SvelteAsync.Full.Pkg08Async03
