/-
  Annex D.9 (SvelteAsync), work package 08-async-05: the invariant of fork objects and of the promises of
  `commit()` (sec-async-fork-client), and the reason of the aborted signals (async.abort.reason).
-/
import SvelteAsync.Pkg08Async05Fork

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup latest_spec latest_none)
open SvelteAsync.Full.Pkg08Async03 hiding Current
open SvelteAsync.Full.Conn (DSig openId Cmtd openId_iff)
open SvelteAsync.Full.Row08 (ErrO)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V] {R : Type}

/-! ## The forks of the machine -/

/-- The forks: their times and their writes. -/
def fsk (s : Pkg08Async03.FSt V) : List (Nat × List (W V)) := s.forks.map (fun f => (f.id, f.ws))

theorem fsk_follow {P : Comp V} (s : Pkg08Async03.FSt V) (st' : St V) : fsk (follow P s st') = fsk s := by
  unfold fsk
  rw [follow_forks, List.map_map]
  refine List.map_congr_left (fun f _ => ?_)
  obtain ⟨h1, _, h3⟩ := revalB_skel P.A st' f
  simp only [Function.comp_apply, h1, h3]

theorem fsk_tstab {P : Comp V} : ∀ (n : Nat) (t : TSt V), fsk (tstab P n t).s = fsk t.s
  | 0, _ => rfl
  | n + 1, t => by
    simp only [tstab]
    split
    · rfl
    · rename_i s' he
      rw [fsk_tstab n]
      show fsk s' = _
      rw [(fadvance_st he).2]; exact fsk_follow _ _

theorem fsk_tstep {P : Comp V} (t : TSt V) (e : FEvent V) : fsk (tstep P t e).s = fsk (fpre P t.s e) := by
  unfold tstep
  simp only
  rw [fsk_tstab]
  show fsk (ffirst P t.s e) = _
  unfold ffirst
  split
  · rw [fsk_follow]; exact fsk_follow _ _
  · exact fsk_follow _ _

theorem findFork_none {s : Pkg08Async03.FSt V} {n : Nat} (h : Pkg08Async03.findFork s n = none) : ∀ f ∈ s.forks, f.id ≠ n := by
  intro f hf
  have := List.find?_eq_none.1 h f hf
  simpa using this

theorem fsk_drop {P : Comp V} (s : Pkg08Async03.FSt V) (n : Nat) :
    fsk (fpre P s (.discard n)) = (fsk s).filter (fun p => decide (p.1 ≠ n)) ∧
      fsk (fpre P s (.commitFork n)) = (fsk s).filter (fun p => decide (p.1 ≠ n)) := by
  have hf : (fsk s).filter (fun p => decide (p.1 ≠ n)) = (s.forks.filter (fun g => decide (g.id ≠ n))).map (fun f => (f.id, f.ws)) := by
    unfold fsk; rw [List.filter_map]; rfl
  rw [hf]
  simp only [fpre]
  cases h : Pkg08Async03.findFork s n with
  | some f => exact ⟨rfl, rfl⟩
  | none =>
    have : s.forks.filter (fun g => decide (g.id ≠ n)) = s.forks :=
      List.filter_eq_self.2 (fun f hf => by simpa using findFork_none h f hf)
    rw [this]; exact ⟨rfl, rfl⟩

/-- `discard()` changes nothing outside the fork (async.fork.discard). -/
theorem discard_st {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (n : Nat) : (tstep P t (.discard n)).s.st = t.s.st := by
  have i := freach_inv hP (treach_freach h)
  have hp : (fpre P t.s (.discard n)).st = t.s.st := by simp only [fpre]; split <;> rfl
  have hst : (fstart P t.s (.discard n)).st = t.s.st := by
    show revalAll P.A (fpre P t.s (.discard n)).st = _
    rw [hp]; exact Full.revalAll_id i.valid i.validH
  unfold tstep
  simp only
  rw [ffirst_plain (by intro m h; cases h), mark_mark, tstab_id (by show NoReady P.A (fstart P t.s (.discard n)).st; rw [hst]; exact freach_noReady hP (treach_freach h))]
  exact hst

theorem discards {P : Comp V} (hP : P.WF) : ∀ (l : List Nat) {t : TSt V}, TReach P t →
    TReach P (l.foldl (fun t i => tstep P t (.discard i)) t) ∧ (l.foldl (fun t i => tstep P t (.discard i)) t).s.st = t.s.st ∧
      fsk (l.foldl (fun t i => tstep P t (.discard i)) t).s = (fsk t.s).filter (fun p => decide (p.1 ∉ l)) ∧
      TLater P t (l.foldl (fun t i => tstep P t (.discard i)) t)
  | [], t, h => ⟨h, rfl, by
      show fsk t.s = _
      exact (List.filter_eq_self.2 (fun _ _ => by simp)).symm, .refl⟩
  | n :: l, t, h => by
    obtain ⟨h1, h2, h3, h4⟩ := discards hP l (.step (.discard n) h)
    refine ⟨h1, h2.trans (discard_st hP h n), ?_, (tstep_later h _).trans h4⟩
    rw [List.foldl_cons, h3, fsk_tstep, (fsk_drop t.s n).1, List.filter_filter]
    refine List.filter_congr (fun p _ => ?_)
    simp only [List.mem_cons, not_or]
    by_cases h5 : p.1 = n <;> by_cases h6 : p.1 ∈ l <;> simp [h5, h6]

theorem sub_after {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (e : FEvent V) : Sub (fpre P t.s e).st (tstep P t e).s.st := by
  have i := freach_inv hP (treach_freach h)
  have h1 : Sub (fpre P t.s e).st (ffirst P t.s e).st := by
    have h0 : Sub (fpre P t.s e).st (fstart P t.s e).st := sub_revalAll P.A _
    rcases ffirst_cases (P := P) t.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact h0.trans ((sub_op o).trans (sub_revalAll P.A s0))
    · rw [he]; exact h0
  have h2 : ∀ (n : Nat) (u : TSt V), Sub u.s.st (tstab P n u).s.st := by
    intro n
    induction n with
    | zero => intro u; exact ⟨rfl, fun b hb i hi => ⟨b, hb, hi⟩, fun i hi => .inl hi⟩
    | succ n ih =>
      intro u
      simp only [tstab]
      split
      · exact ⟨rfl, fun b hb i hi => ⟨b, hb, hi⟩, fun i hi => .inl hi⟩
      · rename_i s' he
        obtain ⟨s0, o, hs⟩ := fadvance_cases he
        refine Sub.trans (b := s'.st) ?_ (ih (mark P s' u.cm))
        rw [hs]; exact (sub_op o).trans (sub_revalAll P.A s0)
  exact h1.trans (h2 _ _)

theorem keep_after {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (e : FEvent V) : Keep (fpre P t.s e).st (tstep P t e).s.st := by
  have i := freach_inv hP (treach_freach h)
  have i1 := fstart_inv hP i e
  rw [tstep_s]
  have h0 : Keep (fpre P t.s e).st (fstart P t.s e).st := keep_revalAll P.A _
  have h1 : Keep (fpre P t.s e).st (ffirst P t.s e).st := by
    rcases ffirst_cases (P := P) t.s e with ⟨s0, o, he⟩ | he
    · rw [he]; exact h0.trans ((keep_op i1.inv o).trans (keep_revalAll P.A s0))
    · rw [he]; exact h0
  exact h1.trans (keep_fstab hP _ (ffirst_inv hP i e))

/-! ## Batches of forks after `commit()` -/

/-- Every write of the fork `n` is to a source that a later batch, which is committed, has written
  (async.fork.commit-superseded). -/
def Superseded (st : St V) (n : Nat) (ws : List (W V)) : Prop :=
  ws ≠ [] ∧ ∀ w ∈ ws, ∃ d ∈ st.done, d.src = w.src ∧ n < d.bid

/-- The batch `n` with the writes `ws` is carried by an open batch, or is committed with them. -/
def Carried (st : St V) (n : Nat) (ws : List (W V)) : Prop :=
  (∃ b ∈ st.bs, n ∈ b.ids ∧ ∀ w ∈ ws, w ∈ b.ws) ∨ (Cmtd st n ∧ ∀ w ∈ ws, w ∈ st.done)

theorem carried_keep {st st' : St V} (k : Keep st st') {n : Nat} {ws : List (W V)} (h : Carried st n ws) : Carried st' n ws := by
  obtain ⟨hd, ext, hl, hb⟩ := k
  rcases h with ⟨b, hbm, h1, h2⟩ | ⟨⟨ids, h1, h2⟩, h3⟩
  · rcases hb b hbm with ⟨b', hb', _, h3, h4⟩ | ⟨ids, h3, h4, h5⟩
    · exact .inl ⟨b', hb', h3 _ h1, fun w hw => h4 w (h2 w hw)⟩
    · exact .inr ⟨⟨ids, by rw [hl]; exact List.mem_append_right _ h3, h4 _ h1⟩, fun w hw => h5 w (h2 w hw)⟩
  · exact .inr ⟨⟨ids, by rw [hl]; exact List.mem_append_left _ h1, h2⟩, fun w hw => hd w (h3 w hw)⟩

theorem superseded_keep {st st' : St V} (k : ∀ w ∈ st.done, w ∈ st'.done) {n : Nat} {ws : List (W V)} (h : Superseded st n ws) :
    Superseded st' n ws :=
  ⟨h.1, fun w hw => by obtain ⟨d, h1, h2⟩ := h.2 w hw; exact ⟨d, k d h1, h2⟩⟩

theorem goneNow_spec {st0 : St V} {s : Pkg08Async03.FSt V} {n : Nat} (h : n ∈ goneNow st0 s) :
    ∃ ws, (n, ws) ∈ fsk s ∧ Superseded s.st n ws := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.1 h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hf
  refine ⟨f.ws, List.mem_map.2 ⟨f, h1, rfl⟩, ?_⟩
  simp only [obsolete, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h2
  obtain ⟨h3, ids, _, _, h5⟩ := h2
  refine ⟨h3, fun w hw => ?_⟩
  obtain ⟨d, hd, ⟨h6, _⟩, h7⟩ := h5 w hw
  exact ⟨d, hd, h6, h7⟩

theorem goneNow_nil {st0 : St V} {s : Pkg08Async03.FSt V} (h : commitsOf s.st.log = commitsOf st0.log) : goneNow st0 s = [] := by
  unfold goneNow
  rw [h, List.drop_length]
  have : s.forks.filter (obsolete [] s.st.done) = [] := by
    rw [List.filter_eq_nil_iff]; intro f _; simp [obsolete]
  rw [this]; rfl

/-! ## The invariant of the world -/

/-- The fork object has a batch that is still a fork. -/
def FObj.live (o : FObj V) : Bool := decide (o.sta = .active) && !o.gone

/-- The fork `n` in the objects `objs` for a promise of its `commit()` (sec-async-fork-client). -/
def PromOk (objs : List (FObj V)) (st : St V) (p : Nat × PSta V) : Prop :=
  ∃ o ∈ objs, o.id = p.1 ∧ match p.2 with
    | .pending => o.sta = .committed
    | .resolved => o.sta = .committed ∧ openId st p.1 = false
    | .rejected e => e = .discarded ∧ o.sta = .discarded

/-- The state of the signal of `x`. -/
def sigOf (J : ErrO R) (t : TSt V) (x : Rid) : DSig R :=
  if x ∈ aborts t then ⟨some (J.newError staleMessage), 1⟩ else ⟨none, 0⟩

/-- The invariant of the fork objects without the promises and the signals (sec-async-fork-client), in the
  state `s` of the machine:
  * the forks of the machine are the batches of the objects that are active and whose batch has not been
    discarded because later batches wrote all its sources (sec-commitbatch step 9.a);
  * the batch of a committed object is carried by an open batch or committed, unless it was so discarded;
  * a batch so discarded is superseded; a discarded batch is never open nor committed. -/
structure ObjInv (s : Pkg08Async03.FSt V) (objs : List (FObj V)) : Prop where
  nd : (objs.map (·.id)).Nodup
  lt : ∀ o ∈ objs, 0 < o.id ∧ o.id < s.st.clock
  fk : fsk s = (objs.filter FObj.live).map (fun o => (o.id, o.ws))
  co : ∀ o ∈ objs, o.sta = .committed → o.gone = false → Carried s.st o.id o.ws
  go : ∀ o ∈ objs, o.gone = true → Superseded s.st o.id o.ws
  nv : ∀ o ∈ objs, o.gone = true ∨ o.sta = .discarded → Never s.st o.id

/-- The invariant of the world (sec-async-fork-client, sec-getabortsignal). -/
structure PInv (P : Comp V) (J : ErrO R) (w : World V R) : Prop where
  r : TReach P w.t
  ob : ObjInv w.t.s w.objs
  pr : ∀ p ∈ w.proms, PromOk w.objs w.t.s.st p
  pend : ∀ p ∈ w.proms, p.2 = .pending → openId w.t.s.st p.1 = true
  sg : ∀ x, w.sigs x = sigOf J w.t x

/-- Step 9.a of CommitBatch for the object of a fork. -/
def FObj.markGone (G : List Nat) (o : FObj V) : FObj V := if o.id ∈ G then { o with gone := true } else o

theorem eq_of_oid {l : List (FObj V)} (hn : (l.map (·.id)).Nodup) {a b : FObj V} (ha : a ∈ l) (hb : b ∈ l) (he : a.id = b.id) : a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.1 ha with ha' | ha' <;> rcases List.mem_cons.1 hb with hb' | hb'
    · rw [ha', hb']
    · exact absurd ⟨b, hb', by rw [← he, ha']⟩ hn.1
    · exact absurd ⟨a, ha', by rw [he, hb']⟩ hn.1
    · exact ih hn.2 ha' hb'

theorem markGone_id (G : List Nat) (o : FObj V) : (o.markGone G).id = o.id ∧ (o.markGone G).ws = o.ws ∧ (o.markGone G).sta = o.sta := by
  unfold FObj.markGone; split <;> exact ⟨rfl, rfl, rfl⟩

theorem filter_markGone (G : List Nat) (objs : List (FObj V)) :
    ((objs.map (FObj.markGone G)).filter FObj.live).map (fun o => (o.id, o.ws)) =
      ((objs.filter FObj.live).map (fun o => (o.id, o.ws))).filter (fun p => decide (p.1 ∉ G)) := by
  induction objs with
  | nil => rfl
  | cons o l ih =>
    obtain ⟨h1, h2, h3⟩ := markGone_id G o
    simp only [List.map_cons, List.filter_cons]
    by_cases hG : o.id ∈ G
    · have : (o.markGone G).live = false := by simp [FObj.live, FObj.markGone, hG]
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [List.map_cons, List.filter_cons, hG, not_true, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      · exact ih
    · have : o.markGone G = o := by simp [FObj.markGone, hG]
      rw [this]
      split
      · simp only [List.map_cons, List.filter_cons, hG, not_false_eq_true, decide_true, ↓reduceIte, ih]
      · exact ih

theorem never_after {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (e : FEvent V) {n : Nat} (hn : Never (fpre P t.s e).st n) :
    Never (tstep P t e).s.st n := never_sub (sub_after hP h e) hn

/-- **The fork objects follow the machine**: if the objects satisfy the invariant in the state to which the
  input leads before the validation, they satisfy it after the input, with step 9.a of CommitBatch. -/
theorem world_step {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (e : FEvent V) {objs : List (FObj V)}
    {proms : List (Nat × PSta V)} (ho : ObjInv (fpre P w.t.s e) objs) (hp : ∀ p ∈ proms, PromOk objs (fpre P w.t.s e).st p)
    (cur : List (Nat × V)) :
    PInv P J { t := (mstep P J w e).t, cur := cur, objs := objs.map (FObj.markGone (goneNow w.t.s.st (tstep P w.t e).s)),
               proms := proms.map (settleP (mstep P J w e).t.s.st), sigs := (mstep P J w e).sigs } := by
  have hr1 := TReach.step e i.r
  obtain ⟨d1, d2, d3, d4⟩ := discards hP (goneNow w.t.s.st (tstep P w.t e).s) hr1
  have hk := keep_after hP i.r e
  have hsub := sub_after hP i.r e
  generalize hG : goneNow w.t.s.st (tstep P w.t e).s = G at *
  have ht : (mstep P J w e).t = G.foldl (fun t i => tstep P t (.discard i)) (tstep P w.t e) := by
    simp only [mstep, hG]
  have hid : ∀ o ∈ objs.map (FObj.markGone G), ∃ o0 ∈ objs, o0.id = o.id ∧ o0.ws = o.ws ∧ o0.sta = o.sta ∧
      (o.gone = true → o0.gone = true ∨ o0.id ∈ G) ∧ (o.gone = false → o0.gone = false) := by
    intro o hom
    obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 hom
    obtain ⟨h1, h2, h3⟩ := markGone_id G o0
    refine ⟨o0, h0, h1.symm, h2.symm, h3.symm, ?_, ?_⟩
    · unfold FObj.markGone; split
      · rename_i h; exact fun _ => .inr h
      · exact fun h => .inl h
    · unfold FObj.markGone; split
      · intro h; cases h
      · exact fun h => h
  -- the objects whose fork is discarded by step 9.a
  have hgone : ∀ o ∈ objs, o.id ∈ G → Superseded (tstep P w.t e).s.st o.id o.ws ∧ Never (tstep P w.t e).s.st o.id := by
    intro o hom hoG
    rw [← hG] at hoG
    obtain ⟨ws, h1, h2⟩ := goneNow_spec hoG
    have h1' := h1
    rw [fsk_tstep, ho.fk] at h1
    obtain ⟨o', h3, h4⟩ := List.mem_map.1 h1
    have h5 := (List.mem_filter.1 h3).1
    simp only [Prod.mk.injEq] at h4
    have hoo : o' = o := eq_of_oid ho.nd h5 hom h4.1
    subst hoo
    refine ⟨h4.2 ▸ h2, ?_⟩
    obtain ⟨f, hf, hfe⟩ := List.mem_map.1 h1'
    simp only [Prod.mk.injEq] at hfe
    exact hfe.1 ▸ never_fork ((freach_inv hP (treach_freach hr1)).forks f hf).1
  refine ⟨by show TReach P (mstep P J w e).t; rw [ht]; exact d1, ?_, ?_, ?_, ?_⟩
  · show ObjInv (mstep P J w e).t.s _
    rw [ht]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.map_map]
      have : ((fun o : FObj V => o.id) ∘ FObj.markGone G) = fun o => o.id := by funext o; exact (markGone_id G o).1
      rw [this]; exact ho.nd
    · intro o hom
      obtain ⟨o0, h0, h1, _⟩ := hid o hom
      rw [← h1, d2, hsub.1]; exact ho.lt o0 h0
    · rw [d3, fsk_tstep, ho.fk, filter_markGone]
    · intro o hom hs hg
      obtain ⟨o0, h0, h1, h2, h3, _, h5⟩ := hid o hom
      rw [← h1, ← h2, d2]
      exact carried_keep hk (ho.co o0 h0 (h3.trans hs) (h5 hg))
    · intro o hom hg
      obtain ⟨o0, h0, h1, h2, _, h4, _⟩ := hid o hom
      rw [← h1, ← h2, d2]
      rcases h4 hg with h4 | h4
      · exact superseded_keep hk.1 (ho.go o0 h0 h4)
      · exact (hgone o0 h0 h4).1
    · intro o hom hg
      obtain ⟨o0, h0, h1, _, h3, h4, _⟩ := hid o hom
      rw [← h1, d2]
      rcases hg with hg | hg
      · rcases h4 hg with h4 | h4
        · exact never_sub hsub (ho.nv o0 h0 (.inl h4))
        · exact (hgone o0 h0 h4).2
      · exact never_sub hsub (ho.nv o0 h0 (.inr (h3.trans hg)))
  · intro p hpm
    obtain ⟨p0, h0, rfl⟩ := List.mem_map.1 hpm
    obtain ⟨o, hom, h1, h2⟩ := hp p0 h0
    obtain ⟨m1, _, m3⟩ := markGone_id G o
    show PromOk (objs.map (FObj.markGone G)) (mstep P J w e).t.s.st (settleP (mstep P J w e).t.s.st p0)
    obtain ⟨n, q⟩ := p0
    cases q with
    | pending =>
      simp only [settleP]
      cases hop : openId (mstep P J w e).t.s.st n with
      | true => exact ⟨_, List.mem_map_of_mem hom, m1.trans h1, m3.trans h2⟩
      | false => exact ⟨_, List.mem_map_of_mem hom, m1.trans h1, m3.trans h2, hop⟩
    | resolved =>
      refine ⟨_, List.mem_map_of_mem hom, m1.trans h1, m3.trans h2.1, ?_⟩
      show openId (mstep P J w e).t.s.st n = false
      cases hop : openId (mstep P J w e).t.s.st n with
      | false => rfl
      | true =>
        rw [ht, d2] at hop
        obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
        have := openId_iff.2 (hsub.2.1 b hb n hi)
        rw [h2.2] at this; cases this
    | rejected x => exact ⟨_, List.mem_map_of_mem hom, m1.trans h1, h2.1, m3.trans h2.2⟩
  · intro p hpm hpe
    obtain ⟨⟨n, q⟩, h0, rfl⟩ := List.mem_map.1 hpm
    show openId (mstep P J w e).t.s.st _ = true
    cases q with
    | pending =>
      simp only [settleP] at hpe ⊢
      cases hop : openId (mstep P J w e).t.s.st n with
      | true => rfl
      | false => rw [hop] at hpe; cases hpe
    | resolved => cases hpe
    | rejected x => cases hpe
  · intro x
    show (mstep P J w e).sigs x = sigOf J (mstep P J w e).t x
    have hl : TLater P w.t (mstep P J w e).t := by rw [ht]; exact (tstep_later i.r e).trans d4
    have hdef : (mstep P J w e).sigs x =
        if x ∈ aborts (mstep P J w e).t then (w.sigs x).signalAbort (J.newError staleMessage) else w.sigs x := rfl
    rw [hdef, i.sg x]
    unfold sigOf
    by_cases h1 : x ∈ aborts (mstep P J w e).t
    · simp only [h1, ↓reduceIte]
      split <;> rfl
    · have h2 : x ∉ aborts w.t := fun h => h1 (mem_aborts.2 (ab_later hP hl (mem_aborts.1 h)))
      simp only [h1, h2, ↓reduceIte]

theorem never_pre {P : Comp V} {s : Pkg08Async03.FSt V} {e : FEvent V} (he : ∀ n, e ≠ .commitFork n) {o : FObj V}
    (h : Never s.st o.id) : Never (fpre P s e).st o.id := never_fpre he h

/-- The world after an input that adds and removes no fork. -/
theorem pinv_input {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (e : Event V) (cur : List (Nat × V)) :
    PInv P J { mstep P J w (.input e) with cur := cur } := by
  have he : ∀ n, (FEvent.input e : FEvent V) ≠ .commitFork n := by intro n h; cases h
  have hk : Keep w.t.s.st (fpre P w.t.s (.input e)).st := keep_fpre (freach_inv hP (treach_freach i.r)) (.input e)
  refine world_step hP i (.input e) (objs := w.objs) (proms := w.proms) ⟨i.ob.nd, fun o ho => ?_, ?_, ?_, ?_, ?_⟩ ?_ cur
  · have h1 := i.ob.lt o ho
    refine ⟨h1.1, Nat.lt_of_lt_of_le h1.2 ?_⟩
    cases e with
    | update t ws => simp only [fpre, pre]; split
                     · simp only [addBatch]; omega
                     · exact Nat.le_refl _
    | resolve r v => simp only [fpre, pre]; split <;> exact Nat.le_refl _
  · rw [← i.ob.fk]
    cases e with
    | update t ws => rfl
    | resolve r v => simp only [fsk, fpre, List.map_map]; rfl
  · exact fun o ho h1 h2 => carried_keep hk (i.ob.co o ho h1 h2)
  · exact fun o ho h1 => superseded_keep hk.1 (i.ob.go o ho h1)
  · exact fun o ho h1 => never_fpre he (i.ob.nv o ho h1)
  · intro p hp
    obtain ⟨o, h1, h2, h3⟩ := i.pr p hp
    refine ⟨o, h1, h2, ?_⟩
    obtain ⟨n, q⟩ := p
    cases q with
    | pending => exact h3
    | rejected x => exact h3
    | resolved =>
      refine ⟨h3.1, ?_⟩
      cases hop : openId (fpre P w.t.s (.input e)).st n with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
        have hlt : n < w.t.s.st.clock := by have := (i.ob.lt o h1).2; rw [h2] at this; exact this
        have : ∃ b ∈ w.t.s.st.bs, n ∈ b.ids := by
          cases e with
          | update t ws =>
            simp only [fpre, pre] at hb
            split at hb
            · simp only [addBatch, List.mem_append, List.mem_singleton] at hb
              rcases hb with hb | rfl
              · exact ⟨b, hb, hi⟩
              · simp only [newBatch, List.mem_singleton] at hi; omega
            · exact ⟨b, hb, hi⟩
          | resolve r v =>
            obtain ⟨b0, hb0, he0⟩ := pre_resolve_ids r v b hb
            exact ⟨b0, hb0, he0 ▸ hi⟩
        have := openId_iff.2 this
        rw [h3.2] at this; cases this

theorem pinv_flush {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) : PInv P J (flushW P J w) := by
  unfold flushW
  split
  · exact i
  · exact pinv_input hP i _ []

/-! ### `fork()`, `commit()` and `discard()` -/

theorem forks_clock {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) : ∀ f ∈ t.s.forks, f.id < t.s.st.clock :=
  fun f hf => ((freach_inv hP (treach_freach h)).forks f hf).1.lt

/-- What `fork(fn)` does when the function throws (sec-fork step 5): the batch that was created is dropped
  again, and nothing else has changed. -/
theorem forkW_error {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (fn : Fn V) {ws : List (Nat × V)} {e : Err V}
    (hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] = (ws, .error e)) :
    forkW P J false w fn = (flushW P J w, .error e) := by
  have i1 := pinv_flush hP i
  generalize hw1 : flushW P J w = w1 at *
  have hf : (w1.t.s.forks ++ [newBatch w1.t.s.st.clock ws]).filter (fun f => decide (f.id ≠ w1.t.s.st.clock)) = w1.t.s.forks := by
    rw [List.filter_append]
    have h1 : w1.t.s.forks.filter (fun f => decide (f.id ≠ w1.t.s.st.clock)) = w1.t.s.forks :=
      List.filter_eq_self.2 (fun f hf => by have := forks_clock hP i1.r f hf; simp only [decide_eq_true_eq]; omega)
    rw [h1]; simp [newBatch]
  unfold forkW
  simp only [forkCheck, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hw1, hr, hf]

/-- `fork(fn)` when the function returns (sec-fork steps 4 to 7). -/
theorem forkW_ok {P : Comp V} {J : ErrO R} {w : World V R} {fn : Fn V} {ws : List (Nat × V)} {u : Unit}
    (hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] = (ws, .ok u)) :
    forkW P J false w fn =
      ({ mstep P J (flushW P J w) (.fork (flushW P J w).t.s.st.clock ws) with
          objs := (mstep P J (flushW P J w) (.fork (flushW P J w).t.s.st.clock ws)).objs ++
            [{ id := (flushW P J w).t.s.st.clock, ws := (newBatch (flushW P J w).t.s.st.clock ws).ws }] },
        .ok (flushW P J w).t.s.st.clock) := by
  unfold forkW
  simp only [forkCheck, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hr]

theorem commits_fork {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (n : Nat) (ws : List (Nat × V)) :
    goneNow t.s.st (tstep P t (.fork n ws)).s = [] := by
  refine goneNow_nil ?_
  rw [(fork_aborts_nothing hP h n ws).2.2]

theorem commits_discard {P : Comp V} (hP : P.WF) {t : TSt V} (h : TReach P t) (n : Nat) : goneNow t.s.st (tstep P t (.discard n)).s = [] := by
  refine goneNow_nil ?_
  rw [discard_st hP h n]

theorem markGone_nil (o : FObj V) : o.markGone [] = o := by simp [FObj.markGone]

theorem fpre_fork_clock {P : Comp V} (s : Pkg08Async03.FSt V) (ws : List (Nat × V)) :
    fpre P s (.fork s.st.clock ws) =
      { s with st := { s.st with clock := s.st.clock + 1 }, forks := s.forks ++ [newBatch s.st.clock ws] } := by
  simp only [fpre, Nat.le_refl, ↓reduceIte]

theorem pinv_fork {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (eff : Bool) (fn : Fn V) :
    PInv P J (forkW P J eff w fn).1 := by
  cases eff with
  | true => exact i
  | false =>
    cases hr : fn.run P.A (flushW P J w).t.s.st.hist (flushW P J w).t.s.st.clock [] with
    | mk ws res =>
      cases res with
      | error e => rw [forkW_error hP i fn hr]; exact pinv_flush hP i
      | ok u =>
        rw [forkW_ok hr]
        have i1 := pinv_flush hP i
        generalize flushW P J w = w1 at *
        have hn := commits_fork hP i1.r w1.t.s.st.clock ws
        have hck := (freach_inv hP (treach_freach i1.r)).inv.base.clock
        have he : ∀ n, (FEvent.fork w1.t.s.st.clock ws : FEvent V) ≠ .commitFork n := by intro n h; cases h
        have h1 := world_step hP i1 (.fork w1.t.s.st.clock ws) (proms := w1.proms)
          (objs := w1.objs ++ [{ id := w1.t.s.st.clock, ws := (newBatch w1.t.s.st.clock ws).ws }]) ?_ ?_ w1.cur
        · have hobj : (mstep P J w1 (.fork w1.t.s.st.clock ws)).objs = w1.objs.map (FObj.markGone []) := by
            show w1.objs.map (FObj.markGone (goneNow w1.t.s.st (tstep P w1.t (.fork w1.t.s.st.clock ws)).s)) = _
            rw [hn]
          rw [hn, List.map_append] at h1
          rw [hobj]
          have h2 : ([{ id := w1.t.s.st.clock, ws := (newBatch w1.t.s.st.clock ws).ws }] : List (FObj V)).map (FObj.markGone []) =
              [{ id := w1.t.s.st.clock, ws := (newBatch w1.t.s.st.clock ws).ws }] := by simp [markGone_nil]
          rw [h2] at h1
          exact h1
        · rw [fpre_fork_clock]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨i1.ob.nd, by simp, fun a ha b hb => ?_⟩
            obtain ⟨o, ho, rfl⟩ := List.mem_map.1 ha
            have := (i1.ob.lt o ho).2
            simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
            omega
          · intro o ho
            rcases List.mem_append.1 ho with ho | ho
            · have := i1.ob.lt o ho; simp only; omega
            · rw [List.mem_singleton.1 ho]; simp only; omega
          · have := i1.ob.fk
            unfold fsk at this ⊢
            rw [List.map_append, this, List.filter_append, List.map_append]
            rfl
          · intro o ho h2 h3
            rcases List.mem_append.1 ho with ho | ho
            · exact i1.ob.co o ho h2 h3
            · rw [List.mem_singleton.1 ho] at h2; cases h2
          · intro o ho h2
            rcases List.mem_append.1 ho with ho | ho
            · exact i1.ob.go o ho h2
            · rw [List.mem_singleton.1 ho] at h2; cases h2
          · intro o ho h2
            rcases List.mem_append.1 ho with ho | ho
            · have h3 := i1.ob.nv o ho h2
              exact ⟨h3.pos, by have := h3.lt; simp only; omega, h3.cmt, h3.ids⟩
            · rw [List.mem_singleton.1 ho] at h2; rcases h2 with h2 | h2 <;> cases h2
        · rw [fpre_fork_clock]
          intro p hp
          obtain ⟨o, h2, h3⟩ := i1.pr p hp
          exact ⟨o, List.mem_append_left _ h2, h3⟩

theorem become_id (n : Nat) (s : FSta) (o : FObj V) : (o.become n s).id = o.id ∧ (o.become n s).ws = o.ws ∧ (o.become n s).gone = o.gone := by
  unfold FObj.become; split <;> exact ⟨rfl, rfl, rfl⟩

theorem become_markGone (n : Nat) (s : FSta) (G : List Nat) (o : FObj V) : (o.markGone G).become n s = (o.become n s).markGone G := by
  obtain ⟨m, ws, sta, g⟩ := o
  unfold FObj.become FObj.markGone
  by_cases h1 : m ∈ G <;> by_cases h2 : m = n ∧ sta = .active <;> simp only [h1, h2, ↓reduceIte] <;> (try simp only [h2.1 ▸ h1, ↓reduceIte]) <;> simp_all

theorem filter_become {n : Nat} {s : FSta} (hs : s ≠ .active) (objs : List (FObj V)) :
    ((objs.map (FObj.become n s)).filter FObj.live).map (fun o => (o.id, o.ws)) =
      ((objs.filter FObj.live).map (fun o => (o.id, o.ws))).filter (fun p => decide (p.1 ≠ n)) := by
  induction objs with
  | nil => rfl
  | cons o l ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases h1 : o.id = n
    · have h2 : (o.become n s).live = false := by
        unfold FObj.become FObj.live
        by_cases h3 : o.sta = .active <;> simp [h1, h3, hs]
      rw [h2]
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · simp only [List.map_cons, List.filter_cons, h1, ne_eq, not_true, decide_false, Bool.false_eq_true, ↓reduceIte]; exact ih
      · exact ih
    · have h2 : o.become n s = o := by simp [FObj.become, h1]
      rw [h2]
      split
      · simp only [List.map_cons, List.filter_cons, h1, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, ih]
      · exact ih

theorem mem_live {s : Pkg08Async03.FSt V} {objs : List (FObj V)} (h : ObjInv s objs) {o : FObj V} (ho : o ∈ objs) (h1 : o.sta = .active)
    (h2 : o.gone = false) : ∃ f ∈ s.forks, f.id = o.id ∧ f.ws = o.ws := by
  have : (o.id, o.ws) ∈ fsk s := by
    rw [h.fk]; exact List.mem_map.2 ⟨o, List.mem_filter.2 ⟨ho, by simp [FObj.live, h1, h2]⟩, rfl⟩
  obtain ⟨f, hf, he⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at he
  exact ⟨f, hf, he⟩

/-- A fork whose object is not active, or whose batch step 9.a has discarded, has no batch. -/
theorem no_fork {s : Pkg08Async03.FSt V} {objs : List (FObj V)} (h : ObjInv s objs) {o : FObj V} (ho : o ∈ objs) (h1 : o.live = false) :
    Pkg08Async03.findFork s o.id = none := by
  unfold Pkg08Async03.findFork
  rw [List.find?_eq_none]
  intro f hf hfo
  simp only [decide_eq_true_eq] at hfo
  have : (f.id, f.ws) ∈ fsk s := List.mem_map.2 ⟨f, hf, rfl⟩
  rw [h.fk] at this
  obtain ⟨o', h2, he⟩ := List.mem_map.1 this
  simp only [Prod.mk.injEq] at he
  obtain ⟨h3, h4⟩ := List.mem_filter.1 h2
  rw [eq_of_oid h.nd h3 ho (he.1.trans hfo)] at h4
  rw [h1] at h4; cases h4

theorem obj_spec {w : World V R} {n : Nat} {o : FObj V} (h : w.obj n = some o) : o ∈ w.objs ∧ o.id = n :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- The state before the validation of `commit()`. -/
theorem fpre_commit {P : Comp V} (s : Pkg08Async03.FSt V) (n : Nat) :
    (Pkg08Async03.findFork s n = none ∧ fpre P s (.commitFork n) = s) ∨
      ∃ f, Pkg08Async03.findFork s n = some f ∧ f ∈ s.forks ∧ f.id = n ∧
        (fpre P s (.commitFork n)).st = { s.st with bs := Pkg08Async03.insertB f s.st.bs, hist := s.st.hist ++ f.ws } := by
  cases h : Pkg08Async03.findFork s n with
  | none => exact .inl ⟨rfl, by simp only [fpre, h]⟩
  | some f =>
    obtain ⟨h1, h2⟩ := findFork_spec h
    exact .inr ⟨f, rfl, h1, h2, by simp only [fpre, h]⟩

theorem pinv_commit {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (n : Nat) : PInv P J (commitW P J w n) := by
  unfold commitW
  cases hob : w.obj n with
  | none => exact i
  | some o =>
    obtain ⟨hom, hid⟩ := obj_spec hob
    simp only
    have iv := freach_inv hP (treach_freach i.r)
    have hk : Keep w.t.s.st (fpre P w.t.s (.commitFork n)).st := keep_fpre iv (.commitFork n)
    -- the promise of the call
    let q : Nat × PSta V := (n, if o.sta = .discarded then .rejected .discarded else .pending)
    have hck : (fpre P w.t.s (.commitFork n)).st.clock = w.t.s.st.clock := by
      rcases fpre_commit (P := P) w.t.s n with ⟨_, h⟩ | ⟨f, _, _, _, h⟩ <;> rw [h]
    have hnv : ∀ o' ∈ w.objs, Never w.t.s.st o'.id → (o'.id = n → o'.live = false) → Never (fpre P w.t.s (.commitFork n)).st o'.id := by
      intro o' ho' hv hl
      rcases fpre_commit (P := P) w.t.s n with ⟨_, h⟩ | ⟨f, h1, h2, h3, h⟩
      · rw [h]; exact hv
      · have hne : o'.id ≠ n := by
          intro he
          have := no_fork i.ob ho' (hl he)
          rw [he, h1] at this; cases this
        rw [h]
        refine ⟨hv.pos, hv.lt, hv.cmt, fun b hb hi => ?_⟩
        rcases mem_insertB hb with hb | rfl
        · exact hv.ids b hb hi
        · rw [(iv.forks b h2).1.ids, List.mem_singleton] at hi; exact hne (hi.trans h3)
    have hstep := world_step hP i (.commitFork n) (objs := w.objs.map (FObj.become n .committed)) (proms := w.proms ++ [q]) ?_ ?_ w.cur
    · have hobj : (mstep P J w (.commitFork n)).objs.map (FObj.become n .committed) =
          (w.objs.map (FObj.become n .committed)).map (FObj.markGone (goneNow w.t.s.st (tstep P w.t (.commitFork n)).s)) := by
        show (w.objs.map (FObj.markGone _)).map _ = _
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun o _ => become_markGone n .committed _ o)
      rw [hobj]
      have hprom : (mstep P J w (.commitFork n)).proms ++ [(n, if o.sta = .discarded then PSta.rejected .discarded
          else if openId (mstep P J w (.commitFork n)).t.s.st n then .pending else .resolved)] =
          (w.proms ++ [q]).map (settleP (mstep P J w (.commitFork n)).t.s.st) := by
        rw [List.map_append]
        show w.proms.map (settleP _) ++ _ = _
        congr 1
        simp only [List.map_cons, List.map_nil, q]
        by_cases hd : o.sta = .discarded <;> simp [settleP, hd]
      rw [hprom]
      exact hstep
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_map]
        have : ((fun o : FObj V => o.id) ∘ FObj.become n .committed) = fun o => o.id := by funext o; exact (become_id n _ o).1
        rw [this]; exact i.ob.nd
      · intro o' ho'
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        rw [(become_id n _ o0).1, hck]; exact i.ob.lt o0 h0
      · rw [(fsk_drop w.t.s n).2, i.ob.fk, filter_become (by intro h; cases h)]
      · intro o' ho' h1 h2
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, b2, b3⟩ := become_id n .committed o0
        rw [b1, b2]
        rw [b3] at h2
        by_cases ha : o0.id = n ∧ o0.sta = .active
        · obtain ⟨f, hf, hf1, hf2⟩ := mem_live i.ob h0 ha.2 h2
          rcases fpre_commit (P := P) w.t.s n with ⟨h3, _⟩ | ⟨g, h3, h4, h5, h⟩
          · exact absurd (hf1.trans ha.1) (findFork_none h3 f hf)
          · have hfg : f = g := eq_of_id iv.fnd hf h4 ((hf1.trans ha.1).trans h5.symm)
            subst hfg
            rw [h, ← hf1, ← hf2]
            exact .inl ⟨f, mem_insertB_self, by rw [(iv.forks f hf).1.ids]; simp, fun w hw => hw⟩
        · have : o0.become n .committed = o0 := by unfold FObj.become; rw [ite_eq_right ha]
          rw [this] at h1
          exact carried_keep hk (i.ob.co o0 h0 h1 h2)
      · intro o' ho' h1
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, b2, b3⟩ := become_id n .committed o0
        rw [b1, b2]; rw [b3] at h1
        exact superseded_keep hk.1 (i.ob.go o0 h0 h1)
      · intro o' ho' h1
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, _, b3⟩ := become_id n .committed o0
        rw [b1]; rw [b3] at h1
        have h2 : o0.gone = true ∨ o0.sta = .discarded := by
          rcases h1 with h1 | h1
          · exact .inl h1
          · by_cases ha : o0.id = n ∧ o0.sta = .active
            · unfold FObj.become at h1; rw [ite_eq_left ha] at h1; cases h1
            · unfold FObj.become at h1; rw [ite_eq_right ha] at h1; exact .inr h1
        refine hnv o0 h0 (i.ob.nv o0 h0 h2) (fun _ => ?_)
        rcases h2 with h2 | h2 <;> simp [FObj.live, h2]
    · intro p hp
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨o0, h0, h1, h2⟩ := i.pr p hp
        have hna : o0.sta ≠ .active := by
          intro ha
          obtain ⟨m, s⟩ := p
          cases s with
          | pending => rw [ha] at h2; cases h2
          | resolved => rw [ha] at h2; cases h2.1
          | rejected x => rw [ha] at h2; cases h2.2
        have hbe : o0.become n .committed = o0 := by unfold FObj.become; rw [ite_eq_right (fun h => hna h.2)]
        refine ⟨o0, List.mem_map.2 ⟨o0, h0, hbe⟩, h1, ?_⟩
        obtain ⟨m, s⟩ := p
        cases s with
        | pending => exact h2
        | rejected x => exact h2
        | resolved =>
          refine ⟨h2.1, ?_⟩
          show openId (fpre P w.t.s (.commitFork n)).st m = false
          rcases fpre_commit (P := P) w.t.s n with ⟨_, h⟩ | ⟨f, h3, h4, h5, h⟩
          · rw [h]; exact h2.2
          · cases hop : openId (fpre P w.t.s (.commitFork n)).st m with
            | false => rfl
            | true =>
              exfalso
              rw [h] at hop
              obtain ⟨b, hb, hi⟩ := openId_iff.1 hop
              rcases mem_insertB hb with hb | rfl
              · have := openId_iff.2 ⟨b, hb, hi⟩
                rw [h2.2] at this; cases this
              · rw [(iv.forks b h4).1.ids, List.mem_singleton] at hi
                have := no_fork i.ob h0 (by simp [FObj.live, h2.1])
                rw [h1] at this
                simp only at this hi
                rw [hi, h5, h3] at this; cases this
      · rw [List.mem_singleton.1 hp]
        refine ⟨o.become n .committed, List.mem_map_of_mem hom, (become_id n _ o).1.trans hid, ?_⟩
        by_cases hd : o.sta = .discarded
        · simp only [q, hd, ↓reduceIte]
          refine ⟨trivial, ?_⟩
          unfold FObj.become; rw [ite_eq_right (fun h => by rw [hd] at h; cases h.2)]; exact hd
        · simp only [q, hd, ↓reduceIte]
          unfold FObj.become
          split
          · rfl
          · rename_i h
            cases hs : o.sta with
            | active => exact absurd ⟨hid, hs⟩ h
            | committed => rfl
            | discarded => exact absurd hs hd

theorem pinv_discard {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) (n : Nat) : PInv P J (discardW P J w n) := by
  unfold discardW
  cases hob : w.obj n with
  | none => exact i
  | some o =>
    simp only
    have iv := freach_inv hP (treach_freach i.r)
    have hst : (fpre P w.t.s (.discard n)).st = w.t.s.st := by simp only [fpre]; split <;> rfl
    have hstep := world_step hP i (.discard n) (objs := w.objs.map (FObj.become n .discarded)) (proms := w.proms) ?_ ?_ w.cur
    · have hobj : (mstep P J w (.discard n)).objs.map (FObj.become n .discarded) =
          (w.objs.map (FObj.become n .discarded)).map (FObj.markGone (goneNow w.t.s.st (tstep P w.t (.discard n)).s)) := by
        show (w.objs.map (FObj.markGone _)).map _ = _
        rw [List.map_map, List.map_map]
        exact List.map_congr_left (fun o _ => become_markGone n .discarded _ o)
      rw [hobj]; exact hstep
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_map]
        have : ((fun o : FObj V => o.id) ∘ FObj.become n .discarded) = fun o => o.id := by funext o; exact (become_id n _ o).1
        rw [this]; exact i.ob.nd
      · intro o' ho'
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        rw [(become_id n _ o0).1, hst]; exact i.ob.lt o0 h0
      · rw [(fsk_drop w.t.s n).1, i.ob.fk, filter_become (by intro h; cases h)]
      · intro o' ho' h1 h2
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, b2, b3⟩ := become_id n .discarded o0
        rw [b1, b2, hst]
        rw [b3] at h2
        by_cases ha : o0.id = n ∧ o0.sta = .active
        · unfold FObj.become at h1; rw [ite_eq_left ha] at h1; cases h1
        · unfold FObj.become at h1; rw [ite_eq_right ha] at h1
          exact i.ob.co o0 h0 h1 h2
      · intro o' ho' h1
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, b2, b3⟩ := become_id n .discarded o0
        rw [b1, b2, hst]; rw [b3] at h1
        exact i.ob.go o0 h0 h1
      · intro o' ho' h1
        obtain ⟨o0, h0, rfl⟩ := List.mem_map.1 ho'
        obtain ⟨b1, _, b3⟩ := become_id n .discarded o0
        rw [b1, hst]; rw [b3] at h1
        by_cases hg : o0.gone = true ∨ o0.sta = .discarded
        · exact i.ob.nv o0 h0 hg
        · have hg1 : o0.gone = false := by
            cases h : o0.gone with
            | false => rfl
            | true => exact absurd (.inl h) hg
          rcases h1 with h1 | h1
          · exact absurd (.inl h1) hg
          · by_cases ha : o0.id = n ∧ o0.sta = .active
            · obtain ⟨f, hf, hf1, _⟩ := mem_live i.ob h0 ha.2 hg1
              exact hf1 ▸ never_fork (iv.forks f hf).1
            · unfold FObj.become at h1; rw [ite_eq_right ha] at h1; exact absurd (.inr h1) hg
    · intro p hp
      obtain ⟨o0, h0, h1, h2⟩ := i.pr p hp
      have hna : o0.sta ≠ .active := by
        intro ha
        obtain ⟨m, s⟩ := p
        cases s with
        | pending => rw [ha] at h2; cases h2
        | resolved => rw [ha] at h2; cases h2.1
        | rejected x => rw [ha] at h2; cases h2.2
      have hbe : o0.become n .discarded = o0 := by unfold FObj.become; rw [ite_eq_right (fun h => hna h.2)]
      rw [hst]
      exact ⟨o0, List.mem_map.2 ⟨o0, h0, hbe⟩, h1, h2⟩

/-- **The invariant holds in every reachable world** (sec-async-fork-client). -/
theorem wreach_inv {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (h : WReach P J w) : PInv P J w := by
  induction h with
  | init =>
    refine ⟨.init, ⟨by simp [initW], by simp [initW], ?_, by simp [initW], by simp [initW], by simp [initW]⟩, by simp [initW], by simp [initW], fun x => ?_⟩
    · show fsk (tinit P).s = []
      unfold tinit
      rw [fsk_tstab]; rfl
    · show (if x ∈ aborts (tinit P) then _ else _) = sigOf J (tinit P) x
      unfold sigOf; rfl
  | write i v _ ih => exact ⟨ih.r, ih.ob, ih.pr, ih.pend, ih.sg⟩
  | flush _ ih => exact pinv_flush hP ih
  | fork eff fn _ ih => exact pinv_fork hP ih eff fn
  | commit n _ ih => exact pinv_commit hP ih n
  | discard n _ ih => exact pinv_discard hP ih n
  | settle r v _ ih => exact pinv_input hP ih (.resolve r v) _

/-- Inputs of the machine that change nothing leave the world as it is. -/
theorem mstep_noop {P : Comp V} (hP : P.WF) {J : ErrO R} {w : World V R} (i : PInv P J w) {e : FEvent V} (hp : fpre P w.t.s e = w.t.s) :
    mstep P J w e = w := by
  have ht := tstep_noop hP i.r hp
  have hg : goneNow w.t.s.st (tstep P w.t e).s = [] := goneNow_nil (by rw [ht])
  have hobj : w.objs.map (fun o => if o.id ∈ ([] : List Nat) then { o with gone := true } else o) = w.objs := by simp
  have hprom : w.proms.map (settleP w.t.s.st) = w.proms := by
    conv => rhs; rw [← List.map_id w.proms]
    refine List.map_congr_left (fun p hp => ?_)
    obtain ⟨n, q⟩ := p
    cases q with
    | pending => simp only [settleP, i.pend _ hp rfl, ↓reduceIte, id]
    | resolved => rfl
    | rejected x => rfl
  have hsig : (fun x => if x ∈ aborts w.t then (w.sigs x).signalAbort (J.newError staleMessage) else w.sigs x) = w.sigs := by
    funext x
    split
    · rename_i h; rw [i.sg x]; simp only [sigOf, h, ↓reduceIte]; rfl
    · rfl
  unfold mstep
  rw [ht] at hg
  simp only [ht, hg, List.foldl_nil, hobj, hprom, hsig]

end SvelteAsync.Full.Pkg08Async05
