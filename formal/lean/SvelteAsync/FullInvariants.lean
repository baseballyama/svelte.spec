/-
  Annex D.9 (SvelteAsync), the extended model: the invariants of the reachable states and their
  preservation (sec-annex-d-async-full-invariants).
-/
import SvelteAsync.FullLemmas

namespace SvelteAsync.Full

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Validation of every expression of a batch -/

/-- What the validation of the expressions `0 .. n - 1` of batch `b` establishes.
  (sec-async-batch-view, sec-annex-d-async-full-invariants) -/
structure BPost (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (n : Nat) (p : Batch V × List Ev) : Prop where
  id : p.1.id = b.id
  ids : p.1.ids = b.ids
  ws : p.1.ws = b.ws
  nseq : b.nseq ≤ p.1.nseq
  ok : ∀ j < n, okJ A st s sOwn p.1 j
  runs : ∀ r ∈ p.1.runs, r ∈ b.runs ∨ (r.rid.bid = b.id ∧ A.pb r.rid.expr ∈ st.rev ∧ r.out = none ∧ r.rid.expr < n)
  wf : ∀ r ∈ p.1.runs, RunWF A r
  nd : (p.1.runs.map (·.rid.expr)).Nodup
  evs : ∀ e ∈ p.2, AbortEv A e

theorem revalB_fold (A : App V) (hA : A.WF) (st : St V) (s sOwn : Nat → V)
    (hsh : ∀ j c, st.shown j = some c → ShownWF A j c) :
    ∀ (n : Nat) (b : Batch V), (∀ r ∈ b.runs, RunWF A r) → (b.runs.map (·.rid.expr)).Nodup →
    BPost A st s sOwn b n ((List.range n).foldl
      (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, []))
  | 0, b, hwf, hnd => ⟨rfl, rfl, rfl, Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _),
      fun r hr => .inl hr, hwf, hnd, by simp⟩
  | n + 1, b, hwf, hnd => by
    have ih := revalB_fold A hA st s sOwn hsh n b hwf hnd
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize hp : (List.range n).foldl
      (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b, []) = p at ih ⊢
    have hj := revalJ_spec A hA st s sOwn p.1 n (hsh n) ih.wf ih.nd
    refine ⟨hj.id.trans ih.id, hj.ids.trans ih.ids, hj.ws.trans ih.ws, Nat.le_trans ih.nseq hj.nseq, ?_, ?_,
      hj.wf, hj.nd, ?_⟩
    · intro j hjn
      by_cases hjn' : j = n
      · subst hjn'; exact hj.ok
      · exact okJ_persist hA ih.wf (hsh j) (fun k hk => hj.other k (by omega)) (ih.ok j (by omega))
    · intro r hr
      rcases hj.runs r hr with h | ⟨hrid, hact, hout⟩
      · rcases ih.runs r h with h' | ⟨h1, h2, h3, h4⟩
        · exact .inl h'
        · exact .inr ⟨h1, h2, h3, by omega⟩
      · exact .inr ⟨by rw [hrid, ih.id], by rw [hrid]; exact hact, hout, by rw [hrid]; exact Nat.lt_succ_self n⟩
    · intro e he
      simp only [List.mem_append] at he
      rcases he with he | he
      · exact ih.evs e he
      · exact hj.evs e he

theorem revalB_spec (A : App V) (hA : A.WF) (st : St V) (hsh : ∀ j c, st.shown j = some c → ShownWF A j c)
    (b : Batch V) (hwf : ∀ r ∈ b.runs, RunWF A r) (hnd : (b.runs.map (·.rid.expr)).Nodup) :
    BPost A st (view A st b) (ownView A st b) b A.nA (revalB A st b) :=
  revalB_fold A hA st _ _ hsh A.nA b hwf hnd

/-! ## Validation of the content that does not show yet -/

/-- What the validation of the held runs establishes for expression `j`
  (sec-annex-d-async-full-invariants): if its unit does not show its content, it has a held run,
  which is valid in the real world. -/
def okH (A : App V) (st : St V) (hl : List (Run V)) (j : Nat) : Prop :=
  A.pb j ∉ st.rev → ∃ r, ownRun hl j = some r ∧ okHeld A (hO A st hl) r = true

theorem hO_agree (A : App V) (st : St V) {hl hl' : List (Run V)} {j : Nat}
    (h : ∀ k < j, ownRun hl' k = ownRun hl k) : ∀ key, Plt j key → hO A st hl key = hO A st hl' key := by
  intro key hk
  cases key with
  | sig x => rfl
  | asy k => simp only [hO, h k (hk k rfl)]

theorem okH_persist {A : App V} (hA : A.WF) {st : St V} {hl hl' : List (Run V)} {j : Nat}
    (hwf : ∀ r ∈ hl, RunWF A r) (h : ∀ k ≤ j, ownRun hl' k = ownRun hl k) (hok : okH A st hl j) :
    okH A st hl' j := by
  intro hact
  obtain ⟨r, hr, hokr⟩ := hok hact
  refine ⟨r, by rw [h j (Nat.le_refl j)]; exact hr, ?_⟩
  have ⟨hm, he⟩ := ownRun_mem hr
  rw [← okHeld_congr hA (hwf r hm) (fun k hk => hO_agree A st (fun k hk' => h k (by omega)) k (he ▸ hk))]
  exact hokr

/-- What the validation of the held run of expression `j` establishes.
  (sec-createboundarycontent step 5, sec-annex-d-async-full-invariants) -/
structure HJPost (A : App V) (st : St V) (acc acc' : List (Run V) × Nat × List Ev) (j : Nat) : Prop where
  nseq : acc.2.1 ≤ acc'.2.1
  other : ∀ k, k ≠ j → ownRun acc'.1 k = ownRun acc.1 k
  ok : okH A st acc'.1 j
  runs : ∀ r ∈ acc'.1, r ∈ acc.1 ∨ (r.rid = ⟨0, j, acc.2.1⟩ ∧ A.pb j ∉ st.rev ∧ r.out = none)
  wf : ∀ r ∈ acc'.1, RunWF A r
  nd : (acc'.1.map (·.rid.expr)).Nodup
  evs : ∃ ext, acc'.2.2 = acc.2.2 ++ ext ∧ ∀ e ∈ ext, AbortEv A e ∨ ∃ r, e = .start r

theorem revalHJ_spec (A : App V) (hA : A.WF) (st : St V) (acc : List (Run V) × Nat × List Ev) (j : Nat)
    (hwf : ∀ r ∈ acc.1, RunWF A r) (hnd : (acc.1.map (·.rid.expr)).Nodup) :
    HJPost A st acc (revalHJ A st acc j) j := by
  obtain ⟨hl, n, evs⟩ := acc
  have hsame : okH A st hl j → HJPost A st (hl, n, evs) (hl, n, evs) j :=
    fun hok => ⟨Nat.le_refl _, fun _ _ => rfl, hok, fun r hr => .inl hr, hwf, hnd, ⟨[], by simp, by simp⟩⟩
  -- a new held run of `j`, added to `hf`, a list without a run of `j`
  have hnew : ∀ (hf : List (Run V)) (e : List Ev), ownRun hf j = none →
      (∀ k, k ≠ j → ownRun hf k = ownRun hl k) → (∀ r ∈ hf, r ∈ hl) → (hf.map (·.rid.expr)).Nodup →
      A.pb j ∉ st.rev → (∀ x ∈ e, AbortEv A x) →
      HJPost A st (hl, n, evs) (hf ++ [mkHeld A (hO A st hl) ⟨0, j, n⟩], n + 1,
        evs ++ e ++ (if (mkHeld A (hO A st hl) ⟨0, j, n⟩).blk then [] else [.start (mkHeld A (hO A st hl) ⟨0, j, n⟩).rid])) j := by
    intro hf e hn hk hsub hndf hact he
    have hnr : (mkHeld A (hO A st hl) ⟨0, j, n⟩).rid.expr = j := by rw [mkHeld_rid]
    refine ⟨Nat.le_succ n, ?_, ?_, ?_, ?_, nodup_append_none hndf _ hn hnr, ?_⟩
    · intro k hkj
      simp only
      rw [ownRun_append_ne _ (by rw [hnr]; exact fun h => hkj h.symm), hk k hkj]
    · intro _
      refine ⟨_, ownRun_append_self hn hnr, ?_⟩
      have hag : ∀ k < j, ownRun (hf ++ [mkHeld A (hO A st hl) ⟨0, j, n⟩]) k = ownRun hl k := by
        intro k hkj
        rw [ownRun_append_ne _ (by omega), hk k (by omega)]
      rw [← okHeld_congr hA (mkHeld_wf A _ _) (fun k hk' => hO_agree A st hag k (hnr ▸ hk'))]
      exact okHeld_mkHeld A _ _
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact .inl (hsub r hr)
      · exact .inr ⟨mkHeld_rid A _ _, hact, mkHeld_out A _ _⟩
    · intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hwf r (hsub r hr)
      · exact mkHeld_wf A _ _
    · refine ⟨e ++ (if (mkHeld A (hO A st hl) ⟨0, j, n⟩).blk then [] else [.start (mkHeld A (hO A st hl) ⟨0, j, n⟩).rid]),
        by simp, ?_⟩
      intro x hx
      simp only [List.mem_append] at hx
      rcases hx with hx | hx
      · exact .inl (he x hx)
      · split at hx
        · simp at hx
        · simp only [List.mem_singleton] at hx
          exact .inr ⟨_, hx⟩
  by_cases hact : A.pb j ∈ st.rev
  · have he : revalHJ A st (hl, n, evs) j = (hl, n, evs) := by simp [revalHJ, hact]
    rw [he]
    exact hsame (fun h => absurd hact h)
  · cases hr : ownRun hl j with
    | some r =>
      have ⟨hrm, hre⟩ := ownRun_mem hr
      by_cases hok : okHeld A (hO A st hl) r = true
      · have he : revalHJ A st (hl, n, evs) j = (hl, n, evs) := by simp [revalHJ, hact, hr, hok]
        rw [he]
        exact hsame (fun _ => ⟨r, hr, hok⟩)
      · have he : revalHJ A st (hl, n, evs) j =
            (hl.filter (fun x => decide (x.rid.expr ≠ j)) ++ [mkHeld A (hO A st hl) ⟨0, j, n⟩], n + 1,
              evs ++ (if A.sig j && !r.blk then [.abort r.rid] else []) ++
                (if (mkHeld A (hO A st hl) ⟨0, j, n⟩).blk then [] else [.start (mkHeld A (hO A st hl) ⟨0, j, n⟩).rid])) := by
          simp [revalHJ, hact, hr, hok]
        rw [he]
        refine hnew _ _ (ownRun_filter_self _ _) (fun k hk => ownRun_filter_ne _ hk)
          (fun r hr => (List.mem_filter.1 hr).1) (nodup_filter_map hnd _) hact ?_
        intro e he
        by_cases hs : (A.sig j && !r.blk) = true
        · simp only [hs, ↓reduceIte, List.mem_singleton] at he
          subst he
          simp only [Bool.and_eq_true] at hs
          exact ⟨r.rid, rfl, hre ▸ hs.1⟩
        · simp [hs] at he
    | none =>
      have he : revalHJ A st (hl, n, evs) j =
          (hl ++ [mkHeld A (hO A st hl) ⟨0, j, n⟩], n + 1,
            evs ++ [] ++ (if (mkHeld A (hO A st hl) ⟨0, j, n⟩).blk then [] else [.start (mkHeld A (hO A st hl) ⟨0, j, n⟩).rid])) := by
        simp [revalHJ, hact, hr]
      rw [he]
      exact hnew hl [] hr (fun _ _ => rfl) (fun r hr => hr) hnd hact (by simp)

/-- What the validation of the held runs of the expressions `0 .. n - 1` establishes.
  (sec-createboundarycontent step 5, sec-annex-d-async-full-invariants) -/
structure HPost (A : App V) (st : St V) (acc acc' : List (Run V) × Nat × List Ev) (n : Nat) : Prop where
  nseq : acc.2.1 ≤ acc'.2.1
  ok : ∀ j < n, okH A st acc'.1 j
  runs : ∀ r ∈ acc'.1, r ∈ acc.1 ∨ (r.rid.bid = 0 ∧ A.pb r.rid.expr ∉ st.rev ∧ r.out = none ∧ r.rid.expr < n)
  wf : ∀ r ∈ acc'.1, RunWF A r
  nd : (acc'.1.map (·.rid.expr)).Nodup
  evs : ∃ ext, acc'.2.2 = acc.2.2 ++ ext ∧ ∀ e ∈ ext, AbortEv A e ∨ ∃ r, e = .start r

theorem revalH_fold (A : App V) (hA : A.WF) (st : St V) :
    ∀ (n : Nat) (acc : List (Run V) × Nat × List Ev), (∀ r ∈ acc.1, RunWF A r) → (acc.1.map (·.rid.expr)).Nodup →
    HPost A st acc ((List.range n).foldl (revalHJ A st) acc) n
  | 0, acc, hwf, hnd => ⟨Nat.le_refl _, fun j hj => absurd hj (Nat.not_lt_zero _), fun r hr => .inl hr, hwf, hnd,
      ⟨[], by simp, by simp⟩⟩
  | n + 1, acc, hwf, hnd => by
    have ih := revalH_fold A hA st n acc hwf hnd
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl (revalHJ A st) acc = p at ih ⊢
    have hj := revalHJ_spec A hA st p n ih.wf ih.nd
    refine ⟨Nat.le_trans ih.nseq hj.nseq, ?_, ?_, hj.wf, hj.nd, ?_⟩
    · intro j hjn
      by_cases hjn' : j = n
      · subst hjn'; exact hj.ok
      · exact okH_persist hA ih.wf (fun k hk => hj.other k (by omega)) (ih.ok j (by omega))
    · intro r hr
      rcases hj.runs r hr with h | ⟨hrid, hact, hout⟩
      · rcases ih.runs r h with h' | ⟨h1, h2, h3, h4⟩
        · exact .inl h'
        · exact .inr ⟨h1, h2, h3, by omega⟩
      · exact .inr ⟨by rw [hrid], by rw [hrid]; exact hact, hout, by rw [hrid]; exact Nat.lt_succ_self n⟩
    · obtain ⟨e1, he1, h1⟩ := ih.evs
      obtain ⟨e2, he2, h2⟩ := hj.evs
      refine ⟨e1 ++ e2, by rw [he2, he1, List.append_assoc], ?_⟩
      intro e he
      simp only [List.mem_append] at he
      rcases he with he | he
      · exact h1 e he
      · exact h2 e he

/-! ## The invariants -/

/-- Every batch is valid in its view (sec-annex-d-async-full-invariants). -/
def Valid (A : App V) (st : St V) : Prop :=
  ∀ b ∈ st.bs, ∀ j < A.nA, okJ A st (view A st b) (ownView A st b) b j

/-- Every expression of a unit that does not show its content has a held run valid in the real
  world. (sec-createboundarycontent step 5, sec-annex-d-async-full-invariants) -/
def ValidH (A : App V) (st : St V) : Prop := ∀ j < A.nA, okH A st st.held j

/-- Nothing is left to do: no conflict of step 3 of CommitBatch, no batch without pending work, and
  no unit whose own work has settled and that could show its content.
  (sec-commitbatch steps 3 to 5, sec-createboundarycontent step 5, sec-settlerun step 5) -/
def NoReady (A : App V) (st : St V) : Prop :=
  findConflict A st = none ∧ (∀ b ∈ st.bs, ready b = false) ∧ (∀ B < A.nB, readyB A st B = false)

/-- The invariants that every operation preserves (sec-annex-d-async-full-invariants). -/
structure Base (A : App V) (st : St V) : Prop where
  clock : 0 < st.clock
  ids : (st.bs.map (·.id)).Nodup
  fresh : ∀ b ∈ st.bs, 0 < b.id ∧ b.id < st.clock
  act : ∀ b ∈ st.bs, ∀ r ∈ b.runs, r.rid.expr < A.nA ∧ A.pb r.rid.expr ∈ st.rev
  runs : ∀ b ∈ st.bs, ∀ r ∈ b.runs, RunWF A r
  nd : ∀ b ∈ st.bs, (b.runs.map (·.rid.expr)).Nodup
  hact : ∀ r ∈ st.held, r.rid.expr < A.nA ∧ A.pb r.rid.expr ∉ st.rev
  hruns : ∀ r ∈ st.held, RunWF A r
  hnd : (st.held.map (·.rid.expr)).Nodup
  shownWF : ∀ j c, st.shown j = some c → ShownWF A j c
  coh : ∀ j < A.nA, A.pb j ∈ st.rev → ∃ c, st.shown j = some c ∧ cons (fun k => some (K A st k)) c.deps = true
  revTop : ∀ B ∈ st.rev, B = 0 ∨ A.rpar B ∈ st.rev
  revU : ∀ B ∈ st.rev, B < A.nB ∧ A.unit B = true
  revNd : st.rev.Nodup
  abortSig : ∀ r, Ev.abort r ∈ st.log → A.sig r.expr = true

/-! ## Validation of everything -/

theorem revalJ_skel (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) :
    (revalJ A st s sOwn b j).1.id = b.id ∧ (revalJ A st s sOwn b j).1.ids = b.ids ∧
      (revalJ A st s sOwn b j).1.ws = b.ws := by
  unfold revalJ
  split
  · split
    · split
      · exact ⟨rfl, rfl, rfl⟩
      · split
        · exact ⟨rfl, rfl, rfl⟩
        · simp only
          split <;> exact ⟨rfl, rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem revalB_skel (A : App V) (st : St V) (b : Batch V) :
    (revalB A st b).1.id = b.id ∧ (revalB A st b).1.ids = b.ids ∧ (revalB A st b).1.ws = b.ws := by
  unfold revalB
  generalize view A st b = s
  generalize ownView A st b = sOwn
  suffices h : ∀ (l : List Nat) (acc : Batch V × List Ev),
      (l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) acc).1.id = acc.1.id ∧
      (l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) acc).1.ids = acc.1.ids ∧
      (l.foldl (fun acc j => let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) acc).1.ws = acc.1.ws from
    h _ (b, [])
  intro l
  induction l with
  | nil => intro acc; exact ⟨rfl, rfl, rfl⟩
  | cons j l ih =>
    intro acc
    simp only [List.foldl]
    obtain ⟨h1, h2, h3⟩ := ih (let q := revalJ A st s sOwn acc.1 j; (q.1, acc.2 ++ q.2))
    obtain ⟨g1, g2, g3⟩ := revalJ_skel A st s sOwn acc.1 j
    exact ⟨h1.trans g1, h2.trans g2, h3.trans g3⟩

theorem revalAll_bs (A : App V) (st : St V) : (revalAll A st).bs = st.bs.map (fun b => (revalB A st b).1) := by
  simp [revalAll, List.map_map]

theorem earlier_skel {a a' b b' : Batch V} (ha : a'.id = a.id) (haw : a'.ws = a.ws) (hb : b'.id = b.id)
    (hbw : b'.ws = b.ws) : earlier b' a' = earlier b a := by
  simp [earlier, inter, ha, haw, hb, hbw]

theorem folded_map (st st' : St V) (g : Batch V → Batch V) (hbs : st'.bs = st.bs.map g)
    (hg : ∀ b, (g b).id = b.id ∧ (g b).ws = b.ws) (b : Batch V) : folded st' (g b) = folded st b := by
  unfold folded
  rw [hbs, List.filter_map, List.map_map]
  congr 1
  have h1 : st.bs.filter (earlier (g b) ∘ g) = st.bs.filter (earlier b) :=
    List.filter_congr (fun a _ => by
      simp only [Function.comp]
      exact earlier_skel (hg a).1 (hg a).2 (hg b).1 (hg b).2)
  rw [h1]
  apply List.map_congr_left
  intro a _
  simp [Function.comp, (hg a).2]

theorem view_revalAll (A : App V) (st : St V) (b : Batch V) :
    view A (revalAll A st) (revalB A st b).1 = view A st b := by
  unfold view
  rw [(revalB_skel A st b).2.2, folded_map st (revalAll A st) (fun b => (revalB A st b).1) (revalAll_bs A st)
    (fun b => ⟨(revalB_skel A st b).1, (revalB_skel A st b).2.2⟩) b]
  rfl

theorem ownView_revalAll (A : App V) (st : St V) (b : Batch V) :
    ownView A (revalAll A st) (revalB A st b).1 = ownView A st b := by
  unfold ownView
  rw [(revalB_skel A st b).2.2]
  rfl

theorem bO_st {A : App V} {st st' : St V} (h : st'.shown = st.shown) : bO A st' = bO A st := by
  funext s b key
  cases key <;> simp [bO, h]

theorem okJ_st {A : App V} {st st' : St V} (hr : st'.rev = st.rev) (h : st'.shown = st.shown)
    (s sOwn : Nat → V) (b : Batch V) (j : Nat) : okJ A st' s sOwn b j ↔ okJ A st s sOwn b j := by
  have hc : cokJ A st' sOwn b j = cokJ A st sOwn b j := by unfold cokJ; rw [bO_st h, h]
  unfold okJ
  rw [bO_st h, hr, hc]

theorem hO_st {A : App V} {st st' : St V} (hr : st'.rev = st.rev) (h : st'.shown = st.shown)
    (hd : st'.done = st.done) : hO A st' = hO A st := by
  funext hl key
  cases key <;> simp [hO, h, hr, sigma, hd]

theorem okH_st {A : App V} {st st' : St V} (hr : st'.rev = st.rev) (h : st'.shown = st.shown)
    (hd : st'.done = st.done) (hl : List (Run V)) (j : Nat) : okH A st' hl j ↔ okH A st hl j := by
  unfold okH
  rw [hO_st hr h hd, hr]

theorem revalAll_valid (A : App V) (hA : A.WF) (st : St V) (h : Base A st) :
    Valid A (revalAll A st) ∧ ValidH A (revalAll A st) := by
  constructor
  · intro b' hb' j hj
    rw [revalAll_bs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [view_revalAll, ownView_revalAll, okJ_st rfl rfl]
    exact (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).ok j hj
  · intro j hj
    rw [okH_st rfl rfl rfl]
    exact (revalH_fold A hA st A.nA (st.held, st.hseq, []) h.hruns h.hnd).ok j hj

theorem revalAll_base (A : App V) (hA : A.WF) (st : St V) (h : Base A st) : Base A (revalAll A st) := by
  have hbs := revalAll_bs A st
  have hH := revalH_fold A hA st A.nA (st.held, st.hseq, []) h.hruns h.hnd
  refine ⟨h.clock, ?_, ?_, ?_, ?_, ?_, ?_, hH.wf, hH.nd, h.shownWF, h.coh, h.revTop, h.revU, h.revNd, ?_⟩
  · rw [hbs, List.map_map]
    have : ((fun b : Batch V => b.id) ∘ fun b => (revalB A st b).1) = fun b => b.id := by
      funext b; exact (revalB_skel A st b).1
    rw [this]; exact h.ids
  · intro b' hb'
    rw [hbs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rw [(revalB_skel A st b).1]
    exact h.fresh b hb
  · intro b' hb' r hr
    rw [hbs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    rcases (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).runs r hr with h' | ⟨_, h2, _, h4⟩
    · exact h.act b hb r h'
    · exact ⟨h4, h2⟩
  · intro b' hb' r hr
    rw [hbs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).wf r hr
  · intro b' hb'
    rw [hbs] at hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hb'
    exact (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).nd
  · intro r hr
    rcases hH.runs r hr with h' | ⟨_, h2, _, h4⟩
    · exact h.hact r h'
    · exact ⟨h4, h2⟩
  · intro r hr
    simp only [revalAll, List.mem_append] at hr
    rcases hr with (hr | hr) | hr
    · exact h.abortSig r hr
    · simp only [List.mem_flatten, List.mem_map] at hr
      obtain ⟨l, ⟨p, ⟨b, hb, rfl⟩, rfl⟩, hl⟩ := hr
      obtain ⟨r', he, hs⟩ := (revalB_spec A hA st h.shownWF b (h.runs b hb) (h.nd b hb)).evs _ hl
      cases he; exact hs
    · obtain ⟨ext, hext, hx⟩ := hH.evs
      simp only [List.nil_append] at hext
      have hr' : Ev.abort r ∈ ext := by rw [← hext]; exact hr
      clear hr
      have hr := hr'
      rcases hx _ hr with ⟨r', he, hs⟩ | ⟨r', he⟩
      · cases he; exact hs
      · cases he

/-! ## Units -/

theorem anc_in_rev {A : App V} {st : St V} (hT : ∀ B ∈ st.rev, B = 0 ∨ A.rpar B ∈ st.rev)
    {U B : Nat} (hU : AncU A U B) : B ∈ st.rev → U ∈ st.rev := by
  induction hU with
  | refl => exact id
  | up hB _ ih =>
    intro h
    rcases hT _ h with h0 | hp
    · exact absurd h0 hB
    · exact ih hp

theorem anc_reveal {A : App V} {st : St V} (hT : ∀ B ∈ st.rev, B = 0 ∨ A.rpar B ∈ st.rev) {U B : Nat}
    (hU : AncU A U B) (hp : B = 0 ∨ A.rpar B ∈ st.rev) : U = B ∨ U ∈ st.rev := by
  cases hU with
  | refl => exact .inl rfl
  | up hB hU' =>
    rcases hp with h0 | hp
    · exact absurd h0 hB
    · exact .inr (anc_in_rev hT hU' hp)

/-! ## Commits -/

theorem K_commit (A : App V) (st : St V) (c : Batch V) (hf : folded st c = [])
    (key : Key) (x : V) (hx : bO A st (view A st c) c key = some x) : K A (commitB st c) key = x := by
  cases key with
  | sig s =>
    simp only [bO, Option.some.injEq] at hx
    subst hx
    simp only [K, sigma, commitB, view, hf, List.append_nil]
  | asy k =>
    simp only [bO] at hx
    simp only [K, commitB, commitShown]
    cases hr : ownRun c.runs k with
    | some r =>
      rw [hr] at hx
      simp only at hx
      simp [hx]
    | none =>
      rw [hr] at hx
      simp only at hx
      cases hs : st.shown k with
      | none => rw [hs] at hx; simp at hx
      | some c0 => rw [hs] at hx; simp only [Option.map_some, Option.some.injEq] at hx; simp [hx]

theorem RunWF.not_blk {A : App V} {r : Run V} (h : RunWF A r) (ho : r.out.isSome = true) : r.blk = false := by
  cases hb : r.blk
  · rfl
  · have := h.1 hb; rw [this] at ho; simp at ho

theorem commitB_base (A : App V) (st : St V) (c : Batch V) (h : Base A st) (hV : Valid A st)
    (hc : c ∈ st.bs) (hrd : ready c = true) (hf : folded st c = []) : Base A (commitB st c) := by
  have hsub : ∀ b ∈ (commitB st c).bs, b ∈ st.bs := fun b hb => (List.mem_filter.1 hb).1
  have hout : ∀ r ∈ c.runs, r.out.isSome = true := by
    have := hrd; simp only [ready, List.all_eq_true] at this; exact this
  refine ⟨h.clock, ?_, fun b hb => h.fresh b (hsub b hb), fun b hb => h.act b (hsub b hb),
    fun b hb => h.runs b (hsub b hb), fun b hb => h.nd b (hsub b hb), h.hact, h.hruns, h.hnd, ?_, ?_,
    h.revTop, h.revU, h.revNd, ?_⟩
  · exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h.ids
  · intro j c' hj
    simp only [commitB, commitShown] at hj
    cases hr : ownRun c.runs j with
    | none => simp only [hr] at hj; exact h.shownWF j c' hj
    | some r =>
      have ⟨hm, he⟩ := ownRun_mem hr
      cases ho : r.out with
      | none => simp only [hr, ho] at hj; exact h.shownWF j c' hj
      | some v =>
        simp only [hr, ho, Option.some.injEq] at hj
        subst hj
        have hwf := h.runs c hc r hm
        have hb := hwf.not_blk (by rw [ho]; rfl)
        obtain ⟨po, hpo⟩ := hwf.2 hb
        exact ⟨he ▸ (h.act c hc r hm).1, he, po, he ▸ hpo⟩
  · intro j hj hact
    have hok := hV c hc j hj hact
    have hown : ownView A st c = view A st c := by simp [ownView, view, hf]
    cases hr : ownRun c.runs j with
    | some r =>
      rw [hr] at hok
      have ⟨hm, _⟩ := ownRun_mem hr
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hout r hm)
      have hb := (h.runs c hc r hm).not_blk (by rw [hv]; rfl)
      simp only [okRun, hb, Bool.false_eq_true, ↓reduceIte] at hok
      refine ⟨⟨r.rid, r.req, v, r.deps⟩, by simp [commitB, commitShown, hr, hv], ?_⟩
      rw [cons_iff] at hok ⊢
      intro q hq
      rw [K_commit A st c hf q.1 q.2 (hok.1 q hq)]
    | none =>
      rw [hr] at hok
      obtain ⟨c0, hc0, hcc⟩ := (cokJ_iff A st _ c j).1 hok
      refine ⟨c0, by simp [commitB, commitShown, hr, hc0], ?_⟩
      rw [hown, cons_iff] at hcc
      rw [cons_iff]
      intro q hq
      rw [K_commit A st c hf q.1 q.2 (hcc q hq)]
  · intro r hr
    simp only [commitB, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · exact h.abortSig r hr
    · cases hr

/-! ## Merges -/

theorem mergeInto_runs {a c : Batch V} {r : Run V} (hr : r ∈ (mergeInto a c).runs) : r ∈ c.runs ∨ r ∈ a.runs := by
  simp only [mergeInto, List.mem_append, List.mem_filter] at hr
  rcases hr with hr | ⟨hr, _⟩
  · exact .inl hr
  · exact .inr hr

theorem mergeInto_nd {a c : Batch V} (ha : (a.runs.map (·.rid.expr)).Nodup) (hc : (c.runs.map (·.rid.expr)).Nodup) :
    ((mergeInto a c).runs.map (·.rid.expr)).Nodup := by
  simp only [mergeInto, List.map_append]
  rw [List.nodup_append]
  refine ⟨hc, nodup_filter_map ha _, ?_⟩
  intro x hx y hy
  simp only [List.mem_map, List.mem_filter] at hx hy
  obtain ⟨r, hr, rfl⟩ := hx
  obtain ⟨r', ⟨_, hn⟩, rfl⟩ := hy
  intro he
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, decide_eq_true_eq] at hn
  exact hn r hr he

theorem mem_mergeSt {A : App V} {st : St V} {a c b : Batch V}
    (hb : b ∈ (mergeSt A st a c).bs) : (b ∈ st.bs ∧ b.id ≠ c.id ∧ b.id ≠ a.id) ∨ (b = mergeInto a c ∧ a.id ≠ c.id) := by
  simp only [mergeSt, List.mem_map, List.mem_filter] at hb
  obtain ⟨x, ⟨hx, hxc⟩, rfl⟩ := hb
  simp only [decide_eq_true_eq] at hxc
  by_cases hxa : x.id = a.id
  · right
    exact ⟨by simp [hxa], hxa ▸ hxc⟩
  · left
    have : (if x.id = a.id then mergeInto a c else x) = x := by simp [hxa]
    rw [this]
    exact ⟨hx, hxc, hxa⟩

theorem mergeSt_base (A : App V) (st : St V) (a c : Batch V) (h : Base A st) (ha : a ∈ st.bs) (hc : c ∈ st.bs) :
    Base A (mergeSt A st a c) := by
  have hrun : ∀ b ∈ (mergeSt A st a c).bs, ∀ r ∈ b.runs, ∃ b0 ∈ st.bs, r ∈ b0.runs := by
    intro b hb r hr
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact ⟨b, hb', hr⟩
    · rcases mergeInto_runs hr with hr | hr
      · exact ⟨c, hc, hr⟩
      · exact ⟨a, ha, hr⟩
  refine ⟨h.clock, ?_, ?_, ?_, ?_, ?_, h.hact, h.hruns, h.hnd, h.shownWF, h.coh, h.revTop, h.revU, h.revNd, ?_⟩
  · simp only [mergeSt, List.map_map]
    have : ((fun b : Batch V => b.id) ∘ fun x => if x.id = a.id then mergeInto a c else x) = fun b => b.id := by
      funext x; simp only [Function.comp]; split
      · rename_i hx; simp [mergeInto, hx]
      · rfl
    rw [this]
    exact List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h.ids
  · intro b hb
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact h.fresh b hb'
    · exact h.fresh a ha
  · intro b hb r hr
    obtain ⟨b0, hb0, hr0⟩ := hrun b hb r hr
    exact h.act b0 hb0 r hr0
  · intro b hb r hr
    obtain ⟨b0, hb0, hr0⟩ := hrun b hb r hr
    exact h.runs b0 hb0 r hr0
  · intro b hb
    rcases mem_mergeSt hb with ⟨hb', _, _⟩ | ⟨rfl, _⟩
    · exact h.nd b hb'
    · exact mergeInto_nd (h.nd a ha) (h.nd c hc)
  · intro r hr
    simp only [mergeSt, List.mem_append, List.mem_map] at hr
    rcases hr with hr | ⟨x, hx, he⟩
    · exact h.abortSig r hr
    · cases he
      simp only [dropped, List.mem_filter, Bool.and_eq_true] at hx
      exact hx.2.1.2

/-! ## Revealing a unit -/

theorem K_reveal (A : App V) (st : St V) (B : Nat) (hB : B ∉ st.rev) (key : Key) (x : V)
    (hsc : ∀ k, key = .asy k → A.pb k = B ∨ A.pb k ∈ st.rev)
    (hx : hO A st st.held key = some x) : K A (revealB A st B) key = x := by
  cases key with
  | sig s =>
    simp only [hO, Option.some.injEq] at hx
    subst hx
    rfl
  | asy k =>
    simp only [K, revealB, revealShown]
    rcases hsc k rfl with hk | hk
    · have hk' : A.pb k ∉ st.rev := hk ▸ hB
      simp only [hO, hk', ↓reduceIte] at hx
      simp only [hk, ↓reduceIte]
      cases hr : ownRun st.held k with
      | none => rw [hr] at hx; simp at hx
      | some r => rw [hr] at hx; simp only at hx; simp [hx]
    · have hkB : A.pb k ≠ B := fun he => hB (he ▸ hk)
      simp only [hO, hk, ↓reduceIte] at hx
      simp only [hkB, ↓reduceIte]
      cases hs : st.shown k with
      | none => rw [hs] at hx; simp at hx
      | some c0 => rw [hs] at hx; simp only [Option.map_some, Option.some.injEq] at hx; simp [hx]

theorem K_reveal_old (A : App V) (st : St V) (B : Nat) (hB : B ∉ st.rev) (key : Key)
    (hsc : ∀ k, key = .asy k → A.pb k ∈ st.rev) : K A (revealB A st B) key = K A st key := by
  cases key with
  | sig s => rfl
  | asy k =>
    have hkB : A.pb k ≠ B := fun he => hB (he ▸ hsc k rfl)
    simp [K, revealB, revealShown, hkB]

theorem readyB_spec {A : App V} {st : St V} {B : Nat} (h : readyB A st B = true) :
    B < A.nB ∧ A.unit B = true ∧ B ∉ st.rev ∧ (B = 0 ∨ A.rpar B ∈ st.rev) ∧
      ∀ j < A.nA, A.pb j = B → ∃ r, ownRun st.held j = some r ∧ r.out.isSome = true := by
  simp only [readyB, ownDone, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true,
    decide_eq_false_iff_not, Bool.or_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, h4, ?_⟩
  intro j hj hpb
  have := h5 j hj
  cases hr : ownRun st.held j with
  | none => simp [hr, hpb] at this
  | some r => simp only [hr, hpb] at this; exact ⟨r, rfl, by simpa using this⟩

theorem revealB_base (A : App V) (hA : A.WF) (st : St V) (B : Nat) (h : Base A st) (hH : ValidH A st)
    (hr : readyB A st B = true) : Base A (revealB A st B) := by
  obtain ⟨hBn, hBu, hBr, hBp, hown⟩ := readyB_spec hr
  have hrev : ∀ x, x ∈ st.rev → x ∈ (revealB A st B).rev := fun x hx => List.mem_cons_of_mem _ hx
  refine ⟨h.clock, h.ids, h.fresh, fun b hb r hr => ⟨(h.act b hb r hr).1, hrev _ (h.act b hb r hr).2⟩,
    h.runs, h.nd, ?_, fun r hr => h.hruns r (List.mem_filter.1 hr).1,
    nodup_filter_map h.hnd _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    have ⟨hm, hne⟩ := List.mem_filter.1 hr
    simp only [decide_eq_true_eq] at hne
    refine ⟨(h.hact r hm).1, ?_⟩
    simp only [revealB, List.mem_cons, not_or]
    exact ⟨hne, (h.hact r hm).2⟩
  · intro j c hj
    simp only [revealB, revealShown] at hj
    split at hj
    · cases hr : ownRun st.held j with
      | none => simp only [hr] at hj; exact h.shownWF j c hj
      | some r =>
        have ⟨hm, he⟩ := ownRun_mem hr
        cases ho : r.out with
        | none => simp only [hr, ho] at hj; exact h.shownWF j c hj
        | some v =>
          simp only [hr, ho, Option.some.injEq] at hj
          subst hj
          have hwf := h.hruns r hm
          obtain ⟨po, hpo⟩ := hwf.2 (hwf.not_blk (by rw [ho]; rfl))
          exact ⟨he ▸ (h.hact r hm).1, he, po, he ▸ hpo⟩
    · exact h.shownWF j c hj
  · intro j hj hact
    simp only [revealB, List.mem_cons] at hact
    by_cases hjB : A.pb j = B
    · obtain ⟨r, hrj, hro⟩ := hown j hj hjB
      have ⟨hm, he⟩ := ownRun_mem hrj
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hro
      have hwf := h.hruns r hm
      have hb := hwf.not_blk (by rw [hv]; rfl)
      obtain ⟨r', hr', hok⟩ := hH j hj (hjB ▸ hBr)
      rw [hrj] at hr'
      cases hr'
      simp only [okHeld, hb, Bool.false_eq_true, ↓reduceIte] at hok
      refine ⟨⟨r.rid, r.req, v, r.deps⟩, by simp [revealB, revealShown, hjB, hrj, hv], ?_⟩
      obtain ⟨po, hpo⟩ := hwf.2 hb
      have hP := KProg.run_reads (hA.reads r.rid.expr) hpo
      rw [cons_iff] at hok ⊢
      intro q hq
      rw [K_reveal A st B hBr q.1 q.2 ?_ (hok q hq)]
      intro k hk
      have := ((hP q hq) k hk).2
      rw [he, hjB] at this
      exact anc_reveal h.revTop this hBp
    · rcases hact with hact | hact
      · exact absurd hact hjB
      · obtain ⟨c, hc, hcc⟩ := h.coh j hj hact
        refine ⟨c, by simp [revealB, revealShown, hjB, hc], ?_⟩
        have hP := (h.shownWF j c hc)
        obtain ⟨_, _, po, hpo⟩ := hP
        have hR := KProg.run_reads (hA.reads j) hpo
        rw [cons_iff] at hcc ⊢
        intro q hq
        rw [K_reveal_old A st B hBr q.1 (fun k hk => anc_in_rev h.revTop ((hR q hq) k hk).2 hact)]
        exact hcc q hq
  · intro x hx
    simp only [revealB, List.mem_cons] at hx ⊢
    rcases hx with rfl | hx
    · rcases hBp with h0 | hp
      · exact .inl h0
      · exact .inr (.inr hp)
    · rcases h.revTop x hx with h0 | hp
      · exact .inl h0
      · exact .inr (.inr hp)
  · intro x hx
    simp only [revealB, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨hBn, hBu⟩
    · exact h.revU x hx
  · simp only [revealB, List.nodup_cons]
    exact ⟨hBr, h.revNd⟩
  · intro r hr
    simp only [revealB, List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | hr
    · exact h.abortSig r hr
    · cases hr

/-! ## Inputs -/

theorem resolveRun_wf {A : App V} {r : Rid} {v : V} {x : Run V} (h : RunWF A x) : RunWF A (resolveRun r v x) := by
  unfold resolveRun
  split
  · rename_i hc
    exact ⟨fun hb => by simp [hc.2.2] at hb, fun _ => h.2 hc.2.2⟩
  · exact h

theorem resolveRun_rid (r : Rid) (v : V) (x : Run V) : (resolveRun r v x).rid = x.rid := by
  unfold resolveRun; split <;> rfl

theorem map_resolveRun_expr (r : Rid) (v : V) (l : List (Run V)) :
    (l.map (resolveRun r v)).map (·.rid.expr) = l.map (·.rid.expr) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  simp [resolveRun_rid]

theorem pre_base (A : App V) (st : St V) (e : Event V) (h : Base A st) : Base A (pre st e) := by
  cases e with
  | update t ws =>
    simp only [pre]
    split
    · rename_i ht
      have hnew : ∀ b ∈ (addBatch st t ws).bs, b ∈ st.bs ∨ b = newBatch t ws := by
        intro b hb
        simp only [addBatch, List.mem_append, List.mem_singleton] at hb
        exact hb
      refine ⟨by simp [addBatch], ?_, ?_, ?_, ?_, ?_, h.hact, h.hruns, h.hnd, h.shownWF, h.coh, h.revTop,
        h.revU, h.revNd, h.abortSig⟩
      · simp only [addBatch, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨h.ids, by simp, ?_⟩
        intro x hx y hy
        simp only [List.mem_singleton] at hy
        simp only [List.mem_map] at hx
        obtain ⟨b, hb, rfl⟩ := hx
        have := (h.fresh b hb).2
        rw [hy]
        change b.id ≠ t
        omega
      · intro b hb
        rcases hnew b hb with hb | rfl
        · have := h.fresh b hb; simp only [addBatch]; omega
        · simp only [newBatch, addBatch]; have := h.clock; omega
      · intro b hb r hr
        rcases hnew b hb with hb | rfl
        · exact h.act b hb r hr
        · simp [newBatch] at hr
      · intro b hb r hr
        rcases hnew b hb with hb | rfl
        · exact h.runs b hb r hr
        · simp [newBatch] at hr
      · intro b hb
        rcases hnew b hb with hb | rfl
        · exact h.nd b hb
        · simp [newBatch]
    · exact h
  | resolve r v =>
    simp only [pre]
    split
    · have hmem : ∀ b ∈ (st.bs.map (fun b => { b with runs := b.runs.map (resolveRun r v) })), ∃ b0 ∈ st.bs,
          b = { b0 with runs := b0.runs.map (resolveRun r v) } := by
        intro b hb
        obtain ⟨b0, hb0, rfl⟩ := List.mem_map.1 hb
        exact ⟨b0, hb0, rfl⟩
      refine ⟨h.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.shownWF, h.coh, h.revTop, h.revU, h.revNd, ?_⟩
      · simp only [List.map_map]
        exact h.ids
      · intro b hb
        obtain ⟨b0, hb0, rfl⟩ := hmem b hb
        exact h.fresh b0 hb0
      · intro b hb x hx
        obtain ⟨b0, hb0, rfl⟩ := hmem b hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [resolveRun_rid]
        exact h.act b0 hb0 y hy
      · intro b hb x hx
        obtain ⟨b0, hb0, rfl⟩ := hmem b hb
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact resolveRun_wf (h.runs b0 hb0 y hy)
      · intro b hb
        obtain ⟨b0, hb0, rfl⟩ := hmem b hb
        simp only
        rw [map_resolveRun_expr]
        exact h.nd b0 hb0
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        rw [resolveRun_rid]
        exact h.hact y hy
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact resolveRun_wf (h.hruns y hy)
      · simp only
        rw [map_resolveRun_expr]
        exact h.hnd
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact h.abortSig x hx
        · cases hx
    · exact h

/-! ## Settlement -/

theorem filter_len_le {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
    (l.filter q).length ≤ (l.filter p).length
  | [], _ => by simp
  | y :: l, h => by
    have ih := filter_len_le p q l (fun z hz => h z (List.mem_cons_of_mem _ hz))
    by_cases hy : q y = true
    · have hp := h y (by simp) hy
      simp only [List.filter_cons, hy, hp, ↓reduceIte, List.length_cons]
      omega
    · have hy' : q y = false := by simpa using hy
      simp only [List.filter_cons, hy', Bool.false_eq_true, ↓reduceIte]
      cases hp : p y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem filter_len_lt {α : Type} (p q : α → Bool) : ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) →
    ∀ x ∈ l, p x = true → q x = false → (l.filter q).length < (l.filter p).length
  | [], _, x, hx, _, _ => by simp at hx
  | y :: l, h, x, hx, hp, hq => by
    have h' : ∀ z ∈ l, q z = true → p z = true := fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · have := filter_len_le p q l h'
      simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · have ih := filter_len_lt p q l h' x hx hp hq
      by_cases hy : q y = true
      · have hpy := h y (by simp) hy
        simp only [List.filter_cons, hy, hpy, ↓reduceIte, List.length_cons]
        omega
      · have hy' : q y = false := by simpa using hy
        simp only [List.filter_cons, hy', Bool.false_eq_true, ↓reduceIte]
        cases hpy : p y <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem measure_revalAll (A : App V) (st : St V) : measure A (revalAll A st) = measure A st := by
  simp [measure, revalAll]

theorem bs_filter_lt {st : St V} {c : Batch V} (hc : c ∈ st.bs) :
    (st.bs.filter (fun a => decide (a.id ≠ c.id))).length < st.bs.length :=
  List.length_filter_lt_length_iff_exists.2 ⟨c, hc, by simp⟩

theorem measure_commitB (A : App V) (st : St V) {c : Batch V} (hc : c ∈ st.bs) :
    measure A (commitB st c) < measure A st := by
  unfold measure
  have hb : (commitB st c).bs = st.bs.filter (fun a => decide (a.id ≠ c.id)) := rfl
  have hr : (commitB st c).rev = st.rev := rfl
  rw [hb, hr]
  exact Nat.add_lt_add_right (bs_filter_lt hc) _

theorem measure_mergeSt (A : App V) (st : St V) (a : Batch V) {c : Batch V} (hc : c ∈ st.bs) :
    measure A (mergeSt A st a c) < measure A st := by
  unfold measure
  have hb : (mergeSt A st a c).bs.length = (st.bs.filter (fun x => decide (x.id ≠ c.id))).length := by
    simp [mergeSt]
  have hr : (mergeSt A st a c).rev = st.rev := rfl
  rw [hb, hr]
  exact Nat.add_lt_add_right (bs_filter_lt hc) _

theorem measure_revealB (A : App V) (st : St V) {B : Nat} (hr : readyB A st B = true) :
    measure A (revealB A st B) < measure A st := by
  obtain ⟨hBn, hBu, hBr, _, _⟩ := readyB_spec hr
  unfold measure
  have hb : (revealB A st B).bs = st.bs := rfl
  have hrv : (revealB A st B).rev = B :: st.rev := rfl
  rw [hb, hrv]
  apply Nat.add_lt_add_left
  apply filter_len_lt
  · intro x _ hx
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, List.mem_cons,
      not_or] at hx ⊢
    exact ⟨hx.1, hx.2.2⟩
  · exact List.mem_range.2 hBn
  · simp [hBu, hBr]
  · simp

theorem findConflict_spec {A : App V} {st : St V} {b a : Batch V} (h : findConflict A st = some (b, a)) :
    b ∈ st.bs ∧ a ∈ st.bs ∧ conflict A b a = true := by
  obtain ⟨x, hx, hfx⟩ := List.exists_of_findSome?_eq_some h
  cases hc : conflictWith A st x with
  | none => rw [hc] at hfx; simp at hfx
  | some a' =>
    rw [hc] at hfx
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfx
    obtain ⟨rfl, rfl⟩ := hfx
    have := List.mem_of_getLast? hc
    exact ⟨hx, (List.mem_filter.1 this).1, (List.mem_filter.1 this).2⟩

theorem findConflict_none {A : App V} {st : St V} (h : findConflict A st = none) :
    ∀ b ∈ st.bs, ∀ a ∈ st.bs, conflict A b a = false := by
  intro b hb a ha
  have := List.findSome?_eq_none_iff.1 h b hb
  cases hc : conflictWith A st b with
  | some a' => rw [hc] at this; simp at this
  | none =>
    unfold conflictWith at hc
    rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hc
    simpa using hc a ha

theorem advance_none {A : App V} {st : St V} (he : advance A st = none) : NoReady A st := by
  unfold advance at he
  cases hfc : findConflict A st with
  | some p => obtain ⟨b, a⟩ := p; simp [hfc] at he
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c => simp [hrd] at he
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | some B => simp [hrv] at he
      | none =>
        refine ⟨hfc, fun b hb => by simpa using List.find?_eq_none.1 hrd b hb, fun B hB => ?_⟩
        simpa using List.find?_eq_none.1 hrv B (List.mem_range.2 hB)

theorem advance_some {A : App V} (hA : A.WF) {st st' : St V} (h : Base A st) (hV : Valid A st)
    (hH : ValidH A st) (he : advance A st = some st') :
    Base A st' ∧ Valid A st' ∧ ValidH A st' ∧ measure A st' < measure A st := by
  have fin : ∀ s : St V, Base A s → measure A s < measure A st →
      Base A (revalAll A s) ∧ Valid A (revalAll A s) ∧ ValidH A (revalAll A s) ∧ measure A (revalAll A s) < measure A st :=
    fun s hs hm => ⟨revalAll_base A hA s hs, (revalAll_valid A hA s hs).1, (revalAll_valid A hA s hs).2,
      by rw [measure_revalAll]; exact hm⟩
  unfold advance at he
  cases hfc : findConflict A st with
  | some p =>
    obtain ⟨b, a⟩ := p
    simp only [hfc, Option.some.injEq] at he
    subst he
    obtain ⟨hb, ha, _⟩ := findConflict_spec hfc
    exact fin _ (mergeSt_base A st a b h ha hb) (measure_mergeSt A st a hb)
  | none =>
    simp only [hfc] at he
    cases hrd : st.bs.find? ready with
    | some c =>
      simp only [hrd, Option.some.injEq] at he
      subst he
      have hc := List.mem_of_find?_eq_some hrd
      have hcr := List.find?_some hrd
      cases hn : nearest st.bs c with
      | some a =>
        have ha := (List.mem_filter.1 (List.mem_of_getLast? hn)).1
        exact fin _ (mergeSt_base A st a c h ha hc) (measure_mergeSt A st a hc)
      | none =>
        have hf : folded st c = [] := by
          unfold nearest at hn
          rw [List.getLast?_eq_none_iff] at hn
          simp [folded, hn]
        exact fin _ (commitB_base A st c h hV hc hcr hf) (measure_commitB A st hc)
    | none =>
      simp only [hrd] at he
      cases hrv : (List.range A.nB).find? (readyB A st) with
      | none => simp [hrv] at he
      | some B =>
        simp only [hrv, Option.some.injEq] at he
        subst he
        have hB := List.find?_some hrv
        exact fin _ (revealB_base A hA st B h hH hB) (measure_revealB A st hB)

/-- The invariants of every state that settlement reaches, with enough fuel.
  (sec-settlerun step 5) -/
structure Inv (A : App V) (st : St V) : Prop where
  base : Base A st
  valid : Valid A st
  validH : ValidH A st
  noReady : NoReady A st

theorem noReady_of_measure_zero {A : App V} {st : St V} (hm : measure A st = 0) : NoReady A st := by
  unfold measure at hm
  have hbs : st.bs = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hu : ((List.range A.nB).filter (fun B => A.unit B && !(decide (B ∈ st.rev)))) = [] :=
    List.eq_nil_of_length_eq_zero (by omega)
  refine ⟨by simp [findConflict, hbs], by simp [hbs], ?_⟩
  intro B hB
  have := List.filter_eq_nil_iff.1 hu B (List.mem_range.2 hB)
  cases hrb : readyB A st B
  · rfl
  · obtain ⟨_, hBu, hBr, _, _⟩ := readyB_spec hrb
    exact absurd (by simp [hBu, hBr]) this

theorem stab_inv {A : App V} (hA : A.WF) : ∀ (n : Nat) (st : St V), Base A st → Valid A st → ValidH A st →
    measure A st ≤ n → Inv A (stab A n st)
  | 0, st, h, hV, hH, hm => ⟨h, hV, hH, noReady_of_measure_zero (Nat.le_zero.1 hm)⟩
  | n + 1, st, h, hV, hH, hm => by
    simp only [stab]
    cases he : advance A st with
    | none => exact ⟨h, hV, hH, advance_none he⟩
    | some st' =>
      obtain ⟨h', hV', hH', hm'⟩ := advance_some hA h hV hH he
      exact stab_inv hA n st' h' hV' hH' (by omega)

theorem settle_inv {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (hV : Valid A st) (hH : ValidH A st) :
    Inv A (settle A st) :=
  stab_inv hA _ st h hV hH (Nat.le_refl _)

theorem step_inv {A : App V} (hA : A.WF) {st : St V} (h : Base A st) (e : Event V) : Inv A (step A st e) := by
  have hp := pre_base A st e h
  exact settle_inv hA (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1 (revalAll_valid A hA _ hp).2

theorem empty_base (A : App V) : Base A (St.empty : St V) where
  clock := by simp [St.empty]
  ids := by simp [St.empty]
  fresh := by simp [St.empty]
  act := by simp [St.empty]
  runs := by simp [St.empty]
  nd := by simp [St.empty]
  hact := by simp [St.empty]
  hruns := by simp [St.empty]
  hnd := by simp [St.empty]
  shownWF := by simp [St.empty]
  coh := by simp [St.empty]
  revTop := by simp [St.empty]
  revU := by simp [St.empty]
  revNd := by simp [St.empty]
  abortSig := by simp [St.empty]

theorem init_inv {A : App V} (hA : A.WF) : Inv A (init A) := by
  have hp := empty_base (V := V) A
  exact settle_inv hA (revalAll_base A hA _ hp) (revalAll_valid A hA _ hp).1 (revalAll_valid A hA _ hp).2

/-- Every reachable state satisfies the invariants (sec-annex-d-async-full-invariants). -/
theorem reach_inv {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) : Inv A st := by
  induction h with
  | init => exact init_inv hA
  | step e _ ih => exact step_inv hA ih.base e

end SvelteAsync.Full
