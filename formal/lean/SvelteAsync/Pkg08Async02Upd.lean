/-
  Annex D.9 (SvelteAsync), work package 08-async-02: a change of a dependency evaluates an async
  expression again in the batch of the change (async.expr.update), and a run of an async derived that
  resolves to its current value evaluates none of its readers again (async.derived.equal).
-/
import SvelteAsync.Pkg08Async02Thm
import SvelteAsync.Lemmas

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## Updates (async.expr.update) -/

/-- **A change of a dependency evaluates the expression again in the batch of the change, and the
  DOM shows the new value once the batch is committed** (async.expr.update). For every order of the
  inputs, in every reachable state, every write `w` that an update has made is
  * either in an open batch `b`, that of the update or the earlier batch into which it was merged;
    then every async expression whose shown value read a key that has another value with the
    changes of `b` (`ownView`) has a run in `b`, whose request, once it has started, is the
    expression evaluated in the view of `b`, and whose start is in the ledger; and a run that has not
    started waits for a run of `b` of
    an async value that it reads;
  * or committed; then every async expression that shows has a value that is the fulfillment value
    of a run that read only values that the keys still have, and whose request is the expression evaluated with the committed state, which contains
    `w`. The DOM shows that value (`dom_real`). -/
theorem expr_update {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s : PSt V}
    (h : PReach A op es s) {w : W V} (hw : w ∈ s.st.hist) :
    (∃ b ∈ s.st.bs, w ∈ b.ws ∧ w.bid ∈ b.ids ∧ ∀ j < A.nA, ∀ c, s.st.shown j = some c → A.pb j ∈ s.st.rev →
      (∃ p ∈ c.deps, bO A s.st (ownView A s.st b) b p.1 ≠ some p.2) →
      ∃ r, ownRun b.runs j = some r ∧
        (r.blk = false → (A.req j).run (bO A s.st (view A s.st b) b) = some (r.deps, r.req) ∧
          .start r.rid r.req false ∈ s.led) ∧
        (r.blk = true → ∃ k < j, (A.req j).waitsOn (bO A s.st (view A s.st b) b) = some (.asy k) ∧
          ∃ r', ownRun b.runs k = some r' ∧ r'.out = none)) ∨
    (w ∈ s.st.done ∧ ∀ j < A.nA, A.pb j ∈ s.st.rev → ∃ c, s.st.shown j = some c ∧
      (∀ p ∈ c.deps, K A s.st p.1 = p.2) ∧ c.req = (A.req j).eval (K A s.st) ∧ FulfilledBy A op es c.rid c.req c.val) := by
  have P := (preach_inv hA h).post
  rcases (P.si.hist w hw).2 with ⟨b, hb, hwb⟩ | ⟨hd, _⟩
  · refine .inl ⟨b, hb, hwb, P.si.wsIds b hb w hwb, fun j hj c hc hact ⟨p, hp, hne⟩ => ?_⟩
    have hok := P.valid b hb j hj hact
    cases hr : ownRun b.runs j with
    | none =>
      rw [hr] at hok
      obtain ⟨c', hc', hcc⟩ := (cokJ_iff A s.st _ b j).1 hok
      rw [hc] at hc'; cases hc'
      exact absurd ((cons_iff _ _).1 hcc p hp) hne
    | some r =>
      rw [hr] at hok
      have ⟨hm, he⟩ := ownRun_mem hr
      refine ⟨r, rfl, fun hbl => ?_, fun hbl => ?_⟩
      · have hok := hok.1
        simp only [okRun, hbl, Bool.false_eq_true, ↓reduceIte] at hok
        obtain ⟨po, hpo⟩ := (P.base.runs b hb r hm).2 hbl
        rw [he] at hpo
        exact ⟨KProg.run_cons hpo ((cons_iff _ _).1 hok), P.started r (.inl ⟨b, hb, hm⟩) hbl⟩
      · have hst : ∃ r q, .start r q false ∈ s.led ∧ r.expr = j := (P.crtLt j (P.revCrt j hj hact)).2
        exact (derived_independent hA h hst).2.1 b hb r hr hbl
  · refine .inr ⟨hd, fun j hj hact => ?_⟩
    obtain ⟨c, hc, hdeps, hreq⟩ := shown_real P.base hj hact
    exact ⟨c, hc, hdeps, hreq, (P.shown j c hc).1⟩

theorem advOp_hist {A : App V} {st st' : St V} {evs : List (LEv V)} (he : advOp A st = some (st', evs)) :
    st'.hist = st.hist ∧ st'.clock = st.clock := by
  rcases advOp_cases he with ⟨_, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> exact ⟨rfl, rfl⟩

theorem stab_hist (A : App V) : ∀ (n : Nat) (c : Core V),
    (c.stab A n).st.hist = c.st.hist ∧ (c.stab A n).st.clock = c.st.clock
  | 0, _ => ⟨rfl, rfl⟩
  | n + 1, c => by
    simp only [Core.stab]
    cases he : advOp A c.st with
    | none => exact ⟨rfl, rfl⟩
    | some p =>
      obtain ⟨h1, h2⟩ := advOp_hist he
      obtain ⟨g1, g2⟩ := stab_hist A n (Core.reval A { st := p.1, crt := c.crt, led := c.led ++ p.2 })
      exact ⟨g1.trans h1, g2.trans h2⟩

theorem settle_hist (A : App V) (c : Core V) :
    (c.settle A).st.hist = c.st.hist ∧ (c.settle A).st.clock = c.st.clock :=
  stab_hist A _ (c.reval A)

theorem dedup_unique : ∀ {ws : List (Nat × V)} {p p' : Nat × V}, p ∈ dedup ws → p' ∈ dedup ws → p.1 = p'.1 → p = p'
  | [], _, _, h, _, _ => by cases h
  | q :: ws, p, p', h, h', he => by
    have hsub : ∀ {ws : List (Nat × V)} {x : Nat × V}, x ∈ dedup ws → x ∈ ws := by
      intro ws
      induction ws with
      | nil => intro x hx; cases hx
      | cons y ys ih =>
        intro x hx
        simp only [dedup] at hx
        split at hx
        · exact List.mem_cons_of_mem _ (ih hx)
        · rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hx)
    simp only [dedup] at h h'
    split at h
    · rename_i hc
      rw [ite_eq_left hc] at h'
      exact dedup_unique h h' he
    · rename_i hc
      rw [ite_eq_right hc] at h'
      have hno : ∀ x ∈ dedup ws, x.1 ≠ q.1 := by
        intro x hx hxe
        exact hc (List.any_eq_true.2 ⟨x, hsub hx, by simpa using hxe⟩)
      rcases List.mem_cons.1 h with h1 | h1 <;> rcases List.mem_cons.1 h' with h2 | h2
      · rw [h1, h2]
      · exact absurd (by rw [← he, h1]) (hno _ h2)
      · exact absurd (by rw [he, h2]) (hno _ h1)
      · exact dedup_unique h1 h2 he

/-- The latest of a list of writes that contains `w`, when every other write of the source of `w` is
  earlier (sec-async-batch-view). -/
theorem srcVal_latest {init : Nat → V} {ws : List (W V)} {w : W V} (hw : w ∈ ws)
    (hu : ∀ w' ∈ ws, w'.src = w.src → w' = w ∨ w'.bid < w.bid) : srcVal init ws w.src = w.val := by
  unfold srcVal
  cases hl : latest ws w.src with
  | none => exact absurd rfl (SvelteAsync.latest_none hl w hw)
  | some w' =>
    obtain ⟨h1, h2, h3⟩ := SvelteAsync.latest_spec hl
    have := h3 w hw rfl
    rcases hu w' h1 h2 with rfl | hlt
    · rfl
    · omega

/-- **An update of a source starts the evaluation in its own batch at once** (async.expr.update).
  After an update at time `t` that sets source `i` to `v` (the last value it writes to `i`), every
  async expression that still shows a value computed from another value of `i` has a run in an open
  batch that carries the update; that run has started, with the request evaluated in the view of
  that batch, unless it reads an async value that is pending in the batch. -/
theorem expr_update_source {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s0 : PSt V}
    (h0 : PReach A op es s0) {t : Nat} (ht : s0.st.clock ≤ t) {ws : List (Nat × V)} {i : Nat} {v : V}
    (hi : (i, v) ∈ dedup ws) {j : Nat} (hj : j < A.nA) {c : Shown V} {x : V}
    (hc : (pstep A op s0 (.input (.update t ws))).st.shown j = some c)
    (hact : A.pb j ∈ (pstep A op s0 (.input (.update t ws))).st.rev) (hd : (Key.sig (.src i), x) ∈ c.deps) (hx : x ≠ v) :
    let s := pstep A op s0 (.input (.update t ws))
    ∃ b ∈ s.st.bs, t ∈ b.ids ∧ ∃ r, ownRun b.runs j = some r ∧
      (r.blk = false → (A.req j).run (bO A s.st (view A s.st b) b) = some (r.deps, r.req) ∧
        .start r.rid r.req false ∈ s.led) ∧
      (r.blk = true → ∃ k < j, (A.req j).waitsOn (bO A s.st (view A s.st b) b) = some (.asy k) ∧
        ∃ r', ownRun b.runs k = some r' ∧ r'.out = none) := by
  intro s
  have h : PReach A op (es ++ [.input (.update t ws)]) s := .step _ h0
  have P0 := (preach_inv hA h0).post
  have P := (preach_inv hA h).post
  have hhist : s.st.hist = s0.st.hist ++ (newBatch t ws).ws := by
    show ((s0.core.pre op (.update t ws)).settle A).st.hist = _
    rw [(settle_hist A _).1]
    simp only [Core.pre, Full.pre]
    rw [ite_eq_left ht]; rfl
  have hw : (⟨i, v, t⟩ : W V) ∈ (newBatch t ws).ws := List.mem_map.2 ⟨(i, v), hi, rfl⟩
  have hwh : (⟨i, v, t⟩ : W V) ∈ s.st.hist := by rw [hhist]; exact List.mem_append_right _ hw
  -- every write of source `i` other than that of the update is earlier
  have hu : ∀ w' ∈ s.st.hist, w'.src = i → w' = ⟨i, v, t⟩ ∨ w'.bid < t := by
    intro w' hw' hsrc
    rw [hhist, List.mem_append] at hw'
    rcases hw' with hw' | hw'
    · exact .inr (Nat.lt_of_lt_of_le (P0.si.hist w' hw').1 ht)
    · left
      simp only [newBatch, List.mem_map] at hw'
      obtain ⟨p, hp, rfl⟩ := hw'
      have := dedup_unique hp hi hsrc
      rw [this]
  have hval : ∀ l : List (W V), (⟨i, v, t⟩ : W V) ∈ l → (∀ w' ∈ l, w' ∈ s.st.hist) → srcVal A.init l i = v := by
    intro l hl hs
    exact srcVal_latest (w := ⟨i, v, t⟩) hl (fun w' hw' hsrc => hu w' (hs w' hw') hsrc)
  rcases expr_update hA h hwh with ⟨b, hb, hwb, hids, hrun⟩ | ⟨hwd, _⟩
  · refine ⟨b, hb, hids, hrun j hj c hc hact ⟨_, hd, ?_⟩⟩
    have hown : ownView A s.st b i = v := by
      unfold ownView
      refine hval _ (List.mem_append_left _ hwb) (fun w' hw' => ?_)
      rcases List.mem_append.1 hw' with hw' | hw'
      · exact P.si.wsHist b hb w' hw'
      · exact P.doneHist w' hw'
    simp only [bO, ne_eq, Option.some.injEq]
    show ¬ ownView A s.st b i = x
    rw [hown]; exact fun h => hx h.symm
  · exfalso
    obtain ⟨c', hc', hdeps, _⟩ := shown_real P.base hj hact
    rw [show s.st.shown j = some c from hc] at hc'; cases hc'
    have := hdeps _ hd
    refine hx (this.symm.trans ?_)
    show srcVal A.init s.st.done i = v
    exact hval _ hwd (fun w' hw' => P.doneHist w' hw')

/-- **A change that affects several async deriveds evaluates all of them at once**
  (async.derived.independent). After an update at time `t` that sets source `i` to `v`, and before
  any promise settles: every async derived `j` (of all of them, whatever their order in the script)
  that reads no async value, and that still shows a value computed from another value of `i`, has
  a run in an open batch that carries the update, and that run has started: its start is in the ledger,
  and its request is the expression evaluated in the view of the batch. `derived_independent` alone does
  not state that the run exists. -/
theorem independent_update {A : App V} (hA : A.WF) {op : Nat → V → Operand V} {es : List (OEvent V)} {s0 : PSt V}
    (h0 : PReach A op es s0) {t : Nat} (ht : s0.st.clock ≤ t) {ws : List (Nat × V)} {i : Nat} {v : V}
    (hi : (i, v) ∈ dedup ws) :
    let s := pstep A op s0 (.input (.update t ws))
    ∀ j < A.nA, (A.req j).Reads (fun key => ∃ x, key = .sig x) → A.pb j ∈ s.st.rev →
      ∀ c x, s.st.shown j = some c → (Key.sig (.src i), x) ∈ c.deps → x ≠ v →
      ∃ b ∈ s.st.bs, t ∈ b.ids ∧ ∃ r, ownRun b.runs j = some r ∧ r.blk = false ∧
        (A.req j).run (bO A s.st (view A s.st b) b) = some (r.deps, r.req) ∧ .start r.rid r.req false ∈ s.led := by
  intro s j hj hR hact c x hc hd hx
  have h : PReach A op (es ++ [.input (.update t ws)]) s := .step _ h0
  have P := (preach_inv hA h).post
  obtain ⟨b, hb, hids, r, hr, h1, _⟩ := expr_update_source hA h0 ht hi hj hc hact hd hx
  have hst : ∃ r q, .start r q false ∈ s.led ∧ r.expr = j := (P.crtLt j (P.revCrt j hj hact)).2
  have hbl := ((derived_independent hA h hst).2.2 hR).2 b hb r hr
  exact ⟨b, hb, hids, r, hr, hbl, h1 hbl⟩

end SvelteAsync.Full.Pkg08Async02
