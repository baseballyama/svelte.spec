/-
  Annex D.9 (SvelteAsync), row 08 of the coverage table (sec-annex-d-async-row08-fail): the
  settlement of started pending runs, one at a time, terminates, so that the withdrawal of the
  work of destroyed content (sec-createasyncexpression step 3, async.pending.destroyed-work) always
  completes with enough fuel.

  The potential `pot` counts, in every open batch and in the content that does not show yet, the
  expressions whose current run has no outcome (pending or blocked). In a reachable state, the
  settlement of a started pending run (`.resolve`, sec-settlerun) either commits, merges or reveals
  something (the machine's `measure` decreases, sec-settlerun step 5), or else it decreases the
  potential: the settled run now has an outcome, and validation again (sec-async-batch-view,
  sec-createboundarycontent step 5) replaces no run that has an outcome and starts no run for an
  expression that had none, because the oracles of the validation only gain values (`Ext`). The
  bound `wbound` combines both, and every settlement of a started pending run decreases it.
-/
import SvelteAsync.FullTheorems

namespace SvelteAsync.Full.Row08

open SvelteAsync.Full

open SvelteAsync (Rid)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The potential -/

/-- The current run of `k` in `rs` has no outcome yet: it is pending or blocked (sec-settlerun;
  sec-annex-d-async-row08-fail). -/
def noneAt (rs : List (Run V)) (k : Nat) : Bool :=
  match ownRun rs k with
  | some r => r.out.isNone
  | none => false

/-- The number of expressions below `n` whose current run in `rs` has no outcome
  (sec-annex-d-async-row08-fail). -/
def cntN (n : Nat) (rs : List (Run V)) : Nat := ((List.range n).filter (noneAt rs)).length

/-- The potential of a state (sec-annex-d-async-row08-fail): the expressions without outcome of
  every open batch and of the content that does not show yet. -/
def pot (A : App V) (st : St V) : Nat := (st.bs.map (fun b => cntN A.nA b.runs)).sum + cntN A.nA st.held

/-- The bound of a sequence of settlements of started pending runs from `st`
  (sec-settlerun step 5; sec-annex-d-async-row08-fail). -/
def wbound (A : App V) (st : St V) : Nat :=
  measure A st * ((measure A st + 1) * A.nA + 1) + pot A st

/-! ## Comparing lists of runs -/

/-- The runs `n` compared with the runs `o` (sec-annex-d-async-row08-fail): every expression without
  outcome in `n` is without outcome in `o`, every run of `o` with an outcome is kept, and an
  expression without run in `o` has none in `n`. -/
structure RunsLe (o n : List (Run V)) : Prop where
  none_le : ∀ k, noneAt n k = true → noneAt o k = true
  keep : ∀ k r, ownRun o k = some r → r.out.isSome = true → ownRun n k = some r
  absent : ∀ k, ownRun o k = none → ownRun n k = none

theorem RunsLe.refl (o : List (Run V)) : RunsLe o o := ⟨fun _ h => h, fun _ _ h _ => h, fun _ h => h⟩

theorem RunsLe.trans {a b c : List (Run V)} (h1 : RunsLe a b) (h2 : RunsLe b c) : RunsLe a c :=
  ⟨fun k h => h1.none_le k (h2.none_le k h), fun k r h ho => h2.keep k r (h1.keep k r h ho) ho,
   fun k h => h2.absent k (h1.absent k h)⟩

theorem ownRun_map_resolve (x : Rid) (v : V) (rs : List (Run V)) (k : Nat) :
    ownRun (rs.map (resolveRun x v)) k = (ownRun rs k).map (resolveRun x v) := by
  unfold ownRun
  rw [List.find?_map]
  congr 1
  apply congrArg (fun p => List.find? p rs)
  funext r
  simp [Function.comp, resolveRun_rid]

theorem resolveRun_some {x : Rid} {v : V} {r : Run V} (h : r.out.isSome = true) : resolveRun x v r = r := by
  unfold resolveRun
  split
  · rename_i hc; rw [hc.2.1] at h; cases h
  · rfl

theorem resolveRun_none_out {x : Rid} {v : V} {r : Run V} (h : (resolveRun x v r).out.isNone = true) :
    r.out.isNone = true := by
  unfold resolveRun at h
  split at h
  · simp at h
  · exact h

theorem resolveRun_blk (x : Rid) (v : V) (r : Run V) : (resolveRun x v r).blk = r.blk := by
  unfold resolveRun; split <;> rfl

theorem resolveRun_deps (x : Rid) (v : V) (r : Run V) : (resolveRun x v r).deps = r.deps := by
  unfold resolveRun; split <;> rfl

theorem runsLe_resolve (x : Rid) (v : V) (rs : List (Run V)) : RunsLe rs (rs.map (resolveRun x v)) := by
  refine ⟨fun k h => ?_, fun k r h ho => ?_, fun k h => ?_⟩
  · unfold noneAt at h ⊢
    rw [ownRun_map_resolve] at h
    cases hk : ownRun rs k with
    | none => rw [hk] at h; cases h
    | some r => rw [hk] at h; exact resolveRun_none_out h
  · rw [ownRun_map_resolve, h]; simp [resolveRun_some ho]
  · rw [ownRun_map_resolve, h]; rfl

/-- The resolved run has an outcome; the list loses one expression without outcome
  (sec-settlerun step 4). -/
theorem cntN_resolve_lt {A : App V} {x : Rid} {v : V} {rs : List (Run V)} (hnd : (rs.map (·.rid.expr)).Nodup)
    {r : Run V} (hr : r ∈ rs) (hx : r.rid = x) (ho : r.out = none) (hb : r.blk = false) (hlt : r.rid.expr < A.nA) :
    cntN A.nA (rs.map (resolveRun x v)) < cntN A.nA rs := by
  unfold cntN
  apply filter_len_lt (noneAt rs) (noneAt (rs.map (resolveRun x v))) _
    (fun k _ h => (runsLe_resolve x v rs).none_le k h) r.rid.expr (List.mem_range.2 hlt)
  · simp [noneAt, ownRun_of_nodup hnd hr, ho]
  · subst hx
    simp [noneAt, ownRun_map_resolve, ownRun_of_nodup hnd hr, resolveRun, ho, hb]

theorem cntN_le_of {n : Nat} {o m : List (Run V)} (h : RunsLe o m) : cntN n m ≤ cntN n o :=
  filter_len_le (noneAt o) (noneAt m) _ (fun k _ hk => h.none_le k hk)

theorem cntN_le (n : Nat) (rs : List (Run V)) : cntN n rs ≤ n := by
  unfold cntN
  have := List.length_filter_le (noneAt rs) (List.range n)
  simpa using this

/-! ## Oracles that only gain values -/

/-- `po'` gives every value that `po` gives (sec-annex-d-async-row08-fail). -/
def Ext (po po' : Key → Option V) : Prop := ∀ key u, po key = some u → po' key = some u

theorem cons_ext {po po' : Key → Option V} (h : Ext po po') {d : List (Key × V)} (hc : cons po d = true) :
    cons po' d = true := by
  rw [cons_iff] at hc ⊢
  exact fun q hq => h q.1 q.2 (hc q hq)

theorem bO_ext (A : App V) {st st' : St V} (hs : st'.shown = st.shown) (s : Nat → V) {b b' : Batch V}
    (h : RunsLe b.runs b'.runs) : Ext (bO A st s b) (bO A st' s b') := by
  intro key u hk
  cases key with
  | sig x => simpa [bO] using hk
  | asy k =>
    simp only [bO] at hk ⊢
    cases ho : ownRun b.runs k with
    | none => rw [ho] at hk; rw [h.absent k ho, hs]; exact hk
    | some r =>
      rw [ho] at hk
      have hk' : r.out = some u := hk
      rw [h.keep k r ho (by rw [hk']; rfl)]; exact hk'

theorem hO_ext (A : App V) {st st' : St V} (hs : st'.shown = st.shown) (hr : st'.rev = st.rev)
    (hd : st'.done = st.done) {hl hl' : List (Run V)} (h : RunsLe hl hl') : Ext (hO A st hl) (hO A st' hl') := by
  intro key u hk
  cases key with
  | sig x => simpa [hO, sigma, hd] using hk
  | asy k =>
    simp only [hO, hr, hs] at hk ⊢
    split
    · rename_i hp; simpa [hp] using hk
    · rename_i hp
      simp only [hp, ↓reduceIte] at hk
      cases ho : ownRun hl k with
      | none => rw [ho] at hk; cases hk
      | some r =>
        rw [ho] at hk
        have hk' : r.out = some u := hk
        rw [h.keep k r ho (by rw [hk']; rfl)]; exact hk'

/-! ## Validation after a settlement -/

section Fold

variable (A : App V) (hA : A.WF) (st st' : St V) (x : Rid) (v : V)

include hA

/-- One expression of a batch validated again after a settlement (sec-async-batch-view): its run
  keeps its outcome, and an expression that had no run gets none. -/
theorem revalJ_le (hs : st'.shown = st.shown) (hr : st'.rev = st.rev) (s sOwn : Nat → V)
    (b b1 acc : Batch V) (n : Nat) (hok : okJ A st s sOwn b n) (hwfb : ∀ r ∈ b.runs, RunWF A r)
    (h1 : ∀ k, ownRun b1.runs k = (ownRun b.runs k).map (resolveRun x v))
    (hle : RunsLe b1.runs acc.runs) (hn : ownRun acc.runs n = ownRun b1.runs n)
    (hsh : ∀ c, st'.shown n = some c → ShownWF A n c)
    (hwf : ∀ r ∈ acc.runs, RunWF A r) (hnd : (acc.runs.map (·.rid.expr)).Nodup) :
    RunsLe b1.runs (revalJ A st' s sOwn acc n).1.runs := by
  have J := revalJ_spec A hA st' s sOwn acc n hsh hwf hnd
  have hlb : RunsLe b.runs acc.runs := (by
    have hb : RunsLe b.runs b1.runs := by
      refine ⟨fun k h => ?_, fun k r h ho => ?_, fun k h => ?_⟩
      · have := (runsLe_resolve x v b.runs).none_le k; unfold noneAt at h this ⊢
        rw [ownRun_map_resolve] at this; rw [h1] at h; exact this h
      · rw [h1, h]; simp [resolveRun_some ho]
      · rw [h1, h]; rfl
    exact hb.trans hle)
  have hE : ∀ t, Ext (bO A st t b) (bO A st' t acc) := fun t => bO_ext A hs t hlb
  -- the result equals `acc` when the run of `n` has an outcome or `n` has no run
  have same : (revalJ A st' s sOwn acc n).1 = acc → RunsLe b1.runs (revalJ A st' s sOwn acc n).1.runs := by
    intro he; rw [he]; exact hle
  cases h1n : ownRun b1.runs n with
  | some r1 =>
    cases hr1 : r1.out with
    | none =>
      -- the run of `n` has no outcome: whatever validation does, `n` was without outcome
      refine ⟨fun k hk => ?_, fun k r hk ho => ?_, fun k hk => ?_⟩
      · by_cases hkn : k = n
        · subst hkn; simp [noneAt, h1n, hr1]
        · unfold noneAt at hk; rw [J.other k hkn] at hk; exact hle.none_le k hk
      · by_cases hkn : k = n
        · subst hkn; rw [h1n] at hk; cases hk; rw [hr1] at ho; cases ho
        · rw [J.other k hkn]; exact hle.keep k r hk ho
      · by_cases hkn : k = n
        · subst hkn; rw [h1n] at hk; cases hk
        · rw [J.other k hkn]; exact hle.absent k hk
    | some u =>
      apply same
      have hb1 := h1 n
      rw [h1n] at hb1
      cases h0 : ownRun b.runs n with
      | none => rw [h0] at hb1; cases hb1
      | some r0 =>
        rw [h0] at hb1
        simp only [Option.map_some, Option.some.injEq] at hb1
        have hbl : r0.blk = false := by
          cases hbk : r0.blk
          · rfl
          · have := (hwfb r0 (ownRun_mem h0).1).1 hbk
            have h2 : (resolveRun x v r0).out = none := by
              unfold resolveRun; split
              · rename_i hc; rw [hbk] at hc; simp at hc
              · exact this
            rw [← hb1, hr1] at h2; cases h2
        have hbl1 : r1.blk = false := by rw [hb1, resolveRun_blk]; exact hbl
        unfold revalJ
        by_cases hact : A.pb n ∈ st'.rev
        · simp only [hact, ↓reduceIte]
          rw [hn, h1n]
          have hok' := hok (hr ▸ hact)
          rw [h0] at hok'
          have hc0 : cons (bO A st s b) r0.deps = true := by
            have := hok'.1; simpa [okRun, hbl] using this
          have hc1 : okRun A (bO A st' s acc) r1 = true := by
            simp only [okRun, hbl1, Bool.false_eq_true, ↓reduceIte]
            rw [hb1, resolveRun_deps]
            exact cons_ext (hE s) hc0
          simp [hbl1, hc1]
        · simp [hact]
  | none =>
    apply same
    have h0 : ownRun b.runs n = none := by
      have hb1 := h1 n; rw [h1n] at hb1
      cases h0 : ownRun b.runs n with
      | none => rfl
      | some _ => rw [h0] at hb1; cases hb1
    unfold revalJ
    by_cases hact : A.pb n ∈ st'.rev
    · simp only [hact, ↓reduceIte]
      rw [hn, h1n]
      have hok' := hok (hr ▸ hact)
      rw [h0] at hok'
      have hc : cokJ A st' sOwn acc n = true := by
        unfold cokJ at hok' ⊢
        rw [hs]
        cases hsn : st.shown n with
        | none => rw [hsn] at hok'; cases hok'
        | some c => rw [hsn] at hok'; exact cons_ext (hE sOwn) hok'
      simp [hc]
    · simp [hact]

/-- A batch validated again after a settlement (sec-async-batch-view). -/
theorem revalB_fold_le (hs : st'.shown = st.shown) (hr : st'.rev = st.rev) (s sOwn : Nat → V)
    (b b1 : Batch V) (hok : ∀ j < A.nA, okJ A st s sOwn b j) (hwfb : ∀ r ∈ b.runs, RunWF A r)
    (h1 : ∀ k, ownRun b1.runs k = (ownRun b.runs k).map (resolveRun x v))
    (hsh : ∀ j c, st'.shown j = some c → ShownWF A j c)
    (hwf1 : ∀ r ∈ b1.runs, RunWF A r) (hnd1 : (b1.runs.map (·.rid.expr)).Nodup) :
    ∀ n, n ≤ A.nA →
      let p := (List.range n).foldl (fun acc j => let q := revalJ A st' s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b1, [])
      RunsLe b1.runs p.1.runs ∧ (∀ k, n ≤ k → ownRun p.1.runs k = ownRun b1.runs k) ∧
        (∀ r ∈ p.1.runs, RunWF A r) ∧ (p.1.runs.map (·.rid.expr)).Nodup
  | 0, _ => ⟨RunsLe.refl _, fun _ _ => rfl, hwf1, hnd1⟩
  | n + 1, hn => by
    have ih := revalB_fold_le hs hr s sOwn b b1 hok hwfb h1 hsh hwf1 hnd1 n (by omega)
    simp only at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl
      (fun acc j => let q := revalJ A st' s sOwn acc.1 j; (q.1, acc.2 ++ q.2)) (b1, []) = p at ih ⊢
    obtain ⟨hle, hrest, hwf, hnd⟩ := ih
    have J := revalJ_spec A hA st' s sOwn p.1 n (hsh n) hwf hnd
    refine ⟨revalJ_le A hA st st' x v hs hr s sOwn b b1 p.1 n (hok n (by omega)) hwfb h1 hle (hrest n (Nat.le_refl _))
        (hsh n) hwf hnd, fun k hk => ?_, J.wf, J.nd⟩
    rw [J.other k (by omega)]
    exact hrest k (by omega)

/-- The held run of one expression validated again after a settlement
  (sec-createboundarycontent step 5). -/
theorem revalHJ_le (hs : st'.shown = st.shown) (hr : st'.rev = st.rev) (hd : st'.done = st.done)
    (hl hl1 : List (Run V)) (acc : List (Run V) × Nat × List Ev) (n : Nat) (hok : okH A st hl n)
    (hwfb : ∀ r ∈ hl, RunWF A r)
    (h1 : ∀ k, ownRun hl1 k = (ownRun hl k).map (resolveRun x v))
    (hle : RunsLe hl1 acc.1) (hn : ownRun acc.1 n = ownRun hl1 n)
    (hwf : ∀ r ∈ acc.1, RunWF A r) (hnd : (acc.1.map (·.rid.expr)).Nodup) :
    RunsLe hl1 (revalHJ A st' acc n).1 := by
  have J := revalHJ_spec A hA st' acc n hwf hnd
  have hlb : RunsLe hl acc.1 := by
    have hb : RunsLe hl hl1 := by
      refine ⟨fun k h => ?_, fun k r h ho => ?_, fun k h => ?_⟩
      · have := (runsLe_resolve x v hl).none_le k; unfold noneAt at h this ⊢
        rw [ownRun_map_resolve] at this; rw [h1] at h; exact this h
      · rw [h1, h]; simp [resolveRun_some ho]
      · rw [h1, h]; rfl
    exact hb.trans hle
  have hE : Ext (hO A st hl) (hO A st' acc.1) := hO_ext A hs hr hd hlb
  have same : revalHJ A st' acc n = acc → RunsLe hl1 (revalHJ A st' acc n).1 := by
    intro he; rw [he]; exact hle
  have gen : (∀ r, ownRun hl1 n = some r → r.out = none) → RunsLe hl1 (revalHJ A st' acc n).1 := by
    intro hno
    refine ⟨fun k hk => ?_, fun k r hk ho => ?_, fun k hk => ?_⟩
    · by_cases hkn : k = n
      · subst hkn
        cases h1n : ownRun hl1 k with
        | some r => simp [noneAt, h1n, hno r h1n]
        | none =>
          -- `n` has no held run: then its unit shows its content and nothing changes
          have h0 : ownRun hl k = none := by
            have hb1 := h1 k; rw [h1n] at hb1
            cases h0 : ownRun hl k with
            | none => rfl
            | some _ => rw [h0] at hb1; cases hb1
          have hact : A.pb k ∈ st'.rev := by
            apply Classical.byContradiction; intro hna
            obtain ⟨r, hr0, _⟩ := hok (hr ▸ hna)
            rw [h0] at hr0; cases hr0
          have : revalHJ A st' acc k = acc := by unfold revalHJ; simp [hact]
          rw [this] at hk; exact hle.none_le k hk
      · unfold noneAt at hk; rw [J.other k hkn] at hk; exact hle.none_le k hk
    · by_cases hkn : k = n
      · subst hkn; have := hno r hk; rw [this] at ho; cases ho
      · rw [J.other k hkn]; exact hle.keep k r hk ho
    · by_cases hkn : k = n
      · subst hkn
        have h0 : ownRun hl k = none := by
          have hb1 := h1 k; rw [hk] at hb1
          cases h0 : ownRun hl k with
          | none => rfl
          | some _ => rw [h0] at hb1; cases hb1
        have hact : A.pb k ∈ st'.rev := by
          apply Classical.byContradiction; intro hna
          obtain ⟨r, hr0, _⟩ := hok (hr ▸ hna)
          rw [h0] at hr0; cases hr0
        have : revalHJ A st' acc k = acc := by unfold revalHJ; simp [hact]
        rw [this]; exact hle.absent k hk
      · rw [J.other k hkn]; exact hle.absent k hk
  cases h1n : ownRun hl1 n with
  | none => exact gen (fun r h => by rw [h1n] at h; cases h)
  | some r1 =>
    cases hr1 : r1.out with
    | none => exact gen (fun r h => by rw [h1n] at h; cases h; exact hr1)
    | some u =>
      apply same
      have hb1 := h1 n
      rw [h1n] at hb1
      cases h0 : ownRun hl n with
      | none => rw [h0] at hb1; cases hb1
      | some r0 =>
        rw [h0] at hb1
        simp only [Option.map_some, Option.some.injEq] at hb1
        have hbl : r0.blk = false := by
          cases hbk : r0.blk
          · rfl
          · have := (hwfb r0 (ownRun_mem h0).1).1 hbk
            have h2 : (resolveRun x v r0).out = none := by
              unfold resolveRun; split
              · rename_i hc; rw [hbk] at hc; simp at hc
              · exact this
            rw [← hb1, hr1] at h2; cases h2
        have hbl1 : r1.blk = false := by rw [hb1, resolveRun_blk]; exact hbl
        unfold revalHJ
        by_cases hact : A.pb n ∈ st'.rev
        · simp [hact]
        · simp only [hact, ↓reduceIte]
          rw [hn, h1n]
          obtain ⟨r, hr0, hokr⟩ := hok (hr ▸ hact)
          have hrr : r = r0 := by rw [h0] at hr0; exact (Option.some.inj hr0).symm
          subst hrr
          have hc0 : cons (hO A st hl) r.deps = true := by simpa [okHeld, hbl] using hokr
          have hc1 : okHeld A (hO A st' acc.1) r1 = true := by
            simp only [okHeld, hbl1, Bool.false_eq_true, ↓reduceIte]
            rw [hb1, resolveRun_deps]
            exact cons_ext hE hc0
          simp [hc1]

/-- The content that does not show yet validated again after a settlement
  (sec-createboundarycontent step 5). -/
theorem revalH_fold_le (hs : st'.shown = st.shown) (hr : st'.rev = st.rev) (hd : st'.done = st.done)
    (hl : List (Run V)) (hok : ∀ j < A.nA, okH A st hl j) (hwfb : ∀ r ∈ hl, RunWF A r)
    (hl1 : List (Run V)) (h1 : ∀ k, ownRun hl1 k = (ownRun hl k).map (resolveRun x v))
    (hwf1 : ∀ r ∈ hl1, RunWF A r) (hnd1 : (hl1.map (·.rid.expr)).Nodup) (sq : Nat) :
    ∀ n, n ≤ A.nA →
      let p := (List.range n).foldl (revalHJ A st') (hl1, sq, [])
      RunsLe hl1 p.1 ∧ (∀ k, n ≤ k → ownRun p.1 k = ownRun hl1 k) ∧ (∀ r ∈ p.1, RunWF A r) ∧
        (p.1.map (·.rid.expr)).Nodup
  | 0, _ => ⟨RunsLe.refl _, fun _ _ => rfl, hwf1, hnd1⟩
  | n + 1, hn => by
    have ih := revalH_fold_le hs hr hd hl hok hwfb hl1 h1 hwf1 hnd1 sq n (by omega)
    simp only at ih ⊢
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl]
    generalize (List.range n).foldl (revalHJ A st') (hl1, sq, []) = p at ih ⊢
    obtain ⟨hle, hrest, hwf, hnd⟩ := ih
    have J := revalHJ_spec A hA st' p n hwf hnd
    refine ⟨revalHJ_le A hA st st' x v hs hr hd hl hl1 p n (hok n (by omega)) hwfb h1 hle (hrest n (Nat.le_refl _))
        hwf hnd, fun k hk => ?_, J.wf, J.nd⟩
    rw [J.other k (by omega)]
    exact hrest k (by omega)

end Fold

/-! ## The potential decreases -/

theorem sum_le_map {α : Type} (f g : α → Nat) : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_le_map f g l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have := h a (List.mem_cons_self ..)
    omega

theorem sum_lt_map {α : Type} (f g : α → Nat) : ∀ (l : List α), (∀ a ∈ l, f a ≤ g a) → ∀ a ∈ l, f a < g a →
    (l.map f).sum < (l.map g).sum
  | [], _, _, ha, _ => by simp at ha
  | b :: l, h, a, ha, hlt => by
    simp only [List.map_cons, List.sum_cons]
    have hle := sum_le_map f g l (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · have := sum_lt_map f g l (fun c hc => h c (List.mem_cons_of_mem _ hc)) a ha hlt
      have := h b (List.mem_cons_self ..)
      omega

theorem sum_cnt_le (n : Nat) : ∀ (l : List (Batch V)), (l.map (fun b => cntN n b.runs)).sum ≤ l.length * n
  | [] => by simp
  | b :: l => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := sum_cnt_le n l
    have := cntN_le n b.runs
    omega

theorem pot_le (A : App V) (st : St V) : pot A st ≤ (measure A st + 1) * A.nA := by
  unfold pot
  have h1 := sum_cnt_le A.nA st.bs
  have h2 := cntN_le A.nA st.held
  have h3 : st.bs.length ≤ measure A st := by unfold measure; omega
  have h4 : st.bs.length * A.nA ≤ measure A st * A.nA := Nat.mul_le_mul_right _ h3
  rw [Nat.succ_mul]
  omega

/-- The settlement of a started pending run in a valid state, before settlement, does not increase
  the potential and decreases it by the settled run (sec-settlerun steps 1 to 4,
  sec-async-batch-view; sec-annex-d-async-row08-fail). -/
theorem pot_revalAll_pre {A : App V} (hA : A.WF) {st : St V} (I : Inv A st) {x : Rid} {v : V}
    (hp : pendingRid st x = true) : pot A (revalAll A (pre st (.resolve x v))) < pot A st := by
  have hs : (pre st (.resolve x v)).shown = st.shown := by simp [pre, hp]
  have hr : (pre st (.resolve x v)).rev = st.rev := by simp [pre, hp]
  have hd : (pre st (.resolve x v)).done = st.done := by simp [pre, hp]
  have hbs0 : (pre st (.resolve x v)).bs = st.bs.map (fun b => { b with runs := b.runs.map (resolveRun x v) }) := by
    simp [pre, hp]
  have hheld : (pre st (.resolve x v)).held = st.held.map (resolveRun x v) := by simp [pre, hp]
  generalize pre st (.resolve x v) = st' at hs hr hd hbs0 hheld ⊢
  have hsh : ∀ j c, st'.shown j = some c → ShownWF A j c := by rw [hs]; exact I.base.shownWF
  let bx : Batch V → Batch V := fun b => { b with runs := b.runs.map (resolveRun x v) }
  have hbs : st'.bs = st.bs.map bx := hbs0
  -- every batch
  have hB : ∀ b ∈ st.bs, cntN A.nA (revalB A st' (bx b)).1.runs ≤ cntN A.nA (bx b).runs := by
    intro b hb
    have hv : view A st' (bx b) = view A st b := by
      unfold view
      rw [folded_map st st' bx hbs (fun _ => ⟨rfl, rfl⟩) b, hd]
    have hov : ownView A st' (bx b) = ownView A st b := by unfold ownView; rw [hd]
    have hok : ∀ j < A.nA, okJ A st (view A st' (bx b)) (ownView A st' (bx b)) b j := by
      rw [hv, hov]; exact fun j hj => I.valid b hb j hj
    have F := revalB_fold_le A hA st st' x v hs hr _ _ b (bx b) hok (I.base.runs b hb)
      (fun k => ownRun_map_resolve x v b.runs k) hsh
      (fun r hr' => by
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
        exact resolveRun_wf (I.base.runs b hb r0 hr0))
      (by simp only [bx]; rw [map_resolveRun_expr]; exact I.base.nd b hb) A.nA (Nat.le_refl _)
    exact cntN_le_of F.1
  -- the held runs
  have hH : cntN A.nA (revalH A st').1 ≤ cntN A.nA (st.held.map (resolveRun x v)) := by
    have F := revalH_fold_le A hA st st' x v hs hr hd st.held (fun j hj => I.validH j hj) I.base.hruns
      (st.held.map (resolveRun x v)) (fun k => ownRun_map_resolve x v st.held k)
      (fun r hr' => by
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.1 hr'
        exact resolveRun_wf (I.base.hruns r0 hr0))
      (by rw [map_resolveRun_expr]; exact I.base.hnd) st'.hseq A.nA (Nat.le_refl _)
    unfold revalH
    rw [hheld]
    exact cntN_le_of F.1
  have hrb : (revalAll A st').bs = st.bs.map (fun b => (revalB A st' (bx b)).1) := by
    rw [revalAll_bs, hbs, List.map_map]; rfl
  have hrh : (revalAll A st').held = (revalH A st').1 := rfl
  unfold pot
  rw [hrb, hrh, List.map_map]
  have hle1 : (st.bs.map ((fun b => cntN A.nA b.runs) ∘ fun b => (revalB A st' (bx b)).1)).sum ≤
      (st.bs.map (fun b => cntN A.nA (bx b).runs)).sum :=
    sum_le_map _ _ _ (fun b hb => hB b hb)
  have hle2 : ∀ b ∈ st.bs, cntN A.nA (bx b).runs ≤ cntN A.nA b.runs :=
    fun b _ => cntN_le_of (runsLe_resolve x v b.runs)
  have hle3 : cntN A.nA (st.held.map (resolveRun x v)) ≤ cntN A.nA st.held := cntN_le_of (runsLe_resolve x v _)
  -- the settled run
  unfold pendingRid at hp
  rcases Bool.or_eq_true_iff.1 hp with hp | hp
  · obtain ⟨b, hb, hb'⟩ := List.any_eq_true.1 hp
    obtain ⟨r, hr', hrr⟩ := List.any_eq_true.1 hb'
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hrr
    have hlt : (st.bs.map (fun b => cntN A.nA (bx b).runs)).sum < (st.bs.map (fun b => cntN A.nA b.runs)).sum :=
      sum_lt_map _ _ _ hle2 b hb (cntN_resolve_lt (I.base.nd b hb) hr' hrr.1.1 hrr.1.2 hrr.2
        (I.base.act b hb r hr').1)
    omega
  · obtain ⟨r, hr', hrr⟩ := List.any_eq_true.1 hp
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hrr
    have hlt := cntN_resolve_lt (v := v) (A := A) I.base.hnd hr' hrr.1.1 hrr.1.2 hrr.2 (I.base.hact r hr').1
    have hle4 := sum_le_map _ _ _ hle2
    omega

/-- Settlement either does nothing or decreases the measure (sec-settlerun step 5). -/
theorem stab_le {A : App V} (hA : A.WF) : ∀ (n : Nat) (s : St V), Base A s → Valid A s → ValidH A s →
    stab A n s = s ∨ measure A (stab A n s) < measure A s
  | 0, _, _, _, _ => .inl rfl
  | n + 1, s, h, hV, hH => by
    cases he : advance A s with
    | none => left; simp [stab, he]
    | some s' =>
      have e2 : stab A (n + 1) s = stab A n s' := by simp [stab, he]
      rw [e2]
      obtain ⟨h', hV', hH', hm⟩ := advance_some hA h hV hH he
      rcases stab_le hA n s' h' hV' hH' with e | e
      · rw [e]; exact .inr hm
      · exact .inr (Nat.lt_trans e hm)

/-- **The settlement of a started pending run decreases the bound** (sec-settlerun;
  sec-annex-d-async-row08-fail): in every reachable state, the settlement, with any outcome, of a run
  that is started and pending decreases `wbound`. -/
theorem wbound_step {A : App V} (hA : A.WF) {st : St V} (h : Reach A st) {x : Rid} (v : V)
    (hp : pendingRid st x = true) : wbound A (step A st (.resolve x v)) < wbound A st := by
  have I := reach_inv hA h
  have hb0 := pre_base A st (.resolve x v) I.base
  have hb1 := revalAll_base A hA _ hb0
  have hv1 := revalAll_valid A hA _ hb0
  have hm0 : measure A (revalAll A (pre st (.resolve x v))) = measure A st := by
    rw [measure_revalAll]; simp [measure, pre, hp]
  have hpot := pot_revalAll_pre hA I (v := v) hp
  unfold step settle
  generalize hs : revalAll A (pre st (.resolve x v)) = s at hb1 hv1 hm0 hpot
  rcases stab_le hA (measure A s) s hb1 hv1.1 hv1.2 with e | e
  · rw [e]; unfold wbound; rw [hm0]; omega
  · unfold wbound
    generalize hM' : measure A (stab A (measure A s) s) = M' at e
    generalize hM : measure A st = M at hm0
    rw [hm0] at e
    have hp' := pot_le A (stab A (measure A s) s)
    rw [hM'] at hp'
    generalize pot A (stab A (measure A s) s) = P' at hp' ⊢
    -- M' * a + P' < (M' + 1) * a ≤ M * a ≤ M * b
    have ha : (M' + 1) * A.nA + 1 ≤ (M + 1) * A.nA + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1
    have h1 : (M' + 1) * ((M' + 1) * A.nA + 1) ≤ M * ((M' + 1) * A.nA + 1) := Nat.mul_le_mul_right _ (by omega)
    have h2 : M * ((M' + 1) * A.nA + 1) ≤ M * ((M + 1) * A.nA + 1) := Nat.mul_le_mul_left _ ha
    rw [Nat.succ_mul] at h1
    omega

end SvelteAsync.Full.Row08
