/-
  Annex D (SvelteLegacy): proofs about the flush of reactive statements
  (sec-legacy-reactive-client, legacy.reactive.once-per-flush, legacy.reactive.topological,
  legacy.reactive.self-invalidation, legacy.reactive.rerun, legacy.reactive.initial-run).
  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-theorems).
-/
import SvelteLegacy.Flush
import SvelteLegacy.OrderProofs

namespace SvelteLegacy

section
variable {V : Type} (eq : V → V → Bool) (o : List RStmt)
  (body : RStmt → (String → V) → List (String × V))

/-! ## Writes -/

theorem write_ran (st : RState V) (w : String × V) : (write eq o st w).ran = st.ran := by
  unfold write; split <;> rfl

theorem write_trace (st : RState V) (w : String × V) : (write eq o st w).trace = st.trace := by
  unfold write; split <;> rfl

theorem write_env_ne (st : RState V) (w : String × V) (n : String) (h : n ≠ w.1) :
    (write eq o st w).env n = st.env n := by
  unfold write; split
  · rfl
  · simp [upd, h]

theorem write_dirty_mono (st : RState V) (w : String × V) (s : RStmt)
    (h : st.dirty s = true) : (write eq o st w).dirty s = true := by
  unfold write; split
  · exact h
  · simp [h]

theorem write_dirty_new (st : RState V) (w : String × V) (s : RStmt)
    (h : (write eq o st w).dirty s = true) : st.dirty s = true ∨ (s ∈ o ∧ w.1 ∈ s.deps) := by
  unfold write at h; split at h
  · exact Or.inl h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem writes_ran : ∀ (ws : List (String × V)) (st : RState V),
    (ws.foldl (write eq o) st).ran = st.ran := by
  intro ws; induction ws with
  | nil => intro st; rfl
  | cons w t ih => intro st; simp only [List.foldl_cons]; rw [ih, write_ran]

theorem writes_trace : ∀ (ws : List (String × V)) (st : RState V),
    (ws.foldl (write eq o) st).trace = st.trace := by
  intro ws; induction ws with
  | nil => intro st; rfl
  | cons w t ih => intro st; simp only [List.foldl_cons]; rw [ih, write_trace]

theorem writes_env : ∀ (ws : List (String × V)) (st : RState V) (n : String),
    (∀ w ∈ ws, w.1 ≠ n) → (ws.foldl (write eq o) st).env n = st.env n := by
  intro ws; induction ws with
  | nil => intro st n _; rfl
  | cons w t ih =>
    intro st n h
    simp only [List.foldl_cons]
    rw [ih _ n (fun w' hw' => h w' (by simp [hw'])),
      write_env_ne _ _ _ _ _ (fun he => h w (by simp) he.symm)]

theorem writes_dirty_mono : ∀ (ws : List (String × V)) (st : RState V) (s : RStmt),
    st.dirty s = true → (ws.foldl (write eq o) st).dirty s = true := by
  intro ws; induction ws with
  | nil => intro st s h; exact h
  | cons w t ih =>
    intro st s h
    simp only [List.foldl_cons]
    exact ih _ s (write_dirty_mono _ _ _ _ _ h)

theorem writes_dirty_new : ∀ (ws : List (String × V)) (st : RState V) (s : RStmt),
    (ws.foldl (write eq o) st).dirty s = true →
      st.dirty s = true ∨ (s ∈ o ∧ ∃ w ∈ ws, w.1 ∈ s.deps) := by
  intro ws; induction ws with
  | nil => intro st s h; exact Or.inl h
  | cons w t ih =>
    intro st s h
    simp only [List.foldl_cons] at h
    rcases ih _ s h with h' | ⟨hs, w', hw', hd⟩
    · rcases write_dirty_new _ _ _ _ _ h' with h'' | ⟨hs, hd⟩
      · exact Or.inl h''
      · exact Or.inr ⟨hs, w, by simp, hd⟩
    · exact Or.inr ⟨hs, w', by simp [hw'], hd⟩

/-! ## Running one effect -/

theorem runEffect_of_ran (r : RStmt) (st : RState V) (h : st.ran r = true) :
    runEffect eq o body r st = { st with dirty := fun s => if s = r then false else st.dirty s } := by
  simp [runEffect, h]

/-- What a run of the body of `r` changes. -/
theorem runEffect_of_not_ran (r : RStmt) (st : RState V) (h : st.ran r = false) :
    let st' := runEffect eq o body r st
    st'.trace = st.trace ++ [(r, st.env)] ∧
    (∀ s, st'.ran s = true ↔ s = r ∨ st.ran s = true) ∧
    (∀ n, (∀ w ∈ body r st.env, w.1 ≠ n) → st'.env n = st.env n) ∧
    (∀ s, s ≠ r → st.dirty s = true → st'.dirty s = true) ∧
    (∀ s, st'.dirty s = true →
      (s ≠ r ∧ st.dirty s = true) ∨ (s ∈ o ∧ ∃ w ∈ body r st.env, w.1 ∈ s.deps)) := by
  simp only [runEffect, h]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [writes_trace]
  · intro s
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [writes_ran]
    by_cases hs : s = r <;> simp [hs]
  · intro n hn
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [writes_env _ _ _ _ n hn]
  · intro s hs hd
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact writes_dirty_mono _ _ _ _ s (by simp [hs, hd])
  · intro s hd
    simp only [Bool.false_eq_true, ↓reduceIte] at hd
    rcases writes_dirty_new _ _ _ _ s hd with h' | h'
    · by_cases hs : s = r
      · simp [hs] at h'
      · simp only [hs, ↓reduceIte] at h'
        exact Or.inl ⟨hs, h'⟩
    · exact Or.inr h'

/-! ## At most once per flush, for every program -/

/-- The runs since `st0`: no statement twice, and every one of them marked as having run (sec-legacy-reactive-client). -/
def OnceInv (st0 st : RState V) : Prop :=
  ∃ T, st.trace = st0.trace ++ T ∧ (T.map Prod.fst).Nodup ∧
    ∀ x ∈ T.map Prod.fst, st.ran x = true

theorem stepR_once (st0 st : RState V) (r : RStmt) (h : OnceInv st0 st) :
    OnceInv st0 (stepR eq o body st r) := by
  obtain ⟨T, ht, hnd, hran⟩ := h
  unfold stepR
  split
  · cases hr : st.ran r with
    | true =>
      rw [runEffect_of_ran _ _ _ _ _ hr]
      exact ⟨T, ht, hnd, hran⟩
    | false =>
      obtain ⟨h1, h2, _, _, _⟩ := runEffect_of_not_ran eq o body r st hr
      refine ⟨T ++ [(r, st.env)], by rw [h1, ht, List.append_assoc], ?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hnd, List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
        intro a ha b hb he
        simp only [List.mem_singleton] at hb
        subst hb; subst he
        have := hran _ ha
        rw [hr] at this; cases this
      · intro x hx
        simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
          List.mem_singleton] at hx
        rcases hx with hx | hx
        · exact (h2 x).2 (Or.inr (hran x hx))
        · exact (h2 x).2 (Or.inl hx)
  · exact ⟨T, ht, hnd, hran⟩

theorem fold_once (st0 : RState V) : ∀ (L : List RStmt) (st : RState V), OnceInv st0 st →
    OnceInv st0 (L.foldl (stepR eq o body) st) := by
  intro L; induction L with
  | nil => intro st h; exact h
  | cons r t ih => intro st h; exact ih _ (stepR_once eq o body st0 st r h)

/-- **At most once per flush** (legacy.reactive.once-per-flush, legacy.reactive.self-invalidation,
    sec-legacy-reactive-client). For every program, every body and every state: in one flush,
    the body of each reactive statement runs at most once, whatever its dependencies and writes
    (including writes to its own dependencies). -/
theorem flush_once (st : RState V) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧ (T.map Prod.fst).Nodup := by
  obtain ⟨T, ht, hnd, _⟩ := fold_once eq o body st o _
    (fold_once eq o body st o st ⟨[], by simp, by simp, by simp⟩)
  exact ⟨T, ht, hnd⟩

/-- A flush in which no reactive statement effect is dirty runs no statement and writes
    nothing (legacy.reactive.dependencies: a statement runs again only when a dependency
    changed). -/
theorem fold_idle : ∀ (L : List RStmt) (st : RState V), (∀ x, st.dirty x = false) →
    L.foldl (stepR eq o body) st = st := by
  intro L; induction L with
  | nil => intro st _; rfl
  | cons r t ih =>
    intro st h
    simp only [List.foldl_cons, stepR, h r, Bool.false_eq_true, ↓reduceIte]
    exact ih st h

theorem flush_idle (st : RState V) (h : ∀ x, st.dirty x = false) :
    (flush eq o body st).trace = st.trace ∧ (flush eq o body st).env = st.env := by
  simp only [flush, pass]
  rw [fold_idle eq o body o st h, fold_idle eq o body o st h]
  exact ⟨rfl, rfl⟩

/-! ## The ordering guarantee at run time -/

/-- The hypotheses of the run-time theorems:

* `order`: the statements run in the order of OrderReactiveStatements, which succeeded;
* `writes`: the body of a statement writes only the bindings that the compiler counts as its
  assignments (sec-legacy-reactive-dependencies; the NOTE of sec-orderreactivestatements
  describes what happens otherwise);
* `unique`: no binding is assigned by two reactive statements. -/
structure Hyp (stmts o : List RStmt) (body : RStmt → (String → V) → List (String × V)) : Prop where
  order : orderReactiveStatements stmts = .ok o
  writes : ∀ r ∈ stmts, ∀ env w, w ∈ body r env → w.1 ∈ r.assigns
  unique : ∀ s1 ∈ stmts, ∀ s2 ∈ stmts, ∀ n, n ∈ s1.assigns → n ∈ s2.assigns → s1 = s2

/-- The invariant of the first pass, after the statements `p` have been visited and `q` remain (sec-legacy-reactive-client). -/
def Inv1 (st0 : RState V) (p q : List RStmt) (st : RState V) : Prop :=
  (∃ T, st.trace = st0.trace ++ T ∧ (T.map Prod.fst).Sublist p ∧
    (∀ x, st.ran x = true ↔ x ∈ T.map Prod.fst) ∧
    (∀ e ∈ T, ∀ d, d ∈ e.1.deps → d ∉ e.1.assigns → e.2 d = st.env d) ∧
    (∀ x ∈ p, st0.dirty x = true → x ∈ T.map Prod.fst)) ∧
  (∀ x, st.dirty x = true → x ∈ q ∨ st.ran x = true) ∧
  (∀ x, st.dirty x = true → x ∈ o) ∧
  (∀ x ∈ q, st0.dirty x = true → st.dirty x = true)

/-- One step of the first pass preserves `Inv1` (sec-legacy-reactive-client). -/
theorem pass1_step {stmts : List RStmt} (H : Hyp stmts o body) (st0 : RState V)
    (p q' : List RStmt) (r : RStmt) (st : RState V) (he : o = p ++ r :: q')
    (h : Inv1 o st0 p (r :: q') st) : Inv1 o st0 (p ++ [r]) q' (stepR eq o body st r) := by
  have hg := (order_good H.order).1
  have hnd := hg.nodup
  have hmem := (order_perm H.order).2
  obtain ⟨⟨T, ht, hsub, hran, hfresh, hcomp⟩, hdq, hdo, hkeep⟩ := h
  have hro : r ∈ o := by rw [he]; simp
  have hrs : r ∈ stmts := (hmem r).1 hro
  have hnd' := he ▸ hnd
  have hrp : r ∉ p := fun hp => (List.nodup_append.1 hnd').2.2 r hp r (by simp) rfl
  have hrq : r ∉ q' := (List.nodup_cons.1 (List.nodup_append.1 hnd').2.1).1
  have hclosed : ∀ x ∈ p, ∀ s, Prereq stmts x s → s ∈ p := hg.prefix_closed he
  have hranr : st.ran r = false := by
    cases hh : st.ran r with
    | false => rfl
    | true => exact absurd (hsub.subset ((hran r).1 hh)) hrp
  unfold stepR
  split
  · rename_i hdr
    obtain ⟨h1, h2, h3, h4, h5⟩ := runEffect_of_not_ran eq o body r st hranr
    have hframe : ∀ n, n ∉ r.assigns →
        (runEffect eq o body r st).env n = st.env n := by
      intro n hn
      exact h3 n (fun w hw hwn => hn (hwn ▸ H.writes r hrs st.env w hw))
    refine ⟨⟨T ++ [(r, st.env)], by rw [h1, ht, List.append_assoc], ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact hsub.append (List.Sublist.refl _)
    · intro x
      rw [h2 x, hran x]
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton]
      exact ⟨fun hx => hx.elim Or.inr Or.inl, fun hx => hx.elim Or.inr Or.inl⟩
    · intro e he d hd hna
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · have hdr' : d ∉ r.assigns := by
          intro hda
          have hep : e.1 ∈ p := hsub.subset (List.mem_map.2 ⟨e, he, rfl⟩)
          exact hrp (hclosed e.1 hep r ⟨d, hd, hna, hrs, hda⟩)
        rw [hframe d hdr', hfresh e he d hd hna]
      · exact (hframe d hna).symm
    · intro x hx hd0
      simp only [List.mem_append, List.mem_singleton] at hx
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append,
        List.mem_singleton]
      rcases hx with hx | rfl
      · exact Or.inl (hcomp x hx hd0)
      · exact Or.inr rfl
    · intro x hx
      rcases h5 x hx with ⟨hxr, hdx⟩ | ⟨hxo, w, hw, hwd⟩
      · rcases hdq x hdx with hq | hr
        · simp only [List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact absurd rfl hxr
          · exact Or.inl hq
        · exact Or.inr ((h2 x).2 (Or.inr hr))
      · have hwa : w.1 ∈ r.assigns := H.writes r hrs st.env w hw
        have hxs : x ∈ stmts := (hmem x).1 hxo
        by_cases hxa : w.1 ∈ x.assigns
        · have := H.unique x hxs r hrs w.1 hxa hwa
          exact Or.inr ((h2 x).2 (Or.inl this))
        · left
          have hpre : Prereq stmts x r := ⟨w.1, hwd, hxa, hrs, hwa⟩
          rw [he] at hxo
          simp only [List.mem_append, List.mem_cons] at hxo
          rcases hxo with hxp | rfl | hxq
          · exact absurd (hclosed x hxp r hpre) hrp
          · exact absurd hwa hxa
          · exact hxq
    · intro x hx
      rcases h5 x hx with ⟨_, hdx⟩ | ⟨hxo, _⟩
      · exact hdo x hdx
      · exact hxo
    · intro x hx hd0
      have hxr : x ≠ r := fun hxr => hrq (hxr ▸ hx)
      exact h4 x hxr (hkeep x (by simp [hx]) hd0)
  · rename_i hdr
    have hdr' : st.dirty r = false := by simpa using hdr
    refine ⟨⟨T, ht, hsub.trans (List.sublist_append_left _ _), hran, hfresh, ?_⟩, ?_, hdo, ?_⟩
    · intro x hx hd0
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hcomp x hx hd0
      · have := hkeep x (by simp) hd0
        rw [hdr'] at this; cases this
    · intro x hx
      rcases hdq x hx with hq | hr
      · simp only [List.mem_cons] at hq
        rcases hq with rfl | hq
        · rw [hdr'] at hx; cases hx
        · exact Or.inl hq
      · exact Or.inr hr
    · intro x hx hd0
      exact hkeep x (by simp [hx]) hd0

theorem pass1_spec {stmts : List RStmt} (H : Hyp stmts o body) (st0 : RState V) :
    ∀ (q p : List RStmt) (st : RState V), o = p ++ q → Inv1 o st0 p q st →
      Inv1 o st0 o [] (q.foldl (stepR eq o body) st) := by
  intro q
  induction q with
  | nil => intro p st he h; simp only [List.append_nil] at he; subst he; exact h
  | cons r q' ih =>
    intro p st he h
    have he' : o = (p ++ [r]) ++ q' := by rw [he]; simp
    exact ih (p ++ [r]) _ he' (pass1_step eq o body H st0 p q' r st he h)

theorem pass2_spec : ∀ (q : List RStmt) (st : RState V),
    (∀ x, st.dirty x = true → x ∈ q ∧ st.ran x = true) →
    let st' := q.foldl (stepR eq o body) st
    st'.trace = st.trace ∧ st'.env = st.env ∧ ∀ x, st'.dirty x = false := by
  intro q
  induction q with
  | nil =>
    intro st h
    refine ⟨rfl, rfl, fun x => ?_⟩
    cases hx : st.dirty x with
    | false => exact hx
    | true => exact absurd (h x hx).1 (by simp)
  | cons r q' ih =>
    intro st h
    simp only [List.foldl_cons]
    unfold stepR
    split
    · rename_i hdr
      have hr : st.ran r = true := (h r hdr).2
      rw [runEffect_of_ran _ _ _ _ _ hr]
      refine ih _ ?_
      intro x hx
      by_cases hxr : x = r
      · simp [hxr] at hx
      · simp only [hxr, ↓reduceIte] at hx
        obtain ⟨hq, hrx⟩ := h x hx
        simp only [List.mem_cons] at hq
        exact ⟨hq.resolve_left hxr, hrx⟩
    · rename_i hdr
      refine ih _ ?_
      intro x hx
      obtain ⟨hq, hrx⟩ := h x hx
      simp only [List.mem_cons] at hq
      refine ⟨hq.resolve_left ?_, hrx⟩
      rintro rfl; exact hdr hx

/-- The combined statement of the run-time theorems, for a state in which no statement has run
    in the current flush and only statements of the component are dirty (every state reached
    from `initial` by flushes and external writes, `reachable_pre`). -/
theorem flush_spec {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      (T.map Prod.fst).Sublist o ∧
      (∀ e ∈ T, ∀ d, d ∈ e.1.deps → d ∉ e.1.assigns → e.2 d = (flush eq o body st).env d) ∧
      (∀ r, st.dirty r = true → r ∈ T.map Prod.fst) ∧
      (∀ r, (flush eq o body st).dirty r = false) ∧
      (∀ r, (flush eq o body st).ran r = false) := by
  have hinit : Inv1 o st [] o st := by
    refine ⟨⟨[], by simp, by simp, ?_, by simp, by simp⟩, ?_, hdo, fun x _ h => h⟩
    · intro x; simp [hran x]
    · intro x hx; exact Or.inl (hdo x hx)
  obtain ⟨⟨T, ht, hsub, hran1, hfresh, hcomp⟩, hdq, hdo1, _⟩ :=
    pass1_spec eq o body H st o [] st (by simp) hinit
  obtain ⟨htr2, henv2, hd2⟩ := pass2_spec eq o body o (o.foldl (stepR eq o body) st) (by
    intro x hx
    refine ⟨hdo1 x hx, ?_⟩
    rcases hdq x hx with h | h
    · simp at h
    · exact h)
  refine ⟨T, ?_, hsub, ?_, fun r hr => hcomp r (hdo r hr) hr, ?_, fun _ => rfl⟩
  · simp only [flush, pass]; rw [htr2, ht]
  · intro e he d hd hna
    simp only [flush, pass]; rw [henv2]; exact hfresh e he d hd hna
  · intro r; simp only [flush, pass]; exact hd2 r

/-- **Order at run time** (legacy.reactive.topological, sec-legacy-reactive-client). The bodies
    that run in a flush run in the order of OrderReactiveStatements. -/
theorem flush_in_order {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧ (T.map Prod.fst).Sublist o := by
  obtain ⟨T, ht, hs, _⟩ := flush_spec eq o body H st hran hdo
  exact ⟨T, ht, hs⟩

/-- **Every statement reads final values** (legacy.reactive.topological,
    sec-legacy-reactive-client). Every statement that runs in a flush reads, for each of its
    dependencies that it does not assign itself, the value that the binding has at the end of the
    flush: no statement that runs later in the flush writes it, so the template, which is updated
    after the statements, and every later statement see the same values. -/
theorem flush_fresh {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      ∀ e ∈ T, ∀ d, d ∈ e.1.deps → d ∉ e.1.assigns → e.2 d = (flush eq o body st).env d := by
  obtain ⟨T, ht, _, hf, _⟩ := flush_spec eq o body H st hran hdo
  exact ⟨T, ht, hf⟩

/-- **Changed dependencies cause a run** (legacy.reactive.rerun, legacy.state.assignment). Every
    reactive statement whose effect is dirty when the flush starts (one of its dependencies was
    written with a value that its equality function does not consider equal) runs in that
    flush. -/
theorem flush_runs_dirty {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      ∀ r, st.dirty r = true → r ∈ T.map Prod.fst := by
  obtain ⟨T, ht, _, _, hc, _⟩ := flush_spec eq o body H st hran hdo
  exact ⟨T, ht, hc⟩

/-- **No update is left pending** (legacy.reactive.self-invalidation,
    legacy.reactive.once-per-flush). After a flush, no reactive statement effect is dirty: the
    writes made by the statements during the flush, including a statement's writes to its own
    dependencies, are all accounted for, so they do not make any statement run at a later flush. -/
theorem flush_clean {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∀ r, (flush eq o body st).dirty r = false := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := flush_spec eq o body H st hran hdo
  exact hc

/-- **The initial run** (legacy.reactive.initial-run). At initialization every reactive statement
    runs exactly once, in the order of OrderReactiveStatements. -/
theorem initial_run {stmts : List RStmt} (H : Hyp stmts o body) (env : String → V) :
    (flush eq o body (initial o env)).trace.map Prod.fst = o := by
  obtain ⟨T, ht, hs, _, hc, _⟩ := flush_spec eq o body H (initial o env)
    (fun _ => rfl) (fun r h => by simpa [initial] using h)
  have hT : (flush eq o body (initial o env)).trace = T := by rw [ht]; rfl
  rw [hT]
  have hnd := (order_good H.order).1.nodup
  have hall : ∀ r ∈ o, r ∈ T.map Prod.fst := fun r hr => hc r (by simp [initial, hr])
  have hle := length_le_of_nodup_subset o (T.map Prod.fst) hnd hall
  exact hs.eq_of_length (Nat.le_antisymm hs.length_le hle)

/-- The states reached from the initial state by flushes, each preceded by writes made outside
    the reactive statements (event handlers, sec-legacy-reactive-client). -/
inductive Reachable : RState V → Prop where
  | init (env : String → V) : Reachable (flush eq o body (initial o env))
  | step (ws : List (String × V)) {st : RState V} : Reachable st →
      Reachable (flush eq o body (external eq o ws st))

theorem external_pre (st : RState V) (hclean : ∀ r, st.ran r = false ∧ st.dirty r = false)
    (ws : List (String × V)) :
    (∀ r, (external eq o ws st).ran r = false) ∧
      (∀ r, (external eq o ws st).dirty r = true → r ∈ o) := by
  refine ⟨fun r => by simp only [external]; rw [writes_ran]; exact (hclean r).1, ?_⟩
  intro r hr
  simp only [external] at hr
  rcases writes_dirty_new eq o ws st r hr with h' | ⟨h', _⟩
  · rw [(hclean r).2] at h'; cases h'
  · exact h'

/-- In every reachable state, no statement is dirty or marked as having run. -/
theorem reachable_clean {stmts : List RStmt} (H : Hyp stmts o body) {st : RState V}
    (h : Reachable eq o body st) : ∀ r, st.ran r = false ∧ st.dirty r = false := by
  induction h with
  | init env =>
    intro r
    exact ⟨rfl, flush_clean eq o body H _ (fun _ => rfl)
      (fun r h => by simpa [initial] using h) r⟩
  | step ws _ ih =>
    intro r
    have := external_pre eq o _ ih ws
    exact ⟨rfl, flush_clean eq o body H _ this.1 this.2 r⟩

/-- Every reachable state satisfies the preconditions of the run-time theorems after the writes
    of the next event handler, so `flush_in_order`, `flush_fresh`, `flush_runs_dirty` and
    `flush_clean` hold for every flush of every run of the component. -/
theorem reachable_pre {stmts : List RStmt} (H : Hyp stmts o body) {st : RState V}
    (h : Reachable eq o body st) (ws : List (String × V)) :
    (∀ r, (external eq o ws st).ran r = false) ∧
      (∀ r, (external eq o ws st).dirty r = true → r ∈ o) :=
  external_pre eq o st (reachable_clean eq o body H h) ws

end

end SvelteLegacy
