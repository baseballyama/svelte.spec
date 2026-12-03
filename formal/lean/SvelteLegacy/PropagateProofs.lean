/-
  Annex D (SvelteLegacy): proofs that a change of a dependency makes a reactive statement run,
  and that nothing else does (sec-legacy-reactive-client, legacy.reactive.rerun,
  legacy.reactive.dependencies, legacy.state.assignment, sec-internalset step 1).
  See spec/93-annex-d-formal/11-legacy.md (sec-annex-d-legacy-theorems).
-/
import SvelteLegacy.FlushProofs

namespace SvelteLegacy

section
variable {V : Type} (eq : V → V → Bool) (o : List RStmt)
  (body : RStmt → (String → V) → List (String × V))

/-! ## Which writes invalidate -/

theorem effWrites_sub : ∀ (ws : List (String × V)) (env : String → V) (d : String),
    d ∈ effWrites eq env ws → ∃ w ∈ ws, w.1 = d := by
  intro ws
  induction ws with
  | nil => intro env d h; simp [effWrites] at h
  | cons w t ih =>
    intro env d h
    simp only [effWrites] at h
    split at h
    · obtain ⟨w', hw', he⟩ := ih _ d h
      exact ⟨w', by simp [hw'], he⟩
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨w, by simp, rfl⟩
      · obtain ⟨w', hw', he⟩ := ih _ d h
        exact ⟨w', by simp [hw'], he⟩

/-- The statements that a list of writes marks dirty are exactly the statements of the component
    that depend on a binding that one of the writes changes (sec-legacyassign, sec-internalset
    steps 1 and 7, sec-markreactions). -/
theorem writes_dirty_iff : ∀ (ws : List (String × V)) (st : RState V) (x : RStmt),
    (ws.foldl (write eq o) st).dirty x = true ↔
      st.dirty x = true ∨ (x ∈ o ∧ ∃ d ∈ effWrites eq st.env ws, d ∈ x.deps) := by
  intro ws
  induction ws with
  | nil => intro st x; simp [effWrites]
  | cons w t ih =>
    intro st x
    simp only [List.foldl_cons]
    rw [ih]
    unfold write
    by_cases hw : eq w.2 (st.env w.1) = true
    · simp only [hw, ↓reduceIte, effWrites]
    · simp only [hw, Bool.false_eq_true, ↓reduceIte, effWrites, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_cons,
        exists_eq_or_imp]
      constructor
      · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inl h2⟩
        · exact Or.inr ⟨h1, Or.inr h2⟩
      · rintro (h | ⟨h1, h2 | h2⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr ⟨h1, h2⟩)
        · exact Or.inr ⟨h1, h2⟩

/-- **Assignments invalidate exactly the dependents** (legacy.state.assignment,
    legacy.reactive.rerun, sec-legacyassign, sec-internalset). After the writes `ws` of an event
    handler, a reactive statement is dirty exactly when it was dirty before or it is a statement
    of the component with a dependency that one of the writes changes, a write being a change
    when the equality function of the binding does not consider the new value equal to the
    current one. -/
theorem external_dirty_iff (ws : List (String × V)) (st : RState V) (x : RStmt) :
    (external eq o ws st).dirty x = true ↔
      st.dirty x = true ∨ (x ∈ o ∧ ∃ d ∈ effWrites eq st.env ws, d ∈ x.deps) :=
  writes_dirty_iff eq o ws st x

/-- What the run of the body of `r` marks dirty (sec-legacy-reactive-client step 1,
    sec-internalset). -/
theorem runEffect_dirty_iff (r : RStmt) (st : RState V) (h : st.ran r = false) (x : RStmt) :
    (runEffect eq o body r st).dirty x = true ↔
      (x ≠ r ∧ st.dirty x = true) ∨
        (x ∈ o ∧ ∃ d ∈ effWrites eq st.env (body r st.env), d ∈ x.deps) := by
  simp only [runEffect, h, Bool.false_eq_true, ↓reduceIte]
  rw [writes_dirty_iff]
  by_cases hx : x = r <;> simp [hx]

/-! ## The invariant of the first pass -/

/-- The run of the trace entry `e` changes a dependency `d` of `x` (sec-internalset step 1). -/
def Changes (e : RStmt × (String → V)) (x : RStmt) : Prop :=
  ∃ d ∈ effWrites eq e.2 (body e.1 e.2), d ∈ x.deps

/-- The invariant of the first pass that relates runs and invalidations, with `q` the
    statements still to be visited (sec-legacy-reactive-client): a dirty statement was dirty at
    the start of the flush or a run changed one of its dependencies; every statement of the
    component that a run changes a dependency of (that it does not assign) runs later, or is
    still to be visited and dirty; and every run is of a statement that was dirty at the start
    or of which an earlier run changed a dependency. -/
def Inv2 (st0 : RState V) (q : List RStmt) (st : RState V) : Prop :=
  ∃ T, st.trace = st0.trace ++ T ∧
    (∀ x, st.dirty x = true → st0.dirty x = true ∨ ∃ e ∈ T, Changes eq body e x) ∧
    (∀ A e B, T = A ++ e :: B → ∀ x ∈ o,
      (∃ d ∈ effWrites eq e.2 (body e.1 e.2), d ∈ x.deps ∧ d ∉ x.assigns) →
        x ∈ B.map Prod.fst ∨ (x ∈ q ∧ st.dirty x = true)) ∧
    (∀ A e B, T = A ++ e :: B →
      st0.dirty e.1 = true ∨ ∃ A1 e' A2, A = A1 ++ e' :: A2 ∧ Changes eq body e' e.1)

theorem split_snoc {α : Type} {T A B : List α} {e a : α} (h : T ++ [a] = A ++ e :: B) :
    (B = [] ∧ e = a ∧ A = T) ∨ ∃ B0, B = B0 ++ [a] ∧ T = A ++ e :: B0 := by
  rcases List.eq_nil_or_concat B with hB | ⟨B0, b, hB⟩
  · subst hB
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact Or.inl ⟨rfl, this.2.symm, this.1.symm⟩
  · subst hB
    right
    refine ⟨B0, ?_, ?_⟩
    · have : T ++ [a] = (A ++ e :: B0) ++ [b] := by rw [h]; simp
      have := (List.append_inj' this rfl).2
      simp only [List.cons.injEq, and_true] at this
      rw [this, List.concat_eq_append]
    · have : T ++ [a] = (A ++ e :: B0) ++ [b] := by rw [h]; simp
      exact (List.append_inj' this rfl).1

theorem pass1_step2 {stmts : List RStmt} (H : Hyp stmts o body) (st0 : RState V)
    (p q' : List RStmt) (r : RStmt) (st : RState V) (he : o = p ++ r :: q')
    (h1 : Inv1 o st0 p (r :: q') st) (h2 : Inv2 eq o body st0 (r :: q') st) :
    Inv2 eq o body st0 q' (stepR eq o body st r) := by
  have hg := (order_good H.order).1
  have hnd := hg.nodup
  have hmem := (order_perm H.order).2
  obtain ⟨⟨T, ht, hsub, hran, _, _⟩, _, _, _⟩ := h1
  obtain ⟨T2, ht2, hD, hP, hO⟩ := h2
  have hTT : T2 = T := List.append_cancel_left (ht2.symm.trans ht)
  subst hTT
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
    obtain ⟨h1, _, _, h4, _⟩ := runEffect_of_not_ran eq o body r st hranr
    have hdi := runEffect_dirty_iff eq o body r st hranr
    refine ⟨T2 ++ [(r, st.env)], by rw [h1, ht, List.append_assoc], ?_, ?_, ?_⟩
    · intro x hx
      rcases (hdi x).1 hx with ⟨_, hxd⟩ | ⟨_, hc⟩
      · rcases hD x hxd with h | ⟨e, he', hc⟩
        · exact Or.inl h
        · exact Or.inr ⟨e, by simp [he'], hc⟩
      · exact Or.inr ⟨(r, st.env), by simp, hc⟩
    · intro A e B hT x hxo ⟨d, hdw, hdx, hdna⟩
      rcases split_snoc hT with ⟨rfl, rfl, rfl⟩ | ⟨B0, rfl, hT0⟩
      · -- the run of `r` changed `d`, a dependency of `x` that `x` does not assign
        right
        refine ⟨?_, (hdi x).2 (Or.inr ⟨hxo, d, hdw, hdx⟩)⟩
        obtain ⟨w, hw, hwd⟩ := effWrites_sub eq _ _ d hdw
        have hda : d ∈ r.assigns := hwd ▸ H.writes r hrs st.env w hw
        have hpre : Prereq stmts x r := ⟨d, hdx, hdna, hrs, hda⟩
        rw [he] at hxo
        simp only [List.mem_append, List.mem_cons] at hxo
        rcases hxo with hxp | rfl | hxq
        · exact absurd (hclosed x hxp r hpre) hrp
        · exact absurd hda hdna
        · exact hxq
      · rcases hP A e B0 hT0 x hxo ⟨d, hdw, hdx, hdna⟩ with h | ⟨hxq, hxd⟩
        · left; simp only [List.map_append, List.mem_append]; exact Or.inl h
        · simp only [List.mem_cons] at hxq
          rcases hxq with rfl | hxq
          · left; simp
          · have hxr : x ≠ r := fun h => hrq (h ▸ hxq)
            exact Or.inr ⟨hxq, h4 x hxr hxd⟩
    · intro A e B hT
      rcases split_snoc hT with ⟨rfl, rfl, rfl⟩ | ⟨B0, rfl, hT0⟩
      · rcases hD r hdr with h | ⟨e', he', hc⟩
        · exact Or.inl h
        · obtain ⟨A1, A2, hA⟩ := List.append_of_mem he'
          exact Or.inr ⟨A1, e', A2, hA, hc⟩
      · exact hO A e B0 hT0
  · rename_i hdr
    have hdr' : st.dirty r = false := by simpa using hdr
    refine ⟨T2, ht2, hD, ?_, hO⟩
    intro A e B hT x hxo hc
    rcases hP A e B hT x hxo hc with h | ⟨hxq, hxd⟩
    · exact Or.inl h
    · simp only [List.mem_cons] at hxq
      rcases hxq with rfl | hxq
      · rw [hdr'] at hxd; cases hxd
      · exact Or.inr ⟨hxq, hxd⟩

theorem pass1_spec2 {stmts : List RStmt} (H : Hyp stmts o body) (st0 : RState V) :
    ∀ (q p : List RStmt) (st : RState V), o = p ++ q → Inv1 o st0 p q st →
      Inv2 eq o body st0 q st → Inv2 eq o body st0 [] (q.foldl (stepR eq o body) st) := by
  intro q
  induction q with
  | nil => intro p st _ _ h; exact h
  | cons r q' ih =>
    intro p st he h1 h2
    have he' : o = (p ++ [r]) ++ q' := by rw [he]; simp
    exact ih (p ++ [r]) _ he' (pass1_step eq o body H st0 p q' r st he h1)
      (pass1_step2 eq o body H st0 p q' r st he h1 h2)

/-- The combined statement of the theorems on invalidation within a flush, for the states of
    `flush_spec`. -/
theorem flush_spec2 {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      (∀ A e B, T = A ++ e :: B → ∀ x ∈ o,
        (∃ d ∈ effWrites eq e.2 (body e.1 e.2), d ∈ x.deps ∧ d ∉ x.assigns) →
          x ∈ B.map Prod.fst) ∧
      (∀ A e B, T = A ++ e :: B →
        st.dirty e.1 = true ∨ ∃ A1 e' A2, A = A1 ++ e' :: A2 ∧ Changes eq body e' e.1) := by
  have hinit1 : Inv1 o st [] o st := by
    refine ⟨⟨[], by simp, by simp, ?_, by simp, by simp⟩, ?_, hdo, fun x _ h => h⟩
    · intro x; simp [hran x]
    · intro x hx; exact Or.inl (hdo x hx)
  have hinit2 : Inv2 eq o body st o st := by
    refine ⟨[], by simp, fun x h => Or.inl h, ?_, ?_⟩
    · intro A e B hT; exact absurd hT (by simp)
    · intro A e B hT; exact absurd hT (by simp)
  obtain ⟨_, hdq, hdo1, _⟩ :=
    pass1_spec eq o body H st o [] st (by simp) hinit1
  obtain ⟨T, ht, _, hP, hO⟩ := pass1_spec2 eq o body H st o [] st (by simp) hinit1 hinit2
  obtain ⟨htr2, _, _⟩ := pass2_spec eq o body o (o.foldl (stepR eq o body) st) (by
    intro x hx
    refine ⟨hdo1 x hx, ?_⟩
    rcases hdq x hx with h | h
    · simp at h
    · exact h)
  refine ⟨T, ?_, ?_, hO⟩
  · simp only [flush, pass]; rw [htr2, ht]
  · intro A e B hT x hxo hc
    rcases hP A e B hT x hxo hc with h | ⟨h, _⟩
    · exact h
    · simp at h

/-! ## The theorems -/

/-- **Changes propagate within a flush** (legacy.reactive.rerun, legacy.reactive.topological,
    sec-legacy-reactive-client: the writes that reactive statements make to bindings that later
    statements depend on are seen because those effects run later in the same flush). When the
    run of a reactive statement in a flush changes a binding (writes a value that the equality
    function of the binding does not consider equal to the current one), every statement of the
    component that depends on that binding without assigning it runs later in the same flush. -/
theorem flush_propagates {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      ∀ A e B, T = A ++ e :: B → ∀ x ∈ o,
        (∃ d ∈ effWrites eq e.2 (body e.1 e.2), d ∈ x.deps ∧ d ∉ x.assigns) →
          x ∈ B.map Prod.fst := by
  obtain ⟨T, ht, hP, _⟩ := flush_spec2 eq o body H st hran hdo
  exact ⟨T, ht, hP⟩

/-- **Only changes cause runs** (legacy.reactive.dependencies: a statement is re-run only when
    one of its dependencies changes, sec-legacy-reactive-client). Every statement that runs in a
    flush was dirty when the flush started, or an earlier run in the same flush changed one of
    its dependencies. -/
theorem flush_runs_only_if {stmts : List RStmt} (H : Hyp stmts o body) (st : RState V)
    (hran : ∀ r, st.ran r = false) (hdo : ∀ r, st.dirty r = true → r ∈ o) :
    ∃ T, (flush eq o body st).trace = st.trace ++ T ∧
      ∀ A e B, T = A ++ e :: B →
        st.dirty e.1 = true ∨ ∃ A1 e' A2, A = A1 ++ e' :: A2 ∧ Changes eq body e' e.1 := by
  obtain ⟨T, ht, _, hO⟩ := flush_spec2 eq o body H st hran hdo
  exact ⟨T, ht, hO⟩

/-- **A statement runs exactly when a dependency changed** (legacy.reactive.rerun,
    legacy.reactive.dependencies, legacy.state.assignment, sec-legacy-reactive-client). In every
    state reached from the initial state (`Reachable`), consider the flush that follows the
    writes `ws` of an event handler. Every statement of the component that depends on a binding
    that the handler changes runs in that flush; every statement that depends, without assigning
    it, on a binding that an earlier run of the flush changes runs after that run; and every
    statement that runs depends on a binding that the handler or an earlier run of the flush
    changed. A change is a write that the equality function of the binding does not consider
    equal to the current value. -/
theorem handler_flush_runs {stmts : List RStmt} (H : Hyp stmts o body) {st : RState V}
    (h : Reachable eq o body st) (ws : List (String × V)) :
    let st1 := external eq o ws st
    ∃ T, (flush eq o body st1).trace = st1.trace ++ T ∧
      (∀ x ∈ o, (∃ d ∈ effWrites eq st.env ws, d ∈ x.deps) → x ∈ T.map Prod.fst) ∧
      (∀ A e B, T = A ++ e :: B → ∀ x ∈ o,
        (∃ d ∈ effWrites eq e.2 (body e.1 e.2), d ∈ x.deps ∧ d ∉ x.assigns) →
          x ∈ B.map Prod.fst) ∧
      (∀ A e B, T = A ++ e :: B →
        (∃ d ∈ effWrites eq st.env ws, d ∈ e.1.deps) ∨
          ∃ A1 e' A2, A = A1 ++ e' :: A2 ∧ Changes eq body e' e.1) := by
  intro st1
  have hclean := reachable_clean eq o body H h
  obtain ⟨hran, hdo⟩ := reachable_pre eq o body H h ws
  obtain ⟨T, ht, _, _, hc, _⟩ := flush_spec eq o body H st1 hran hdo
  obtain ⟨T', ht', hP, hO⟩ := flush_spec2 eq o body H st1 hran hdo
  have hTT : T' = T := List.append_cancel_left (ht'.symm.trans ht)
  subst hTT
  have hdi : ∀ x, st1.dirty x = true ↔ x ∈ o ∧ ∃ d ∈ effWrites eq st.env ws, d ∈ x.deps := by
    intro x
    rw [external_dirty_iff]
    simp [(hclean x).2]
  refine ⟨T', ht', fun x hxo hx => hc x ((hdi x).2 ⟨hxo, hx⟩), hP, ?_⟩
  intro A e B hT
  rcases hO A e B hT with h' | h'
  · exact Or.inl ((hdi e.1).1 h').2
  · exact Or.inr h'

end

end SvelteLegacy
