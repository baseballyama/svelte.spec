/-
  Annex D.9 (SvelteAsync): lemmas about the operations of the machine (sec-annex-d-async-theorems):
  consistency of runs, the last write, the current run of an expression, and the validation of
  a batch.
-/
import SvelteAsync.Machine

namespace SvelteAsync

open SvelteReactivity (Sig)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Consistency -/

section
variable [DecidableEq V]

theorem cons_iff (o : Sig → V) (deps : List (Sig × V)) :
    cons o deps = true ↔ ∀ p ∈ deps, o p.1 = p.2 := by
  simp [cons, List.all_eq_true]

/-- The dependencies that a run records are consistent with the oracle it was evaluated with. -/
theorem cons_mk (o : Sig → V) (p : SvelteReactivity.Prog V) :
    cons o ((p.reads o).map (fun s => (s, o s))) = true := by
  rw [cons_iff]
  intro q hq
  simp only [List.mem_map] at hq
  obtain ⟨s, _, rfl⟩ := hq
  rfl

/-- A run whose recorded values are those of an oracle `o'` computes, under `o'`, the request
  it computed (sec-async-dependency-tracking). -/
theorem eval_of_cons (o o' : Sig → V) (p : SvelteReactivity.Prog V)
    (h : cons o' ((p.reads o).map (fun s => (s, o s))) = true) : p.eval o' = p.eval o := by
  rw [cons_iff] at h
  have := (SvelteReactivity.Prog.eval_congr o o' p (fun s hs => by
    have := h (s, o s) (List.mem_map.mpr ⟨s, hs, rfl⟩)
    exact this.symm)).1
  exact this.symm

end

/-! ## The last write -/

theorem latest_spec : ∀ {ws : List (W V)} {i : Nat} {w : W V}, latest ws i = some w →
    w ∈ ws ∧ w.src = i ∧ ∀ w' ∈ ws, w'.src = i → w'.bid ≤ w.bid
  | [], _, _, h => by simp [latest] at h
  | x :: ws, i, w, h => by
    unfold latest at h
    cases hl : latest ws i with
    | none =>
      rw [hl] at h
      by_cases hx : x.src = i
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by simp, hx, ?_⟩
        intro w' hw' hs
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | hw'
        · exact Nat.le_refl _
        · exact absurd hs (latest_none hl w' hw')
      · simp [hx] at h
    | some y =>
      rw [hl] at h
      obtain ⟨hy, hys, hmax⟩ := latest_spec hl
      by_cases hx : x.src = i ∧ y.bid ≤ x.bid
      · simp only [hx, and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by simp, hx.1, ?_⟩
        intro w' hw' hs
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | hw'
        · exact Nat.le_refl _
        · exact Nat.le_trans (hmax w' hw' hs) hx.2
      · simp only [hx, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨by simp [hy], hys, ?_⟩
        intro w' hw' hs
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | hw'
        · have := fun hle => hx ⟨hs, hle⟩
          omega
        · exact hmax w' hw' hs
where
  latest_none : ∀ {ws : List (W V)} {i : Nat}, latest ws i = none → ∀ w ∈ ws, w.src ≠ i
    | [], _, _, w, hw => by simp at hw
    | x :: ws, i, h, w, hw => by
      unfold latest at h
      cases hl : latest ws i with
      | none =>
        rw [hl] at h
        by_cases hx : x.src = i
        · simp [hx] at h
        · simp only [List.mem_cons] at hw
          rcases hw with rfl | hw
          · exact hx
          · exact latest_none hl w hw
      | some y =>
        rw [hl] at h
        by_cases hx : x.src = i ∧ y.bid ≤ x.bid <;> simp [hx] at h

theorem latest_none {ws : List (W V)} {i : Nat} (h : latest ws i = none) : ∀ w ∈ ws, w.src ≠ i :=
  latest_spec.latest_none h

/-! ## The current run of an expression -/

theorem find?_filter_of {α : Type} (p q : α → Bool) (hpq : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter q).find? p = l.find? p
  | [] => rfl
  | x :: l => by
    by_cases hq : q x = true
    · rw [List.filter_cons_of_pos hq]
      by_cases hp : p x = true
      · rw [List.find?_cons_of_pos hp, List.find?_cons_of_pos hp]
      · rw [List.find?_cons_of_neg hp, List.find?_cons_of_neg hp]
        exact find?_filter_of p q hpq l
    · rw [List.filter_cons_of_neg hq]
      have hp : ¬ p x = true := fun hp => hq (hpq x hp)
      rw [List.find?_cons_of_neg hp]
      exact find?_filter_of p q hpq l

theorem ownRun_filter_self (b : Batch V) (j : Nat) :
    ownRun { b with runs := b.runs.filter (fun x => decide (x.rid.expr ≠ j)) } j = none := by
  unfold ownRun
  rw [List.find?_eq_none]
  intro x hx
  simp only [List.mem_filter] at hx
  simpa using hx.2

theorem ownRun_filter_ne (b : Batch V) {j j' : Nat} (h : j' ≠ j) :
    ownRun { b with runs := b.runs.filter (fun x => decide (x.rid.expr ≠ j)) } j' = ownRun b j' := by
  unfold ownRun
  apply find?_filter_of
  intro x hx
  simp only [decide_eq_true_eq] at hx ⊢
  rw [hx]; exact h

theorem ownRun_append_ne (b : Batch V) (r : Run V) {j : Nat} (h : r.rid.expr ≠ j) (l : List (Run V)) :
    ownRun { b with runs := l ++ [r] } j = ownRun { b with runs := l } j := by
  unfold ownRun
  simp only [List.find?_append, List.find?_singleton]
  have : (decide (r.rid.expr = j)) = false := by simp [h]
  rw [this]
  simp

theorem ownRun_append_none (b : Batch V) (r : Run V) {j : Nat} (h : r.rid.expr = j)
    (l : List (Run V)) (hl : ownRun { b with runs := l } j = none) :
    ownRun { b with runs := l ++ [r] } j = some r := by
  unfold ownRun at hl ⊢
  simp only [List.find?_append, List.find?_singleton, hl]
  simp [h]

theorem ownRun_mem {b : Batch V} {j : Nat} {r : Run V} (h : ownRun b j = some r) :
    r ∈ b.runs ∧ r.rid.expr = j := by
  unfold ownRun at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem ownRun_eq_none {b : Batch V} {j : Nat} (h : ∀ r ∈ b.runs, r.rid.expr ≠ j) : ownRun b j = none := by
  unfold ownRun
  rw [List.find?_eq_none]
  intro x hx
  simpa using h x hx

/-! ## Validation of a batch -/

section
variable [DecidableEq V] [Inhabited V]

/-- What a validation establishes for expression `j` of batch `b` (sec-annex-d-async-invariants):
  the current run of `j` in `b` read the values of the view (oracle `o`), or else `b` has no run of
  `j` and the committed value of `j` read the values of the own view (oracle `ot`, `ownView`). -/
def okJ (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V) (j : Nat) : Prop :=
  match ownRun b j with
  | some r => cons o r.deps = true
  | none => ∃ c, shown j = some c ∧ cons ot c.deps = true

/-- A run records its request and the values it read with some oracle
  (sec-createasyncexpression, step 2.b; sec-annex-d-async-invariants). -/
def RunWF (A : App V) (r : Run V) : Prop :=
  r.rid.expr < A.nA ∧ ∃ o : Sig → V,
    r.deps = ((A.areq r.rid.expr).reads o).map (fun s => (s, o s)) ∧ r.req = (A.areq r.rid.expr).eval o

/-- The part of a batch that validation does not change (sec-annex-d-async-invariants). -/
def skel (b : Batch V) : Nat × List Nat × List (W V) × Bool := (b.id, b.ids, b.ws, b.fork)

theorem mkRun_wf (A : App V) (o : Sig → V) (b : Batch V) {j : Nat} (hj : j < A.nA) :
    RunWF A (mkRun A o b j) := ⟨hj, o, rfl, rfl⟩

theorem okJ_congr {shown : Nat → Option (Shown V)} {ot o : Sig → V} {b b' : Batch V} {j : Nat}
    (h : ownRun b' j = ownRun b j) (hb : okJ shown ot o b j) : okJ shown ot o b' j := by
  unfold okJ at hb ⊢
  rw [h]; exact hb

/-- Adding a new run of expression `j` to a batch that has no run of `j`. -/
theorem addRun_spec (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V)
    {j : Nat} (hj : j < A.nA) (hnone : ownRun b j = none) :
    let b' : Batch V := { b with runs := b.runs ++ [mkRun A o b j], nseq := b.nseq + 1 }
    okJ shown ot o b' j ∧ skel b' = skel b ∧ (∀ j', j' ≠ j → ownRun b' j' = ownRun b j') ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (RunWF A r ∧ r.out = none) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · unfold okJ
    have := ownRun_append_none b (mkRun A o b j) (j := j) rfl b.runs hnone
    simp only [ownRun] at this ⊢
    rw [this]
    exact cons_mk o _
  · intro j' hj'
    have := ownRun_append_ne b (mkRun A o b j) (j := j') (fun h => hj' h.symm) b.runs
    simpa [ownRun] using this
  · intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr | rfl
    · exact Or.inl hr
    · exact Or.inr ⟨mkRun_wf A o b hj, rfl⟩

theorem startJ_spec (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V)
    {j : Nat} (hj : j < A.nA) (hnone : ownRun b j = none) :
    let b' := (startJ A shown ot o b j).1
    okJ shown ot o b' j ∧ skel b' = skel b ∧ (∀ j', j' ≠ j → ownRun b' j' = ownRun b j') ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (RunWF A r ∧ r.out = none) := by
  unfold startJ
  cases hs : shown j with
  | none => exact addRun_spec A shown ot o b hj hnone
  | some c =>
    simp only
    split
    next hc =>
      refine ⟨?_, rfl, fun _ _ => rfl, fun r hr => Or.inl hr⟩
      unfold okJ
      rw [hnone]
      exact ⟨c, hs, hc⟩
    next => exact addRun_spec A shown ot o b hj hnone

theorem revalJ_spec (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V)
    {j : Nat} (hj : j < A.nA) :
    let b' := (revalJ A shown ot o b j).1
    okJ shown ot o b' j ∧ skel b' = skel b ∧ (∀ j', j' ≠ j → ownRun b' j' = ownRun b j') ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (RunWF A r ∧ r.out = none) := by
  unfold revalJ
  cases hr : ownRun b j with
  | none => exact startJ_spec A shown ot o b hj hr
  | some r =>
    simp only
    split
    next hc =>
      refine ⟨?_, rfl, fun _ _ => rfl, fun r hr => Or.inl hr⟩
      unfold okJ; rw [hr]; exact hc
    next =>
      let bf : Batch V := { b with runs := b.runs.filter (fun x => decide (x.rid.expr ≠ j)) }
      have hnone : ownRun bf j = none := ownRun_filter_self b j
      obtain ⟨h1, h2, h3, h4⟩ := addRun_spec A shown ot o bf hj hnone
      refine ⟨h1, h2, ?_, ?_⟩
      · intro j' hj'
        rw [h3 j' hj']
        exact ownRun_filter_ne b hj'
      · intro x hx
        rcases h4 x hx with hx | hx
        · simp only [bf, List.mem_filter] at hx
          exact Or.inl hx.1
        · exact Or.inr hx

theorem revalB_fold (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) :
    ∀ (L : List Nat) (b : Batch V) (e : List Ev), (∀ j ∈ L, j < A.nA) →
    let b' := (L.foldl (fun acc j => let p := revalJ A shown ot o acc.1 j; (p.1, acc.2 ++ p.2)) (b, e)).1
    (∀ j ∈ L, okJ shown ot o b' j) ∧ skel b' = skel b ∧ (∀ j', j' ∉ L → ownRun b' j' = ownRun b j') ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (RunWF A r ∧ r.out = none)
  | [], b, e, _ => ⟨fun _ h => by simp at h, rfl, fun _ _ => rfl, fun r hr => Or.inl hr⟩
  | j :: L, b, e, hL => by
    simp only [List.foldl_cons]
    obtain ⟨k1, k2, k3, k4⟩ := revalJ_spec A shown ot o b (hL j (by simp))
    obtain ⟨i1, i2, i3, i4⟩ := revalB_fold A shown ot o L (revalJ A shown ot o b j).1
      (e ++ (revalJ A shown ot o b j).2) (fun x hx => hL x (by simp [hx]))
    dsimp only at i1 i2 i3 i4 ⊢
    refine ⟨?_, by rw [i2, k2], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      by_cases hxL : x ∈ L
      · exact i1 x hxL
      · rcases hx with rfl | hx
        · exact okJ_congr (i3 x hxL) k1
        · exact absurd hx hxL
    · intro x hx
      simp only [List.mem_cons, not_or] at hx
      rw [i3 x hx.2, k3 x hx.1]
    · intro r hr
      rcases i4 r hr with hr | hr
      · exact k4 r hr
      · exact Or.inr hr

theorem revalB_spec (A : App V) (st : St V) (b : Batch V) :
    let b' := (revalB A st b).1
    (∀ j < A.nA, okJ st.shown (ov A (ownView A st b)) (ov A (view A st b)) b' j) ∧ skel b' = skel b ∧
      ∀ r ∈ b'.runs, r ∈ b.runs ∨ (RunWF A r ∧ r.out = none) := by
  obtain ⟨h1, h2, _, h4⟩ := revalB_fold A st.shown (ov A (ownView A st b)) (ov A (view A st b))
    (List.range A.nA) b []
    (fun j hj => List.mem_range.mp hj)
  exact ⟨fun j hj => h1 j (List.mem_range.mpr hj), h2, h4⟩

end

end SvelteAsync
