/-
  Annex D.6 (SvelteRender), the instance tree on the reactivity machine, part 3: DestroyEffect of a
  subtree, and the first flush after a mount.

  See spec/93-annex-d-formal/06-render.md (sec-annex-d-render-link).
-/
import SvelteRender.LinkMachineRun

namespace SvelteRender.Link

open SvelteRender.Comp
open SvelteReactivity (St Event fset fset_ne fset_same)

set_option linter.unusedSectionVars false

variable {K V : Type} {M : Type} [Inhabited M] [DecidableEq M]

section
variable (rs : List Row)

local notation "G" => (graphOf rs : SvelteReactivity.Graph M)

/-! ## User effects are leaves -/

mutual
/-- A user effect has no children (sec-createusereffect: the callbacks of the model create no
    effect). -/
theorem leafE (e : Comp.Eff K V) (b p : Nat) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e)) :
    ∀ j, b ≤ j → j < b + sizeE e → (rowAt rs j).kind = .user → SvelteReactivity.children G j = [] := by
  match e with
  | .user c r k ran =>
    intro j h1 h2 _
    have hj : j = b := by simp [sizeE] at h2; omega
    subst hj
    exact children_user rs j (by simpa [sizeE] using ho)
  | .slot s c ch alts key br =>
    intro j h1 h2 hk
    have hs' := hs
    simp only [rowsE] at hs'
    obtain ⟨h0, hs1⟩ := seg_cons hs'
    obtain ⟨h1', hs2⟩ := seg_cons hs1
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = sizeL br + 2 := rfl
    rw [hsz] at ho h2
    rcases Nat.lt_or_ge j (b + 2) with h3 | h3
    · rcases Nat.lt_or_ge j (b + 1) with h4 | h4
      · have hj : j = b := by omega
        subst hj; rw [rowAt_of h0] at hk; cases hk
      · have hj : j = b + 1 := by omega
        subst hj; rw [rowAt_of h1'] at hk; cases hk
    · exact leafL br (b + 2) (b + 1) hs2
        (by intro c' h1'' h2'' q hq
            rcases ho c' (by omega) h2'' q hq with h | h
            · exact Or.inl (by omega)
            · exact Or.inr (by omega))
        (by omega) j h3 (by omega) hk
  termination_by 2 * sizeE e
  decreasing_by all_goals (simp only [sizeE]; omega)

/-- `leafE` for the effects of a list of children of `p`. -/
theorem leafL (es : List (Comp.Eff K V)) (b p : Nat) (hs : Seg rs b (rowsL b p es))
    (ho : Out rs b (b + sizeL es)) (hp : p < b) :
    ∀ j, b ≤ j → j < b + sizeL es → (rowAt rs j).kind = .user → SvelteReactivity.children G j = [] := by
  match es with
  | [] => intro j h1 h2; simp [sizeL] at h2; omega
  | e :: es =>
    intro j h1 h2 hk
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    rcases Nat.lt_or_ge j (b + sizeE e) with h3 | h3
    · exact leafE e b p hse (out_head rs hs ho hp) j h1 h3 hk
    · exact leafL es (b + sizeE e) p hsl
        (out_mono rs (by rw [hsz, ← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega) j h3
        (by rw [hsz] at h2; omega) hk
  termination_by 2 * sizeL es + 1
  decreasing_by
    all_goals (have := sizeE_pos e; simp only [sizeL]; omega)
end

/-! ## Destroying a subtree -/

/-- The teardown event of the instance tree that a teardown event of the machine stands for: the
    teardown of the user effect of the row (sec-runteardown, sec-destroyeffect step 5). -/
def tdOf (j : Nat) : Option (Comp.Ev K V) :=
  if (rowAt rs j).kind = .user ∧ (rowAt rs j).td = true then
    (rowAt rs j).lab.map (fun l => .teardown l.1 l.2.1)
  else none

/-- `tdOf` of an event of the machine (Annex D.1, `Event`). (sec-runteardown) -/
def tdOfEv : Event → Option (Comp.Ev K V)
  | .teardown j _ => tdOf rs j
  | _ => none

/-- What DestroyEffect of the effects of a segment `[b, b + s)` does (sec-destroyeffect,
    sec-destroyeffectchildren): they are destroyed and hold no teardown, no other effect changes,
    and the teardowns that run are those of the user effects of the segment with a teardown, in
    tree order. -/
structure Gone (b s : Nat) (st st' : St M) : Prop where
  inside : ∀ j, b ≤ j → j < b + s → st'.dead j = true ∧ st'.td j = none
  outside : ∀ j, (j < b ∨ b + s ≤ j) → st'.dead j = st.dead j ∧ st'.td j = st.td j
  ev : ∃ evs, st'.ev = st.ev ++ evs ∧
    evs.filterMap (tdOfEv rs : Event → Option (Comp.Ev K V)) =
      (List.range' b s).filterMap (tdOf rs : Nat → Option (Comp.Ev K V))

theorem Gone.refl (b : Nat) (st : St M) : Gone (K := K) (V := V) rs b 0 st st where
  inside := fun j h1 h2 => by omega
  outside := fun _ _ => ⟨rfl, rfl⟩
  ev := ⟨[], by simp, by simp⟩

theorem Gone.trans {b s₁ s₂ : Nat} {st₁ st₂ st₃ : St M} (h₁ : Gone (K := K) (V := V) rs b s₁ st₁ st₂)
    (h₂ : Gone (K := K) (V := V) rs (b + s₁) s₂ st₂ st₃) : Gone (K := K) (V := V) rs b (s₁ + s₂) st₁ st₃ where
  inside := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (b + s₁) with h3 | h3
    · obtain ⟨a, c⟩ := h₂.outside j (Or.inl h3)
      rw [a, c]; exact h₁.inside j h1 h3
    · exact h₂.inside j h3 (by omega)
  outside := fun j h => by
    obtain ⟨a, c⟩ := h₂.outside j (by omega)
    obtain ⟨a', c'⟩ := h₁.outside j (by omega)
    exact ⟨a.trans a', c.trans c'⟩
  ev := by
    obtain ⟨e₁, h1, h1'⟩ := h₁.ev
    obtain ⟨e₂, h2, h2'⟩ := h₂.ev
    refine ⟨e₁ ++ e₂, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.filterMap_append, h1', h2', ← List.filterMap_append, List.range'_append_1]

/-- The step of DestroyEffectChildren (step 2 of sec-destroyeffect): a child that exists and is
    not a root effect is destroyed. -/
def D (a : St M) (c : Nat) : St M :=
  if a.dead c = false ∧ decide ((G).kind c ≠ .root) = true then SvelteReactivity.destroy G c a else a

theorem destroy_fold (e : Nat) (st : St M) :
    SvelteReactivity.destroy G e st =
      SvelteReactivity.destroyTail G e ((SvelteReactivity.children G e).foldl (D rs) st) := by
  rw [SvelteReactivity.destroy_eq]; rfl

/-- Steps 3 to 6 of DestroyEffect (sec-destroyeffect) of an effect whose teardown reads and writes
    nothing. -/
theorem destroyTail_spec (e : Nat) (st : St M) (htd : st.td e = none ∨ st.td e = some .done) :
    let st' := SvelteReactivity.destroyTail G e st
    st'.dead = fset st.dead e true ∧ st'.td = fset st.td e none ∧
    st'.ev = st.ev ++ (if (st.td e).isSome then [.teardown e true] else []) ++ [.destroy e] := by
  intro st'
  rcases htd with h | h
  · simp [st', SvelteReactivity.destroyTail, SvelteReactivity.runTeardown, h]
    funext x; by_cases hx : x = e
    · subst hx; simp [h]
    · simp [fset_ne _ _ hx]
  · simp [st', SvelteReactivity.destroyTail, SvelteReactivity.runTeardown, h,
      SvelteReactivity.runTd]

/-- The teardown that a run of an effect of the graph stores (step 8 of sec-runeffect). -/
theorem teardown_eq (j : Nat) :
    (G).teardown j [] = if (rowAt rs j).td then some .done else none := rfl

/-- DestroyEffect of one effect whose children are destroyed already (steps 3 to 6 of
    sec-destroyeffect). -/
theorem gone_tail (q : Nat) (st : St M) (htd : st.td q = (G).teardown q []) :
    Gone (K := K) (V := V) rs q 1 st (SvelteReactivity.destroyTail G q st) := by
  have htd' : st.td q = none ∨ st.td q = some .done := by
    rw [htd, teardown_eq]; split <;> simp
  obtain ⟨a, c, d⟩ := destroyTail_spec rs q st htd'
  refine ⟨?_, ?_, ?_⟩
  · intro j h1 h2
    have hj : j = q := by omega
    subst hj; rw [a, c]; simp
  · intro j h
    have hne : j ≠ q := by omega
    rw [a, c, fset_ne _ _ hne, fset_ne _ _ hne]; exact ⟨rfl, rfl⟩
  · refine ⟨_, d.trans (List.append_assoc _ _ _), ?_⟩
    simp only [List.range'_succ, List.range'_zero, List.filterMap_cons, List.filterMap_nil]
    rw [htd, teardown_eq]
    by_cases ht : (rowAt rs q).td = true
    · simp only [ht, ite_true, Option.isSome_some, List.filterMap_append, List.filterMap_cons,
        tdOfEv, List.filterMap_nil]
      cases (tdOf rs q : Option (Comp.Ev K V)) <;> rfl
    · have : tdOf rs q = (none : Option (Comp.Ev K V)) := by simp [tdOf, ht]
      simp [ht, tdOfEv, this]

/-- DestroyEffect of an effect after its children (sec-destroyeffect steps 2 and 5): when the
    effect itself has no teardown event, the teardowns are those of its children in tree order. -/
theorem Gone.after {q s : Nat} {st₁ st₂ st₃ : St M} (h₁ : Gone (K := K) (V := V) rs (q + 1) s st₁ st₂)
    (h₂ : Gone (K := K) (V := V) rs q 1 st₂ st₃) (hq : tdOf rs q = (none : Option (Comp.Ev K V))) :
    Gone (K := K) (V := V) rs q (1 + s) st₁ st₃ where
  inside := fun j h1 h2 => by
    rcases Nat.lt_or_ge j (q + 1) with h3 | h3
    · exact h₂.inside j h1 h3
    · obtain ⟨a, c⟩ := h₂.outside j (Or.inr h3)
      rw [a, c]; exact h₁.inside j h3 (by omega)
  outside := fun j h => by
    obtain ⟨a, c⟩ := h₂.outside j (by omega)
    obtain ⟨a', c'⟩ := h₁.outside j (by omega)
    exact ⟨a.trans a', c.trans c'⟩
  ev := by
    obtain ⟨e₁, h1, h1'⟩ := h₁.ev
    obtain ⟨e₂, h2, h2'⟩ := h₂.ev
    refine ⟨e₁ ++ e₂, by rw [h2, h1, List.append_assoc], ?_⟩
    rw [List.filterMap_append, h1', h2', Nat.add_comm 1 s, List.range'_succ (s := q) (n := s)]
    simp [hq]

theorem tdOf_nonuser (q : Nat) (h : (rowAt rs q).kind ≠ .user) :
    tdOf rs q = (none : Option (Comp.Ev K V)) := by
  simp [tdOf, h]

mutual
/-- **DestroyEffect of a subtree** (sec-destroyeffect, sec-destroyeffectchildren): every effect of
    the rows of `e` is destroyed, children in order, each one's descendants first, and the
    teardowns of its user effects run in tree order. -/
theorem destroyE (e : Comp.Eff K V) (b p : Nat) (st : St M) (hs : Seg rs b (rowsE b p e))
    (ho : Out rs b (b + sizeE e))
    (hpre : ∀ j, b ≤ j → j < b + sizeE e → st.dead j = false ∧ st.td j = (G).teardown j []) :
    Gone (K := K) (V := V) rs b (sizeE e) st (SvelteReactivity.destroy G b st) := by
  match e with
  | .user c r k ran =>
    rw [destroy_fold, children_user rs b (by simpa [sizeE] using ho)]
    exact gone_tail (K := K) (V := V) rs b st (hpre b (Nat.le_refl _) (by simp [sizeE])).2
  | .slot s c ch alts key br =>
    have hs' := hs
    simp only [rowsE] at hs'
    obtain ⟨h0, hs1⟩ := seg_cons hs'
    obtain ⟨h1, hs2⟩ := seg_cons hs1
    have hchb := children_block (M := M) rs b p s c ch alts key br hs ho
    have hchr := children_branch (M := M) rs b p s c ch alts key br hs ho
    have hsz : sizeE (Comp.Eff.slot s c ch alts key br) = 1 + (1 + sizeL br) := by
      simp only [sizeE]; omega
    rw [hsz] at ho hpre ⊢
    rw [destroy_fold, hchb]
    simp only [List.foldl_cons, List.foldl_nil]
    have hk1 : (graphOf rs : SvelteReactivity.Graph M).kind (b + 1) = .branch := by
      show (rowAt rs (b + 1)).kind = _; rw [rowAt_of h1]
    have hD : D rs st (b + 1) = SvelteReactivity.destroy G (b + 1) st := by
      simp [D, (hpre (b + 1) (by omega) (by omega)).1, hk1]
    rw [hD, destroy_fold, hchr]
    have g1 := destroyL br (b + 2) (b + 1) st hs2
      (by intro c' h1' h2' q hq
          rcases ho c' (by omega) h2' q hq with h | h
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
      (by omega) (fun j h1' h2' => hpre j (by omega) (by omega))
    have g2 := gone_tail (K := K) (V := V) rs (b + 1) _
      (by rw [(g1.outside (b + 1) (Or.inl (by omega))).2]
          exact (hpre (b + 1) (by omega) (by omega)).2)
    have g12 := Gone.after rs g1 g2 (tdOf_nonuser rs (b + 1) (by rw [rowAt_of h1]; simp))
    have g3 := gone_tail (K := K) (V := V) rs b _
      (by rw [(g12.outside b (Or.inl (by omega))).2]
          exact (hpre b (Nat.le_refl _) (by omega)).2)
    exact Gone.after rs g12 g3 (tdOf_nonuser rs b (by rw [rowAt_of h0]; simp))
  termination_by 2 * sizeE e
  decreasing_by all_goals (simp only [sizeE]; omega)

/-- **DestroyEffectChildren** (step 2 of sec-destroyeffect) of a parent `p` whose children are the
    effects of `es`: each is destroyed in order, with its subtree. -/
theorem destroyL (es : List (Comp.Eff K V)) (b p : Nat) (st : St M) (hs : Seg rs b (rowsL b p es))
    (ho : Out rs b (b + sizeL es)) (hp : p < b)
    (hpre : ∀ j, b ≤ j → j < b + sizeL es → st.dead j = false ∧ st.td j = (G).teardown j []) :
    Gone (K := K) (V := V) rs b (sizeL es) st ((kidPos b es).foldl (D rs) st) := by
  match es with
  | [] => exact Gone.refl rs b st
  | e :: es =>
    have hsz : sizeL (e :: es) = sizeE e + sizeL es := rfl
    simp only [kidPos, List.foldl_cons]
    have hs' := hs
    simp only [rowsL] at hs'
    have hse := (seg_append hs').1
    have hsl := (seg_append hs').2
    rw [rowsE_length] at hsl
    have hroot : (graphOf rs : SvelteReactivity.Graph M).kind b ≠ .root := by
      show (rowAt rs b).kind ≠ _
      cases e with
      | user =>
        simp only [rowsE] at hse; rw [rowAt_of (seg_cons hse).1]; simp
      | slot =>
        simp only [rowsE] at hse; rw [rowAt_of (seg_cons hse).1]; simp
    have hD : D rs st b = SvelteReactivity.destroy G b st := by
      simp [D, (hpre b (Nat.le_refl _) (by have := sizeE_pos e; rw [hsz]; omega)).1, hroot]
    rw [hD]
    have g1 := destroyE e b p st hse (out_head rs hs ho hp)
      (fun j h1 h2 => hpre j h1 (by rw [hsz]; omega))
    have g2 := destroyL es (b + sizeE e) p _ hsl
      (out_mono rs (by rw [hsz, ← Nat.add_assoc] at ho; exact ho) (by omega)) (by omega)
      (fun j h1 h2 => by
        rw [(g1.outside j (Or.inr h1)).1, (g1.outside j (Or.inr h1)).2]
        exact hpre j (by omega) (by rw [hsz]; omega))
    rw [hsz]
    exact Gone.trans rs g1 g2
  termination_by 2 * sizeL es + 1
  decreasing_by
    all_goals (have := sizeE_pos e; simp only [sizeL]; omega)
end

end

end SvelteRender.Link
