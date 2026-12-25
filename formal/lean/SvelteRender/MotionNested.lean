/-
  Annex D.6 (SvelteRender), area render-motion-units: a removable unit that a flush deselects keeps
  its content (transition.outro.nested-change). The update functions of `MotionUnits.lean` update the
  content of the selected units only, as UpdateBranchSlot (sec-updatebranchslot) and CreateEachBlock
  (sec-createeachblock) do in the traversal, whichever effect or handler made the change. Svelte
  5.59.2 applies a change of a nested block that a user effect made before a later effect of the same
  flush removed the unit (sec-annex-f-outro-deferred-commit).
  See spec/93-annex-d-formal/06-render.md, sec-annex-d-render-motion-units.
-/
import SvelteRender.MotionUnits

set_option linter.unusedSectionVars false

namespace SvelteRender
namespace MotionU

open Lean.Grind

/-- A fold that appends one unit per unit: each unit of the result is related to one of the list. -/
theorem fold_units {σ : Type} (R : IUnit → IUnit → Prop) (step : σ × List IUnit → IUnit → σ × List IUnit)
    (h : ∀ acc u, ∃ T u', step acc u = (T, acc.2 ++ [u']) ∧ R u u') :
    ∀ (us : List IUnit) (acc : σ × List IUnit) (u' : IUnit), u' ∈ (us.foldl step acc).2 →
      u' ∈ acc.2 ∨ ∃ u ∈ us, R u u' := by
  intro us
  induction us with
  | nil => intro acc u' hu; exact .inl hu
  | cons a us ih =>
    intro acc u' hu
    obtain ⟨T, a', he, hR⟩ := h acc a
    rw [List.foldl_cons, he] at hu
    rcases ih _ _ hu with h1 | ⟨u, hu1, hu2⟩
    · rcases List.mem_append.1 h1 with h2 | h2
      · exact .inl h2
      · rw [List.mem_singleton] at h2; subst h2
        exact .inr ⟨a, List.mem_cons_self, hR⟩
    · exact .inr ⟨u, List.mem_cons_of_mem _ hu1, hu2⟩

/-- Two units with the same key and the same content. -/
def SameKids (u u' : IUnit) : Prop := u'.key = u.key ∧ u'.kids = u.kids

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F]
  [OrderedRing F] [DecidableEq F] [DecidableLT F] (C : UCtx F)

theorem pauseUnit_same (S : UState F) (g : Option Nat) (u : IUnit) : SameKids u (pauseUnit C S g u).2 := by
  cases u; exact ⟨rfl, rfl⟩

theorem resumeUnit_same (S : UState F) (u : IUnit) : SameKids u (resumeUnit C S u).2 := by
  cases u with
  | mk k st g kids => cases st <;> exact ⟨rfl, rfl⟩

/-- **A unit that the flush does not select keeps its content** (transition.outro.nested-change):
    after the update of an `#if`, `#key` or `<svelte:element>` block, a unit whose key is not the
    selected one has the content of a unit with its key before the update: `upd`, which updates the
    nested blocks, is not applied to it, so no nested content is created or removed. The content of
    a unit with the selected key is new, or `upd` of the content it had, also when it was being
    removed: the changes held back while its outros ran are applied then. -/
theorem slot_nested (S : UState F) (want : Option Val) (create : UState F → Val → UState F × List INode)
    (upd : UState F → List INode → UState F × List INode) (us : List IUnit) (u' : IUnit)
    (h : u' ∈ (slotUpd C S want create upd us).2) :
    (some u'.key ≠ want → ∃ u ∈ us, SameKids u u') ∧
      (some u'.key = want → (∃ u ∈ us, u'.key = u.key ∧ (u'.kids = u.kids ∧ u'.st ≠ .on ∨
          ∃ T, u'.kids = (upd T u.kids).2)) ∨ ∃ T T' k, u'.kids = (upd T (create T' k).2).2) := by
  -- the units after steps 2 and 3
  let P : IUnit → Prop := fun v => (∃ u ∈ us, SameKids u v) ∨ (some v.key = want ∧ v.st = .on ∧ ∃ T' k, v.kids = (create T' k).2)
  let R : IUnit → IUnit → Prop := fun v u' => u'.key = v.key ∧
    ((some v.key ≠ want ∧ u'.kids = v.kids) ∨ (some v.key = want ∧
      ((u'.kids = v.kids ∧ u'.st ≠ .on ∧ v.st ≠ .on) ∨ ∃ T, u'.kids = (upd T v.kids).2)))
  have finish : ∀ (S1 : UState F) (vs : List IUnit), (∀ v ∈ vs, P v) → ∀ u',
      u' ∈ (vs.foldl (fun (acc : UState F × List IUnit) (u : IUnit) =>
        let (S, out) := acc
        if some u.key == want then
          match u.st with
          | .on =>
            let (S, a) := upd S u.kids
            (S, out ++ [u.withKids a])
          | .leaving _ => (S, out ++ [u])
        else
          match u.st with
          | .on =>
            let (S, u) := pauseUnit C S none u
            (S, out ++ [u])
          | .leaving _ => (S, out ++ [u])) (S1, [])).2 →
      ∃ v, P v ∧ R v u' := by
    intro S1 vs hvs u' hu
    rcases fold_units R _ (by
      intro acc u
      obtain ⟨S, out⟩ := acc
      by_cases hk : some u.key = want
      · cases hs : u.st with
        | on =>
          refine ⟨(upd S u.kids).1, u.withKids (upd S u.kids).2, by simp [hk], ?_⟩
          cases u
          exact ⟨rfl, .inr ⟨hk, .inr ⟨S, rfl⟩⟩⟩
        | leaving p =>
          exact ⟨S, u, by simp [hk], rfl, .inr ⟨hk, .inl ⟨rfl, by rw [hs]; simp, by rw [hs]; simp⟩⟩⟩
      · cases hs : u.st with
        | on =>
          have hp := pauseUnit_same C S none u
          exact ⟨(pauseUnit C S none u).1, (pauseUnit C S none u).2, by simp [hk], hp.1,
            .inl ⟨hk, hp.2⟩⟩
        | leaving p => exact ⟨S, u, by simp [hk], rfl, .inl ⟨hk, rfl⟩⟩) vs (S1, []) u' hu with h | ⟨v, hv, hR⟩
    · cases h
    · exact ⟨v, hvs v hv, hR⟩
  have main : ∃ v, P v ∧ R v u' := by
    unfold slotUpd at h
    cases hw : want with
    | none =>
      subst hw
      exact finish S us (fun v hv => .inl ⟨v, hv, rfl, rfl⟩) u' h
    | some k =>
      rw [hw] at h
      dsimp only at h
      split at h
      · subst hw
        refine finish _ _ ?_ u' h
        intro v hv
        rcases fold_units SameKids _ (by
          intro acc u
          obtain ⟨S, out⟩ := acc
          by_cases hk : u.key = k
          · cases hs : u.st with
            | on => exact ⟨S, u, by simp [hk], rfl, rfl⟩
            | leaving p =>
              exact ⟨(resumeUnit C S u).1, (resumeUnit C S u).2, by simp [hk], resumeUnit_same C S u⟩
          · exact ⟨S, u, by simp [hk], rfl, rfl⟩) us (S, []) v hv with h | h
        · cases h
        · exact .inl h
      · subst hw
        refine finish _ _ ?_ u' h
        intro v hv
        rcases List.mem_append.1 hv with hv | hv
        · exact .inl ⟨v, hv, rfl, rfl⟩
        · rw [List.mem_singleton] at hv; subst hv
          exact .inr ⟨rfl, rfl, S, k, rfl⟩
  obtain ⟨v, hP, hkey, hR⟩ := main
  constructor
  · intro hne
    rw [hkey] at hne
    rcases hR with ⟨_, hR⟩ | ⟨h1, _⟩
    · rcases hP with ⟨u, hu, hs⟩ | ⟨h1, _⟩
      · exact ⟨u, hu, hkey.trans hs.1, hR.trans hs.2⟩
      · exact absurd h1 hne
    · exact absurd h1 hne
  · intro he
    rw [hkey] at he
    rcases hR with ⟨h1, _⟩ | ⟨_, hR⟩
    · exact absurd he h1
    · rcases hP with ⟨u, hu, hs⟩ | ⟨_, hon, T', k, hk⟩
      · refine .inl ⟨u, hu, hkey.trans hs.1, ?_⟩
        rw [← hs.2]
        exact hR.imp (fun h => ⟨h.1, h.2.1⟩) id
      · rcases hR with ⟨_, _, h2⟩ | ⟨T, h1⟩
        · exact absurd hon h2
        · exact .inr ⟨T, T', k, by rw [h1, hk]⟩

/-- The same fold as in `fold_units` with a state that holds the list among other things. -/
theorem fold_units_of {α : Type} (R : IUnit → IUnit → Prop) (out : α → List IUnit) (step : α → IUnit → α)
    (h : ∀ acc u, ∃ u', out (step acc u) = out acc ++ [u'] ∧ R u u') :
    ∀ (us : List IUnit) (acc : α) (u' : IUnit), u' ∈ out (us.foldl step acc) →
      u' ∈ out acc ∨ ∃ u ∈ us, R u u' := by
  intro us
  induction us with
  | nil => intro acc u' hu; exact .inl hu
  | cons a us ih =>
    intro acc u' hu
    obtain ⟨a', he, hR⟩ := h acc a
    rw [List.foldl_cons] at hu
    rcases ih _ _ hu with h1 | ⟨u, hu1, hu2⟩
    · rw [he] at h1
      rcases List.mem_append.1 h1 with h2 | h2
      · exact .inl h2
      · rw [List.mem_singleton] at h2; subst h2
        exact .inr ⟨a, List.mem_cons_self, hR⟩
    · exact .inr ⟨u, List.mem_cons_of_mem _ hu1, hu2⟩

/-- **A removed item keeps its content** (transition.outro.nested-change): after the update of a
    keyed each block, an item whose key is not among the new keys has the content of an item with
    its key before the update; nothing is created or removed in it. -/
theorem each_nested (S : UState F) (anim : Option Nat) (oldKs ks : List Nat)
    (create : UState F → Nat → UState F × List INode)
    (upd : UState F → Nat → List INode → UState F × List INode) (us : List IUnit) (u' : IUnit)
    (h : u' ∈ (eachUpd C S anim oldKs ks create upd us).2) (hs : selected ks u' = false) :
    ∃ u ∈ us, SameKids u u' := by
  let R : IUnit → IUnit → Prop := fun u u' => selected ks u' = false → SameKids u u'
  -- the items created afterwards have keys of `ks`
  have cr : ∀ (js : List Nat), (∀ j ∈ js, j ∈ ks) → ∀ (acc : UState F × List IUnit) (u' : IUnit),
      u' ∈ (js.foldl (fun (acc : UState F × List IUnit) k =>
        let (S, out) := acc
        if out.any (fun u => u.key == [k]) then (S, out)
        else
          let (S, a) := create S k
          (S, out ++ [IUnit.mk [k] .on none a])) acc).2 → u' ∈ acc.2 ∨ selected ks u' = true := by
    intro js
    induction js with
    | nil => intro _ acc u' hu; exact .inl hu
    | cons j js ih =>
      intro hj acc u' hu
      rw [List.foldl_cons] at hu
      rcases ih (fun x hx => hj x (List.mem_cons_of_mem _ hx)) _ _ hu with h1 | h1
      · dsimp only at h1
        split at h1
        · exact .inl h1
        · rcases List.mem_append.1 h1 with h2 | h2
          · exact .inl h2
          · rw [List.mem_singleton] at h2; subst h2
            exact .inr (List.any_eq_true.2 ⟨j, hj j List.mem_cons_self, by simp [IUnit.key]⟩)
      · exact .inr h1
  unfold eachUpd at h
  dsimp only at h
  rcases cr ks (fun _ h => h) _ u' h with h1 | h1
  · rcases fold_units_of R (fun (a : UState F × List IUnit × List Val) => a.2.1) _ (by
      intro acc u
      obtain ⟨S, out, res⟩ := acc
      by_cases hk : selected ks u = true
      · have hkey : ∀ v, SameKids u v → selected ks v = true := by
          intro v hv
          unfold selected at hk ⊢
          rw [hv.1]; exact hk
        cases hs : u.st with
        | on =>
          refine ⟨u.withKids (upd S (u.key.headD 0) u.kids).2, by simp [hk], fun hf => ?_⟩
          have : selected ks (u.withKids (upd S (u.key.headD 0) u.kids).2) = selected ks u := by
            cases u; rfl
          rw [this, hk] at hf; cases hf
        | leaving p =>
          exact ⟨_, by simp only [hk, ite_true]; rfl, fun _ => resumeUnit_same C _ u⟩
      · cases hs : u.st with
        | on => exact ⟨_, by simp only [hk]; rfl, fun _ => pauseUnit_same C S _ u⟩
        | leaving p => exact ⟨u, by simp [hk], fun _ => ⟨rfl, rfl⟩⟩) us (_, [], []) u' h1 with h2 | ⟨u, hu, hR⟩
    · cases h2
    · exact ⟨u, hu, hR hs⟩
  · rw [hs] at h1; cases h1

end MotionU
end SvelteRender
