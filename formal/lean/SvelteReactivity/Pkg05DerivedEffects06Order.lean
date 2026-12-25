/-
  Annex D.1, package 05-derived-effects-06: the order of the runs of a flush
  (sec-effect-ordering), for every effect tree, with effects that write, create effects and throw.

  * `step_round`: the events of a round are the segments of the traversal followed by the segments
    of the user effects, each in tree order.
  * `order_siblings` (effect.order.siblings), `order_pre_before_user`
    (effect.order.pre-before-user), `order_rounds` and `scheduled_runs_later`
    (effect.order.rounds).
  * `Preorder`, `TreeBefore`, `lt_iff_treeBefore`: the numbers of the effects are their tree order.

  Clause references: sec-effect-ordering, sec-processbatch, sec-traverseeffecttree,
  sec-runusereffects, sec-reactivity-effect-records.
-/
import SvelteReactivity.Pkg05DerivedEffects06Flush

namespace SvelteReactivity.Pkg05DerivedEffects06

open SvelteReactivity

set_option linter.unusedSectionVars false

variable {V : Type} [Inhabited V] [DecidableEq V]

/-! ### Tree order -/

/-- `d` is `a` or a descendant of `a` in the effect tree (sec-reactivity-effect-records). -/
inductive Below (g : Graph V) (a : Nat) : Nat → Prop
  | refl : Below g a a
  | child {p c : Nat} : Below g a p → g.parent c = some p → Below g a c

/-- The numbers of the effects are a depth-first pre-order of the effect tree, as the
  documentation of `Graph` requires: a parent comes before its children, and the effects between a
  parent and one of its descendants are descendants of the parent. -/
structure Preorder (g : Graph V) : Prop where
  parent_lt : ∀ c p, g.parent c = some p → p < c
  interval : ∀ p c x, Below g p c → p < x → x < c → Below g p x

/-- `a` comes before `b` in tree order (sec-reactivity-effect-records): `a` is an ancestor of `b`,
  or `a` and `b` are in the subtrees of two siblings (or of two top-level effects) of which the
  first was created first. -/
def TreeBefore (g : Graph V) (a b : Nat) : Prop :=
  (Below g a b ∧ a ≠ b) ∨
    ∃ u v, g.parent u = g.parent v ∧ u < v ∧ Below g u a ∧ Below g v b

section
variable (g : Graph V) (Q : St V → List Nat)

theorem Below.le (h : Preorder g) {a b : Nat} (hb : Below g a b) : a ≤ b := by
  induction hb with
  | refl => exact Nat.le_refl _
  | child _ hp ih => exact Nat.le_of_lt (Nat.lt_of_le_of_lt ih (h.parent_lt _ _ hp))

theorem Below.trans {a b c : Nat} (h1 : Below g a b) (h2 : Below g b c) : Below g a c := by
  induction h2 with
  | refl => exact h1
  | child _ hp ih => exact .child ih hp

/-- Two effects are related by ancestry or lie below two different siblings or top-level effects. -/
theorem below_or_siblings (h : Preorder g) : ∀ (n b a : Nat), b = n → a < b →
    Below g a b ∨ ∃ u v, g.parent u = g.parent v ∧ u < v ∧ Below g u a ∧ Below g v b := by
  -- the ancestor of `a` under a common parent is found from the ancestor chain of `b`
  have chain : ∀ (n a : Nat), a = n → ∀ b, a < b → ¬ Below g a b →
      (∀ p, g.parent b = some p → Below g p a) → ∃ u, g.parent u = g.parent b ∧ Below g u a ∧ u < b := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro a han b hab hnb hpar
      by_cases hs : g.parent a = g.parent b
      · exact ⟨a, hs, .refl, hab⟩
      · cases hpa : g.parent a with
        | none =>
          cases hpb : g.parent b with
          | none => rw [hpa, hpb] at hs; exact absurd rfl hs
          | some p =>
            have hb := hpar p hpb
            cases hb with
            | refl => exact absurd (.child .refl hpb) hnb
            | child _ hq => rw [hpa] at hq; cases hq
        | some q =>
          have hqa := h.parent_lt a q hpa
          have hnq : ¬ Below g q b ∨ Below g q b := Classical.em _ |>.symm
          rcases hnq with hnq | hq
          · obtain ⟨u, h1, h2, h3⟩ := ih q (by omega) q rfl b (by omega) hnq (fun p hp => by
              have hb := hpar p hp
              cases hb with
              | refl => exact absurd (.child .refl hp) hnb
              | child hb' hq' => rw [hpa] at hq'; cases hq'; exact hb')
            exact ⟨u, h1, .child h2 hpa, h3⟩
          · exfalso
            -- `q` is an ancestor of `b` and the parent of `b` is above `a`
            cases hq with
            | refl => omega
            | @child p _ hqp hp =>
              have hpaB := hpar p hp
              cases hpaB with
              | refl => exact hnb (.child .refl hp)
              | child hb' hq' =>
                rw [hpa] at hq'; cases hq'
                have h1 := Below.le g h hqp
                have h2 := Below.le g h hb'
                have : p = q := Nat.le_antisymm h2 h1
                subst this
                exact hs (hpa.trans hp.symm)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro b a hbn hab
    by_cases hb : Below g a b
    · exact Or.inl hb
    · refine Or.inr ?_
      cases hpb : g.parent b with
      | none =>
        obtain ⟨u, h1, h2, h3⟩ := chain a a rfl b hab hb (fun p hp => by rw [hpb] at hp; cases hp)
        exact ⟨u, b, h1, h3, h2, .refl⟩
      | some p =>
        have hpb' := h.parent_lt b p hpb
        rcases Nat.lt_trichotomy p a with hlt | heq | hgt
        · have hpa : Below g p a := h.interval p b a (.child .refl hpb) hlt hab
          obtain ⟨u, h1, h2, h3⟩ := chain a a rfl b hab hb (fun p' hp' => by
            rw [hpb] at hp'; cases hp'; exact hpa)
          exact ⟨u, b, h1, h3, h2, .refl⟩
        · subst heq; exact absurd (.child .refl hpb) hb
        · rcases ih p (by omega) p a rfl hgt with h' | ⟨u, v, h1, h2, h3, h4⟩
          · exact absurd (.child h' hpb) hb
          · exact ⟨u, v, h1, h2, h3, .child h4 hpb⟩

/-- **The numbers are the tree order** (sec-reactivity-effect-records): in a graph numbered in
  pre-order, `a < b` exactly when `a` comes before `b` in the effect tree. -/
theorem lt_iff_treeBefore (h : Preorder g) (a b : Nat) : a < b ↔ TreeBefore g a b := by
  constructor
  · intro hab
    rcases below_or_siblings g h b b a rfl hab with h' | h'
    · exact Or.inl ⟨h', Nat.ne_of_lt hab⟩
    · exact Or.inr h'
  · rintro (⟨h1, h2⟩ | ⟨u, v, _, h2, h3, h4⟩)
    · exact Nat.lt_of_le_of_ne (Below.le g h h1) h2
    · have hvb := Below.le g h h4
      apply Classical.byContradiction
      intro hn
      -- `v ≤ b ≤ a`, so `v` is below `u`, but its parent is that of `u`
      have hva : v ≤ a := by omega
      have huv : Below g u v := by
        rcases Nat.lt_or_eq_of_le hva with hlt | heq
        · exact h.interval u a v h3 h2 hlt
        · subst heq; exact h3
      cases huv with
      | refl => omega
      | @child p _ hup hp =>
        have hpu : g.parent u = some p := by rw [← hp]; assumption
        have := h.parent_lt u p hpu
        have := Below.le g h hup
        omega

end

end SvelteReactivity.Pkg05DerivedEffects06
