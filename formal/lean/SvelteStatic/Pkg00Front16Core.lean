/-
  Annex D.5 (SvelteStatic), work package 00-front-16: what the functions of the Lean core library
  and the functions on positions do with related arguments (notation.tests.whitespace-insignificant).
  Each theorem has the form that `param` (Pkg00Front16Tool.lean) reads: for each argument of the
  function the left value, the right value and their relation.
-/
import SvelteStatic.Pkg00Front16Tool

namespace SvelteStatic.Pkg00Front16

open SvelteCore

set_option linter.unusedVariables false

/-! ## Conditions and propositions -/

namespace R
universe u
theorem ite {α' α : Sort u} (Rα : α' → α → Prop) (c' c : Prop) (hc : c' ↔ c) (i' : Decidable c')
    (i : Decidable c) (_ : True) (t' : α') (t : α) (ht : c → Rα t' t) (e' : α') (e : α) (he : ¬ c → Rα e' e) :
    Rα (@ite _ c' i' t' e') (@ite _ c i t e) := by
  by_cases h : c
  · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]; exact ht h
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (hc.mp h'))]; exact he h
theorem dite {α' α : Sort u} (Rα : α' → α → Prop) (c' c : Prop) (hc : c' ↔ c) (i' : Decidable c')
    (i : Decidable c) (_ : True) (t' : c' → α') (t : c → α) (ht : ∀ h' h, Rα (t' h') (t h))
    (e' : ¬ c' → α') (e : ¬ c → α) (he : ∀ h' h, Rα (e' h') (e h)) :
    Rα (@dite _ c' i' t' e') (@dite _ c i t e) := by
  by_cases h : c
  · rw [dite_eq_left h, dite_eq_left (hc.mpr h)]; exact ht _ _
  · rw [dite_eq_right h, dite_eq_right (fun h' => h (hc.mp h'))]; exact he _ _
theorem cond {α' α : Sort u} (Rα : α' → α → Prop) (c' c : Bool) (hc : c' = c) (t' : α') (t : α)
    (ht : Rα t' t) (e' : α') (e : α) (he : Rα e' e) : Rα (cond c' t' e') (cond c t e) := by
  subst hc; cases c' <;> assumption
theorem Decidable.decide (p' p : Prop) (hp : p' ↔ p) (i' : Decidable p') (i : Decidable p) (_ : True) :
    @Decidable.decide p' i' = @Decidable.decide p i := by
  by_cases h : p
  · rw [decide_eq_true h, decide_eq_true (hp.mpr h)]
  · rw [decide_eq_false h, decide_eq_false (fun h' => h (hp.mp h'))]
theorem And (a' a : Prop) (h : a' ↔ a) (b' b : Prop) (g : b' ↔ b) : And a' b' ↔ And a b := and_congr h g
theorem Or (a' a : Prop) (h : a' ↔ a) (b' b : Prop) (g : b' ↔ b) : Or a' b' ↔ Or a b := or_congr h g
theorem Not (a' a : Prop) (h : a' ↔ a) : Not a' ↔ Not a := not_congr h
theorem Iff (a' a : Prop) (h : a' ↔ a) (b' b : Prop) (g : b' ↔ b) : Iff a' b' ↔ Iff a b := by
  rw [propext h, propext g]

/-! ## Boolean equality -/

section
variable {α' α : Type} (Rα : α' → α → Prop) {β' β : Type} (Rβ : β' → β → Prop)

theorem BEq.mk (f' : α' → α' → Bool) (f : α → α → Bool)
    (h : ∀ x' x, Rα x' x → ∀ y' y, Rα y' y → f' x' y' = f x y) : B2 Rα ⟨f'⟩ ⟨f⟩ := h
theorem BEq.beq (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) (x' : α') (x : α) (hx : Rα x' x) (y' : α')
    (y : α) (hy : Rα y' y) : (x' == y') = (x == y) := h _ _ hx _ _ hy
theorem bne (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) (x' : α') (x : α) (hx : Rα x' x) (y' : α')
    (y : α) (hy : Rα y' y) : bne x' y' = bne x y := congrArg not (h _ _ hx _ _ hy)
theorem instBEqOfDecidableEq (i' : DecidableEq α') (i : DecidableEq α) (_ : True)
    (h : ∀ x' x, Rα x' x → ∀ y' y, Rα y' y → (x' = y' ↔ x = y)) :
    B2 Rα (@instBEqOfDecidableEq _ i') (@instBEqOfDecidableEq _ i) := fun x' x hx y' y hy => by
  show decide (x' = y') = decide (x = y)
  exact Decidable.decide _ _ (h _ _ hx _ _ hy) _ _ trivial
theorem instBEqOption (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) :
    B2 (O2 Rα) (@instBEqOption _ i') (@instBEqOption _ i) := by
  intro x' x hx y' y hy
  cases hx <;> cases hy <;> try rfl
  rename_i hx _ _ hy; exact h _ _ hx _ _ hy
theorem instBEqProd (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) (j' : BEq β') (j : BEq β) (g : B2 Rβ j' j) :
    B2 (P2 Rα Rβ) (@instBEqProd _ _ i' j') (@instBEqProd _ _ i j) := by
  intro x' x hx y' y hy
  show (i'.beq _ _ && j'.beq _ _) = (i.beq _ _ && j.beq _ _)
  rw [h _ _ hx.1 _ _ hy.1, g _ _ hx.2 _ _ hy.2]
theorem List.beq (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) (x' : List α') (x : List α) (hx : L2 Rα x' x)
    (y' : List α') (y : List α) (hy : L2 Rα y' y) :
    @List.beq _ i' x' y' = @List.beq _ i x y := by
  induction hx generalizing y' y with
  | nil => cases hy <;> rfl
  | cons ha _ ih =>
    cases hy with
    | nil => rfl
    | cons hb hr => simp only [_root_.List.beq]; rw [ih _ _ hr]; rw [show (_ == _) = (_ == _) from h _ _ ha _ _ hb]
theorem List.instBEq (i' : BEq α') (i : BEq α) (h : B2 Rα i' i) :
    B2 (L2 Rα) (@List.instBEq _ i') (@List.instBEq _ i) := fun _ _ hx _ _ hy => List.beq _ _ _ h _ _ hx _ _ hy
end

/-! ## Options and pairs -/

section
variable {α' α : Type} (Rα : α' → α → Prop) {β' β : Type} (Rβ : β' → β → Prop)

theorem Prod.mk (x' : α') (x : α) (hx : Rα x' x) (y' : β') (y : β) (hy : Rβ y' y) :
    P2 Rα Rβ (x', y') (x, y) := ⟨hx, hy⟩
theorem Prod.fst (p' : α' × β') (p : α × β) (h : P2 Rα Rβ p' p) : Rα p'.1 p.1 := h.1
theorem Prod.snd (p' : α' × β') (p : α × β) (h : P2 Rα Rβ p' p) : Rβ p'.2 p.2 := h.2

theorem Option.none : O2 Rα none none := .none
theorem Option.some (x' : α') (x : α) (h : Rα x' x) : O2 Rα (some x') (some x) := .some h
theorem Option.isSome (o' : Option α') (o : Option α) (h : O2 Rα o' o) : o'.isSome = o.isSome := by
  cases h <;> rfl
theorem Option.isNone (o' : Option α') (o : Option α) (h : O2 Rα o' o) : o'.isNone = o.isNone := by
  cases h <;> rfl
theorem Option.getD (o' : Option α') (o : Option α) (h : O2 Rα o' o) (d' : α') (d : α) (hd : Rα d' d) :
    Rα (o'.getD d') (o.getD d) := by cases h <;> assumption
theorem Option.map (f' : α' → β') (f : α → β) (hf : ∀ x' x, Rα x' x → Rβ (f' x') (f x)) (o' : Option α')
    (o : Option α) (h : O2 Rα o' o) : O2 Rβ (o'.map f') (o.map f) := by
  cases h with
  | none => exact .none
  | some h => exact .some (hf _ _ h)
theorem Option.bind (o' : Option α') (o : Option α) (h : O2 Rα o' o) (f' : α' → Option β')
    (f : α → Option β) (hf : ∀ x' x, Rα x' x → O2 Rβ (f' x') (f x)) : O2 Rβ (o'.bind f') (o.bind f) := by
  cases h with
  | none => exact .none
  | some h => exact hf _ _ h
theorem Option.any (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x) (o' : Option α')
    (o : Option α) (h : O2 Rα o' o) : o'.any f' = o.any f := by
  cases h with
  | none => rfl
  | some h => exact hf _ _ h
theorem Option.all (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x) (o' : Option α')
    (o : Option α) (h : O2 Rα o' o) : o'.all f' = o.all f := by
  cases h with
  | none => rfl
  | some h => exact hf _ _ h
theorem Option.elim (o' : Option α') (o : Option α) (h : O2 Rα o' o) (b' : β') (b : β) (hb : Rβ b' b)
    (f' : α' → β') (f : α → β) (hf : ∀ x' x, Rα x' x → Rβ (f' x') (f x)) :
    Rβ (o'.elim b' f') (o.elim b f) := by
  cases h with
  | none => exact hb
  | some h => exact hf _ _ h
theorem Option.filter (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (o' : Option α') (o : Option α) (h : O2 Rα o' o) : O2 Rα (o'.filter f') (o.filter f) := by
  cases h with
  | none => exact .none
  | some h => simp only [_root_.Option.filter, hf _ _ h]; split <;> constructor; exact h
theorem Option.toList (o' : Option α') (o : Option α) (h : O2 Rα o' o) : L2 Rα o'.toList o.toList := by
  cases h with
  | none => exact .nil
  | some h => exact .cons h .nil
theorem Option.orElse (o' : Option α') (o : Option α) (h : O2 Rα o' o) (g' : Unit → Option α')
    (g : Unit → Option α) (hg : ∀ x' x, x' = x → O2 Rα (g' x') (g x)) :
    O2 Rα (o'.orElse g') (o.orElse g) := by
  cases h with
  | none => exact hg _ _ rfl
  | some h => exact .some h
end

/-! ## Lists -/

section
variable {α' α : Type} (Rα : α' → α → Prop) {β' β : Type} (Rβ : β' → β → Prop)

theorem List.nil : L2 Rα [] [] := .nil
theorem List.cons (x' : α') (x : α) (hx : Rα x' x) (l' : List α') (l : List α) (h : L2 Rα l' l) :
    L2 Rα (x' :: l') (x :: l) := .cons hx h
theorem List.append (l' : List α') (l : List α) (h : L2 Rα l' l) (m' : List α') (m : List α)
    (g : L2 Rα m' m) : L2 Rα (l'.append m') (l.append m) := L2.append h g
theorem List.length (l' : List α') (l : List α) (h : L2 Rα l' l) : l'.length = l.length := h.length
theorem List.isEmpty (l' : List α') (l : List α) (h : L2 Rα l' l) : l'.isEmpty = l.isEmpty := by
  cases h <;> rfl
theorem List.reverse (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα l'.reverse l.reverse := h.reverse
theorem List.head? (l' : List α') (l : List α) (h : L2 Rα l' l) : O2 Rα l'.head? l.head? := by
  cases h with
  | nil => exact .none
  | cons h _ => exact .some h
theorem List.headD (l' : List α') (l : List α) (h : L2 Rα l' l) (d' : α') (d : α) (hd : Rα d' d) :
    Rα (l'.headD d') (l.headD d) := by cases h <;> assumption
theorem List.tail (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα l'.tail l.tail := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h
theorem List.getLast? (l' : List α') (l : List α) (h : L2 Rα l' l) : O2 Rα l'.getLast? l.getLast? := by
  rw [← _root_.List.head?_reverse, ← _root_.List.head?_reverse]; exact List.head? _ _ _ h.reverse
theorem List.getLastD (l' : List α') (l : List α) (h : L2 Rα l' l) (d' : α') (d : α) (hd : Rα d' d) :
    Rα (l'.getLastD d') (l.getLastD d) := by
  rw [_root_.List.getLastD_eq_getLast?, _root_.List.getLastD_eq_getLast?]
  exact Option.getD _ _ _ (List.getLast? _ _ _ h) _ _ hd
theorem List.take (n' n : Nat) (hn : n' = n) (l' : List α') (l : List α) (h : L2 Rα l' l) :
    L2 Rα (l'.take n') (l.take n) := by
  subst hn
  induction h generalizing n' with
  | nil => simp; exact .nil
  | cons ha _ ih => cases n' with
    | zero => exact .nil
    | succ n => exact .cons ha (ih n)
theorem List.drop (n' n : Nat) (hn : n' = n) (l' : List α') (l : List α) (h : L2 Rα l' l) :
    L2 Rα (l'.drop n') (l.drop n) := by
  subst hn
  induction h generalizing n' with
  | nil => simp; exact .nil
  | cons ha hr ih => cases n' with
    | zero => exact .cons ha hr
    | succ n => exact ih n
theorem List.dropLast (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα l'.dropLast l.dropLast := by
  rw [_root_.List.dropLast_eq_take, _root_.List.dropLast_eq_take, h.length]
  exact List.take _ _ _ rfl _ _ h
theorem List.takeWhile (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα (l'.takeWhile f') (l.takeWhile f) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    simp only [_root_.List.takeWhile, hf _ _ ha]
    split
    · exact .cons ha ih
    · exact .nil
theorem List.dropWhile (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα (l'.dropWhile f') (l.dropWhile f) := by
  induction h with
  | nil => exact .nil
  | cons ha hr ih =>
    simp only [_root_.List.dropWhile, hf _ _ ha]
    split
    · exact ih
    · exact .cons ha hr
theorem List.map (f' : α' → β') (f : α → β) (hf : ∀ x' x, Rα x' x → Rβ (f' x') (f x)) (l' : List α')
    (l : List α) (h : L2 Rα l' l) : L2 Rβ (l'.map f') (l.map f) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (hf _ _ ha) ih
theorem List.filter (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : L2 Rα (l'.filter f') (l.filter f) := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
    simp only [_root_.List.filter, hf _ _ ha]
    split
    · exact .cons ha ih
    · exact ih
theorem List.filterMap (f' : α' → Option β') (f : α → Option β)
    (hf : ∀ x' x, Rα x' x → O2 Rβ (f' x') (f x)) (l' : List α')
    (l : List α) (h : L2 Rα l' l) : L2 Rβ (l'.filterMap f') (l.filterMap f) := by
  induction h with
  | nil => exact .nil
  | @cons a' a _ _ ha _ ih =>
    simp only [_root_.List.filterMap]
    have := hf _ _ ha
    generalize f' a' = x' at this; generalize f a = x at this
    cases this with
    | none => exact ih
    | some h => exact .cons h ih
theorem List.flatten (l' : List (List α')) (l : List (List α)) (h : L2 (L2 Rα) l' l) :
    L2 Rα l'.flatten l.flatten := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact ha.append ih
theorem List.flatMap (f' : α' → List β') (f : α → List β)
    (hf : ∀ x' x, Rα x' x → L2 Rβ (f' x') (f x)) (l' : List α')
    (l : List α) (h : L2 Rα l' l) : L2 Rβ (l'.flatMap f') (l.flatMap f) := by
  rw [_root_.List.flatMap_def, _root_.List.flatMap_def]
  exact List.flatten _ _ _ (List.map _ _ _ _ hf _ _ h)
theorem List.find? (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : O2 Rα (l'.find? f') (l.find? f) := by
  induction h with
  | nil => exact .none
  | cons ha _ ih =>
    simp only [_root_.List.find?, hf _ _ ha]
    split
    · exact .some ha
    · exact ih
theorem List.findSome? (f' : α' → Option β') (f : α → Option β)
    (hf : ∀ x' x, Rα x' x → O2 Rβ (f' x') (f x)) (l' : List α')
    (l : List α) (h : L2 Rα l' l) : O2 Rβ (l'.findSome? f') (l.findSome? f) := by
  induction h with
  | nil => exact .none
  | @cons a' a _ _ ha _ ih =>
    simp only [_root_.List.findSome?]
    have := hf _ _ ha
    generalize f' a' = x' at this; generalize f a = x at this
    cases this with
    | none => exact ih
    | some h => exact .some h
theorem List.any (l' : List α') (l : List α) (h : L2 Rα l' l) (f' : α' → Bool) (f : α → Bool)
    (hf : ∀ x' x, Rα x' x → f' x' = f x) : l'.any f' = l.any f := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [_root_.List.any_cons, hf _ _ ha, ih]
theorem List.all (l' : List α') (l : List α) (h : L2 Rα l' l) (f' : α' → Bool) (f : α → Bool)
    (hf : ∀ x' x, Rα x' x → f' x' = f x) : l'.all f' = l.all f := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [_root_.List.all_cons, hf _ _ ha, ih]
theorem List.foldl (f' : α' → β' → α') (f : α → β → α)
    (hf : ∀ a' a, Rα a' a → ∀ b' b, Rβ b' b → Rα (f' a' b') (f a b)) (i' : α') (i : α) (hi : Rα i' i)
    (l' : List β') (l : List β) (h : L2 Rβ l' l) : Rα (l'.foldl f' i') (l.foldl f i) := by
  induction h generalizing i' i with
  | nil => exact hi
  | cons hb _ ih => exact ih _ _ (hf _ _ hi _ _ hb)
theorem List.foldr (f' : α' → β' → β') (f : α → β → β)
    (hf : ∀ a' a, Rα a' a → ∀ b' b, Rβ b' b → Rβ (f' a' b') (f a b)) (i' : β') (i : β) (hi : Rβ i' i)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : Rβ (l'.foldr f' i') (l.foldr f i) := by
  induction h with
  | nil => exact hi
  | cons hb _ ih => exact hf _ _ hb _ _ ih
theorem List.elem (i' : BEq α') (i : BEq α) (hi : B2 Rα i' i) (a' : α') (a : α) (ha : Rα a' a)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : @List.elem _ i' a' l' = @List.elem _ i a l := by
  induction h with
  | nil => rfl
  | cons hb _ ih =>
    simp only [_root_.List.elem]
    rw [show (_ == _) = (_ == _) from hi _ _ ha _ _ hb, ih]
theorem List.contains (i' : BEq α') (i : BEq α) (hi : B2 Rα i' i) (l' : List α') (l : List α)
    (h : L2 Rα l' l) (a' : α') (a : α) (ha : Rα a' a) :
    @List.contains _ i' l' a' = @List.contains _ i l a := List.elem _ _ _ hi _ _ ha _ _ h
theorem List.lookup (i' : BEq α') (i : BEq α) (hi : B2 Rα i' i) (a' : α') (a : α) (ha : Rα a' a)
    (l' : List (α' × β')) (l : List (α × β)) (h : L2 (P2 Rα Rβ) l' l) :
    O2 Rβ (@List.lookup _ _ i' a' l') (@List.lookup _ _ i a l) := by
  induction h with
  | nil => exact .none
  | @cons p' p _ _ hb _ ih =>
    simp only [_root_.List.lookup]
    rw [show (_ == _) = (_ == _) from hi _ _ ha _ _ hb.1]
    split
    · exact .some hb.2
    · exact ih
theorem List.zipIdx (l' : List α') (l : List α) (h : L2 Rα l' l) (n' n : Nat) (hn : n' = n) :
    L2 (P2 Rα Eq) (l'.zipIdx n') (l.zipIdx n) := by
  subst hn
  induction h generalizing n' with
  | nil => exact .nil
  | cons ha _ ih => exact .cons ⟨ha, rfl⟩ (ih _)
theorem List.zip (l' : List α') (l : List α) (h : L2 Rα l' l) (m' : List β') (m : List β) (g : L2 Rβ m' m) :
    L2 (P2 Rα Rβ) (l'.zip m') (l.zip m) := by
  induction h generalizing m' m with
  | nil => simp; exact .nil
  | cons ha _ ih => cases g with
    | nil => simp; exact .nil
    | cons hb hr => exact .cons ⟨ha, hb⟩ (ih _ _ hr)
theorem List.getD (l' : List α') (l : List α) (h : L2 Rα l' l) (n' n : Nat) (hn : n' = n) (d' : α') (d : α)
    (hd : Rα d' d) : Rα (l'.getD n' d') (l.getD n d) := by
  subst hn; exact Option.getD _ _ _ (h.get _) _ _ hd
theorem List.idxOf (i' : BEq α') (i : BEq α) (hi : B2 Rα i' i) (a' : α') (a : α) (ha : Rα a' a)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : @List.idxOf _ i' a' l' = @List.idxOf _ i a l := by
  induction h with
  | nil => rfl
  | cons hb _ ih =>
    rw [_root_.List.idxOf_cons, _root_.List.idxOf_cons, ih,
      show (_ == _) = (_ == _) from hi _ _ hb _ _ ha]
theorem List.findIdx? (f' : α' → Bool) (f : α → Bool) (hf : ∀ x' x, Rα x' x → f' x' = f x)
    (l' : List α') (l : List α) (h : L2 Rα l' l) : l'.findIdx? f' = l.findIdx? f := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [_root_.List.findIdx?_cons, hf _ _ ha, ih]
theorem List.eraseIdx (l' : List α') (l : List α) (h : L2 Rα l' l) (n' n : Nat) (hn : n' = n) :
    L2 Rα (l'.eraseIdx n') (l.eraseIdx n) := by
  subst hn
  induction h generalizing n' with
  | nil => exact .nil
  | cons ha hr ih => cases n' with
    | zero => exact hr
    | succ n => exact .cons ha (ih _)
theorem List.eraseDups (i' : BEq α') (i : BEq α) (hi : B2 Rα i' i) (l' : List α') (l : List α)
    (h : L2 Rα l' l) : L2 Rα (@List.eraseDups _ i' l') (@List.eraseDups _ i l) := by
  have loop : ∀ (l' : List α') (l : List α), L2 Rα l' l → ∀ (r' : List α') (r : List α), L2 Rα r' r →
      L2 Rα (@List.eraseDupsBy.loop _ (@_root_.BEq.beq _ i') l' r') (@List.eraseDupsBy.loop _ (@_root_.BEq.beq _ i) l r) := by
    intro l' l h
    induction h with
    | nil => intro r' r hr; exact hr.reverse
    | @cons a' a _ _ ha _ ih =>
      intro r' r hr
      simp only [_root_.List.eraseDupsBy.loop]
      rw [show r'.any (fun x => @_root_.BEq.beq _ i' a' x) = r.any (fun x => @_root_.BEq.beq _ i a x) from
        List.any _ _ _ hr _ _ (fun _ _ hx => hi _ _ ha _ _ hx)]
      cases r.any (fun x => @_root_.BEq.beq _ i a x) <;> dsimp only
      rotate_left
      · exact ih _ _ hr
      · exact ih _ _ (.cons ha hr)
  exact loop _ _ h _ _ .nil
theorem Membership.mem_list (hinj : ∀ x' x, Rα x' x → ∀ y' y, Rα y' y → (x' = y' ↔ x = y))
    (l' : List α') (l : List α) (h : L2 Rα l' l) (a' : α') (a : α) (ha : Rα a' a) : a' ∈ l' ↔ a ∈ l := by
  induction h with
  | nil => simp
  | cons hb _ ih => rw [_root_.List.mem_cons, _root_.List.mem_cons, ih, hinj _ _ ha _ _ hb]
end

/-! ## Results -/

section
variable {ε α' α : Type} (Rα : α' → α → Prop) {β' β : Type} (Rβ : β' → β → Prop)
theorem E2.bind {m' : Except ε α'} {m : Except ε α} (h : E2 Rα m' m) {f' : α' → Except ε β'}
    {f : α → Except ε β} (hf : ∀ x' x, Rα x' x → E2 Rβ (f' x') (f x)) : E2 Rβ (m'.bind f') (m.bind f) := by
  cases h with
  | error => exact .error
  | ok h => exact hf _ _ h

theorem stateFoldrM {ε S' S α' α β' β : Type} {RS : S' → S → Prop} {Rα : α' → α → Prop} {Rβ : β' → β → Prop}
    {f' : α' → β' → StateT S' (Except ε) β'} {f : α → β → StateT S (Except ε) β}
    (hf : ∀ a' a, Rα a' a → ∀ b' b, Rβ b' b → ∀ s' s, RS s' s → E2 (P2 Rβ RS) (f' a' b' s') (f a b s))
    {i' : β'} {i : β} (hi : Rβ i' i) {l' : _root_.List α'} {l : _root_.List α} (h : L2 Rα l' l) :
    ∀ s' s, RS s' s → E2 (P2 Rβ RS) (l'.foldrM f' i' s') (l.foldrM f i s) := by
  induction h with
  | nil => intro s' s hs; exact .ok ⟨hi, hs⟩
  | cons ha _ ih =>
    intro s' s hs
    simp only [_root_.List.foldrM_cons]
    exact E2.bind _ _ (ih s' s hs) fun x' x hx => hf _ _ ha _ _ hx.1 _ _ hx.2

theorem stateFilterMapM {ε S' S α' α β' β : Type} {RS : S' → S → Prop} {Rα : α' → α → Prop} {Rβ : β' → β → Prop}
    {f' : α' → StateT S' (Except ε) (Option β')} {f : α → StateT S (Except ε) (Option β)}
    (hf : ∀ a' a, Rα a' a → ∀ s' s, RS s' s → E2 (P2 (O2 Rβ) RS) (f' a' s') (f a s))
    {l' : _root_.List α'} {l : _root_.List α} (h : L2 Rα l' l) :
    ∀ s' s, RS s' s → E2 (P2 (L2 Rβ) RS) (l'.filterMapM f' s') (l.filterMapM f s) := by
  induction h with
  | nil => intro s' s hs; exact .ok ⟨.nil, hs⟩
  | cons ha _ ih =>
    intro s' s hs
    simp only [_root_.List.filterMapM_cons]
    refine E2.bind _ _ (hf _ _ ha _ _ hs) fun x' x hx => ?_
    obtain ⟨x', s'⟩ := x'
    obtain ⟨x, s⟩ := x
    obtain ⟨h1, h2⟩ := hx
    dsimp only at h1 h2 ⊢
    cases h1 with
    | none => exact ih _ _ h2
    | some hb => exact E2.bind _ _ (ih _ _ h2) fun y' y hy => .ok ⟨.cons hb hy.1, hy.2⟩

theorem stateForIn {ε S' S α' α β : Type} {RS : S' → S → Prop} {Rα : α' → α → Prop}
    {f' : α' → β → StateT S' (Except ε) (ForInStep β)} {f : α → β → StateT S (Except ε) (ForInStep β)}
    (hf : ∀ a' a, Rα a' a → ∀ b' b, b' = b → ∀ s' s, RS s' s → E2 (P2 (fun x' x => x' = x) RS) (f' a' b' s') (f a b s))
    {i' : β} {i : β} (hi : i' = i) {l' : _root_.List α'} {l : _root_.List α} (h : L2 Rα l' l) :
    ∀ s' s, RS s' s → E2 (P2 (fun x' x => x' = x) RS) (forIn l' i' f' s') (forIn l i f s) := by
  subst hi
  induction h generalizing i' with
  | nil => intro s' s hs; exact .ok ⟨rfl, hs⟩
  | cons ha _ ih =>
    intro s' s hs
    simp only [_root_.List.forIn_cons]
    refine E2.bind _ _ (hf _ _ ha _ _ rfl _ _ hs) fun x' x hx => ?_
    obtain ⟨x', s'⟩ := x'
    obtain ⟨x, s⟩ := x
    obtain ⟨h1, h2⟩ := hx
    dsimp only at h1 h2 ⊢
    subst h1
    cases x' with
    | done b => exact .ok ⟨rfl, h2⟩
    | yield b => exact ih _ _ h2

theorem exceptForM {ε α' α : Type} {R : α' → α → Prop} {l' : _root_.List α'} {l : _root_.List α} (h : L2 R l' l)
    {f' : α' → Except ε PUnit} {f : α → Except ε PUnit} (hf : ∀ x' x, R x' x → f' x' = f x) :
    l'.forM f' = l.forM f := by
  induction h with
  | nil => rfl
  | cons ha _ ih => simp only [_root_.List.forM_eq_forM, _root_.List.forM_cons, hf _ _ ha] at ih ⊢; rw [ih]
end

end R

/-- Related options are equal when their originals are. -/
theorem O2.inj {α' α : Type} {R : α' → α → Prop}
    (h : ∀ x' x, R x' x → ∀ y' y, R y' y → (x' = y' ↔ x = y)) :
    ∀ x' x, O2 R x' x → ∀ y' y, O2 R y' y → (x' = y' ↔ x = y) := by
  intro x' x hx y' y hy
  cases hx <;> cases hy <;> simp
  rename_i hx _ _ hy; exact h _ _ hx _ _ hy

/-! ## Positions -/

/-- A range of the text with the new white space (sec-annex-d-core: spans). -/
def A.SvelteCore.Span (σ : Mv) (s : Span) : Span := ⟨σ.st s.start, σ.en s.stop⟩

theorem exceptError {α' α : Type} {R : α' → α → Prop} {ε : Type} {x' x : ε} (h : x' = x) :
    E2 R (Except.error x') (Except.error x) := by subst h; exact .error

theorem exceptOk {α' α : Type} {R : α' → α → Prop} {ε : Type} {x' : α'} {x : α} (h : R x' x) :
    E2 R (Except.ok (ε := ε) x') (Except.ok x) := .ok h

theorem eqInj {α : Type} (x' x : α) (h : x' = x) (y' y : α) (k : y' = y) : x' = y' ↔ x = y := by
  subst h k; exact Iff.rfl

theorem P2.inj {α' α β' β : Type} {R : α' → α → Prop} {Q : β' → β → Prop}
    (hR : ∀ x' x, R x' x → ∀ y' y, R y' y → (x' = y' ↔ x = y))
    (hQ : ∀ x' x, Q x' x → ∀ y' y, Q y' y → (x' = y' ↔ x = y)) (x' x) (h : P2 R Q x' x) (y' y)
    (k : P2 R Q y' y) : x' = y' ↔ x = y := by
  rw [Prod.ext_iff, Prod.ext_iff, hR _ _ h.1 _ _ k.1, hQ _ _ h.2 _ _ k.2]

theorem I.SvelteCore.Span (σ : Mv) (x' x : Span) (hx : x' = A.SvelteCore.Span σ x) (y' y : Span)
    (hy : y' = A.SvelteCore.Span σ y) : x' = y' ↔ x = y := by
  subst hx hy
  cases x; cases y
  simp only [A.SvelteCore.Span, Span.mk.injEq, σ.st_inj, σ.en_inj]

namespace R
theorem SvelteCore.Span.contains (σ : Mv) (a' a : Span) (ha : a' = A.SvelteCore.Span σ a) (b' b : Span)
    (hb : b' = A.SvelteCore.Span σ b) : a'.contains b' = a.contains b := by
  subst ha hb
  simp only [_root_.SvelteCore.Span.contains, A.SvelteCore.Span, σ.st_le_iff, σ.en_le_iff]
theorem SvelteCore.Span.precedes (σ : Mv) (a' a : Span) (ha : a' = A.SvelteCore.Span σ a) (b' b : Span)
    (hb : b' = A.SvelteCore.Span σ b) : a'.precedes b' = a.precedes b := by
  subst ha hb
  simp only [_root_.SvelteCore.Span.precedes, A.SvelteCore.Span, σ.en_le_st_iff]
theorem SvelteCore.instBEqSpan (σ : Mv) :
    B2 (fun x' x => x' = A.SvelteCore.Span σ x) instBEqSpan instBEqSpan := by
  intro x' x hx y' y hy
  have e : ∀ a b : Span, (a == b) = decide (a = b) := by
    intro a b; cases a; cases b
    simp [_root_.BEq.beq, SvelteCore.instBEqSpan.beq]
  show (x' == y') = (x == y)
  rw [e, e]
  exact Decidable.decide _ _ (I.SvelteCore.Span σ _ _ hx _ _ hy) _ _ trivial
end R

end SvelteStatic.Pkg00Front16
