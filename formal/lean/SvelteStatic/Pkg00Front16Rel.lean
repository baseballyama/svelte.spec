/-
  Annex D.5 (SvelteStatic), work package 00-front-16: moving the positions of a component
  (notation.tests.whitespace-insignificant).

  Two components that differ only in the white space that `_` and `__` match have the same constructs
  at different positions. `Mv` is such a change of positions: white space is put in at some positions
  of a text, so the start of a construct that stands at the position `p` moves to `st p` (after the
  white space at `p`) and the end of a construct that ends at `p` moves to `en p` (before it).
  This file has the relations between the values that a function gives for the moved and for the
  original positions, and their facts for the functions of the Lean core library.
-/
import SvelteCore

namespace SvelteStatic.Pkg00Front16

open SvelteCore

/-- White space put into a text (sec-white-space-syntax, notation.tests.whitespace-insignificant):
    `en p` is the new position of the end of what ended at `p`, `st p` that of the start of what
    started at `p`; between the two is the new white space. Nothing is put in at the start of the text. -/
structure Mv where
  st : Nat → Nat
  en : Nat → Nat
  en_le : ∀ p, en p ≤ st p
  en_succ : ∀ p, en (p + 1) = st p + 1
  zero : st 0 = 0

namespace Mv
variable (σ : Mv)

theorem st_lt (p : Nat) : σ.st p < σ.en (p + 1) := by rw [σ.en_succ]; omega

theorem st_lt_en {a b : Nat} (h : a < b) : σ.st a < σ.en b := by
  induction b with
  | zero => omega
  | succ b ih =>
    have h1 := σ.st_lt b
    have h2 := σ.en_le b
    by_cases hab : a = b
    · subst hab; exact h1
    · have := ih (by omega); omega

theorem st_lt_en_iff {a b : Nat} : σ.st a < σ.en b ↔ a < b := by
  constructor
  · intro h
    by_cases hab : a < b
    · exact hab
    · exfalso
      have h1 := σ.en_le b
      by_cases e : a = b
      · subst e; omega
      · have h2 := σ.st_lt_en (a := b) (b := a) (by omega)
        have h3 := σ.en_le a
        omega
  · exact σ.st_lt_en

theorem st_le_iff {a b : Nat} : σ.st a ≤ σ.st b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have := σ.st_lt_en (a := b) (b := a) (by omega)
      have := σ.en_le a
      omega
  · intro h
    by_cases e : a = b
    · subst e; exact Nat.le_refl _
    · have := σ.st_lt_en (a := a) (b := b) (by omega)
      have := σ.en_le b
      omega

theorem en_le_iff {a b : Nat} : σ.en a ≤ σ.en b ↔ a ≤ b := by
  constructor
  · intro h
    by_cases hab : a ≤ b
    · exact hab
    · have := σ.st_lt_en (a := b) (b := a) (by omega)
      have := σ.en_le b
      omega
  · intro h
    by_cases e : a = b
    · subst e; exact Nat.le_refl _
    · have := σ.st_lt_en (a := a) (b := b) (by omega)
      have := σ.en_le a
      omega

theorem st_lt_iff {a b : Nat} : σ.st a < σ.st b ↔ a < b := by
  have := σ.st_le_iff (a := b) (b := a); omega

theorem st_inj {a b : Nat} : σ.st a = σ.st b ↔ a = b := by
  have := σ.st_le_iff (a := a) (b := b); have := σ.st_le_iff (a := b) (b := a); omega

theorem en_inj {a b : Nat} : σ.en a = σ.en b ↔ a = b := by
  have := σ.en_le_iff (a := a) (b := b); have := σ.en_le_iff (a := b) (b := a); omega

/-- "Ends at or before the start" is kept (sec-scriptignorecomment step 1). -/
theorem en_le_st_iff {a b : Nat} : σ.en a ≤ σ.st b ↔ a ≤ b := by
  have := σ.st_lt_en_iff (a := b) (b := a); omega

theorem en_zero : σ.en 0 = 0 := by have := σ.en_le 0; have := σ.zero; omega

/-- The positions grow by at least what was between them (sec-annex-d-core: spans). -/
theorem length_le (a b : Nat) : b - a ≤ σ.en b - σ.st a := by
  have key : ∀ n, n + 1 ≤ σ.en (a + n + 1) - σ.st a ∧ σ.st a ≤ σ.en (a + n + 1) := by
    intro n
    induction n with
    | zero => have := σ.st_lt a; simp only [Nat.add_zero]; omega
    | succ n ih =>
      have h1 := σ.st_lt (a + n + 1); have h2 := σ.en_le (a + n + 1)
      have e : a + (n + 1) + 1 = a + n + 1 + 1 := by omega
      rw [e]; omega
  by_cases h : a < b
  · have := key (b - a - 1)
    have e : a + (b - a - 1) + 1 = b := by omega
    rw [e] at this; omega
  · omega

end Mv

/-! ## Relations -/

/-- Two lists related item by item. -/
inductive L2 {α' α : Type} (R : α' → α → Prop) : List α' → List α → Prop
  | nil : L2 R [] []
  | cons {a' a l' l} : R a' a → L2 R l' l → L2 R (a' :: l') (a :: l)

/-- Two options related by their values. -/
inductive O2 {α' α : Type} (R : α' → α → Prop) : Option α' → Option α → Prop
  | none : O2 R none none
  | some {a' a} : R a' a → O2 R (some a') (some a)

/-- Two results related by their values, with the same error. -/
inductive E2 {ε α' α : Type} (R : α' → α → Prop) : Except ε α' → Except ε α → Prop
  | error {e} : E2 R (.error e) (.error e)
  | ok {a' a} : R a' a → E2 R (.ok a') (.ok a)

/-- Two pairs related by their parts. -/
def P2 {α' α β' β : Type} (R : α' → α → Prop) (Q : β' → β → Prop) (p' : α' × β') (p : α × β) :
    Prop := R p'.1 p.1 ∧ Q p'.2 p.2

/-- Two Boolean equalities that answer the same on related values. -/
def B2 {α' α : Type} (R : α' → α → Prop) (b' : BEq α') (b : BEq α) : Prop :=
  ∀ x' x, R x' x → ∀ y' y, R y' y → (b'.beq x' y') = (b.beq x y)

section
variable {α' α β' β : Type} {R : α' → α → Prop} {Q : β' → β → Prop}

theorem L2.rfl' {S : α → α → Prop} (h : ∀ x, S x x) : ∀ l, L2 S l l
  | [] => .nil
  | a :: l => .cons (h a) (L2.rfl' h l)
theorem O2.rfl' {S : α → α → Prop} (h : ∀ x, S x x) : ∀ l, O2 S l l
  | Option.none => .none
  | Option.some a => .some (h a)
theorem E2.rfl' {ε : Type} {S : α → α → Prop} (h : ∀ x, S x x) : ∀ l : Except ε α, E2 S l l
  | .error _ => .error
  | .ok a => .ok (h a)
theorem P2.fst {R : α' → α → Prop} {Q : β' → β → Prop} {p' p} (h : P2 R Q p' p) : R p'.1 p.1 := h.1
theorem P2.snd {R : α' → α → Prop} {Q : β' → β → Prop} {p' p} (h : P2 R Q p' p) : Q p'.2 p.2 := h.2

theorem P2.rfl' {S : α → α → Prop} {T : β → β → Prop} (h : ∀ x, S x x) (g : ∀ x, T x x) (p) : P2 S T p p :=
  ⟨h _, g _⟩

theorem L2.toEq {S : α → α → Prop} (h : ∀ x' x, S x' x → x' = x) {l' l} (hl : L2 S l' l) : l' = l := by
  induction hl with
  | nil => rfl
  | cons ha _ ih => rw [h _ _ ha, ih]
theorem O2.toEq {S : α → α → Prop} (h : ∀ x' x, S x' x → x' = x) {l' l} (hl : O2 S l' l) : l' = l := by
  cases hl with
  | none => rfl
  | some ha => rw [h _ _ ha]
theorem E2.toEq {ε : Type} {S : α → α → Prop} (h : ∀ x' x, S x' x → x' = x) {l' l : Except ε α}
    (hl : E2 S l' l) : l' = l := by
  cases hl with
  | error => rfl
  | ok ha => rw [h _ _ ha]
theorem P2.toEq {S : α → α → Prop} {T : β → β → Prop} (h : ∀ x' x, S x' x → x' = x)
    (g : ∀ x' x, T x' x → x' = x) {p' p} (hp : P2 S T p' p) : p' = p :=
  Prod.ext (h _ _ hp.1) (g _ _ hp.2)

theorem L2.ofMap {S : α → α → Prop} {f : α → α} (h : ∀ x, S (f x) x) : ∀ l, L2 S (l.map f) l
  | [] => .nil
  | a :: l => .cons (h a) (L2.ofMap h l)
theorem O2.ofMap {S : α → α → Prop} {f : α → α} (h : ∀ x, S (f x) x) : ∀ l, O2 S (l.map f) l
  | Option.none => .none
  | Option.some a => .some (h a)
theorem L2.toMap {S : α → α → Prop} {f : α → α} (h : ∀ x' x, S x' x → x' = f x) {l' l}
    (hl : L2 S l' l) : l' = l.map f := by
  induction hl with
  | nil => rfl
  | cons ha _ ih => simp only [List.map_cons, h _ _ ha, ih]
theorem O2.toMap {S : α → α → Prop} {f : α → α} (h : ∀ x' x, S x' x → x' = f x) {l' l}
    (hl : O2 S l' l) : l' = l.map f := by
  cases hl with
  | none => rfl
  | some ha => simp only [Option.map_some, h _ _ ha]

theorem L2.ofEq {S : α → α → Prop} (h : ∀ x, S x x) {l' l} (e : l' = l) : L2 S l' l := e ▸ L2.rfl' h _
theorem O2.ofEq {S : α → α → Prop} (h : ∀ x, S x x) {l' l} (e : l' = l) : O2 S l' l := e ▸ O2.rfl' h _
theorem E2.ofEq {ε : Type} {S : α → α → Prop} (h : ∀ x, S x x) {l' l : Except ε α} (e : l' = l) :
    E2 S l' l := e ▸ E2.rfl' h _
theorem P2.ofEq {S : α → α → Prop} {T : β → β → Prop} (h : ∀ x, S x x) (g : ∀ x, T x x) {p' p}
    (e : p' = p) : P2 S T p' p := e ▸ P2.rfl' h g _
theorem B2.ofEq {S : α → α → Prop} (h : ∀ x' x, S x' x → x' = x) {p' p : BEq α}
    (e : p' = p) : B2 S p' p := by
  subst e; intro x' x hx y' y hy; rw [h _ _ hx, h _ _ hy]
theorem O2.mono {S : α' → α → Prop} (hs : ∀ a' a, R a' a → S a' a) {l' l} (h : O2 R l' l) : O2 S l' l := by
  cases h with
  | none => exact .none
  | some h => exact .some (hs _ _ h)
theorem P2.mono {S : α' → α → Prop} {T : β' → β → Prop} (hs : ∀ a' a, R a' a → S a' a)
    (ht : ∀ a' a, Q a' a → T a' a) {l' l} (h : P2 R Q l' l) : P2 S T l' l := ⟨hs _ _ h.1, ht _ _ h.2⟩

theorem L2.append {l' l m' m} (h : L2 R l' l) (g : L2 R m' m) : L2 R (l' ++ m') (l ++ m) := by
  induction h with
  | nil => exact g
  | cons ha _ ih => exact .cons ha ih
theorem L2.length {l' l} (h : L2 R l' l) : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
theorem L2.reverse {l' l} (h : L2 R l' l) : L2 R l'.reverse l.reverse := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => simpa using ih.append (.cons ha .nil)
theorem L2.get {l' l} (h : L2 R l' l) (i : Nat) : O2 R l'[i]? l[i]? := by
  induction h generalizing i with
  | nil => exact .none
  | cons ha _ ih => cases i with
    | zero => exact .some ha
    | succ i => simpa using ih i
theorem L2.mono {S : α' → α → Prop} (hs : ∀ a' a, R a' a → S a' a) {l' l} (h : L2 R l' l) : L2 S l' l := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih => exact .cons (hs _ _ ha) ih
theorem L2.mem {l' l} (h : L2 R l' l) {a'} (ha : a' ∈ l') : ∃ a ∈ l, R a' a := by
  induction h with
  | nil => cases ha
  | cons hb _ ih =>
    cases ha with
    | head => exact ⟨_, .head _, hb⟩
    | tail _ h => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, .tail _ h1, h2⟩
theorem L2.mem' {l' l} (h : L2 R l' l) {a} (ha : a ∈ l) : ∃ a' ∈ l', R a' a := by
  induction h with
  | nil => cases ha
  | cons hb _ ih =>
    cases ha with
    | head => exact ⟨_, .head _, hb⟩
    | tail _ h => obtain ⟨a, h1, h2⟩ := ih h; exact ⟨a, .tail _ h1, h2⟩
end

theorem L2.nilIff {α' α : Type} {R : α' → α → Prop} {l' : List α'} {l : List α} (h : L2 R l' l) :
    l' = [] ↔ l = [] := by
  cases h <;> simp

end SvelteStatic.Pkg00Front16
