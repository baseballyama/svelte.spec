/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: the specificity of selectors (Selectors
  Level 4, CSS Nesting) and what ScopeComplexSelector does to it (css.scope.specificity,
  css.scope.specificity-nested, css.scope.specificity-is, css.scope.where,
  css.global.nested-rules). This module has the definitions and the central theorem `scope_gain`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullSheet

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-! ## Specificity -/

/-- A specificity (A,B,C) of Selectors Level 4 (sec-normative-references-css). -/
structure Spc where
  a : Nat
  b : Nat
  c : Nat
deriving Repr, DecidableEq, Inhabited, Lean.ToJson

/-- (0,0,0) (sec-normative-references-css). -/
def Spc.zero : Spc := ⟨0, 0, 0⟩

/-- The sum of the specificities of the parts of a selector (sec-normative-references-css). -/
def Spc.add (x y : Spc) : Spc := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩

/-- Specificities are compared component by component, A first (sec-normative-references-css). -/
def Spc.le (x y : Spc) : Prop :=
  x.a < y.a ∨ (x.a = y.a ∧ (x.b < y.b ∨ (x.b = y.b ∧ x.c ≤ y.c)))

instance (x y : Spc) : Decidable (x.le y) := by unfold Spc.le; infer_instance

/-- The larger of two specificities (sec-normative-references-css). -/
def Spc.max (x y : Spc) : Spc := if x.le y then y else x

/-- `k` times (0,1,0), the specificity of `k` class selectors (css.scope.specificity). -/
def Spc.cls (k : Nat) : Spc := ⟨0, k, 0⟩

/-- What a pseudo-class selector named `n` contributes by itself, and whether the most specific
    of its arguments is added (Selectors Level 4, "Calculating a selector's specificity"):
    `:is`, `:not` and `:has` count as their most specific argument; `:where` as nothing;
    `:nth-child`, `:nth-last-child`, `:host` and `:host-context` as a pseudo-class and their
    argument; the four pseudo-elements that may be written with one colon as a type selector;
    every other pseudo-class as a class selector. `:global(...)` is not CSS: it counts as its
    argument, since it is read as if `:global(` and `)` were absent, and a bare `:global` as
    nothing (css.global.fn, sec-scopecomplexselector). -/
def pcKind (n : String) : Spc × Bool :=
  if n == "global" || n == "is" || n == "not" || n == "has" then (.zero, true)
  else if n == "where" then (.zero, false)
  else
    let l := lower n
    if l == "is" || l == "not" || l == "has" then (.zero, true)
    else if l == "where" then (.zero, false)
    else if l == "nth-child" || l == "nth-last-child" || l == "host" || l == "host-context" then
      (⟨0, 1, 0⟩, true)
    else if l == "before" || l == "after" || l == "first-line" || l == "first-letter" then
      (⟨0, 0, 1⟩, false)
    else (⟨0, 1, 0⟩, false)

/-- What a pseudo-element selector named `n` contributes by itself, and whether the most specific
    of its arguments is added: a type selector; `::slotted(...)`, `::cue(...)` and
    `::cue-region(...)` add their argument (sec-normative-references-css). -/
def peKind (n : String) : Spc × Bool :=
  let l := lower n
  (⟨0, 0, 1⟩, l == "slotted" || l == "cue" || l == "cue-region")

mutual

/-- The specificity of a simple selector (Selectors Level 4). `P` is the specificity of the
    nesting selector `&`, that of the most specific complex selector of the parent rule (CSS
    Nesting; zero without a parent rule); the complex selectors in pseudo-class arguments whose id
    is in `D` are left out (the unused ones that the effective style sheet removes,
    sec-effective-style-sheet). `scope` is the class selector `.S` (sec-effective-selector). -/
def sS (P : Spc) (D : List Nat) : Simple → Spc
  | .nest => P
  | .type n _ => if n == "*" then .zero else ⟨0, 0, 1⟩
  | .id _ => ⟨1, 0, 0⟩
  | .cls _ => ⟨0, 1, 0⟩
  | .attr _ _ _ _ => ⟨0, 1, 0⟩
  | .pc n none => (pcKind n).1
  | .pc n (some a) => (pcKind n).1.add (if (pcKind n).2 then sList P D a else .zero)
  | .pe n none => (peKind n).1
  | .pe n (some a) => (peKind n).1.add (if (peKind n).2 then sList P D a else .zero)
  | .nth _ => .zero
  | .pct _ => .zero
  | .scope => ⟨0, 1, 0⟩

/-- The specificity of the most specific complex selector of a list
    (sec-normative-references-css). -/
def sList (P : Spc) (D : List Nat) : List Cx → Spc
  | [] => .zero
  | ⟨i, rels⟩ :: cs => if D.contains i then sList P D cs else (sRels P D rels).max (sList P D cs)

/-- The specificity of the relative selectors of a complex selector: the sum of those of its
    simple selectors (sec-normative-references-css). -/
def sRels (P : Spc) (D : List Nat) : List Rel → Spc
  | [] => .zero
  | ⟨_, _, sels⟩ :: rs => (sSels P D sels).add (sRels P D rs)

/-- The specificity of a compound selector (sec-normative-references-css). -/
def sSels (P : Spc) (D : List Nat) : List Simple → Spc
  | [] => .zero
  | s :: ss => (sS P D s).add (sSels P D ss)

end

/-! ## Counting the class selector `.S` -/

mutual

/-- How many times the class selector `.S` counts in the specificity of a simple selector: once
    for `.S` itself; for a pseudo-class that counts as its most specific argument, the largest
    number in one of its arguments; never inside `:where(...)` (css.scope.specificity,
    css.scope.specificity-is, css.scope.where). -/
def bS (D : List Nat) : Simple → Nat
  | .scope => 1
  | .pc n (some a) => if (pcKind n).2 then bList D a else 0
  | .pe n (some a) => if (peKind n).2 then bList D a else 0
  | _ => 0

/-- `bS` for a list of complex selectors: the largest number (css.scope.specificity-is). -/
def bList (D : List Nat) : List Cx → Nat
  | [] => 0
  | ⟨i, rels⟩ :: cs => if D.contains i then bList D cs else Nat.max (bRels D rels) (bList D cs)

/-- `bS` for relative selectors: the sum (css.scope.specificity). -/
def bRels (D : List Nat) : List Rel → Nat
  | [] => 0
  | ⟨_, _, sels⟩ :: rs => bSels D sels + bRels D rs

/-- `bS` for a compound selector: the sum (css.scope.specificity). -/
def bSels (D : List Nat) : List Simple → Nat
  | [] => 0
  | s :: ss => bS D s + bSels D ss

end

/-- Every complex selector of the list is left out (sec-effective-style-sheet). -/
def allOut (D : List Nat) : List Cx → Bool
  | [] => true
  | ⟨i, _⟩ :: cs => D.contains i && allOut D cs

mutual

/-- `.S` counts equally often in every argument of each pseudo-class of the selector that counts
    as its most specific argument, at any depth: then it does not matter which argument is the
    most specific one (css.scope.specificity-is). -/
def uS (D : List Nat) : Simple → Bool
  | .pc n (some a) => if (pcKind n).2 then uList D a else true
  | .pe n (some a) => if (peKind n).2 then uList D a else true
  | _ => true

/-- `uS` for a list of complex selectors: all count `.S` equally often
    (css.scope.specificity-is). -/
def uList (D : List Nat) : List Cx → Bool
  | [] => true
  | ⟨i, rels⟩ :: cs =>
    if D.contains i then uList D cs
    else uRels D rels && uList D cs && (allOut D cs || bRels D rels == bList D cs)

/-- `uS` for relative selectors (css.scope.specificity-is). -/
def uRels (D : List Nat) : List Rel → Bool
  | [] => true
  | ⟨_, _, sels⟩ :: rs => uSels D sels && uRels D rs

/-- `uS` for a compound selector (css.scope.specificity-is). -/
def uSels (D : List Nat) : List Simple → Bool
  | [] => true
  | s :: ss => uS D s && uSels D ss

end

/-! ## Nesting selectors -/

mutual

/-- The simple selector contains a nesting selector, at any depth, outside of the arguments left
    out (`Simple.hasNest` with `D`; css.analysis.nesting). -/
def nS (D : List Nat) : Simple → Bool
  | .nest => true
  | .pc _ (some a) => nList D a
  | .pe _ (some a) => nList D a
  | _ => false

/-- `nS` for a list of complex selectors (css.analysis.nesting). -/
def nList (D : List Nat) : List Cx → Bool
  | [] => false
  | ⟨i, rels⟩ :: cs => if D.contains i then nList D cs else nRels D rels || nList D cs

/-- `nS` for relative selectors (css.analysis.nesting). -/
def nRels (D : List Nat) : List Rel → Bool
  | [] => false
  | ⟨_, _, sels⟩ :: rs => nSels D sels || nRels D rs

/-- `nS` for a compound selector (css.analysis.nesting). -/
def nSels (D : List Nat) : List Simple → Bool
  | [] => false
  | s :: ss => nS D s || nSels D ss

end

/-! ## Selectors as written -/

/-- In a nested rule, a relative selector without a combinator that begins with a bare `:global`
    refers to the parent rule's elements: the bare `:global` is read as `&`
    (css.global.block-nested, step 2.a.iii of sec-scopecomplexselector). -/
def startsNest (hp : Bool) (r : Rel) : Bool := hp && r.comb.isNone && r.startsBlock

/-- The specificity of relative selectors as written, `hp` telling whether the rule is nested:
    `:global(...)` counts as its argument, and a bare `:global` as nothing, or as `&` where it
    refers to the parent rule (css.scope.specificity, css.global.block-nested). -/
def wRels (hp : Bool) (P : Spc) (D : List Nat) : List Rel → Spc
  | [] => .zero
  | r :: rs => ((if startsNest hp r then P else .zero).add (sSels P D r.sels)).add (wRels hp P D rs)

/-! ## Well-formed selectors -/

mutual

/-- What the syntax and the early errors guarantee for the selectors in the arguments of a simple
    selector: `.S` does not occur in them (the constructor `scope` is no source text), no complex
    selector in pseudo-class arguments begins with a bare `:global` (css.global-block.placement), and
    the complex selectors in the arguments of `:global(...)` are not empty
    (sec-style-sheet-abstract-syntax). They are not left out by `D`: only complex selectors in
    the arguments of `:is`, `:where`, `:has` and `:not` are removed as unused
    (sec-effective-style-sheet). -/
def wfS (D : List Nat) : Simple → Bool
  | .pc n (some a) =>
    if n == "is" || n == "where" || n == "has" || n == "not" then wfList D a
    else n != "global" || a.all (fun c => !c.rels.isEmpty && !D.contains c.id)
  | _ => true

/-- `wfS` for the complex selectors of pseudo-class arguments
    (sec-style-sheet-abstract-syntax, css.global-block.placement). -/
def wfList (D : List Nat) : List Cx → Bool
  | [] => true
  | ⟨_, rels⟩ :: cs =>
    bRels D rels == 0 && rels.all (fun r => !startsNest true r) && wfRels D rels && wfList D cs

/-- `wfS` for relative selectors (sec-style-sheet-abstract-syntax). -/
def wfRels (D : List Nat) : List Rel → Bool
  | [] => true
  | ⟨_, _, sels⟩ :: rs => wfSels D sels && wfRels D rs

/-- `wfS` for a compound selector (sec-style-sheet-abstract-syntax). -/
def wfSels (D : List Nat) : List Simple → Bool
  | [] => true
  | s :: ss => wfS D s && wfSels D ss

end

/-- A complex selector of a rule as the syntax and the early errors leave it: see `wfS`
    (sec-style-sheet-abstract-syntax, css.global-block.placement). -/
def wfCx (D : List Nat) (c : Cx) : Bool := bRels D c.rels == 0 && wfRels D c.rels

/-! ## Order and sums of specificities -/

theorem Spc.add_zero (x : Spc) : x.add .zero = x := rfl
theorem Spc.zero_add (x : Spc) : Spc.zero.add x = x := by simp [Spc.add, Spc.zero]
theorem Spc.add_assoc (x y z : Spc) : (x.add y).add z = x.add (y.add z) := by
  simp only [Spc.add, Spc.mk.injEq]; omega
theorem Spc.add_comm (x y : Spc) : x.add y = y.add x := by
  simp only [Spc.add, Spc.mk.injEq]; omega

theorem Spc.max_zero (x : Spc) : x.max .zero = x := by
  obtain ⟨a, b, c⟩ := x
  unfold Spc.max
  by_cases h : Spc.le ⟨a, b, c⟩ .zero
  · rw [ite_eq_left h]
    simp only [Spc.le, Spc.zero, Spc.mk.injEq] at h ⊢
    omega
  · rw [ite_eq_right h]

/-- `e` is between `w` and `w` plus `k` class selectors, and is exactly the latter if `u`
    (css.scope.specificity, css.scope.specificity-is). -/
def Gain (w e : Spc) (k : Nat) (u : Prop) : Prop :=
  w.le e ∧ e.le (w.add (.cls k)) ∧ (u → e = w.add (.cls k))

theorem Gain.refl (w : Spc) (u : Prop) : Gain w w 0 u := by
  refine ⟨?_, ?_, fun _ => ?_⟩ <;> simp [Spc.le, Spc.add, Spc.cls]

theorem Spc.le_add {x y x' y' : Spc} (h : x.le y) (h' : x'.le y') : (x.add x').le (y.add y') := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := x'
  obtain ⟨d, e, f⟩ := y
  obtain ⟨d', e', f'⟩ := y'
  simp only [Spc.le, Spc.add] at *
  omega

theorem Spc.cls_add (w w' : Spc) (k k' : Nat) :
    (w.add (.cls k)).add (w'.add (.cls k')) = (w.add w').add (.cls (k + k')) := by
  simp only [Spc.add, Spc.cls, Spc.mk.injEq]
  omega

theorem Gain.add {w e w' e' : Spc} {k k' : Nat} {u u' : Prop} (h : Gain w e k u)
    (h' : Gain w' e' k' u') : Gain (w.add w') (e.add e') (k + k') (u ∧ u') := by
  refine ⟨Spc.le_add h.1 h'.1, ?_, fun hu => ?_⟩
  · rw [← Spc.cls_add]; exact Spc.le_add h.2.1 h'.2.1
  · rw [← Spc.cls_add, h.2.2 hu.1, h'.2.2 hu.2]

theorem Spc.le_total (x y : Spc) : x.le y ∨ y.le x := by simp only [Spc.le]; omega

theorem Spc.le_refl (x : Spc) : x.le x := by simp [Spc.le]

theorem Spc.le_antisymm {x y : Spc} (h : x.le y) (h' : y.le x) : x = y := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  simp only [Spc.le, Spc.mk.injEq] at *
  omega

theorem Spc.le_trans {x y z : Spc} (h : x.le y) (h' : y.le z) : x.le z := by
  simp only [Spc.le] at *
  omega

theorem Spc.le_max_left (x y : Spc) : x.le (x.max y) := by
  unfold Spc.max
  split
  · assumption
  · exact Spc.le_refl _

theorem Spc.le_max_right (x y : Spc) : y.le (x.max y) := by
  unfold Spc.max
  split
  · exact Spc.le_refl _
  · rename_i h; exact (Spc.le_total x y).resolve_left h

theorem Spc.max_le {x y z : Spc} (h : x.le z) (h' : y.le z) : (x.max y).le z := by
  unfold Spc.max
  split <;> assumption

theorem Spc.cls_mono (w : Spc) {k m : Nat} (h : k ≤ m) : (w.add (.cls k)).le (w.add (.cls m)) := by
  simp only [Spc.le, Spc.add, Spc.cls]
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · right; simp [h]
  · right; simp

theorem Spc.max_cls (w w' : Spc) (k : Nat) :
    (w.add (.cls k)).max (w'.add (.cls k)) = (w.max w').add (.cls k) := by
  apply Spc.le_antisymm
  · exact Spc.max_le (Spc.le_add (Spc.le_max_left ..) (Spc.le_refl _))
      (Spc.le_add (Spc.le_max_right ..) (Spc.le_refl _))
  · unfold Spc.max
    split
    · exact Spc.le_max_right ..
    · exact Spc.le_max_left ..

theorem Gain.max {w e w' e' : Spc} {k k' : Nat} {u u' : Prop} (h : Gain w e k u)
    (h' : Gain w' e' k' u') : Gain (w.max w') (e.max e') (Nat.max k k') (u ∧ u' ∧ k = k') := by
  refine ⟨?_, ?_, ?_⟩
  · exact Spc.max_le (Spc.le_trans h.1 (Spc.le_max_left ..))
      (Spc.le_trans h'.1 (Spc.le_max_right ..))
  · refine Spc.max_le ?_ ?_
    · exact Spc.le_trans h.2.1 (Spc.le_trans (Spc.cls_mono _ (Nat.le_max_left ..))
        (Spc.le_add (Spc.le_max_left ..) (Spc.le_refl _)))
    · exact Spc.le_trans h'.2.1 (Spc.le_trans (Spc.cls_mono _ (Nat.le_max_right ..))
        (Spc.le_add (Spc.le_max_right ..) (Spc.le_refl _)))
  · rintro ⟨hu, hu', rfl⟩
    rw [h.2.2 hu, h'.2.2 hu', Spc.max_cls]
    congr 2
    exact (Nat.max_self k).symm

theorem Gain.mono {w e : Spc} {k : Nat} {u u' : Prop} (h : Gain w e k u) (hu : u' → u) :
    Gain w e k u' := ⟨h.1, h.2.1, fun x => h.2.2 (hu x)⟩

theorem Gain.eq_zero {w e : Spc} {u : Prop} (h : Gain w e 0 u) : e = w := by
  exact Spc.le_antisymm h.2.1 h.1

/-! ## The steps of ScopeComplexSelector on a measure

  The four measures above (`sS`, `bS`, `uS`, `nS`) are extended from simple selectors to compound
  and complex selectors with a commutative operation. The effect of the syntactic steps of
  ScopeComplexSelector on such a measure is proved once. -/

/-- A measure of simple selectors extended to a compound selector (sec-scopecomplexselector). -/
def fld {α : Type} (op : α → α → α) (e : α) (f : Simple → α) : List Simple → α
  | [] => e
  | s :: ss => op (f s) (fld op e f ss)

/-- `fld` for relative selectors (sec-scopecomplexselector). -/
def fldR {α : Type} (op : α → α → α) (e : α) (f : Simple → α) : List Rel → α
  | [] => e
  | r :: rs => op (fld op e f r.sels) (fldR op e f rs)

section Measure

variable {α : Type} (op : α → α → α) (e : α) (f : Simple → α)
  (assoc : ∀ x y z, op (op x y) z = op x (op y z)) (comm : ∀ x y, op x y = op y x)
  (idl : ∀ x, op e x = x)

include assoc idl in
theorem fld_append (l m : List Simple) : fld op e f (l ++ m) = op (fld op e f l) (fld op e f m) := by
  induction l with
  | nil => simp [fld, idl]
  | cons s ss ih => simp [fld, ih, assoc]

include assoc idl in
theorem fldR_append (l m : List Rel) :
    fldR op e f (l ++ m) = op (fldR op e f l) (fldR op e f m) := by
  induction l with
  | nil => simp [fldR, idl]
  | cons s ss ih => simp [fldR, ih, assoc]

include assoc comm idl in
theorem fldR_reverse (l : List Rel) : fldR op e f l.reverse = fldR op e f l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
    rw [List.reverse_cons, fldR_append op e f assoc idl, ih]
    simp only [fldR]
    rw [comm (fld op e f r.sels) e, idl, comm]

/-- Where `addScope` puts the scope requirement (step 2.c.iii of sec-scopecomplexselector). -/
theorem addScope_split (m : Simple) (sels : List Simple) :
    (rootHostOnly sels = true ∧ addScope m sels = sels) ∨
    (rootHostOnly sels = false ∧ ∃ A B, addScope m sels = A ++ m :: B ∧
      (sels = A ++ B ∨ sels = A ++ .type "*" none :: B)) := by
  unfold addScope
  split
  · rename_i s i hl
    have hmem := List.mem_of_getLast? hl
    rw [List.mem_filter] at hmem
    have hget : sels[i]? = some s := getElem?_of_mem_zipIdx hmem.1
    have hnp : s.isPseudo = false := by simpa using hmem.2
    have hroot : rootHostOnly sels = false := by
      simp only [rootHostOnly, Bool.and_eq_false_iff]
      left
      simp only [List.all_eq_false]
      exact ⟨s, List.mem_of_getElem? hget, by simp [hnp]⟩
    have hlt := List.getElem?_eq_some_iff.mp hget
    right
    refine ⟨hroot, ?_⟩
    split
    · refine ⟨_, _, rfl, Or.inr ?_⟩
      conv => lhs; rw [← List.take_append_drop i sels, List.drop_eq_getElem_cons hlt.1, hlt.2]
    · exact ⟨_, _, rfl, Or.inl (List.take_append_drop _ _).symm⟩
  · rename_i hl
    have hall : sels.all Simple.isPseudo = true := by
      rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hl
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      have hz : (x, j) ∈ sels.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [← hjx, List.getElem?_eq_getElem hj]
      simpa using hl (x, j) hz
    by_cases hf : firstRootHost sels = true
    · left; simp [rootHostOnly, hall, hf]
    · right; refine ⟨by simp [rootHostOnly, hf], [], sels, by simp [hf], Or.inl rfl⟩

include assoc comm idl in
theorem fld_addScope (hstar : f (.type "*" none) = e) (m : Simple) (sels : List Simple) :
    fld op e f (addScope m sels) =
      op (if rootHostOnly sels then e else f m) (fld op e f sels) := by
  rcases addScope_split m sels with ⟨h, h'⟩ | ⟨h, A, B, h1, h2⟩
  · rw [h', h]; simp [idl]
  · rw [h1, h]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h2 with h2 | h2 <;> rw [h2] <;>
      simp only [fld_append op e f assoc idl, fld, hstar, idl] <;>
      rw [← assoc, comm (fld op e f A), assoc]

/-- What a measure must satisfy for the removal of `:global` to keep it: a bare `:global` counts
    as nothing; `:global(...)` as its arguments, that is, as `:is(...)`, and as the argument if
    there is one (step 2.a and 2.b of sec-scopecomplexselector). -/
structure GlobalOk (D : List Nat) : Prop where
  bare : f (.pc "global" none) = e
  isArgs : ∀ a, f (.pc "global" (some a)) = f (.pc "is" (some a))
  single : ∀ i rels, D.contains i = false →
    f (.pc "global" (some [⟨i, rels⟩])) = fldR op e f rels

/-- No argument of a `:global(...)` simple selector of the compound selector is left out by `D`
    (sec-effective-style-sheet). -/
def gidOk (D : List Nat) (l : List Simple) : Bool :=
  l.all fun s => match s with
    | .pc "global" (some a) => a.all (fun c => !D.contains c.id)
    | _ => true

include assoc comm idl in
theorem fld_unwrap {D : List Nat} (hg : GlobalOk op e f D) (sels : List Simple)
    (hwf : gidOk D sels = true) : fld op e f (unwrapGlobals sels) = fld op e f sels := by
  induction sels with
  | nil => rfl
  | cons s ss ih =>
    simp only [gidOk, List.all_cons, Bool.and_eq_true] at hwf
    have ih := ih hwf.2
    simp only [unwrapGlobals, List.flatMap_cons] at ih ⊢
    rw [fld_append op e f assoc idl, ih]
    simp only [fld]
    congr 1
    split
    · simp [fld, hg.bare]
    · rename_i ci ri inner
      have h := hwf.1
      simp at h
      rw [hg.single _ _ (by simpa using h)]
      simp only [fldR]
      rw [comm, idl]
    · simp only [fld, hg.isArgs]; rw [comm, idl]
    · simp only [fld]; rw [comm, idl]

include assoc comm idl in
theorem fldR_scopeGlobal {D : List Nat} (hg : GlobalOk op e f D) (hp : Bool) (r : Rel)
    (acc : List Rel) (hr : r.isGlobal = true) (hwf : wfSels D r.sels = true) :
    fldR op e f (scopeGlobalRel hp r acc) =
      op (op (if startsNest hp r then f .nest else e) (fld op e f r.sels)) (fldR op e f acc) := by
  obtain ⟨i, comb, sels⟩ := r
  unfold scopeGlobalRel
  simp only at hwf ⊢
  split
  · -- `:global(c)` with one complex selector `c`
    rename_i ci inner others
    have hb : startsNest hp ⟨i, comb, .pc "global" (some [⟨ci, inner⟩]) :: others⟩ = false := by
      simp [startsNest, Rel.startsBlock, Simple.isBareGlobal]
    rw [wfSels, Bool.and_eq_true] at hwf
    have h := hwf.1
    simp only [wfS] at h
    simp at h
    simp only [hb, Bool.false_eq_true, ↓reduceIte, idl, fld, hg.single _ _ (by simpa using h.2)]
    split
    · rename_i hnil
      simp at hnil
      exact absurd hnil h.1
    · rename_i last initRev hrev
      have hin : inner = initRev.reverse ++ [last] := by
        have := congrArg List.reverse hrev
        simpa using this
      have key : ∀ L : List Rel, fldR op e f ((match L with
          | first :: rest => { first with comb := comb } :: rest
          | [] => []).reverse ++ acc) = op (fldR op e f L) (fldR op e f acc) := by
        intro L
        rw [fldR_append op e f assoc idl, fldR_reverse op e f assoc comm idl]
        cases L <;> rfl
      refine (key _).trans ?_
      rw [hin, fldR_append op e f assoc idl, fldR_append op e f assoc idl]
      simp only [fldR, fld_append op e f assoc idl]
      congr 1
      rw [comm _ e, idl, comm _ e, idl, assoc]
  · -- `:global(...)` with another number of complex selectors
    rename_i a others _
    have hb : startsNest hp ⟨i, comb, .pc "global" (some a) :: others⟩ = false := by
      simp [startsNest, Rel.startsBlock, Simple.isBareGlobal]
    simp only [hb, Bool.false_eq_true, ↓reduceIte, idl, fldR, fld, hg.isArgs]
  · -- a bare `:global`
    rename_i others
    clear hr
    have hs : (⟨i, comb, .pc "global" none :: others⟩ : Rel).startsBlock = true := by
      simp [Rel.startsBlock, Simple.isBareGlobal]
    simp only [fld, hg.bare, idl]
    by_cases hd : comb = some .desc
    · subst hd
      simp only [startsNest, hs, Option.isNone_some, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, idl]
      have hdd : (some Comb.desc == some Comb.desc) = true := rfl
      simp only [hdd, ↓reduceIte]
      cases acc with
      | nil =>
        simp only
        split
        · rename_i h
          have : others = [] := by simpa using h
          subst this
          simp [fldR, fld, idl]
        · simp [fldR]
      | cons prev rest =>
        simp only [fldR, fld_append op e f assoc idl]
        rw [comm (fld op e f prev.sels), assoc]
    · have hd' : (comb == some Comb.desc) = false := by
        cases comb with
        | none => rfl
        | some cb => cases cb <;> first | rfl | exact absurd rfl hd
      simp only [hd', Bool.false_eq_true, ↓reduceIte]
      cases comb with
      | none =>
        cases hp with
        | true => simp [startsNest, hs, fldR, fld]
        | false =>
          simp only [startsNest, Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, idl]
          split
          · rename_i h
            have : others = [] := by simpa using h
            subst this
            simp [fld, idl]
          · simp [fldR]
      | some cb =>
        simp only [startsNest, Option.isNone_some, Bool.false_and, Bool.and_false,
          Bool.false_eq_true, ↓reduceIte, idl]
        split
        · rename_i h
          have : others = [] := by simpa using h
          subst this
          simp [fld, idl]
        · simp [fldR]
  · -- no `:global` at the start: not global
    rename_i h1 h2 h3
    exfalso
    simp only [Rel.isGlobal] at hr
    unfold selsGlobal at hr
    split at hr
    · exact absurd hr (by simp)
    · exact h3 _ rfl
    · rename_i a ss
      exact h2 _ _ rfl
    · exact absurd hr (by simp)

end Measure

/-! ## The four measures -/

theorem sSels_fld (P : Spc) (D : List Nat) (l : List Simple) :
    sSels P D l = fld Spc.add .zero (sS P D) l := by
  induction l with
  | nil => rw [sSels, fld]
  | cons s ss ih => rw [sSels, fld, ih]

theorem sRels_fld (P : Spc) (D : List Nat) (l : List Rel) :
    sRels P D l = fldR Spc.add .zero (sS P D) l := by
  induction l with
  | nil => rw [sRels, fldR]
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [sRels, fldR, ih, sSels_fld]

theorem bSels_fld (D : List Nat) (l : List Simple) : bSels D l = fld HAdd.hAdd 0 (bS D) l := by
  induction l with
  | nil => rw [bSels, fld]
  | cons s ss ih => rw [bSels, fld, ih]

theorem bRels_fld (D : List Nat) (l : List Rel) : bRels D l = fldR HAdd.hAdd 0 (bS D) l := by
  induction l with
  | nil => rw [bRels, fldR]
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [bRels, fldR, ih, bSels_fld]

theorem uSels_fld (D : List Nat) (l : List Simple) : uSels D l = fld Bool.and true (uS D) l := by
  induction l with
  | nil => rw [uSels, fld]
  | cons s ss ih => rw [uSels, fld, ih]

theorem uRels_fld (D : List Nat) (l : List Rel) : uRels D l = fldR Bool.and true (uS D) l := by
  induction l with
  | nil => rw [uRels, fldR]
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [uRels, fldR, ih, uSels_fld]

theorem nSels_fld (D : List Nat) (l : List Simple) : nSels D l = fld Bool.or false (nS D) l := by
  induction l with
  | nil => rw [nSels, fld]
  | cons s ss ih => rw [nSels, fld, ih]

theorem nRels_fld (D : List Nat) (l : List Rel) : nRels D l = fldR Bool.or false (nS D) l := by
  induction l with
  | nil => rw [nRels, fldR]
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [nRels, fldR, ih, nSels_fld]

theorem pcKind_max {n : String} (h : n = "global" ∨ n = "is" ∨ n = "not" ∨ n = "has") :
    pcKind n = (.zero, true) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [pcKind]

theorem pcKind_where : pcKind "where" = (.zero, false) := by simp [pcKind]

theorem s_ok (P : Spc) (D : List Nat) : GlobalOk Spc.add .zero (sS P D) D where
  bare := by rw [sS, pcKind_max (by simp)]
  isArgs a := by rw [sS, sS, pcKind_max (by simp), pcKind_max (by simp)]
  single i rels hi := by
    rw [sS, pcKind_max (by simp), ← sRels_fld]
    simp only [↓reduceIte, sList, hi, Bool.false_eq_true, Spc.zero_add, Spc.max_zero]

theorem b_ok (D : List Nat) : GlobalOk HAdd.hAdd 0 (bS D) D where
  bare := by rw [bS] <;> simp
  isArgs a := by rw [bS, bS, pcKind_max (by simp), pcKind_max (by simp)]
  single i rels hi := by
    rw [bS, pcKind_max (by simp), ← bRels_fld]
    simp only [↓reduceIte, bList, hi, Bool.false_eq_true]
    exact Nat.max_zero _

theorem u_ok (D : List Nat) : GlobalOk Bool.and true (uS D) D where
  bare := by rw [uS] <;> simp
  isArgs a := by rw [uS, uS, pcKind_max (by simp), pcKind_max (by simp)]
  single i rels hi := by
    rw [uS, pcKind_max (by simp), ← uRels_fld]
    rw [uList, hi]
    simp [uList, allOut]

theorem n_ok (D : List Nat) : GlobalOk Bool.or false (nS D) D where
  bare := by rw [nS] <;> simp
  isArgs a := by rw [nS, nS]
  single i rels hi := by
    rw [nS, ← nRels_fld]
    rw [nList, hi]
    simp [nList]

/-! ### The steps of ScopeComplexSelector on each measure -/

theorem sRels_global (hp : Bool) (P : Spc) (D : List Nat) (r : Rel) (acc : List Rel)
    (hr : r.isGlobal = true) (hwf : wfSels D r.sels = true) :
    sRels P D (scopeGlobalRel hp r acc) =
      ((if startsNest hp r then P else .zero).add (sSels P D r.sels)).add (sRels P D acc) := by
  rw [sRels_fld, sRels_fld, sSels_fld, fldR_scopeGlobal _ _ _ Spc.add_assoc Spc.add_comm
    Spc.zero_add (s_ok P D) hp r acc hr hwf, sS]

theorem bRels_global (hp : Bool) (D : List Nat) (r : Rel) (acc : List Rel)
    (hr : r.isGlobal = true) (hwf : wfSels D r.sels = true) :
    bRels D (scopeGlobalRel hp r acc) = bSels D r.sels + bRels D acc := by
  rw [bRels_fld, bRels_fld, bSels_fld, fldR_scopeGlobal _ _ _ Nat.add_assoc Nat.add_comm
    Nat.zero_add (b_ok D) hp r acc hr hwf]
  have : bS D .nest = 0 := by rw [bS] <;> simp
  rw [this]
  simp

theorem uRels_global (hp : Bool) (D : List Nat) (r : Rel) (acc : List Rel)
    (hr : r.isGlobal = true) (hwf : wfSels D r.sels = true) :
    uRels D (scopeGlobalRel hp r acc) = (uSels D r.sels && uRels D acc) := by
  rw [uRels_fld, uRels_fld, uSels_fld, fldR_scopeGlobal _ _ _ Bool.and_assoc Bool.and_comm
    Bool.true_and (u_ok D) hp r acc hr hwf]
  have : uS D .nest = true := by rw [uS] <;> simp
  rw [this]
  simp

theorem nRels_global (hp : Bool) (D : List Nat) (r : Rel) (acc : List Rel)
    (hr : r.isGlobal = true) (hwf : wfSels D r.sels = true) :
    nRels D (scopeGlobalRel hp r acc) = ((startsNest hp r || nSels D r.sels) || nRels D acc) := by
  rw [nRels_fld, nRels_fld, nSels_fld, fldR_scopeGlobal _ _ _ Bool.or_assoc Bool.or_comm
    Bool.false_or (n_ok D) hp r acc hr hwf]
  have : nS D .nest = true := by rw [nS]
  rw [this]
  cases startsNest hp r <;> simp

/-- The scope requirement counts as (0,1,0) as `.S` and as nothing as `:where(.S)`
    (step 2.c.i of sec-scopecomplexselector). -/
theorem scopeMod_measures (P : Spc) (D : List Nat) (b : Bool) :
    sS P D (scopeMod b) = .cls (if b then 0 else 1) ∧ bS D (scopeMod b) = (if b then 0 else 1) ∧
    uS D (scopeMod b) = true ∧ nS D (scopeMod b) = false := by
  cases b
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [scopeMod, sS, bS, uS, nS, Spc.cls]
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [scopeMod, sS, bS, uS, nS, Spc.cls, pcKind_where, nList, nRels, nSels, Spc.add, Spc.zero]

theorem gidOk_append (D : List Nat) (A B : List Simple) :
    gidOk D (A ++ B) = (gidOk D A && gidOk D B) := by simp [gidOk]

theorem gidOk_of_wf {D : List Nat} {l : List Simple} (h : wfSels D l = true) : gidOk D l = true := by
  induction l with
  | nil => rfl
  | cons s ss ih =>
    rw [wfSels, Bool.and_eq_true] at h
    have ih := ih h.2
    simp only [gidOk, List.all_cons, Bool.and_eq_true] at ih ⊢
    refine ⟨?_, ih⟩
    split
    · rename_i a
      have h1 := h.1
      simp only [wfS] at h1
      simp at h1
      simp only [List.all_eq_true]
      intro c hc
      simpa using (h1 c hc).2
    · rfl

theorem unwrap_measures (P : Spc) (D : List Nat) (l : List Simple) (h : gidOk D l = true) :
    sSels P D (unwrapGlobals l) = sSels P D l ∧ bSels D (unwrapGlobals l) = bSels D l ∧
    uSels D (unwrapGlobals l) = uSels D l ∧ nSels D (unwrapGlobals l) = nSels D l := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sSels_fld, sSels_fld,
      fld_unwrap _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add (s_ok P D) _ h]
  · rw [bSels_fld, bSels_fld,
      fld_unwrap _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add (b_ok D) _ h]
  · rw [uSels_fld, uSels_fld,
      fld_unwrap _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and (u_ok D) _ h]
  · rw [nSels_fld, nSels_fld,
      fld_unwrap _ _ _ Bool.or_assoc Bool.or_comm Bool.false_or (n_ok D) _ h]

/-- The number of class selectors that step 2.c.iii of sec-scopecomplexselector adds to a compound
    selector with the state `b`. -/
def addedIf (b : Bool) (sels : List Simple) : Nat := if rootHostOnly sels || b then 0 else 1

theorem scoped_measures (P : Spc) (D : List Nat) (b : Bool) (l : List Simple)
    (hwf : gidOk D l = true) :
    sSels P D (unwrapGlobals (addScope (scopeMod b) l)) = (sSels P D l).add (.cls (addedIf b l)) ∧
    bSels D (unwrapGlobals (addScope (scopeMod b) l)) = bSels D l + addedIf b l ∧
    uSels D (unwrapGlobals (addScope (scopeMod b) l)) = uSels D l ∧
    nSels D (unwrapGlobals (addScope (scopeMod b) l)) = nSels D l := by
  obtain ⟨h1, h2, h3, h4⟩ := scopeMod_measures P D b
  have hw : gidOk D (addScope (scopeMod b) l) = true := by
    have hm : gidOk D [scopeMod b] = true := by
      cases b <;> simp [scopeMod, gidOk]
    have hc : ∀ m B, gidOk D (m :: B) = (gidOk D [m] && gidOk D B) := fun m B =>
      gidOk_append D [m] B
    rcases addScope_split (scopeMod b) l with ⟨_, h⟩ | ⟨_, A, B, h, h' | h'⟩
    · rw [h]; exact hwf
    · rw [h]; rw [h'] at hwf; rw [gidOk_append, hc, hm]; rw [gidOk_append] at hwf; simpa using hwf
    · rw [h]; rw [h'] at hwf; rw [gidOk_append, hc, hm]
      rw [gidOk_append, hc] at hwf
      simp only [Bool.and_eq_true] at hwf ⊢
      exact ⟨hwf.1, trivial, hwf.2.2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sSels_fld, fld_unwrap _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add (s_ok P D) _ hw,
      fld_addScope _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add (by simp [sS]), ← sSels_fld, h1,
      Spc.add_comm]
    unfold addedIf
    cases rootHostOnly l <;> cases b <;> rfl
  · rw [bSels_fld, fld_unwrap _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add (b_ok D) _ hw,
      fld_addScope _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add (by simp [bS]), ← bSels_fld, h2,
      Nat.add_comm]
    unfold addedIf
    cases rootHostOnly l <;> cases b <;> rfl
  · rw [uSels_fld, fld_unwrap _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and (u_ok D) _ hw,
      fld_addScope _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and (by simp [uS]), ← uSels_fld, h3]
    simp
  · rw [nSels_fld, fld_unwrap _ _ _ Bool.or_assoc Bool.or_comm Bool.false_or (n_ok D) _ hw,
      fld_addScope _ _ _ Bool.or_assoc Bool.or_comm Bool.false_or (by simp [nS]), ← nSels_fld, h4]
    simp

/-! ## What scoping keeps -/

theorem scopeSimpleFix_logical (sc : List Nat) (hp b : Bool) (n : String) (a : List Cx)
    (h : (n == "is" || n == "where" || n == "has" || n == "not") = true) :
    scopeSimpleFix sc hp b (.pc n (some a)) = .pc n (some (scopeListFix sc hp b a)) := by
  rw [scopeSimpleFix, ite_eq_left h]

theorem scopeSimpleFix_other (sc : List Nat) (hp b : Bool) (s : Simple) (h : s.logical = false) :
    scopeSimpleFix sc hp b s = s := by
  cases s with
  | pc n a =>
    cases a with
    | none => rw [scopeSimpleFix] <;> (intros; simp_all)
    | some a =>
      simp only [Simple.logical] at h
      rw [scopeSimpleFix]
      simp [h]
  | _ => rw [scopeSimpleFix] <;> (intros; simp_all)

/-- Scoping the arguments keeps the kind of each simple selector, so `:root` and `:host` stay
    where they are (step 3 of sec-scopecomplexselector). -/
theorem rootHostOnly_scope (sc : List Nat) (hp b : Bool) (l : List Simple) :
    rootHostOnly (scopeSimplesFix sc hp b l) = rootHostOnly l := by
  have h1 : ∀ s, (scopeSimpleFix sc hp b s).isPseudo = s.isPseudo ∧
      (scopeSimpleFix sc hp b s).isRootOrHost = s.isRootOrHost := by
    intro s
    by_cases h : s.logical = true
    · cases s with
      | pc n a =>
        cases a with
        | none => simp [Simple.logical] at h
        | some a =>
          rw [scopeSimpleFix_logical _ _ _ _ _ h]
          simp only [Simple.logical, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with ((rfl | rfl) | rfl) | rfl <;> simp [Simple.isPseudo, Simple.isRootOrHost]
      | _ => simp [Simple.logical] at h
    · rw [scopeSimpleFix_other _ _ _ _ (by simpa using h)]
      exact ⟨rfl, rfl⟩
  have h2 : ∀ l, (scopeSimplesFix sc hp b l).all Simple.isPseudo = l.all Simple.isPseudo := by
    intro l
    induction l with
    | nil => rw [scopeSimplesFix]
    | cons s ss ih => rw [scopeSimplesFix, List.all_cons, List.all_cons, ih, (h1 s).1]
  unfold rootHostOnly
  rw [h2]
  congr 1
  cases l with
  | nil => rw [scopeSimplesFix]
  | cons s ss => rw [scopeSimplesFix]; simp [firstRootHost, (h1 s).2]

theorem allOut_scope (D sc : List Nat) (hp b : Bool) (l : List Cx) :
    allOut D (scopeListFix sc hp b l) = allOut D l := by
  induction l with
  | nil => rw [scopeListFix]
  | cons c cs ih => obtain ⟨i, rels⟩ := c; rw [scopeListFix, allOut, allOut, ih]

theorem allOut_zero (P : Spc) (D : List Nat) (l : List Cx) (h : allOut D l = true) :
    sList P D l = .zero ∧ bList D l = 0 := by
  induction l with
  | nil => exact ⟨by rw [sList], by rw [bList]⟩
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    rw [allOut, Bool.and_eq_true] at h
    rw [sList, bList, ite_eq_left h.1, ite_eq_left h.1]
    exact ih h.2

theorem gidOk_scope (D sc : List Nat) (hp b : Bool) (l : List Simple) (h : gidOk D l = true) :
    gidOk D (scopeSimplesFix sc hp b l) = true := by
  induction l with
  | nil => rw [scopeSimplesFix]; exact h
  | cons s ss ih =>
    simp only [gidOk, List.all_cons, Bool.and_eq_true] at h ih
    rw [scopeSimplesFix]
    simp only [gidOk, List.all_cons, Bool.and_eq_true]
    refine ⟨?_, ih h.2⟩
    by_cases hl : s.logical = true
    · cases s with
      | pc n a =>
        cases a with
        | none => simp [Simple.logical] at hl
        | some a =>
          rw [scopeSimpleFix_logical _ _ _ _ _ hl]
          simp only [Simple.logical, Bool.or_eq_true, beq_iff_eq] at hl
          rcases hl with ((rfl | rfl) | rfl) | rfl <;> rfl
      | _ => simp [Simple.logical] at hl
    · rw [scopeSimpleFix_other _ _ _ _ (by simpa using hl)]
      exact h.1

/-! ## The central theorem -/

theorem bS_wf (D : List Nat) (P : Spc) (sc : List Nat) (hp b : Bool) (s : Simple)
    (hl : s.logical = false) (h0 : bS D s = 0) :
    Gain (sS P D s) (sS P D (scopeSimpleFix sc hp b s)) (bS D (scopeSimpleFix sc hp b s))
      (uS D (scopeSimpleFix sc hp b s) = true) ∧
    nS D (scopeSimpleFix sc hp b s) = nS D s := by
  rw [scopeSimpleFix_other _ _ _ _ hl, h0]
  exact ⟨Gain.refl _ _, rfl⟩

/-- The specificity as written of selectors in pseudo-class arguments
    (css.global-block.placement). -/
theorem wRels_args (hp : Bool) (P : Spc) (D : List Nat) (l : List Rel)
    (h : l.all (fun r => !startsNest true r) = true) :
    wRels hp P D l = sRels P D l ∧ l.any (startsNest hp) = false := by
  induction l with
  | nil => exact ⟨by rw [wRels, sRels], rfl⟩
  | cons r rs ih =>
    obtain ⟨i, comb, sels⟩ := r
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    have hs : startsNest hp ⟨i, comb, sels⟩ = false := by
      have h1 := h.1
      cases hp with
      | false => simp [startsNest]
      | true => exact h1
    rw [wRels, sRels, (ih h.2).1, hs, List.any_cons, hs, (ih h.2).2]
    exact ⟨by simp [Spc.zero_add], rfl⟩

mutual

theorem gain_simple (P : Spc) (D sc : List Nat) (hp b : Bool) (s : Simple) (h0 : bS D s = 0)
    (hwf : wfS D s = true) :
    Gain (sS P D s) (sS P D (scopeSimpleFix sc hp b s)) (bS D (scopeSimpleFix sc hp b s))
      (uS D (scopeSimpleFix sc hp b s) = true) ∧
    nS D (scopeSimpleFix sc hp b s) = nS D s := by
  match s with
  | .pc n (some a) =>
    by_cases hl : (n == "is" || n == "where" || n == "has" || n == "not") = true
    · rw [scopeSimpleFix_logical _ _ _ _ _ hl]
      rw [wfS, ite_eq_left hl] at hwf
      obtain ⟨h1, h2⟩ := gain_list P D sc hp b a hwf
      refine ⟨?_, by rw [nS, nS, h2]⟩
      rw [sS, sS, bS, uS]
      cases (pcKind n).2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Gain.refl _ _
      · simp only [↓reduceIte]
        have := (Gain.refl (pcKind n).1 True).add h1
        rw [Nat.zero_add] at this
        exact this.mono fun h => ⟨trivial, h⟩
    · exact bS_wf D P sc hp b _ (by simpa [Simple.logical] using hl) h0
  | .pc n none => exact bS_wf D P sc hp b _ rfl h0
  | .pe n a => exact bS_wf D P sc hp b _ rfl h0
  | .nest => exact bS_wf D P sc hp b _ rfl h0
  | .type _ _ => exact bS_wf D P sc hp b _ rfl h0
  | .id _ => exact bS_wf D P sc hp b _ rfl h0
  | .cls _ => exact bS_wf D P sc hp b _ rfl h0
  | .attr _ _ _ _ => exact bS_wf D P sc hp b _ rfl h0
  | .nth _ => exact bS_wf D P sc hp b _ rfl h0
  | .pct _ => exact bS_wf D P sc hp b _ rfl h0
  | .scope => exact bS_wf D P sc hp b _ rfl h0

theorem gain_list (P : Spc) (D sc : List Nat) (hp b : Bool) (l : List Cx) (hwf : wfList D l = true) :
    Gain (sList P D l) (sList P D (scopeListFix sc hp b l)) (bList D (scopeListFix sc hp b l))
      (uList D (scopeListFix sc hp b l) = true) ∧
    nList D (scopeListFix sc hp b l) = nList D l := by
  match l with
  | [] => rw [scopeListFix, bList]; exact ⟨Gain.refl _ _, rfl⟩
  | ⟨i, rels⟩ :: cs =>
    rw [wfList] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨⟨⟨h0, hns⟩, hr⟩, hcs⟩ := hwf
    obtain ⟨h1, h2⟩ := gain_list P D sc hp b cs hcs
    rw [scopeListFix]
    by_cases hD : D.contains i = true
    · rw [sList, sList, bList, uList, nList, nList]
      simp only [hD, ↓reduceIte]
      exact ⟨h1, h2⟩
    · have hD : D.contains i = false := by simpa using hD
      obtain ⟨h3, h4⟩ := gain_rels P D sc hp b (bumpedAfter sc b rels) rels [] .zero false h0 hr
        (by rw [sRels, bRels]; exact Gain.refl _ _) (by rw [nRels])
      rw [(wRels_args hp P D rels hns).1, Spc.add_zero] at h3
      rw [(wRels_args hp P D rels hns).2] at h4
      have hS : ∀ L, sRels P D (List.reverse L) = sRels P D L := fun L => by
        rw [sRels_fld, sRels_fld, fldR_reverse _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add]
      have hB : ∀ L, bRels D (List.reverse L) = bRels D L := fun L => by
        rw [bRels_fld, bRels_fld, fldR_reverse _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add]
      have hU : ∀ L, uRels D (List.reverse L) = uRels D L := fun L => by
        rw [uRels_fld, uRels_fld, fldR_reverse _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and]
      have hN : ∀ L, nRels D (List.reverse L) = nRels D L := fun L => by
        rw [nRels_fld, nRels_fld, fldR_reverse _ _ _ Bool.or_assoc Bool.or_comm Bool.false_or]
      rw [sList, sList, bList, uList, nList, nList]
      simp only [hD, Bool.false_eq_true, ↓reduceIte, hS, hB, hU, hN]
      refine ⟨?_, by rw [h4, h2]; simp⟩
      by_cases ho : allOut D (scopeListFix sc hp b cs) = true
      · have hz := allOut_zero P D _ ho
        have hz' := allOut_zero P D cs (by rw [allOut_scope] at ho; exact ho)
        rw [hz.1, hz.2, hz'.1, Spc.max_zero, Spc.max_zero]
        have hm : ∀ k : Nat, Nat.max k 0 = k := Nat.max_zero
        rw [hm]
        exact h3.mono fun h => by simp only [Bool.and_eq_true] at h; exact h.1.1
      · refine (h3.max h1).mono fun h => ?_
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, ho, false_or,
          Bool.false_eq_true] at h
        exact ⟨h.1.1, h.1.2, h.2⟩

theorem gain_rels (P : Spc) (D sc : List Nat) (hp b st : Bool) (l acc : List Rel) (w : Spc)
    (n : Bool) (h0 : bRels D l = 0) (hwf : wfRels D l = true)
    (hacc : Gain w (sRels P D acc) (bRels D acc) (uRels D acc = true)) (hn : nRels D acc = n) :
    Gain ((wRels hp P D l).add w) (sRels P D (scopeRelsFix sc hp b st l acc))
      (bRels D (scopeRelsFix sc hp b st l acc)) (uRels D (scopeRelsFix sc hp b st l acc) = true) ∧
    nRels D (scopeRelsFix sc hp b st l acc) = (l.any (startsNest hp) || nRels D l || n) := by
  match l with
  | [] =>
    rw [scopeRelsFix, wRels, Spc.zero_add]
    exact ⟨hacc, by rw [hn, nRels]; simp⟩
  | ⟨i, comb, sels⟩ :: rs =>
    rw [wfRels, Bool.and_eq_true] at hwf
    rw [bRels, Nat.add_eq_zero_iff] at h0
    have hw : ∀ x : Spc, ((x.add (sSels P D sels)).add (wRels hp P D rs)).add w =
        (wRels hp P D rs).add ((x.add (sSels P D sels)).add w) := by
      intro x
      rw [Spc.add_comm (x.add _), Spc.add_assoc]
    rw [scopeRelsFix, wRels, List.any_cons, nRels]
    by_cases hg : selsGlobal sels = true
    · simp only [hg, ↓reduceIte]
      have hr : (⟨i, comb, sels⟩ : Rel).isGlobal = true := hg
      rw [hw]
      have := gain_rels P D sc hp b st rs (scopeGlobalRel hp ⟨i, comb, sels⟩ acc)
        (n := (startsNest hp ⟨i, comb, sels⟩ || nSels D sels) || n) (h0 := h0.2) (hwf := hwf.2)
        (w := ((if startsNest hp ⟨i, comb, sels⟩ then P else .zero).add (sSels P D sels)).add w)
        (by
          rw [sRels_global _ _ _ _ _ hr hwf.1, bRels_global _ _ _ _ hr hwf.1,
            uRels_global _ _ _ _ hr hwf.1, h0.1]
          exact ((Gain.refl _ True).add hacc).mono fun h => by
            simp only [Bool.and_eq_true] at h; exact ⟨trivial, h.2⟩)
        (by rw [nRels_global _ _ _ _ hr hwf.1, hn])
      refine ⟨this.1, ?_⟩
      rw [this.2]
      cases startsNest hp ⟨i, comb, sels⟩ <;> cases nSels D sels <;> cases rs.any (startsNest hp) <;>
        cases nRels D rs <;> cases n <;> rfl
    · have hg' : selsGlobal sels = false := by simpa using hg
      have hs : startsNest hp ⟨i, comb, sels⟩ = false := by
        have : (⟨i, comb, sels⟩ : Rel).startsBlock = false := by
          cases hb : (⟨i, comb, sels⟩ : Rel).startsBlock with
          | false => rfl
          | true =>
            exfalso
            unfold Rel.startsBlock at hb
            simp only at hb
            split at hb
            · rename_i s ss
              unfold Simple.isBareGlobal at hb
              split at hb
              · simp [selsGlobal] at hg'
              · exact absurd hb (by simp)
            · exact absurd hb (by simp)
        simp [startsNest, this]
      obtain ⟨g1, g2⟩ := gain_sels P D sc hp st sels h0.1 hwf.1
      have hgid := gidOk_scope D sc hp st sels (gidOk_of_wf hwf.1)
      rw [hw, hs]
      simp only [hg', Bool.false_eq_true, ↓reduceIte, Bool.false_or, Spc.zero_add]
      by_cases hb : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · simp only [hb, ↓reduceIte]
        obtain ⟨m1, m2, m3, m4⟩ := scoped_measures P D b _ hgid
        have := gain_rels P D sc hp true st rs
          (⟨i, comb, unwrapGlobals (addScope (scopeMod b) (scopeSimplesFix sc hp st sels))⟩ :: acc)
          ((sSels P D sels).add w) (nSels D sels || n) h0.2 hwf.2
          (by
            rw [sRels, bRels, uRels, m1, m2, m3]
            refine Gain.mono (Gain.add ?_ hacc) fun h => by
              simp only [Bool.and_eq_true] at h; exact h
            have hk : Gain .zero (.cls (addedIf b (scopeSimplesFix sc hp st sels)))
                (addedIf b (scopeSimplesFix sc hp st sels)) True := by
              refine ⟨?_, ?_, fun _ => (Spc.zero_add _).symm⟩
              · rw [← Spc.zero_add (.cls _)]; exact Spc.cls_mono .zero (Nat.zero_le _)
              · rw [Spc.zero_add]; exact Spc.le_refl _
            exact (g1.add hk).mono fun h => ⟨h, trivial⟩)
          (by rw [nRels, m4, g2, hn])
        refine ⟨this.1, ?_⟩
        rw [this.2]
        cases nSels D sels <;> cases rs.any (startsNest hp) <;> cases nRels D rs <;> cases n <;> rfl
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨u1, u2, u3, u4⟩ := unwrap_measures P D _ hgid
        have := gain_rels P D sc hp b st rs
          (⟨i, comb, unwrapGlobals (scopeSimplesFix sc hp st sels)⟩ :: acc)
          ((sSels P D sels).add w) (nSels D sels || n) h0.2 hwf.2
          (by
            rw [sRels, bRels, uRels, u1, u2, u3]
            exact (g1.add hacc).mono fun h => by simp only [Bool.and_eq_true] at h; exact h)
          (by
            rw [nRels, u4, g2, hn])
        refine ⟨this.1, ?_⟩
        rw [this.2]
        cases nSels D sels <;> cases rs.any (startsNest hp) <;> cases nRels D rs <;> cases n <;> rfl

theorem gain_sels (P : Spc) (D sc : List Nat) (hp b : Bool) (l : List Simple) (h0 : bSels D l = 0)
    (hwf : wfSels D l = true) :
    Gain (sSels P D l) (sSels P D (scopeSimplesFix sc hp b l)) (bSels D (scopeSimplesFix sc hp b l))
      (uSels D (scopeSimplesFix sc hp b l) = true) ∧
    nSels D (scopeSimplesFix sc hp b l) = nSels D l := by
  match l with
  | [] => rw [scopeSimplesFix, bSels]; exact ⟨Gain.refl _ _, rfl⟩
  | s :: ss =>
    rw [wfSels, Bool.and_eq_true] at hwf
    rw [bSels, Nat.add_eq_zero_iff] at h0
    obtain ⟨h1, h2⟩ := gain_simple P D sc hp b s h0.1 hwf.1
    obtain ⟨h3, h4⟩ := gain_sels P D sc hp b ss h0.2 hwf.2
    rw [scopeSimplesFix, sSels, sSels, bSels, uSels, nSels, nSels, h2, h4]
    exact ⟨(h1.add h3).mono fun h => by simp only [Bool.and_eq_true] at h; exact h, rfl⟩

end

end SvelteStyle.Pkg17Styling08
