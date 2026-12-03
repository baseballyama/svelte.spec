/-
  Annex D.8 (SvelteStyle): lemmas on selector matching (`mS`, `mCmp`, `mRels`) used by the
  theorems of the library.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Sheet

namespace SvelteStyle

variable {α : Type}

theorem mRels_zero (o : Opq α) (req : Rel → Pos α → Bool) (rels : List Rel) (p : Pos α)
    (a : Option (Pos α)) : mRels o req rels 0 p a = true := by
  rw [mRels]

theorem mRels_succ (o : Opq α) (req : Rel → Pos α → Bool) (rels : List Rel) (k : Nat) (p : Pos α)
    (a : Option (Pos α)) :
    mRels o req rels (k + 1) p a = (match rels[k]? with
      | none => false
      | some r => mCmp o p r.sels && req r p &&
        (if k = 0 then (match a with
            | none => true
            | some a => (combCands r.comb p).any (fun q => q.path == a.path))
         else (combCands r.comb p).any (fun q => mRels o req rels k q a))) := by
  rw [mRels]
  split <;> simp_all <;> rfl

theorem mCmp_nil (o : Opq α) (p : Pos α) : mCmp o p [] = true := by
  rw [mCmp]

theorem mCmp_cons (o : Opq α) (p : Pos α) (s : Simple) (ss : List Simple) :
    mCmp o p (s :: ss) = (mS o p s && mCmp o p ss) := by
  rw [mCmp]

theorem mCmp_append (o : Opq α) (p : Pos α) (l1 l2 : List Simple) :
    mCmp o p (l1 ++ l2) = (mCmp o p l1 && mCmp o p l2) := by
  induction l1 with
  | nil => simp [mCmp_nil]
  | cons s ss ih => simp [mCmp_cons, ih, Bool.and_assoc]

theorem mCmp_eq_all (o : Opq α) (p : Pos α) (l : List Simple) :
    mCmp o p l = l.all (mS o p) := by
  induction l with
  | nil => simp [mCmp_nil]
  | cons s ss ih => simp [mCmp_cons, ih]

theorem mS_scope (o : Opq α) (p : Pos α) : mS o p .scope = p.info.bears := by
  rw [mS] <;> first | rfl | (intros; simp_all)

theorem mS_type_star (o : Opq α) (p : Pos α) : mS o p (.type "*" none) = true := by
  rw [mS] <;> first | rfl | (intros; simp_all) | simp [basicMatch]

theorem mS_bare_global (o : Opq α) (p : Pos α) : mS o p (.pc "global" none) = true := by
  rw [mS]; simp

/-- A one-element list of complex selectors with one relative selector matches as its compound
    selector. -/
theorem mAny_single (o : Opq α) (p : Pos α) (i j : Nat) (cb : Option Comb) (B : List Simple) :
    mAny o p [⟨i, [⟨j, cb, B⟩]⟩] = mCmp o p B := by
  rw [mAny, mAny]
  simp only [List.length_cons, List.length_nil, Nat.zero_add]
  rw [mRels_succ]
  simp

theorem mS_global_compound (o : Opq α) (p : Pos α) (i j : Nat) (cb : Option Comb) (B : List Simple) :
    mS o p (.pc "global" (some [⟨i, [⟨j, cb, B⟩]⟩])) = mCmp o p B := by
  rw [mS]; simp [mAny_single]

theorem mS_where_scope (o : Opq α) (p : Pos α) :
    mS o p (.pc "where" (some [⟨0, [⟨0, none, [.scope]⟩]⟩])) = p.info.bears := by
  rw [mS]; simp [mAny_single, mCmp_cons, mCmp_nil, mS_scope]

theorem mS_scopeMod (o : Opq α) (p : Pos α) (b : Bool) : mS o p (scopeMod b) = p.info.bears := by
  cases b <;> simp [scopeMod, mS_scope, mS_where_scope]

theorem mS_global_is (o : Opq α) (p : Pos α) (a : List Cx) :
    mS o p (.pc "global" (some a)) = mS o p (.pc "is" (some a)) := by
  rw [mS, mS]; simp

/-- Removing the `:global` wrappers of a compound selector does not change what it matches
    (sec-scopecomplexselector step 2.b, css.global.fn-compound). -/
theorem mCmp_unwrapGlobals (o : Opq α) (p : Pos α) (sels : List Simple) :
    mCmp o p (unwrapGlobals sels) = mCmp o p sels := by
  induction sels with
  | nil => simp [unwrapGlobals, mCmp_nil]
  | cons s ss ih =>
    simp only [unwrapGlobals, List.flatMap_cons] at ih ⊢
    rw [mCmp_append, ih, mCmp_cons]
    congr 1
    split
    · simp [mCmp_nil, mS_bare_global]
    · simp [mS_global_compound]
    · simp [mCmp_cons, mCmp_nil, mS_global_is]
    · simp [mCmp_cons, mCmp_nil]

/-- Two lists of relative selectors that agree position by position on their combinators and on
    what their compound selectors match (each with its requirement) match the same elements. -/
theorem mRels_congr (o : Opq α) (req1 req2 : Rel → Pos α → Bool) (rels1 rels2 : List Rel)
    (hlen : rels1.length = rels2.length)
    (hcomb : ∀ (i : Nat) (r1 r2 : Rel), rels1[i]? = some r1 → rels2[i]? = some r2 → r1.comb = r2.comb)
    (hcmp : ∀ (i : Nat) (r1 r2 : Rel) (q : Pos α), rels1[i]? = some r1 → rels2[i]? = some r2 →
      (mCmp o q r1.sels && req1 r1 q) = (mCmp o q r2.sels && req2 r2 q)) :
    ∀ k p a, mRels o req1 rels1 k p a = mRels o req2 rels2 k p a := by
  intro k
  induction k with
  | zero => intro p a; simp [mRels_zero]
  | succ k ih =>
    intro p a
    rw [mRels_succ, mRels_succ]
    rcases h1 : rels1[k]? with _ | r1 <;> rcases h2 : rels2[k]? with _ | r2
    · rfl
    · exfalso
      have := List.getElem?_eq_none_iff.mp h1
      have := (List.getElem?_eq_some_iff.mp h2).1
      omega
    · exfalso
      have := List.getElem?_eq_none_iff.mp h2
      have := (List.getElem?_eq_some_iff.mp h1).1
      omega
    · simp only
      rw [hcmp k r1 r2 p h1 h2, hcomb k r1 r2 h1 h2]
      congr 1
      split
      · rfl
      · congr 1
        funext q
        exact ih q a

end SvelteStyle
