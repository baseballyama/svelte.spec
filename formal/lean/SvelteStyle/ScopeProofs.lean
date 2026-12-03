/-
  Annex D.8 (SvelteStyle): theorems on effective selectors (sec-effective-selector): an effective
  selector matches exactly the elements that its selector matches with the scope requirement on
  the relative selectors that receive it (`scope_matches`), and `:global(...)` escapes the scope
  (`scope_global_eq`, `global_matches`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Lemmas

namespace SvelteStyle

variable {α : Type}

/-- A compound selector of pseudo-classes and pseudo-elements whose first simple selector is
    `:root` or `:host`: step 2.c.iii of sec-scopecomplexselector adds no scope requirement to it. -/
def rootHostOnly (sels : List Simple) : Bool := sels.all Simple.isPseudo && firstRootHost sels

/-- The relative selector receives the scope requirement in its effective selector
    (step 2.c of sec-scopecomplexselector): it is marked as scoped (`sc`), it is not global, it is
    not a single `:is(...)` or `:where(...)`, it contains no nesting selector, and it is not a
    compound of pseudo-classes and pseudo-elements that starts with `:root` or `:host`. -/
def needsScope (sc : List Nat) (r : Rel) : Bool :=
  r.getsScope sc && !rootHostOnly (unwrapGlobals r.sels)

/-- The requirement of the scoped semantics (sec-scoped-styles): an element matched by a relative
    selector that receives the scope requirement bears the component scope. -/
def scopeReq (sc : List Nat) : Rel → Pos α → Bool :=
  fun r q => !needsScope sc r || q.info.bears

/-- The simple selector is `:is`, `:where`, `:has` or `:not` with arguments (whose arguments step
    3 of sec-scopecomplexselector scopes). -/
def Simple.logical : Simple → Bool
  | .pc n (some _) => n == "is" || n == "where" || n == "has" || n == "not"
  | _ => false

/-- The relative selector starts with `:global(...)` whose argument is one compound selector
    (css.global.fn-compound). -/
def Rel.globalCompound (r : Rel) : Bool :=
  match r.sels with
  | .pc "global" (some [⟨_, [⟨_, _, _⟩]⟩]) :: _ => true
  | _ => false

/-- The fragment of `scope_matches`: a relative selector that satisfies IsGlobalRelativeSelector
    starts with `:global(...)` around one compound selector (so not with a bare `:global`); any
    other has no `:is`, `:where`, `:has` or `:not` with arguments
    (sec-scopecomplexselector, sec-annex-d-style-theorems). -/
def Rel.scopeFrag (r : Rel) : Bool := if r.isGlobal then r.globalCompound else !r.sels.any Simple.logical

theorem scopeSimples_id (sc : List Nat) (hp b : Bool) (sels : List Simple)
    (h : sels.any Simple.logical = false) : scopeSimples sc hp b sels = sels := by
  induction sels with
  | nil => rw [scopeSimples]
  | cons s ss ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    rw [scopeSimples, ih h.2]
    congr 1
    cases s with
    | pc n a =>
      cases a with
      | none => rw [scopeSimple] <;> (intros; simp_all)
      | some a =>
        simp only [Simple.logical] at h
        rw [scopeSimple]
        simp [h.1]
    | _ => rw [scopeSimple] <;> (intros; simp_all)

/-- An element of the list paired with its index. -/
theorem getElem?_of_mem_zipIdx {l : List Simple} {s : Simple} {i : Nat} (h : (s, i) ∈ l.zipIdx) :
    l[i]? = some s := by
  rw [List.mem_zipIdx_iff_getElem?] at h
  simpa using h

/-- Adding the scope requirement to a compound selector (step 2.c.iii of
    sec-scopecomplexselector) adds the condition that the element bears the scope, unless the
    compound consists of pseudo-classes and pseudo-elements and starts with `:root` or `:host`. -/
theorem mCmp_addScope (o : Opq α) (q : Pos α) (m : Simple) (sels : List Simple) :
    mCmp o q (addScope m sels) = (mCmp o q sels && (rootHostOnly sels || mS o q m)) := by
  rw [mCmp_eq_all, mCmp_eq_all]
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
    have hsplit : sels.all (mS o q) =
        ((sels.take i).all (mS o q) && mS o q s && (sels.drop (i + 1)).all (mS o q)) := by
      conv => lhs; rw [← List.take_append_drop i sels, List.drop_eq_getElem_cons hlt.1, hlt.2]
      simp [List.all_append, Bool.and_assoc]
    have htake : sels.take (i + 1) = sels.take i ++ [s] := by
      rw [List.take_add_one, hget]; rfl
    rw [hroot, hsplit]
    split
    · simp [List.all_append, mS_type_star]
      cases (sels.take i).all (mS o q) <;> cases mS o q m <;> cases (sels.drop (i + 1)).all (mS o q) <;> rfl
    · rw [htake]
      simp [List.all_append]
      cases (sels.take i).all (mS o q) <;> cases mS o q m <;> cases mS o q s <;>
        cases (sels.drop (i + 1)).all (mS o q) <;> rfl
  · rename_i hl
    have hall : sels.all Simple.isPseudo = true := by
      rw [List.getLast?_eq_none_iff, List.filter_eq_nil_iff] at hl
      rw [List.all_eq_true]
      intro x hx
      obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hx
      have hz : (x, j) ∈ sels.zipIdx := by
        rw [List.mem_zipIdx_iff_getElem?]
        simp [← hjx, List.getElem?_eq_getElem hj]
      have := hl (x, j) hz
      simpa using this
    by_cases hf : firstRootHost sels = true
    · simp [rootHostOnly, hall, hf]
    · simp [rootHostOnly, hall, hf, List.all_cons, Bool.and_comm]

/-- What step 2 of ScopeComplexSelector does to a list of relative selectors of the fragment: it
    appends to `acc` (in reverse order) one relative selector for each, with the same combinator,
    whose compound matches exactly when the original matches with the scope requirement. -/
theorem scopeRels_spec (o : Opq α) (sc : List Nat) (argState : Bool) :
    ∀ (rels acc : List Rel) (bumped : Bool), (∀ r ∈ rels, r.scopeFrag = true) →
    ∃ L : List Rel, scopeRels sc false bumped argState rels acc = L.reverse ++ acc ∧
      L.length = rels.length ∧
      ∀ (i : Nat) (r1 r2 : Rel), rels[i]? = some r1 → L[i]? = some r2 →
        r1.comb = r2.comb ∧ ∀ q, mCmp o q r2.sels = (mCmp o q r1.sels && scopeReq sc r1 q) := by
  intro rels
  induction rels with
  | nil => intro acc bumped _; exact ⟨[], by simp [scopeRels], rfl, by simp⟩
  | cons r rs ih =>
    intro acc bumped hf
    have hr := hf r (List.mem_cons_self ..)
    have hrs : ∀ x ∈ rs, x.scopeFrag = true := fun x hx => hf x (List.mem_cons_of_mem _ hx)
    obtain ⟨i, comb, sels⟩ := r
    by_cases hg : selsGlobal sels = true
    · -- a global relative selector `:global(B)` followed by pseudo-classes and pseudo-elements
      have hgc : Rel.globalCompound ⟨i, comb, sels⟩ = true := by
        simpa [Rel.scopeFrag, Rel.isGlobal, hg] using hr
      simp only [Rel.globalCompound] at hgc
      split at hgc
      · rename_i ci ri rc B P
        obtain ⟨L, h1, h2, h3⟩ := ih (⟨ri, comb, B ++ P⟩ :: acc) bumped hrs
        refine ⟨⟨ri, comb, B ++ P⟩ :: L, ?_, by simp [h2], ?_⟩
        · rw [scopeRels]
          simp only [hg, ↓reduceIte]
          simp [scopeGlobalRel, h1]
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            have hns : needsScope sc ⟨i, comb, .pc "global" (some [⟨ci, [⟨ri, rc, B⟩]⟩]) :: P⟩ = false := by
              simp [needsScope, Rel.getsScope, Rel.isGlobal, hg]
            simp [scopeReq, hns, mCmp_append, mCmp_cons, mS_global_compound]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)
      · exact absurd hgc (by simp)
    · have hlog : sels.any Simple.logical = false := by
        have hg' : selsGlobal sels = false := by simpa using hg
        simpa [Rel.scopeFrag, Rel.isGlobal, hg'] using hr
      by_cases hs : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · obtain ⟨L, h1, h2, h3⟩ := ih (⟨i, comb, addScope (scopeMod bumped) (unwrapGlobals sels)⟩ :: acc) true hrs
        refine ⟨⟨i, comb, addScope (scopeMod bumped) (unwrapGlobals sels)⟩ :: L, ?_, by simp [h2], ?_⟩
        · have hg' : selsGlobal sels = false := by simpa using hg
          rw [scopeRels]
          simp only [hg', Bool.false_eq_true, ↓reduceIte, scopeSimples_id sc false argState sels hlog, hs, h1]
          simp
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            rw [mCmp_addScope, mCmp_unwrapGlobals, mS_scopeMod]
            simp [scopeReq, needsScope, hs]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)
      · obtain ⟨L, h1, h2, h3⟩ := ih (⟨i, comb, unwrapGlobals sels⟩ :: acc) bumped hrs
        refine ⟨⟨i, comb, unwrapGlobals sels⟩ :: L, ?_, by simp [h2], ?_⟩
        · have hg' : selsGlobal sels = false := by simpa using hg
          have hs' : Rel.getsScope sc ⟨i, comb, sels⟩ = false := by simpa using hs
          rw [scopeRels]
          simp only [hg', Bool.false_eq_true, ↓reduceIte, scopeSimples_id sc false argState sels hlog, hs', h1]
          simp
        · intro j r1 r2 hj1 hj2
          cases j with
          | zero =>
            simp at hj1 hj2
            subst hj1; subst hj2
            refine ⟨rfl, fun q => ?_⟩
            rw [mCmp_unwrapGlobals]
            simp [scopeReq, needsScope, hs]
          | succ j => exact h3 j r1 r2 (by simpa using hj1) (by simpa using hj2)

/-- **Scoping preserves matching** (sec-scopecomplexselector, css.scope.descendant,
    css.global.fn-compound): for a complex selector of a rule without a parent rule, in the
    fragment `Rel.scopeFrag`, the effective selector matches an element exactly when the selector
    (with each `:global(...)` read as its argument) matches it with every relative selector that
    receives the scope requirement (`needsScope`) matched by an element that bears the scope; for
    every set of relative selectors marked as scoped, every initial specificity state, every
    interpretation of the other pseudo-classes, and every document. -/
theorem scope_matches (o : Opq α) (sc : List Nat) (b : Bool) (c : Cx)
    (hf : ∀ r ∈ c.rels, r.scopeFrag = true) (p : Pos α) :
    matchCx o (scopeCx sc false b c) p = matchesWith o (scopeReq sc) c p := by
  obtain ⟨cid, rels⟩ := c
  obtain ⟨L, h1, h2, h3⟩ := scopeRels_spec o sc (bumpedAfter sc b rels) rels [] b hf
  have heff : scopeCx sc false b ⟨cid, rels⟩ = ⟨cid, L⟩ := by
    simp [scopeCx, scopeList, h1]
  rw [heff]
  simp only [matchCx, matchesWith]
  rw [h2]
  symm
  apply mRels_congr o (scopeReq sc) (fun _ _ => true) rels L h2.symm
  · intro j r1 r2 hj1 hj2; exact (h3 j r1 r2 hj1 hj2).1
  · intro j r1 r2 q hj1 hj2
    rw [(h3 j r1 r2 hj1 hj2).2 q]
    simp

/-- The relative selector `:global(B)P` read as the compound `BP` (css.global.fn). -/
def Rel.unglobal (r : Rel) : Rel :=
  match r.sels with
  | .pc "global" (some [⟨_, [⟨ri, _, B⟩]⟩]) :: P => ⟨ri, r.comb, B ++ P⟩
  | _ => r

/-- **`:global` escapes the scope** (sec-scopecomplexselector step 2.a, css.global.fn): the
    effective selector of a complex selector whose relative selectors all satisfy
    IsGlobalRelativeSelector, each `:global(B)` around one compound selector `B` followed by
    pseudo-classes and pseudo-elements, is the selector with each `:global(B)` replaced by `B`,
    whatever the analysis marked as scoped and whatever the specificity state: it contains no scope
    requirement. -/
theorem scope_global_eq (sc : List Nat) (b : Bool) (c : Cx)
    (hg : ∀ r ∈ c.rels, r.isGlobal = true ∧ r.globalCompound = true) :
    scopeCx sc false b c = ⟨c.id, c.rels.map Rel.unglobal⟩ := by
  obtain ⟨cid, rels⟩ := c
  suffices h : ∀ (rs acc : List Rel) (bumped argState : Bool),
      (∀ r ∈ rs, r.isGlobal = true ∧ r.globalCompound = true) →
      scopeRels sc false bumped argState rs acc = (rs.map Rel.unglobal).reverse ++ acc by
    simp [scopeCx, scopeList, h rels [] b _ hg]
  intro rs
  induction rs with
  | nil => intro acc _ _ _; simp [scopeRels]
  | cons r rs ih =>
    intro acc bumped argState h
    have ⟨h1, h2⟩ := h r (List.mem_cons_self ..)
    obtain ⟨i, comb, sels⟩ := r
    simp only [Rel.globalCompound] at h2
    split at h2
    · rename_i ci ri rc B P
      have hgl : selsGlobal (.pc "global" (some [⟨ci, [⟨ri, rc, B⟩]⟩]) :: P) = true := h1
      rw [scopeRels]
      simp only [hgl, ↓reduceIte, ih _ _ _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
      simp [scopeGlobalRel, Rel.unglobal]
    · exact absurd h2 (by simp)

/-- **`:global` matches globally** (css.global.fn): under the hypotheses of `scope_global_eq`, the
    effective selector matches an element exactly when the selector, with each `:global(B)` read as
    `B`, matches it, without any scope requirement, in every document. -/
theorem global_matches (o : Opq α) (sc : List Nat) (b : Bool) (c : Cx)
    (hg : ∀ r ∈ c.rels, r.isGlobal = true ∧ r.globalCompound = true) (p : Pos α) :
    matchCx o (scopeCx sc false b c) p = matchCx o c p := by
  have hf : ∀ r ∈ c.rels, r.scopeFrag = true := by
    intro r hr
    have ⟨h1, h2⟩ := hg r hr
    simp [Rel.scopeFrag, h1, h2]
  rw [scope_matches o sc b c hf p]
  simp only [matchesWith, matchCx]
  apply mRels_congr <;> try rfl
  · intro j r1 r2 h1 h2; rw [h1] at h2; cases h2; rfl
  · intro j r1 r2 q h1 h2
    rw [h1] at h2; cases h2
    have hgr := (hg r1 (List.mem_of_getElem? h1)).1
    simp [scopeReq, needsScope, Rel.getsScope, hgr]

end SvelteStyle
