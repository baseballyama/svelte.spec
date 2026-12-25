/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: the specificity of an effective complex
  selector (css.scope.specificity, css.scope.specificity-nested, css.scope.specificity-is,
  css.scope.where), from the central theorem `gain_rels` of `Pkg17Styling08.lean`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-! ## Unused arguments -/

mutual

/-- Removes the complex selectors whose id is in `D` from the arguments of a simple selector, at
    any depth (step 2 of sec-effective-style-sheet, for the selector lists in arguments). -/
def dropS (D : List Nat) : Simple → Simple
  | .pc n (some a) => .pc n (some (dropList D a))
  | .pe n (some a) => .pe n (some (dropList D a))
  | s => s

/-- `dropS` for a list of complex selectors: without those in `D` (sec-effective-style-sheet). -/
def dropList (D : List Nat) : List Cx → List Cx
  | [] => []
  | ⟨i, rels⟩ :: cs => if D.contains i then dropList D cs else ⟨i, dropRels D rels⟩ :: dropList D cs

/-- `dropS` for relative selectors (sec-effective-style-sheet). -/
def dropRels (D : List Nat) : List Rel → List Rel
  | [] => []
  | ⟨i, c, sels⟩ :: rs => ⟨i, c, dropSels D sels⟩ :: dropRels D rs

/-- `dropS` for a compound selector (sec-effective-style-sheet). -/
def dropSels (D : List Nat) : List Simple → List Simple
  | [] => []
  | s :: ss => dropS D s :: dropSels D ss

end

mutual

theorem drop_simple (P : Spc) (D : List Nat) (s : Simple) :
    sS P [] (dropS D s) = sS P D s ∧ nS [] (dropS D s) = nS D s := by
  match s with
  | .pc n (some a) =>
    obtain ⟨h1, h2⟩ := drop_list P D a
    rw [dropS, sS, sS, nS, nS, h1, h2]; exact ⟨rfl, rfl⟩
  | .pe n (some a) =>
    obtain ⟨h1, h2⟩ := drop_list P D a
    rw [dropS, sS, sS, nS, nS, h1, h2]; exact ⟨rfl, rfl⟩
  | .pc n none => simp [dropS, sS, nS]
  | .pe n none => simp [dropS, sS, nS]
  | .nest => simp [dropS, sS, nS]
  | .type _ _ => simp [dropS, sS, nS]
  | .id _ => simp [dropS, sS, nS]
  | .cls _ => simp [dropS, sS, nS]
  | .attr _ _ _ _ => simp [dropS, sS, nS]
  | .nth _ => simp [dropS, sS, nS]
  | .pct _ => simp [dropS, sS, nS]
  | .scope => simp [dropS, sS, nS]

theorem drop_list (P : Spc) (D : List Nat) (l : List Cx) :
    sList P [] (dropList D l) = sList P D l ∧ nList [] (dropList D l) = nList D l := by
  match l with
  | [] => simp [dropList, sList, nList]
  | ⟨i, rels⟩ :: cs =>
    obtain ⟨h1, h2⟩ := drop_list P D cs
    obtain ⟨h3, h4⟩ := drop_rels P D rels
    rw [dropList, sList, nList]
    by_cases h : D.contains i = true
    · simp only [h, ↓reduceIte]; exact ⟨h1, h2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      rw [sList, nList, h1, h2, h3, h4]
      simp

theorem drop_rels (P : Spc) (D : List Nat) (l : List Rel) :
    sRels P [] (dropRels D l) = sRels P D l ∧ nRels [] (dropRels D l) = nRels D l := by
  match l with
  | [] => simp [dropRels, sRels, nRels]
  | ⟨i, c, sels⟩ :: rs =>
    obtain ⟨h1, h2⟩ := drop_rels P D rs
    obtain ⟨h3, h4⟩ := drop_sels P D sels
    rw [dropRels, sRels, sRels, nRels, nRels, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

theorem drop_sels (P : Spc) (D : List Nat) (l : List Simple) :
    sSels P [] (dropSels D l) = sSels P D l ∧ nSels [] (dropSels D l) = nSels D l := by
  match l with
  | [] => simp [dropSels, sSels, nSels]
  | s :: ss =>
    obtain ⟨h1, h2⟩ := drop_sels P D ss
    obtain ⟨h3, h4⟩ := drop_simple P D s
    rw [dropSels, sSels, sSels, nSels, nSels, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

end

/-! ## CSS nesting -/

mutual

theorem nest_simple (Q : List Cx) (s : Simple) :
    sS .zero [] (s.replNest Q) = sS (sList .zero [] Q) [] s ∧ nS [] s = s.hasNest := by
  match s with
  | .pc n (some a) =>
    obtain ⟨h1, h2⟩ := nest_list Q a
    rw [Simple.replNest, sS, sS, nS, Simple.hasNest, h1, h2]; exact ⟨rfl, rfl⟩
  | .pe n (some a) =>
    obtain ⟨h1, h2⟩ := nest_list Q a
    rw [Simple.replNest, sS, sS, nS, Simple.hasNest, h1, h2]; exact ⟨rfl, rfl⟩
  | .nest => simp [Simple.replNest, sS, nS, Simple.hasNest, pcKind_max, Spc.zero_add]
  | .pc n none => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .pe n none => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .type _ _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .id _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .cls _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .attr _ _ _ _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .nth _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .pct _ => simp [Simple.replNest, sS, nS, Simple.hasNest]
  | .scope => simp [Simple.replNest, sS, nS, Simple.hasNest]

theorem nest_list (Q : List Cx) (l : List Cx) :
    sList .zero [] (cxsReplNest Q l) = sList (sList .zero [] Q) [] l ∧
    nList [] l = cxsHasNest l := by
  match l with
  | [] => simp [cxsReplNest, sList, nList, cxsHasNest]
  | ⟨i, rels⟩ :: cs =>
    obtain ⟨h1, h2⟩ := nest_list Q cs
    obtain ⟨h3, h4⟩ := nest_rels Q rels
    rw [cxsReplNest, sList, sList, nList, cxsHasNest, h1, h2, h3, h4]
    simp

theorem nest_rels (Q : List Cx) (l : List Rel) :
    sRels .zero [] (relsReplNest Q l) = sRels (sList .zero [] Q) [] l ∧
    nRels [] l = relsHasNest l := by
  match l with
  | [] => simp [relsReplNest, sRels, nRels, relsHasNest]
  | ⟨i, c, sels⟩ :: rs =>
    obtain ⟨h1, h2⟩ := nest_rels Q rs
    obtain ⟨h3, h4⟩ := nest_sels Q sels
    rw [relsReplNest, sRels, sRels, nRels, relsHasNest, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

theorem nest_sels (Q : List Cx) (l : List Simple) :
    sSels .zero [] (selsReplNest Q l) = sSels (sList .zero [] Q) [] l ∧
    nSels [] l = selsHasNest l := by
  match l with
  | [] => simp [selsReplNest, sSels, nSels, selsHasNest]
  | s :: ss =>
    obtain ⟨h1, h2⟩ := nest_sels Q ss
    obtain ⟨h3, h4⟩ := nest_simple Q s
    rw [selsReplNest, sSels, sSels, nSels, selsHasNest, h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

end

mutual

/-- Without a nesting selector the specificity does not depend on the parent rule
    (sec-normative-references-css). -/
theorem noNest_simple (P Q : Spc) (D : List Nat) (s : Simple) (h : nS D s = false) :
    sS P D s = sS Q D s := by
  match s with
  | .pc n (some a) => rw [nS] at h; rw [sS, sS, noNest_list P Q D a h]
  | .pe n (some a) => rw [nS] at h; rw [sS, sS, noNest_list P Q D a h]
  | .nest => rw [nS] at h; exact absurd h (by simp)
  | .pc n none => rw [sS, sS]
  | .pe n none => rw [sS, sS]
  | .type _ _ => rw [sS, sS]
  | .id _ => rw [sS, sS]
  | .cls _ => rw [sS, sS]
  | .attr _ _ _ _ => rw [sS, sS]
  | .nth _ => rw [sS, sS]
  | .pct _ => rw [sS, sS]
  | .scope => rw [sS, sS]

theorem noNest_list (P Q : Spc) (D : List Nat) (l : List Cx) (h : nList D l = false) :
    sList P D l = sList Q D l := by
  match l with
  | [] => rw [sList, sList]
  | ⟨i, rels⟩ :: cs =>
    rw [nList] at h
    rw [sList, sList]
    by_cases hD : D.contains i = true
    · simp only [hD, ↓reduceIte] at h ⊢
      exact noNest_list P Q D cs h
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff] at h ⊢
      rw [noNest_rels P Q D rels h.1, noNest_list P Q D cs h.2]

theorem noNest_rels (P Q : Spc) (D : List Nat) (l : List Rel) (h : nRels D l = false) :
    sRels P D l = sRels Q D l := by
  match l with
  | [] => rw [sRels, sRels]
  | ⟨_, _, sels⟩ :: rs =>
    rw [nRels, Bool.or_eq_false_iff] at h
    rw [sRels, sRels, noNest_sels P Q D sels h.1, noNest_rels P Q D rs h.2]

theorem noNest_sels (P Q : Spc) (D : List Nat) (l : List Simple) (h : nSels D l = false) :
    sSels P D l = sSels Q D l := by
  match l with
  | [] => rw [sSels, sSels]
  | s :: ss =>
    rw [nSels, Bool.or_eq_false_iff] at h
    rw [sSels, sSels, noNest_simple P Q D s h.1, noNest_sels P Q D ss h.2]

end

/-- The specificity of a complex selector in which nesting is resolved
    (sec-normative-references-css). -/
def effSpc (c : Cx) : Spc := sRels .zero [] c.rels

/-- The specificity of the most specific complex selector of the parent rule, zero without a parent
    rule: the specificity of `&` (CSS Nesting, sec-normative-references-css). -/
def nestSpc (Q : Option (List Cx)) : Spc := sList .zero [] (Q.getD [])

/-- **Theorem (css.scope.specificity-nested, css.analysis.nesting).** Resolving nesting
    (`desugar`) gives a complex selector the specificity that CSS nesting specifies: `&` counts as
    the most specific complex selector of the parent rule, and a selector of a nested rule without
    `&` as if it began with `& `. -/
theorem desugar_specificity (Q : Option (List Cx)) (c : Cx) (hne : Q.isSome = true → c.rels ≠ []) :
    effSpc (desugar Q c) =
      (if Q.isSome && !nRels [] c.rels then nestSpc Q else .zero).add
        (sRels (nestSpc Q) [] c.rels) := by
  cases Q with
  | none =>
    simp only [desugar, effSpc, nestSpc, Option.getD, sList, Option.isSome_none, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, Spc.zero_add]
  | some Q =>
    obtain ⟨i, rels⟩ := c
    have hn := (nest_rels Q rels).2
    simp only [desugar, ← hn]
    by_cases h : nRels [] rels = true
    · rw [ite_eq_left h]
      simp only [effSpc, nestSpc, Option.getD, h, Bool.not_true, Bool.and_false, Bool.false_eq_true,
        ↓reduceIte, Spc.zero_add]
      exact (nest_rels Q rels).1
    · have h : nRels [] rels = false := by simpa using h
      rw [ite_eq_right (by simp [h])]
      cases rels with
      | nil => exact absurd rfl (hne rfl)
      | cons r rs =>
        simp only [effSpc, nestSpc, Option.getD, h, Bool.not_false, Bool.and_true,
          Option.isSome_some, ↓reduceIte]
        have : sRels .zero [] (⟨0, none, [.pc "is" (some Q)]⟩ ::
            { r with comb := r.comb.orElse fun _ => some .desc } :: rs) =
            (sList .zero [] Q).add (sRels .zero [] (r :: rs)) := by
          obtain ⟨j, cb, sels⟩ := r
          simp only [sRels, sSels, sS, pcKind_max (n := "is") (by simp), ↓reduceIte, Spc.zero_add,
            Spc.add_zero]
        rw [this, noNest_rels .zero (sList .zero [] Q) [] _ h]

/-! ## The effective complex selector of a rule -/

/-- The effective complex selector of a complex selector `c` of a rule, as the effective style
    sheet has it (sec-effective-style-sheet, sec-scopecomplexselector): scoped with the marks `sc`
    and the state `b`, without the unused arguments `D`, and with nesting resolved for the effective
    selector list `Q` of the parent rule. -/
def effCx (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx) : Cx :=
  desugar Q ⟨c.id, dropRels D (scopeCxFix sc Q.isSome b c).rels⟩

/-- The specificity of a complex selector as written (css.scope.specificity,
    css.scope.specificity-nested): by CSS nesting when the specificity of `&` is `P` (`none` for a
    rule without a parent rule), with `:global(` and `)` read as if they were absent, and
    without the unused arguments `D`. Scoping plays no part in this definition. -/
def written (P : Option Spc) (D : List Nat) (c : Cx) : Spc :=
  (if P.isSome && !(c.rels.any (startsNest true) || nRels D c.rels) then P.getD .zero else .zero).add
    (wRels P.isSome (P.getD .zero) D c.rels)

/-- The complex selector is not empty and does not begin with a lone bare `:global` after a
    combinator (`> :global`), which is an early error (css.global-block.combinator); its
    effective selector is then not empty. -/
def headOk (c : Cx) : Bool :=
  match c.rels with
  | [] => false
  | r :: _ => !r.startsBlock || r.comb.isNone || r.sels.length != 1

theorem scopeCxFix_rels (sc : List Nat) (hp b : Bool) (c : Cx) :
    (scopeCxFix sc hp b c).rels =
      (scopeRelsFix sc hp b (bumpedAfter sc b c.rels) c.rels []).reverse := by
  obtain ⟨i, rels⟩ := c
  simp [scopeCxFix, scopeListFix]

theorem scopeGlobalRel_ne (hp : Bool) (r : Rel) (acc : List Rel) (h : acc ≠ []) :
    scopeGlobalRel hp r acc ≠ [] := by
  unfold scopeGlobalRel
  split
  · split
    · exact h
    · simp [h]
  · simp
  · split
    · cases acc with
      | nil => exact absurd rfl h
      | cons => simp
    · split
      · simp
      · split
        · exact h
        · simp
  · simp

theorem scopeRelsFix_ne (sc : List Nat) (hp b st : Bool) (l acc : List Rel) (h : acc ≠ []) :
    scopeRelsFix sc hp b st l acc ≠ [] := by
  induction l generalizing b acc with
  | nil => rw [scopeRelsFix]; exact h
  | cons r rs ih =>
    obtain ⟨i, comb, sels⟩ := r
    rw [scopeRelsFix]
    split
    · exact ih _ _ (scopeGlobalRel_ne _ _ _ h)
    · dsimp only
      split
      · exact ih _ _ (by simp)
      · exact ih _ _ (by simp)

theorem scope_ne_nil (D sc : List Nat) (b : Bool) (c : Cx) (h : headOk c = true)
    (hwf : wfCx D c = true) : (scopeCxFix sc true b c).rels ≠ [] := by
  obtain ⟨ci, rels⟩ := c
  rw [scopeCxFix_rels]
  simp only [headOk] at h
  cases rels with
  | nil => simp at h
  | cons r rs =>
    obtain ⟨i, comb, sels⟩ := r
    simp only at h
    rw [scopeRelsFix]
    simp only [ne_eq, List.reverse_eq_nil_iff]
    split
    · apply scopeRelsFix_ne
      unfold scopeGlobalRel
      simp only
      split
      · rename_i cj inner others
        simp only [wfCx, Bool.and_eq_true, wfRels, wfSels, wfS] at hwf
        simp at hwf
        split
        · rename_i hn; simp at hn; exact absurd hn hwf.2.1.1.1
        · rename_i last initRev _
          have : ∀ L : List Rel, L ≠ [] → ((match L with
              | first :: rest => { first with comb := comb } :: rest
              | [] => []).reverse ++ [] : List Rel) ≠ [] := by
            intro L hL
            cases L with
            | nil => exact absurd rfl hL
            | cons => simp
          exact this _ (by simp)
      · simp
      · rename_i others _
        have hs : (⟨i, comb, .pc "global" none :: others⟩ : Rel).startsBlock = true := rfl
        rw [hs] at h
        cases comb with
        | none =>
          have : ((none : Option Comb) == some Comb.desc) = false := rfl
          simp [this]
        | some cb =>
          have ho : others ≠ [] := by intro hh; subst hh; simp at h
          have ho' : others.isEmpty = false := by simpa using ho
          simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ho']
          split <;> simp
      · simp
    · split <;> exact scopeRelsFix_ne _ _ _ _ _ _ (by simp)

/-- **Theorem (css.scope.specificity, css.scope.specificity-is).** For every complex selector, every
    set of marks, every state and every parent rule: the specificity of the effective selector is
    at least that of the selector as written and at most that plus `k` times (0,1,0), where `k` is
    the number of times that the class selector `.S` counts in the effective selector (`bRels`:
    never inside `:where(...)`, and by its largest number in one argument of `:is(...)`, `:has(...)`
    or `:not(...)`); and it is exactly the latter if `.S` counts equally often in all the arguments
    of each pseudo-class (`uRels`). -/
theorem scope_gain (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx)
    (hwf : wfCx D c = true) (hh : Q.isSome = true → headOk c = true) :
    Gain (written (Q.map (sList .zero [])) D c) (effSpc (effCx Q D sc b c))
      (bRels D (scopeCxFix sc Q.isSome b c).rels)
      (uRels D (scopeCxFix sc Q.isSome b c).rels = true) := by
  have hwf' := hwf
  simp only [wfCx, Bool.and_eq_true, beq_iff_eq] at hwf'
  obtain ⟨h1, h2⟩ := gain_rels (nestSpc Q) D sc Q.isSome b (bumpedAfter sc b c.rels) c.rels []
    .zero false hwf'.1 hwf'.2 (by rw [sRels, bRels]; exact Gain.refl _ _) (by rw [nRels])
  rw [Spc.add_zero] at h1
  unfold effCx
  rw [desugar_specificity]
  · simp only [(drop_rels _ D _).1, (drop_rels (nestSpc Q) D _).2]
    rw [scopeCxFix_rels]
    have hS : ∀ L, sRels (nestSpc Q) D (List.reverse L) = sRels (nestSpc Q) D L := fun L => by
      rw [sRels_fld, sRels_fld, fldR_reverse _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add]
    have hB : ∀ L, bRels D (List.reverse L) = bRels D L := fun L => by
      rw [bRels_fld, bRels_fld, fldR_reverse _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add]
    have hU : ∀ L, uRels D (List.reverse L) = uRels D L := fun L => by
      rw [uRels_fld, uRels_fld, fldR_reverse _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and]
    have hN : ∀ L, nRels D (List.reverse L) = nRels D L := fun L => by
      rw [nRels_fld, nRels_fld, fldR_reverse _ _ _ Bool.or_assoc Bool.or_comm Bool.false_or]
    rw [hS, hB, hU, hN, h2]
    unfold written
    have hg : ∀ x : Spc, Gain (x.add (wRels Q.isSome (nestSpc Q) D c.rels))
        (x.add (sRels (nestSpc Q) D (scopeRelsFix sc Q.isSome b (bumpedAfter sc b c.rels) c.rels [])))
        (bRels D (scopeRelsFix sc Q.isSome b (bumpedAfter sc b c.rels) c.rels []))
        (uRels D (scopeRelsFix sc Q.isSome b (bumpedAfter sc b c.rels) c.rels []) = true) := by
      intro x
      have := (Gain.refl x True).add h1
      rw [Nat.zero_add] at this
      exact this.mono fun h => ⟨trivial, h⟩
    cases Q with
    | none =>
      simp only [Option.map_none, Option.isSome_none, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, Option.getD_none]
      exact hg .zero
    | some Q =>
      simp only [Option.map_some, Option.isSome_some, Bool.true_and, Option.getD_some, Bool.or_false]
      exact hg _
  · intro hq
    rw [hq]
    have := scope_ne_nil D sc b c (hh hq) hwf
    simp only [ne_eq] at this ⊢
    intro hd
    apply this
    generalize (scopeCxFix sc true b c).rels = L at hd
    cases L with
    | nil => rfl
    | cons r rs => obtain ⟨_, _, _⟩ := r; rw [dropRels] at hd; simp at hd

/-! ## Where `.S` is added -/

mutual

theorem bumped_simple (D sc : List Nat) (hp : Bool) (s : Simple) (h0 : bS D s = 0)
    (hwf : wfS D s = true) : bS D (scopeSimpleFix sc hp true s) = 0 := by
  match s with
  | .pc n (some a) =>
    by_cases hl : (n == "is" || n == "where" || n == "has" || n == "not") = true
    · rw [scopeSimpleFix_logical _ _ _ _ _ hl, bS]
      rw [wfS, ite_eq_left hl] at hwf
      rw [bumped_list D sc hp a hwf]
      simp
    · rw [scopeSimpleFix_other _ _ _ _ (by simpa [Simple.logical] using hl)]; exact h0
  | .pc n none => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .pe n a => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .nest => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .type _ _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .id _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .cls _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .attr _ _ _ _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .nth _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .pct _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .scope => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0

/-- With the state [[Bumped]] true, ScopeSelectorList adds no class selector `.S` that counts, at
    any depth (css.scope.specificity-is, css.scope.specificity-nested). -/
theorem bumped_list (D sc : List Nat) (hp : Bool) (l : List Cx) (hwf : wfList D l = true) :
    bList D (scopeListFix sc hp true l) = 0 := by
  match l with
  | [] => rw [scopeListFix, bList]
  | ⟨i, rels⟩ :: cs =>
    rw [wfList] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    have h1 := bumped_rels D sc hp true rels [] hwf.1.1.1 hwf.1.2
    have h2 := bumped_list D sc hp cs hwf.2
    have hB : ∀ L, bRels D (List.reverse L) = bRels D L := fun L => by
      rw [bRels_fld, bRels_fld, fldR_reverse _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add]
    have hb : bumpedAfter sc true rels = true := by simp [bumpedAfter]
    rw [scopeListFix, bList, h2, hB, hb, h1, bRels]
    simp

/-- The class selectors that ScopeComplexSelector adds to the relative selectors `l` themselves,
    when the arguments are scoped with the state true: one if the state is false and the first
    relative selector that receives the scope requirement is not a `:root` or `:host` compound
    (css.scope.specificity, css.global.root). -/
theorem bumped_rels (D sc : List Nat) (hp b : Bool) (l acc : List Rel) (h0 : bRels D l = 0)
    (hwf : wfRels D l = true) :
    bRels D (scopeRelsFix sc hp b true l acc) = bRels D acc +
      (if b then 0 else match l.find? (Rel.getsScope sc) with
        | some r => if rootHostOnly r.sels then 0 else 1
        | none => 0) := by
  match l with
  | [] => rw [scopeRelsFix]; simp
  | ⟨i, comb, sels⟩ :: rs =>
    rw [wfRels, Bool.and_eq_true] at hwf
    rw [bRels, Nat.add_eq_zero_iff] at h0
    rw [scopeRelsFix, List.find?_cons]
    by_cases hg : selsGlobal sels = true
    · have hs : Rel.getsScope sc ⟨i, comb, sels⟩ = false := by simp [Rel.getsScope, Rel.isGlobal, hg]
      simp only [hg, ↓reduceIte, hs]
      rw [bumped_rels D sc hp b rs _ h0.2 hwf.2, bRels_global _ _ ⟨i, comb, sels⟩ _ hg hwf.1, h0.1, Nat.zero_add]
    · have hz := bumped_sels D sc hp sels h0.1 hwf.1
      have hgid := gidOk_scope D sc hp true sels (gidOk_of_wf hwf.1)
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · simp only [hs, ↓reduceIte]
        rw [bumped_rels D sc hp true rs _ h0.2 hwf.2, bRels,
          (scoped_measures .zero D b _ hgid).2.1, hz, addedIf, rootHostOnly_scope]
        cases b <;> cases rootHostOnly sels <;> simp <;> omega
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [bumped_rels D sc hp b rs _ h0.2 hwf.2, bRels, (unwrap_measures .zero D _ hgid).2.1, hz,
          Nat.zero_add]

theorem bumped_sels (D sc : List Nat) (hp : Bool) (l : List Simple) (h0 : bSels D l = 0)
    (hwf : wfSels D l = true) : bSels D (scopeSimplesFix sc hp true l) = 0 := by
  match l with
  | [] => rw [scopeSimplesFix, bSels]
  | s :: ss =>
    rw [wfSels, Bool.and_eq_true] at hwf
    rw [bSels, Nat.add_eq_zero_iff] at h0
    rw [scopeSimplesFix, bSels, bumped_simple D sc hp s h0.1 hwf.1, bumped_sels D sc hp ss h0.2 hwf.2]

end

mutual

/-- A selector in which `.S` does not count is uniform (css.scope.specificity-is). -/
theorem uni_simple (D : List Nat) (s : Simple) (h : bS D s = 0) : uS D s = true := by
  match s with
  | .pc n (some a) =>
    rw [bS] at h; rw [uS]
    split
    · rename_i hk; rw [ite_eq_left hk] at h; exact uni_list D a h
    · rfl
  | .pe n (some a) =>
    rw [bS] at h; rw [uS]
    split
    · rename_i hk; rw [ite_eq_left hk] at h; exact uni_list D a h
    · rfl
  | .nest => simp [uS]
  | .pc n none => simp [uS]
  | .pe n none => simp [uS]
  | .type _ _ => simp [uS]
  | .id _ => simp [uS]
  | .cls _ => simp [uS]
  | .attr _ _ _ _ => simp [uS]
  | .nth _ => simp [uS]
  | .pct _ => simp [uS]
  | .scope => simp [uS]

theorem uni_list (D : List Nat) (l : List Cx) (h : bList D l = 0) : uList D l = true := by
  match l with
  | [] => rw [uList]
  | ⟨i, rels⟩ :: cs =>
    rw [bList] at h; rw [uList]
    by_cases hD : D.contains i = true
    · rw [ite_eq_left hD] at h ⊢; exact uni_list D cs h
    · rw [ite_eq_right hD] at h ⊢
      have h1 : bRels D rels ≤ 0 := h ▸ Nat.le_max_left ..
      have h2 : bList D cs ≤ 0 := h ▸ Nat.le_max_right ..
      have h1 := Nat.le_zero.mp h1
      have h2 := Nat.le_zero.mp h2
      rw [uni_rels D rels h1, uni_list D cs h2, h1, h2]
      simp

theorem uni_rels (D : List Nat) (l : List Rel) (h : bRels D l = 0) : uRels D l = true := by
  match l with
  | [] => rw [uRels]
  | ⟨_, _, sels⟩ :: rs =>
    rw [bRels, Nat.add_eq_zero_iff] at h
    rw [uRels, uni_sels D sels h.1, uni_rels D rs h.2]; rfl

theorem uni_sels (D : List Nat) (l : List Simple) (h : bSels D l = 0) : uSels D l = true := by
  match l with
  | [] => rw [uSels]
  | s :: ss =>
    rw [bSels, Nat.add_eq_zero_iff] at h
    rw [uSels, uni_simple D s h.1, uni_sels D ss h.2]; rfl

end

/-- When the arguments are scoped with the state true, the effective relative selectors are
    uniform (css.scope.specificity-is). -/
theorem bumped_uni (D sc : List Nat) (hp b : Bool) (l acc : List Rel) (h0 : bRels D l = 0)
    (hwf : wfRels D l = true) (hu : uRels D acc = true) :
    uRels D (scopeRelsFix sc hp b true l acc) = true := by
  induction l generalizing b acc with
  | nil => rw [scopeRelsFix]; exact hu
  | cons r rs ih =>
    obtain ⟨i, comb, sels⟩ := r
    rw [wfRels, Bool.and_eq_true] at hwf
    rw [bRels, Nat.add_eq_zero_iff] at h0
    rw [scopeRelsFix]
    by_cases hg : selsGlobal sels = true
    · simp only [hg, ↓reduceIte]
      refine ih _ _ h0.2 hwf.2 ?_
      rw [uRels_global _ _ ⟨i, comb, sels⟩ _ hg hwf.1, uni_sels D _ h0.1, hu]; rfl
    · have hz := uni_sels D _ (bumped_sels D sc hp sels h0.1 hwf.1)
      have hgid := gidOk_scope D sc hp true sels (gidOk_of_wf hwf.1)
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      split
      · refine ih _ _ h0.2 hwf.2 ?_
        rw [uRels, (scoped_measures .zero D b _ hgid).2.2.1, hz, hu]; rfl
      · refine ih _ _ h0.2 hwf.2 ?_
        rw [uRels, (unwrap_measures .zero D _ hgid).2.2.1, hz, hu]; rfl

theorem bRels_reverse (D : List Nat) (L : List Rel) : bRels D L.reverse = bRels D L := by
  rw [bRels_fld, bRels_fld, fldR_reverse _ _ _ Nat.add_assoc Nat.add_comm Nat.zero_add]

theorem uRels_reverse (D : List Nat) (L : List Rel) : uRels D L.reverse = uRels D L := by
  rw [uRels_fld, uRels_fld, fldR_reverse _ _ _ Bool.and_assoc Bool.and_comm Bool.true_and]

/-- The first relative selector of the complex selector that receives the scope requirement (step
    2.c of sec-scopecomplexselector) is given it as the class selector `.S`: it is not a `:root`
    or `:host` compound (css.scope.specificity, css.global.root). -/
def scopedAsClass (sc : List Nat) (l : List Rel) : Bool :=
  match l.find? (Rel.getsScope sc) with
  | some r => !rootHostOnly r.sels
  | none => false

theorem scopedAsClass_bumps {sc : List Nat} {l : List Rel} (h : scopedAsClass sc l = true) :
    bumpedAfter sc false l = true := by
  unfold scopedAsClass at h
  split at h
  · rename_i r hr
    have := List.find?_some hr
    simp only [bumpedAfter, Bool.false_or, List.any_eq_true]
    exact ⟨r, List.mem_of_find?_eq_some hr, this⟩
  · exact absurd h (by simp)

/-- When the first scoped relative selector is given `.S`, the effective relative selectors have
    exactly one `.S` that counts, whatever is in the arguments (css.scope.specificity,
    css.scope.specificity-is). -/
theorem scopedAsClass_one (D sc : List Nat) (hp : Bool) (c : Cx) (hwf : wfCx D c = true)
    (h : scopedAsClass sc c.rels = true) :
    bRels D (scopeCxFix sc hp false c).rels = 1 ∧
    uRels D (scopeCxFix sc hp false c).rels = true := by
  simp only [wfCx, Bool.and_eq_true, beq_iff_eq] at hwf
  rw [scopeCxFix_rels, bRels_reverse, uRels_reverse, scopedAsClass_bumps h]
  refine ⟨?_, bumped_uni _ _ _ _ _ _ hwf.1 hwf.2 (by rw [uRels])⟩
  rw [bumped_rels _ _ _ _ _ _ hwf.1 hwf.2, bRels]
  unfold scopedAsClass at h
  split at h
  · rename_i r hr
    simp only [Bool.not_eq_true'] at h
    simp [h]
  · exact absurd h (by simp)

/-- **Theorem (css.scope.specificity, css.scope.specificity-is, css.global.nested-rules).** For
    every rule that has no ancestor rule with local selectors (state false), with or without a
    parent rule: a complex selector with a scoped relative selector has the specificity of the
    selector as written plus (0,1,0), regardless of how many of its relative selectors are scoped
    and of what its pseudo-classes contain: the scope requirements inside `:is(...)`, `:has(...)`
    and `:not(...)` add nothing. -/
theorem scope_specificity (Q : Option (List Cx)) (D sc : List Nat) (c : Cx)
    (hwf : wfCx D c = true) (hh : Q.isSome = true → headOk c = true)
    (h : scopedAsClass sc c.rels = true) :
    effSpc (effCx Q D sc false c) = (written (Q.map (sList .zero [])) D c).add ⟨0, 1, 0⟩ := by
  obtain ⟨h1, h2⟩ := scopedAsClass_one D sc Q.isSome c hwf h
  have := (scope_gain Q D sc false c hwf hh).2.2 h2
  rw [h1] at this
  exact this

/-- **Theorem (css.scope.specificity, css.global.root).** A complex selector in whose effective
    selector the class selector `.S` occurs only inside `:where(...)`, or not at all, keeps the
    specificity of the selector as written. -/
theorem scope_specificity_kept (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx)
    (hwf : wfCx D c = true) (hh : Q.isSome = true → headOk c = true)
    (h : bRels D (scopeCxFix sc Q.isSome b c).rels = 0) :
    effSpc (effCx Q D sc b c) = written (Q.map (sList .zero [])) D c := by
  have := scope_gain Q D sc b c hwf hh
  rw [h] at this
  exact this.eq_zero

/-- **Theorem (css.scope.specificity-nested).** A complex selector of a rule with an ancestor rule
    that has local selectors (state true) has exactly the specificity that CSS nesting gives the
    selector as written when `&` has the specificity of the effective selector list `Q` of the
    parent rule: scoping adds nothing. -/
theorem scope_specificity_nested (Q : Option (List Cx)) (D sc : List Nat) (c : Cx)
    (hwf : wfCx D c = true) (hh : Q.isSome = true → headOk c = true) :
    effSpc (effCx Q D sc true c) = written (Q.map (sList .zero [])) D c := by
  apply scope_specificity_kept Q D sc true c hwf hh
  simp only [wfCx, Bool.and_eq_true, beq_iff_eq] at hwf
  have : bumpedAfter sc true c.rels = true := by simp [bumpedAfter]
  rw [scopeCxFix_rels, bRels_reverse, this, bumped_rels _ _ _ _ _ _ hwf.1 hwf.2, bRels]
  rfl

/-! ## Selectors that are not scoped outside of `:where(...)` -/

mutual

/-- Some relative selector in the arguments of `:is`, `:has` or `:not`, at any depth, is given the
    scope requirement; the arguments of `:where` do not count (css.scope.specificity). -/
def outS (sc : List Nat) : Simple → Bool
  | .pc n (some a) => if n == "is" || n == "has" || n == "not" then outList sc a else false
  | _ => false

/-- `outS` for a list of complex selectors (css.scope.specificity). -/
def outList (sc : List Nat) : List Cx → Bool
  | [] => false
  | ⟨_, rels⟩ :: cs => outRels sc rels || outList sc cs

/-- Some relative selector outside of `:where(...)` is given the scope requirement
    (step 2.c of sec-scopecomplexselector, css.scope.specificity). -/
def outRels (sc : List Nat) : List Rel → Bool
  | [] => false
  | ⟨i, c, sels⟩ :: rs =>
    (Rel.getsScope sc ⟨i, c, sels⟩ && !rootHostOnly sels) || outSels sc sels || outRels sc rs

/-- `outS` for a compound selector (css.scope.specificity). -/
def outSels (sc : List Nat) : List Simple → Bool
  | [] => false
  | s :: ss => outS sc s || outSels sc ss

end

mutual

theorem out_simple (D sc : List Nat) (hp b : Bool) (s : Simple) (h0 : bS D s = 0)
    (hwf : wfS D s = true) (h : outS sc s = false) : bS D (scopeSimpleFix sc hp b s) = 0 := by
  match s with
  | .pc n (some a) =>
    by_cases hl : (n == "is" || n == "where" || n == "has" || n == "not") = true
    · rw [scopeSimpleFix_logical _ _ _ _ _ hl, bS]
      rw [wfS, ite_eq_left hl] at hwf
      rw [outS] at h
      by_cases hw : n = "where"
      · subst hw; rw [pcKind_where]; rfl
      · have : (n == "is" || n == "has" || n == "not") = true := by
          simp only [Bool.or_eq_true, beq_iff_eq] at hl ⊢
          rcases hl with ((h | h) | h) | h
          · exact Or.inl (Or.inl h)
          · exact absurd h hw
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        rw [ite_eq_left this] at h
        rw [out_list D sc hp b a hwf h]
        simp
    · rw [scopeSimpleFix_other _ _ _ _ (by simpa [Simple.logical] using hl)]; exact h0
  | .pc n none => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .pe n a => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .nest => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .type _ _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .id _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .cls _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .attr _ _ _ _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .nth _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .pct _ => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0
  | .scope => rw [scopeSimpleFix_other _ _ _ _ rfl]; exact h0

theorem out_list (D sc : List Nat) (hp b : Bool) (l : List Cx) (hwf : wfList D l = true)
    (h : outList sc l = false) : bList D (scopeListFix sc hp b l) = 0 := by
  match l with
  | [] => rw [scopeListFix, bList]
  | ⟨i, rels⟩ :: cs =>
    rw [wfList] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    rw [outList, Bool.or_eq_false_iff] at h
    have h1 := out_rels D sc hp b (bumpedAfter sc b rels) rels [] hwf.1.1.1 hwf.1.2 h.1
    rw [scopeListFix, bList, out_list D sc hp b cs hwf.2 h.2, bRels_reverse, h1, bRels]
    simp

theorem out_rels (D sc : List Nat) (hp b st : Bool) (l acc : List Rel) (h0 : bRels D l = 0)
    (hwf : wfRels D l = true) (h : outRels sc l = false) :
    bRels D (scopeRelsFix sc hp b st l acc) = bRels D acc := by
  match l with
  | [] => rw [scopeRelsFix]
  | ⟨i, comb, sels⟩ :: rs =>
    rw [wfRels, Bool.and_eq_true] at hwf
    rw [bRels, Nat.add_eq_zero_iff] at h0
    rw [outRels, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rw [scopeRelsFix]
    by_cases hg : selsGlobal sels = true
    · simp only [hg, ↓reduceIte]
      rw [out_rels D sc hp b st rs _ h0.2 hwf.2 h.2, bRels_global _ _ ⟨i, comb, sels⟩ _ hg hwf.1, h0.1,
        Nat.zero_add]
    · have hz := out_sels D sc hp st sels h0.1 hwf.1 h.1.2
      have hgid := gidOk_scope D sc hp st sels (gidOk_of_wf hwf.1)
      simp only [hg, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · have hr : rootHostOnly sels = true := by simpa [hs] using h.1.1
        simp only [hs, ↓reduceIte]
        rw [out_rels D sc hp true st rs _ h0.2 hwf.2 h.2, bRels,
          (scoped_measures .zero D b _ hgid).2.1, hz, addedIf, rootHostOnly_scope, hr]
        simp
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [out_rels D sc hp b st rs _ h0.2 hwf.2 h.2, bRels, (unwrap_measures .zero D _ hgid).2.1,
          hz, Nat.zero_add]

theorem out_sels (D sc : List Nat) (hp b : Bool) (l : List Simple) (h0 : bSels D l = 0)
    (hwf : wfSels D l = true) (h : outSels sc l = false) :
    bSels D (scopeSimplesFix sc hp b l) = 0 := by
  match l with
  | [] => rw [scopeSimplesFix, bSels]
  | s :: ss =>
    rw [wfSels, Bool.and_eq_true] at hwf
    rw [bSels, Nat.add_eq_zero_iff] at h0
    rw [outSels, Bool.or_eq_false_iff] at h
    rw [scopeSimplesFix, bSels, out_simple D sc hp b s h0.1 hwf.1 h.1,
      out_sels D sc hp b ss h0.2 hwf.2 h.2]

end

/-- **Theorem (css.scope.specificity, css.scope.where).** A complex selector in which no relative
    selector is scoped, or only relative selectors in the arguments of `:where(...)` are, keeps
    the specificity of the selector as written. -/
theorem scope_specificity_unscoped (Q : Option (List Cx)) (D sc : List Nat) (b : Bool) (c : Cx)
    (hwf : wfCx D c = true) (hh : Q.isSome = true → headOk c = true)
    (h : outRels sc c.rels = false) :
    effSpc (effCx Q D sc b c) = written (Q.map (sList .zero [])) D c := by
  apply scope_specificity_kept Q D sc b c hwf hh
  simp only [wfCx, Bool.and_eq_true, beq_iff_eq] at hwf
  rw [scopeCxFix_rels, bRels_reverse, out_rels _ _ _ _ _ _ _ hwf.1 hwf.2 h, bRels]

/-! ## `:is(...)`, `:has(...)` and `:not(...)` as the only place of `.S` -/

theorem scopeRelsFix_append (sc : List Nat) (hp b st : Bool) (l m acc : List Rel) :
    scopeRelsFix sc hp b st (l ++ m) acc =
      scopeRelsFix sc hp (bumpedAfter sc b l) st m (scopeRelsFix sc hp b st l acc) := by
  induction l generalizing b acc with
  | nil => rw [scopeRelsFix]; simp [bumpedAfter]
  | cons r rs ih =>
    obtain ⟨i, comb, sels⟩ := r
    rw [List.cons_append, scopeRelsFix, scopeRelsFix]
    by_cases hg : selsGlobal sels = true
    · have hs : Rel.getsScope sc ⟨i, comb, sels⟩ = false := by simp [Rel.getsScope, Rel.isGlobal, hg]
      simp only [hg, ↓reduceIte]
      rw [ih]
      simp [bumpedAfter, hs]
    · simp only [hg, Bool.false_eq_true, ↓reduceIte]
      by_cases hs : Rel.getsScope sc ⟨i, comb, sels⟩ = true
      · simp only [hs, ↓reduceIte]
        rw [ih]
        simp [bumpedAfter, hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        simp [bumpedAfter, hs]

theorem scopeSimplesFix_append (sc : List Nat) (hp b : Bool) (l m : List Simple) :
    scopeSimplesFix sc hp b (l ++ m) = scopeSimplesFix sc hp b l ++ scopeSimplesFix sc hp b m := by
  induction l with
  | nil => simp [scopeSimplesFix]
  | cons s ss ih => simp [scopeSimplesFix, ih]

/-- Arguments that are each given `.S` count it once, uniformly (css.scope.specificity-is). -/
theorem scoped_args (D sc : List Nat) (hp : Bool) (a : List Cx) (hwf : wfList D a = true)
    (hne : allOut D a = false)
    (h : ∀ c ∈ a, D.contains c.id = false → scopedAsClass sc c.rels = true) :
    bList D (scopeListFix sc hp false a) = 1 ∧ uList D (scopeListFix sc hp false a) = true := by
  induction a with
  | nil => rw [allOut] at hne; exact absurd hne (by simp)
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    rw [wfList] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    have ih := ih hwf.2
    have h' : ∀ c ∈ cs, D.contains c.id = false → scopedAsClass sc c.rels = true :=
      fun c hc => h c (List.mem_cons_of_mem _ hc)
    rw [scopeListFix, bList, uList]
    rw [allOut] at hne
    by_cases hD : D.contains i = true
    · rw [ite_eq_left hD, ite_eq_left hD]
      rw [hD, Bool.true_and] at hne
      exact ih hne h'
    · have hD' : D.contains i = false := by simpa using hD
      rw [ite_eq_right hD, ite_eq_right hD]
      have h1 := scopedAsClass_one D sc hp ⟨i, rels⟩ (by simp [wfCx, hwf.1.1.1, hwf.1.2])
        (h _ (List.mem_cons_self ..) hD')
      rw [scopeCxFix_rels] at h1
      simp only at h1
      rw [h1.1, h1.2]
      by_cases ho : allOut D cs = true
      · have ho' : allOut D (scopeListFix sc hp false cs) = true := by rw [allOut_scope]; exact ho
        rw [(allOut_zero .zero D _ ho').2, uni_list D _ (allOut_zero .zero D _ ho').2, ho']
        exact ⟨rfl, rfl⟩
      · have := ih (by simpa using ho) h'
        rw [this.1, this.2]
        simp

/-- The largest of a list of specificities (sec-normative-references-css). -/
def maxSpc (l : List Spc) : Spc := l.foldr Spc.max .zero

/-- **Theorem (css.scope.specificity-is).** The arguments of `:is(...)`, `:has(...)` or `:not(...)`
    when (0,1,0) is not already added outside (state false): each argument with a scoped relative
    selector gets (0,1,0), once, the others keep their specificity, and the pseudo-class counts as
    its most specific argument, as in Selectors Level 4. (An argument whose only scoped relative
    selectors are inside a further pseudo-class is covered by `scope_gain`.) -/
theorem scoped_arguments_specificity (P : Spc) (D sc : List Nat) (hp : Bool) (a : List Cx)
    (hwf : wfList D a = true)
    (h : ∀ c ∈ a, D.contains c.id = false →
      scopedAsClass sc c.rels = true ∨ outRels sc c.rels = false) :
    sList P D (scopeListFix sc hp false a) =
      maxSpc ((a.filter fun c => !D.contains c.id).map fun c =>
        (sRels P D c.rels).add (.cls (if scopedAsClass sc c.rels then 1 else 0))) := by
  induction a with
  | nil => rw [scopeListFix, sList]; rfl
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    have ih := ih (by rw [wfList, Bool.and_eq_true] at hwf; exact hwf.2)
      (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [wfList] at hwf
    simp only [Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨⟨⟨h0, hns⟩, hr⟩, _⟩ := hwf
    rw [scopeListFix, sList, List.filter_cons]
    by_cases hD : D.contains i = true
    · simp only [hD, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact ih
    · have hD : D.contains i = false := by simpa using hD
      simp only [hD, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.map_cons]
      rw [ih]
      show _ = Spc.max _ (maxSpc _)
      congr 1
      have hg := (gain_rels P D sc hp false (bumpedAfter sc false rels) rels [] .zero false h0 hr
        (by rw [sRels, bRels]; exact Gain.refl _ _) (by rw [nRels])).1
      rw [(wRels_args hp P D rels hns).1, Spc.add_zero] at hg
      rw [sRels_fld, fldR_reverse _ _ _ Spc.add_assoc Spc.add_comm Spc.zero_add, ← sRels_fld]
      have hc : wfCx D ⟨i, rels⟩ = true := by simp [wfCx, h0, hr]
      by_cases hs : scopedAsClass sc rels = true
      · have h1 := scopedAsClass_one D sc hp ⟨i, rels⟩ hc hs
        rw [scopeCxFix_rels, bRels_reverse, uRels_reverse] at h1
        have := hg.2.2 h1.2
        rw [h1.1] at this
        rw [this, ite_eq_left hs]
      · have ho := (h _ (List.mem_cons_self ..) hD).resolve_left hs
        have h1 := out_rels D sc hp false (bumpedAfter sc false rels) rels [] h0 hr ho
        rw [h1, bRels] at hg
        rw [hg.eq_zero, ite_eq_right hs]
        rfl

/-- **Theorem (css.scope.specificity-is).** Let a complex selector, of a rule without an ancestor
    rule with local selectors, have no scoped relative selector itself (no step 2.c), and let one
    `:is(...)`, `:has(...)` or `:not(...)` in it have scoped arguments, the first scoped relative
    selector of each being given `.S`, while nothing else outside of `:where(...)` is scoped. Then the
    scope requirement inside the pseudo-class adds (0,1,0), once, whatever the number of arguments
    and of scoped relative selectors in them. A relative selector consisting only of `:is(...)`
    is the case `A = B = []`. -/
theorem scope_specificity_is (Q : Option (List Cx)) (D sc : List Nat) (ci : Nat) (pre post : List Rel)
    (i : Nat) (comb : Option Comb) (A B : List Simple) (n : String) (a : List Cx)
    (hn : n = "is" ∨ n = "has" ∨ n = "not")
    (hwf : wfCx D ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩ = true)
    (hh : Q.isSome = true → headOk ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩ = true)
    (hg : Rel.isGlobal ⟨i, comb, A ++ .pc n (some a) :: B⟩ = false)
    (hs : ∀ r ∈ pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post, r.getsScope sc = false)
    (hpre : outRels sc pre = false) (hpost : outRels sc post = false)
    (hA : outSels sc A = false) (hB : outSels sc B = false) (hne : allOut D a = false)
    (ha : ∀ c ∈ a, D.contains c.id = false → scopedAsClass sc c.rels = true) :
    effSpc (effCx Q D sc false ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩) =
      (written (Q.map (sList .zero [])) D
        ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩).add ⟨0, 1, 0⟩ := by
  have key : bRels D (scopeCxFix sc Q.isSome false
        ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩).rels = 1 ∧
      uRels D (scopeCxFix sc Q.isSome false
        ⟨ci, pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post⟩).rels = true := by
    have hst : bumpedAfter sc false (pre ++ ⟨i, comb, A ++ .pc n (some a) :: B⟩ :: post) = false := by
      simp only [bumpedAfter, Bool.false_or, List.any_eq_false]
      intro r hr
      simp [hs r hr]
    have hpb : bumpedAfter sc false pre = false := by
      simp only [bumpedAfter, Bool.false_or, List.any_eq_false]
      intro r hr
      simp [hs r (List.mem_append_left _ hr)]
    have hr := hs ⟨i, comb, A ++ .pc n (some a) :: B⟩ (by simp)
    have wfApp : ∀ l m : List Rel, wfRels D (l ++ m) = (wfRels D l && wfRels D m) := by
      intro l m
      induction l with
      | nil => simp [wfRels]
      | cons r rs ih => obtain ⟨_, _, _⟩ := r; simp [wfRels, ih, Bool.and_assoc]
    have wfsApp : ∀ l m : List Simple, wfSels D (l ++ m) = (wfSels D l && wfSels D m) := by
      intro l m
      induction l with
      | nil => simp [wfSels]
      | cons s ss ih => simp [wfSels, ih, Bool.and_assoc]
    have bApp : ∀ l m : List Rel, bRels D (l ++ m) = bRels D l + bRels D m := by
      intro l m
      rw [bRels_fld, bRels_fld, bRels_fld, fldR_append _ _ _ Nat.add_assoc Nat.zero_add]
    have bsApp : ∀ l m : List Simple, bSels D (l ++ m) = bSels D l + bSels D m := by
      intro l m
      rw [bSels_fld, bSels_fld, bSels_fld, fld_append _ _ _ Nat.add_assoc Nat.zero_add]
    have usApp : ∀ l m : List Simple, uSels D (l ++ m) = (uSels D l && uSels D m) := by
      intro l m
      rw [uSels_fld, uSels_fld, uSels_fld, fld_append _ _ _ Bool.and_assoc Bool.true_and]
    simp only [wfCx, Bool.and_eq_true, beq_iff_eq] at hwf
    obtain ⟨h0, hw⟩ := hwf
    rw [bApp, bRels, bsApp, bSels] at h0
    simp only [Nat.add_eq_zero_iff] at h0
    rw [wfApp, wfRels, wfsApp, wfSels] at hw
    simp only [Bool.and_eq_true] at hw
    obtain ⟨hwp, ⟨hwA, hwa, hwB⟩, hwq⟩ := hw
    obtain ⟨h0p, ⟨h0A, _, h0B⟩, h0q⟩ := h0
    have hl : (n == "is" || n == "where" || n == "has" || n == "not") = true := by
      rcases hn with rfl | rfl | rfl <;> rfl
    have hk : pcKind n = (.zero, true) := by
      rcases hn with rfl | rfl | rfl <;> exact pcKind_max (by simp)
    have hargs := scoped_args D sc Q.isSome a (by rw [wfS, ite_eq_left hl] at hwa; exact hwa) hne ha
    have hsels : bSels D (scopeSimplesFix sc Q.isSome false (A ++ .pc n (some a) :: B)) = 1 ∧
        uSels D (scopeSimplesFix sc Q.isSome false (A ++ .pc n (some a) :: B)) = true := by
      have h1 := out_sels D sc Q.isSome false A h0A hwA hA
      have h2 := out_sels D sc Q.isSome false B h0B hwB hB
      rw [scopeSimplesFix_append, scopeSimplesFix, scopeSimpleFix_logical _ _ _ _ _ hl, bsApp, usApp,
        bSels, uSels, h1, h2, uni_sels D _ h1, uni_sels D _ h2, bS, uS, hk]
      simp [hargs.1, hargs.2]
    have hgid : gidOk D (scopeSimplesFix sc Q.isSome false (A ++ .pc n (some a) :: B)) = true := by
      apply gidOk_scope
      apply gidOk_of_wf
      rw [wfsApp, wfSels, hwA, hwa, hwB]; rfl
    have hquiet : ∀ acc, uRels D acc = true →
        uRels D (scopeRelsFix sc Q.isSome false false post acc) = true := by
      intro acc
      have : ∀ (l acc : List Rel), bRels D l = 0 → wfRels D l = true → outRels sc l = false →
          (∀ r ∈ l, r.getsScope sc = false) → uRels D acc = true →
          uRels D (scopeRelsFix sc Q.isSome false false l acc) = true := by
        intro l
        induction l with
        | nil => intro acc _ _ _ _ h; rw [scopeRelsFix]; exact h
        | cons r rs ih =>
          intro acc h0 hw ho hs hu
          obtain ⟨j, cb, sels⟩ := r
          rw [wfRels, Bool.and_eq_true] at hw
          rw [bRels, Nat.add_eq_zero_iff] at h0
          rw [outRels, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at ho
          have hr := hs _ (List.mem_cons_self ..)
          have hs' := fun r hr => hs r (List.mem_cons_of_mem _ hr)
          rw [scopeRelsFix]
          by_cases hg : selsGlobal sels = true
          · simp only [hg, ↓reduceIte]
            refine ih _ h0.2 hw.2 ho.2 hs' ?_
            rw [uRels_global _ _ ⟨j, cb, sels⟩ _ hg hw.1, uni_sels D _ h0.1, hu]; rfl
          · simp only [hg, hr, Bool.false_eq_true, ↓reduceIte]
            refine ih _ h0.2 hw.2 ho.2 hs' ?_
            rw [uRels, (unwrap_measures .zero D _ (gidOk_scope D sc _ _ _ (gidOk_of_wf hw.1))).2.2.1,
              uni_sels D _ (out_sels D sc _ _ _ h0.1 hw.1 ho.1.2), hu]; rfl
      exact this post acc h0q hwq hpost
        (fun r hr => hs r (List.mem_append_right _ (List.mem_cons_of_mem _ hr)))
    have hpre0 : bRels D (scopeRelsFix sc Q.isSome false false pre []) = 0 := by
      rw [out_rels D sc Q.isSome false false pre [] h0p hwp hpre, bRels]
    rw [scopeCxFix_rels, bRels_reverse, uRels_reverse]
    simp only
    rw [hst, scopeRelsFix_append, hpb, scopeRelsFix]
    have hg' : selsGlobal (A ++ .pc n (some a) :: B) = false := hg
    simp only [hg', hr, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, hquiet _ ?_⟩
    · rw [out_rels D sc _ _ _ _ _ h0q hwq hpost, bRels, (unwrap_measures .zero D _ hgid).2.1,
        hsels.1, hpre0]
    · rw [uRels, (unwrap_measures .zero D _ hgid).2.2.1, hsels.2, uni_rels D _ hpre0]; rfl
  have := (scope_gain Q D sc false _ hwf hh).2.2 key.2
  rw [key.1] at this
  exact this

end SvelteStyle.Pkg17Styling08
