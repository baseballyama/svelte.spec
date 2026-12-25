/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the failures inside a start tag
  (sec-start-tags `StartTag`): the nonterminals that a path from an expression can invoke, and the
  positions of its failures. No failure inside a start tag is one that the rules of
  `Pkg15Components01Classify.lean` read.
-/
import SvelteSyntax.Pkg15Components01Names

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {stk : Stk} {i j k n m pm t : Nat}
  {Γ Γ₁ : Env} {a b : Expr}

/-- Whether an expression invokes only nonterminals of `R`, and not `@LexicalDeclaration`
    (sec-grammar-notation-productions). -/
def within (R : List Nat) : Expr → Bool
  | .ref k => R.contains k
  | .ext x => x != .lexicalDeclaration
  | .seq a b | .choice a b => within R a && within R b
  | .opt a | .star a | .plus a | .and a | .not a | .capture _ a => within R a
  | _ => true

/-- The nonterminals that `StartTag` can invoke, itself included (sec-start-tags, sec-attributes,
    sec-directives). -/
def startNTs : List Nat :=
  [55, 0, 56, 57, 110, 61, 94, 58, 1, 95, 180, 111, 114, 107, 96, 102, 181, 59, 60, 62, 112, 113, 115,
    116, 108, 109, 97, 98, 99, 101, 103, 104, 106, 2, 64, 63, 100, 105, 5, 4, 3]

theorem start_closed : startNTs.all (fun k => (grammar.rules[k]?).any (within startNTs)) = true := by
  decide +kernel

/-- A path stays within the nonterminals that its expression can invoke (sec-match). -/
theorem Chain.within {R : List Nat} (hR : R.all (fun k => (grammar.rules[k]?).any (within R)) = true)
    {e a : Expr} {i q : Nat} {Γ Δ : Env} {s : Stk} (h : Chain grammar S X e i Γ s a q Δ) :
    within R e = true → (∀ f ∈ s, f.1 ∈ R) ∧ Pkg15Components01.within R a = true := by
  induction h with
  | here => exact fun h => ⟨by simp, h⟩
  | capture _ ih => exact fun h => ih h
  | seqL _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | seqR _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | choiceL _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).1
  | choiceR _ _ ih => exact fun h => ih (Bool.and_eq_true_iff.mp h).2
  | opt _ ih => exact fun h => ih h
  | starIn _ ih => exact fun h => ih h
  | starNext _ _ ih => exact fun h => ih h
  | @plus a i Γ s t q Δ _ ih => exact fun h => ih (by simpa [Pkg15Components01.within] using h)
  | @call k b i Γ s t q Δ hk _ ih =>
    intro h
    have hm : k ∈ R := List.contains_iff_mem.mp h
    have hb := (List.all_eq_true.mp hR) k hm
    rw [hk] at hb
    obtain ⟨h1, h2⟩ := ih hb
    refine ⟨fun f hf => ?_, h2⟩
    rcases List.mem_append.mp hf with hf | hf
    · exact h1 f hf
    · rw [List.mem_singleton.mp hf]; exact hm

/-- A path does not leave the source text (sec-match). -/
theorem Chain.bound (hX : ExtSound External.mayBeEmpty S X)
    {e a : Expr} {i q : Nat} {Γ Δ : Env} {s : Stk} (h : Chain grammar S X e i Γ s a q Δ) :
    i ≤ S.size → q ≤ S.size := by
  induction h with
  | here => exact id
  | capture _ ih | seqL _ ih | choiceL _ ih | choiceR _ _ ih | opt _ ih | starIn _ ih | plus _ ih | call _ _ ih => exact ih
  | seqR hm _ ih | starNext hm _ ih => exact fun h => ih (Match.bound hX hm h rfl)

/-- A failure is not after the end of the source text (sec-grammar-notation-syntax-errors). -/
theorem TermFail.bound {a : Expr} {q p : Nat} {Δ : Env} {fs : Stk} {ex : Expected} (h : TermFail grammar S X fs Δ a q p ex)
    (hq : q ≤ S.size) : p ≤ S.size := by
  cases h with
  | @lit cps ci q hl =>
    unfold litK
    split
    · omega
    · obtain ⟨h1, h2, -⟩ := litFailAt_first hl
      have hs : litStep S (cps.take (litFailAt S cps ci q)) ci q = some (q + (cps.take (litFailAt S cps ci q)).length) := by
        simp [litStep, h2]
      have := litStep_bound hs hq
      rw [List.length_take] at this; omega
  | cls _ => exact hq
  | any _ => exact hq
  | ext _ =>
    split
    · unfold extFailPos
      have h1 := (List.takeWhile_sublist (l := (S.extract q S.size).toList) isWs).length_le
      simp only [Array.length_toList, Array.size_extract] at h1
      omega
    · exact hq
  | backref _ => exact hq
  | not _ => exact hq

/-- **The failures inside a start tag** (sec-start-tags): the innermost invocation is one of those
    that a start tag can make, no failure is after the end of the source text, and none is one of
    `@LexicalDeclaration`. -/
theorem startTag_fails (hA : Answers S X) (hn : n ≤ S.size) {fs : Stk} {p : Nat} {ex : Expected}
    (h : Fails S X (.ref 55) n Γ stk fs p ex) : p ≤ S.size ∧ verdict S p ⟨ex, fs⟩ = none ∧ DeclOk S X D ex := by
  obtain ⟨s, a, q, Δ, rfl, hc, ht⟩ := h
  have hw := Chain.within start_closed hc (by decide)
  refine ⟨TermFail.bound ht (Chain.bound hA.sound hc hn), ?_, ?_⟩
  · -- the outermost of the new frames is `StartTag`
    have hs : a = .ref 55 ∨ ∃ s', s = s' ++ [(55, n)] := by
      cases hc with
      | here => exact .inl rfl
      | call _ _ => exact .inr ⟨_, rfl⟩
    rcases hs with rfl | ⟨s', rfl⟩
    · cases ht
    have h24 : ∀ {f : Nat × Nat}, f ∈ s' ++ [(55, n)] → (f.1 == NT.OptionalWhiteSpace) = false →
        readNTs.contains f.1 = false := by
      intro f hf h0
      have := (by decide : ∀ k ∈ startNTs, k ≠ 0 → readNTs.contains k = false) f.1 (hw.1 f hf)
      exact this (by simpa using h0)
    cases s' with
    | nil => exact verdict_other rfl
    | cons f s' =>
      cases h0 : (f.1 == NT.OptionalWhiteSpace) with
      | false => exact verdict_other (h24 (by simp) h0)
      | true =>
        have hv : ∀ (g : Nat × Nat) (r : Stk), g ∈ s' ++ [(55, n)] → headVerdict S p ex g r = none := by
          intro g r hg
          have hg' : g.1 ∈ startNTs := hw.1 g (by simp only [List.cons_append, List.mem_cons]; exact .inr hg)
          have := (by decide : ∀ k ∈ startNTs, (k == NT.EndTag) = false ∧ (k == NT.ElementName) = false ∧
            (k == NT.ComponentElement) = false ∧ (k == NT.Text) = false) g.1 hg'
          simp [headVerdict, this]
        unfold verdict
        simp only [List.cons_append, dropWs, h0, ite_true]
        cases s' with
        | nil => exact hv _ _ (by simp)
        | cons g s' => exact hv _ _ (by simp)
  · intro d hd
    subst hd
    cases ht with
    | ext _ => cases hw.2

end SvelteSyntax.Pkg15Components01
