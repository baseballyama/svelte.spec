/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: a snippet block whose signature is not
  matched is rejected after any markup (snippet.syntax.type-parameters). `typeParameters_first` and
  `annotation_first` give the code when the snippet block is the first markup; here the top level
  has matched any items before it (`Reached`), and the source text is rejected.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Command

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-- No item of the top level matches at a snippet block whose signature is not matched
    (snippet.syntax.type-parameters): no other alternative of `Node` reads `{#snippet`. -/
theorem snippet_item_fails (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {P : Parser}
    (hD : DeclarationsBy S X P) {i k : Nat} {N : Forest} (hN : SnippetOpen S X [] i k N)
    (hx : X .snippetParameters k = none) : Match grammar S X topItem i [] none := by
  obtain ⟨-, -, sn, -⟩ := snippet_ends hX hU hN hx
  obtain ⟨hi, h, a, b, hh, htxt, -, -, -⟩ := hN
  have h35 : S[h]? = some 35 := by have := htxt.head (by decide); rw [this]; rfl
  have named : ∀ {n w}, opensWith n w = true →
      ((cps w)[0]? ≠ some 35 ∨ (cps w)[1]? ≠ some 115) → 1 < (cps w).length →
      Match grammar S X (.ref n) i [] none := by
    intro n w h1 h2 hl
    refine tag_fails h1 hi hh fun ht => ?_
    have e0 := htxt.agree ht 0 (by decide) (by omega)
    have e1 := htxt.agree ht 1 (by decide) hl
    rcases h2 with h2 | h2
    · exact h2 (by rw [List.getElem?_eq_getElem (by omega), ← e0]; rfl)
    · exact h2 (by rw [List.getElem?_eq_getElem hl, ← e1]; rfl)
  have hxd : X .lexicalDeclaration h = none := by
    cases hc : X .lexicalDeclaration h with
    | none => rfl
    | some d =>
      rw [hD, externalLexicalDeclaration_iff] at hc
      rcases hc.1 with h | h | h <;> have := h.1.head (by decide) <;> rw [h35] at this <;>
        exact absurd this (by decide)
  have m1 := lit1 (S := S) (X := X) (c := 123) (i := i) []
  simp only [hi, ite_true] at m1
  have dcl : Match grammar S X (.ref NT.DeclarationTag) i [] none := by
    have hb : grammar.rules[NT.DeclarationTag]? = some (.seq (.lit [123] false)
        (.seq (.ref NT.OptionalWhiteSpace) (.seq (.ext .lexicalDeclaration)
          (seqOf [.ws, .text "}"])))) := by decide +kernel
    have m3 := Match.ext (g := grammar) (S := S) (X := X) (x := .lexicalDeclaration) (i := h) (Γ := [])
    rw [hxd] at m3
    exact Match.ref (r := none) hb (.seqOk m1 (.seqOk ((optional_iff _ _ _).mpr ⟨h, rfl, hh⟩) (.seqFail m3)))
  have exp : Match grammar S X (.ref NT.ExpressionTag) i [] none := by
    have hb : grammar.rules[NT.ExpressionTag]? = some (.seq (.lit [123] false)
        (.seq (.ref NT.OptionalWhiteSpace) (.seq (.not (.ref NT.ExpressionTagReservedStart))
          (seqOf [.ext .expression, .ws, .text "}"])))) := by decide +kernel
    obtain ⟨p, hp⟩ := (reserved_match (S := S) (X := X) h []).1 (.inl h35)
    have m3 : Match grammar S X (.not (.ref NT.ExpressionTagReservedStart)) h [] none := by
      simpa using Match.not hp
    exact Match.ref (r := none) hb (.seqOk m1 (.seqOk ((optional_iff _ _ _).mpr ⟨h, rfl, hh⟩) (.seqFail m3)))
  have blk : Match grammar S X (.ref NT.Block) i [] none :=
    Match.ref (r := none) block_rule
      (.choiceNext (named (w := "#if") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "#each") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "#await") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "#key") (by decide +kernel) (by decide) (by decide)) sn))))
  have spe : Match grammar S X (.ref NT.SpecialTag) i [] none :=
    Match.ref (r := none) special_rule
      (.choiceNext (named (w := "@html") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "@render") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "@const") (by decide +kernel) (by decide) (by decide))
      (.choiceNext (named (w := "@debug") (by decide +kernel) (by decide) (by decide)) dcl))))
  have nod : Match grammar S X (.ref NT.Node) i [] none :=
    Match.ref (r := none) node_rule (.choiceNext (noStart_sound hi 4 _ _ (by decide +kernel))
      (.choiceNext (noStart_sound hi 4 _ _ (by decide +kernel)) (.choiceNext
        (noStart_sound hi 5 _ _ (by decide +kernel)) (.choiceNext blk (.choiceNext spe exp)))))
  rw [topItem_eq]
  exact .choiceNext (noStart_sound hi 4 _ _ (by decide +kernel)) (.choiceNext
    (noStart_sound hi 4 _ _ (by decide +kernel)) (.seqOk
      (not_none (noStart_sound hi 4 _ _ (by decide +kernel))) nod))

/-- **A snippet block whose signature is not matched is a syntax error**
    (snippet.syntax.type-parameters, notation.grammar.whole-input), after any items of the top
    level that are matched before it, whatever follows it. -/
theorem signature_rejected (hX : ExtSound External.mayBeEmpty S X) (hU : UnicodeBy S X) {P : Parser}
    (hD : DeclarationsBy S X P) {i k : Nat} {N : Forest} (hr : Reached S X i)
    (hN : SnippetOpen S X [] i k N) (hx : X .snippetParameters k = none) (XTs : Option Ext)
    (D : DeclOracle) : Int.syntaxErrorInt S X XTs D ≠ none := by
  intro hn
  obtain ⟨Γ, hm⟩ := (hr.accepted_iff hX XTs D).mp hn
  have hs := lt_size hN.brace
  have := hm.det (.starDone (snippet_item_fails hX hU hD hN hx))
  injection this with h
  injection h with h _
  omega

/-- **With [TS] false, the command rejects type parameters and parameter type annotations after any
    markup** (snippet.syntax.type-parameters): for all results of the parsers, where the top level
    comes to a snippet block and `<` stands after its name, or the ECMAScript parser does not read its
    parameter list. -/
theorem tagCore_rejected (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext) {i k : Nat}
    {N : Forest} (hr : Reached C.S (tagExt C.S false P X) i)
    (hN : SnippetOpen C.S (tagExt C.S false P X) [] i k N)
    (h : C.S[k]? = some 60 ∨ ∀ e, ¬ ParameterListAt C.S P k e) :
    ∃ e, tagCore C P PT X XT = .error (some e) := by
  obtain ⟨h1, h2, h3, h4⟩ := tagExt_spec C.S false P X
  have hx : tagExt C.S false P X .snippetParameters k = none := by
    rcases h with h | h
    · exact typeParameters_fail h3 hN h
    · cases hc : tagExt C.S false P X .snippetParameters k with
      | none => rfl
      | some e =>
        rw [h3, externalSnippetParameters_iff] at hc
        rcases hc with ⟨-, hc⟩ | ⟨hc, -⟩
        · exact absurd hc (h e)
        · cases hc.1
  have hne := signature_rejected h1 h4 h2 hr hN hx (some (tagExt C.S true PT XT)) P.declOracle
  obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hne
  exact ⟨e, tagCore_error C hts P PT X XT he⟩

end SvelteSyntax.Pkg10TemplateTags01
