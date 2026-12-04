/-
  Annex D.5 (SvelteStatic), rows 01, 02 and Annex C: the unified early phase of a source text
  (sec-annex-d-static-unified). `earlyUnified` is preprocessing, the grammar, `constructFull` (with
  style sheets) and `checkUnifiedFull`, which decides every compile code of Annex C that
  SvelteStatic decides for a component (`tag_invalid_name` included; `css_unused_selector` is
  decided by SvelteStyle); for a source text that the grammar does not match, the code is that of
  `syntaxErrorInt` (sec-annex-d-syntax-errors-int). The executable runs the same composition as
  two commands: `ast-int` (which evaluates `constructFull` or `syntaxErrorInt`) and then
  `check-unified` (which evaluates `checkUnifiedFull` on the component that `ast-int` printed);
  `earlyUnified` itself is evaluated only through that composition.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.UnifiedFull

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es

/-! ## The early phase from the source text -/

/-- The result of the unified early phase (sec-diagnostic-codes): a syntax error
    (sec-grammar-notation-syntax-errors), or the abstract syntax with its diagnostics. -/
inductive EarlyU where
  | syntaxError (e : SvelteSyntax.Errors.SyntaxError)
  | checked (c : Component) (ds : List UDiag)

/-- **The unified early phase of a source text** (sec-preprocesscomponentsource,
    sec-grammar-notation-goal, sec-style-sheet-abstract-syntax,
    sec-grammar-notation-syntax-errors, sec-diagnostic-codes): `constructFull` of the match of
    the grammar, and `checkUnifiedFull` of it (every compile code of Annex C that SvelteStatic
    decides, `tag_invalid_name` included); for a source text that the grammar does not match, the
    syntax error of `syntaxErrorInt` (sec-annex-d-syntax-errors-int). `ts` is [TS], `X` and `XTs`
    the answers of the external nonterminals, `D` the answers of the ECMAScript parser for
    ExternalLexicalDeclaration, and `u` the inputs of `checkUnified`; all are parameters. -/
def earlyUnified (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput) : EarlyU :=
  let C := buildCtx input ts refs u.syntax.toJsSyntax
  match SvelteSyntax.Full.constructFull C X with
  | some c => .checked c (checkUnifiedFull u c)
  | none =>
    match SvelteSyntax.Int.syntaxErrorInt C.S X (if ts then none else some XTs) D with
    | some e => .syntaxError e
    | none => .checked default []

/-- **Syntax errors are exactly the source texts that the grammar does not match**
    (sec-grammar-notation-goal, notation.grammar.whole-input), for every answer of the external
    nonterminals that respects sec-external-nonterminals-conventions; the error is the one of
    `syntaxErrorInt`. -/
theorem earlyUnified_syntaxError_iff (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput)
    (hX : SvelteSyntax.ExtSound SvelteSyntax.External.mayBeEmpty (sourceOf input) X) :
    (∃ e, earlyUnified input ts refs X XTs D u = .syntaxError e) ↔
      ¬ ∃ Γ, SvelteSyntax.Match SvelteSyntax.Generated.grammar (sourceOf input) X
        (.ref SvelteSyntax.Generated.goal) 0 [] (some ((sourceOf input).size, Γ)) := by
  have hiff := SvelteSyntax.Full.constructFull_iff (buildCtx input ts refs u.syntax.toJsSyntax) X hX
  have hint := SvelteSyntax.Int.syntaxErrorInt_none_iff (sourceOf input) X
    (if ts then none else some XTs) D hX
  simp only [buildCtx] at hiff hint
  unfold earlyUnified
  simp only [buildCtx]
  constructor
  · rintro ⟨e, he⟩ hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hiff.mpr hm)
    rw [hc] at he
    cases he
  · intro hn
    have hnone : SvelteSyntax.Full.constructFull
        { S := sourceOf input, ts, refs, topLevel := u.syntax.toJsSyntax.topLevel } X = none := by
      cases h : SvelteSyntax.Full.constructFull
          { S := sourceOf input, ts, refs, topLevel := u.syntax.toJsSyntax.topLevel } X with
      | none => rfl
      | some c => exact absurd (hiff.mp (by simp [h])) hn
    rw [hnone]
    cases h2 : SvelteSyntax.Int.syntaxErrorInt (sourceOf input) X (if ts then none else some XTs) D with
    | none => exact absurd (hint.mp h2) hn
    | some e => exact ⟨e, rfl⟩

/-- **The diagnostics of an accepted source text are those of `checkUnifiedFull` on its abstract
    syntax**, constructed with its style sheets from a match of the whole source text
    (sec-grammar-notation-abstract-syntax, sec-style-sheet-abstract-syntax). -/
theorem earlyUnified_checked (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput)
    (hX : SvelteSyntax.ExtSound SvelteSyntax.External.mayBeEmpty (sourceOf input) X)
    {Γ : SvelteSyntax.Env}
    (hm : SvelteSyntax.Match SvelteSyntax.Generated.grammar (sourceOf input) X
      (.ref SvelteSyntax.Generated.goal) 0 [] (some ((sourceOf input).size, Γ))) :
    ∃ c, SvelteSyntax.Full.constructFull (buildCtx input ts refs u.syntax.toJsSyntax) X = some c ∧
      earlyUnified input ts refs X XTs D u = .checked c (checkUnifiedFull u c) := by
  have hiff := SvelteSyntax.Full.constructFull_iff (buildCtx input ts refs u.syntax.toJsSyntax) X hX
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hiff.mpr ⟨Γ, hm⟩)
  refine ⟨c, hc, ?_⟩
  unfold earlyUnified
  simp only at hc ⊢
  rw [hc]

/-- **`tag_invalid_name` of a source text that the grammar accepts** (markup.name.invalid,
    sec-isvalidelementname, sec-iscomponentname, notation.grammar.whole-input): the early phase
    constructs the abstract syntax `c` from the match, and reports `tag_invalid_name` at a span
    exactly when an element of a fragment that the walk visits has that span and a tag name that
    is neither IsValidElementName nor IsComponentName. -/
theorem earlyUnified_tagInvalid (input : List Nat) (ts : Bool) (refs : SvelteSyntax.NamedRefs)
    (X XTs : SvelteSyntax.Ext) (D : SvelteSyntax.Full.DeclOracle) (u : UInput)
    (hX : SvelteSyntax.ExtSound SvelteSyntax.External.mayBeEmpty (sourceOf input) X)
    {Γ : SvelteSyntax.Env}
    (hm : SvelteSyntax.Match SvelteSyntax.Generated.grammar (sourceOf input) X
      (.ref SvelteSyntax.Generated.goal) 0 [] (some ((sourceOf input).size, Γ))) :
    ∃ c ds, earlyUnified input ts refs X XTs D u = .checked c ds ∧ ∀ sp,
      (⟨.new .tag_invalid_name, sp⟩ : UDiag) ∈ ds ↔
        ∃ v ∈ (u.ctx c).visits, ∃ e, Node.element e ∈ v.nodes ∧ e.span = sp ∧
          ¬ ValidName e.name.toList ∧ ¬ ComponentName u.side.uni e.name.toList := by
  obtain ⟨c, _, he⟩ := earlyUnified_checked input ts refs X XTs D u hX hm
  exact ⟨c, _, he, fun sp => checkUnifiedFull_tagInvalid u c sp⟩

end SvelteStatic.Unified
