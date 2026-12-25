/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the exception of
  markup.error.expression-runs-on (sec-fragments-syntax-errors) for a missing `}` before the `/>` of
  a self-closing tag. Where in the text the parse of an expression fails is an answer of the
  ECMAScript parser, so the exception is a layer over `syntaxCode` with one more oracle;
  `markupSyntaxCode` is what the command `syntax-code` runs.
-/
import SvelteSyntax.Pkg02Markup01Ends

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01

variable {S : Array Nat} {X : Ext}

/-- The answer of the ECMAScript parser for a position `a` where no prefix of the text parses as an
    expression: whether the parse fails at a `>` that directly follows a `/`, or in a regular
    expression literal that begins with `/>` and is not well-formed
    (markup.error.expression-runs-on). -/
abbrev SlashOracle := Nat → Bool

/-- The failure is at the expression of a chunk of an attribute or directive value (sec-attribute-values),
    not of the content of a `textarea`, a spread attribute, an attach tag or an expression tag. -/
def inValue (y : FailureL) : Bool :=
  match y.fail.stack, y.fail.expected with
  | (k, _) :: s, .ext .expression _ =>
    k == NT.AttributeValueExpression && !s.any fun (k, _) => k == NT.RegularElementTextareaContent
  | _, _ => false

/-- The exception of markup.error.expression-runs-on applies where the source text stops being
    matchable. -/
def slashValue (S : Array Nat) (X : Ext) (F : SlashOracle) : Bool :=
  let fl := (runL S X (fuel S.size)).2
  F fl.pos && fl.fails.any inValue

/-- **The code of the syntax error of a source text**, with the exception of
    markup.error.expression-runs-on: `expected_token` (with the retry of
    notation.syntax-error.ts-retry) instead of `js_parse_error`. -/
def markupSyntaxCode (S : Array Nat) (X : Ext) (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle) :
    Option String :=
  if syntaxCode S X XTs D = some "js_parse_error" ∧ slashValue S X F = true then
    some (withRetry S X XTs "expected_token")
  else syntaxCode S X XTs D

/-- The exception changes no code but `js_parse_error`, so that every other statement about
    `syntaxCode` holds for `markupSyntaxCode`. -/
theorem markupSyntaxCode_other (XTs : Option Ext) (D : DeclOracle) (F : SlashOracle)
    (h : syntaxCode S X XTs D ≠ some "js_parse_error") :
    markupSyntaxCode S X XTs D F = syntaxCode S X XTs D :=
  ite_eq_right fun h' => h h'.1

/-- Without a parse that fails at such a `/>`, the codes are the same. -/
theorem markupSyntaxCode_no_slash (XTs : Option Ext) (D : DeclOracle) {F : SlashOracle}
    (h : ∀ a, F a = false) : markupSyntaxCode S X XTs D F = syntaxCode S X XTs D :=
  ite_eq_right fun h' => by have := h'.2; simp [slashValue, h] at this

/-- `slashValue` in terms of the paths of Match, where the source text stops at `p`. -/
theorem slashValue_iff (hX : ExtSound External.mayBeEmpty S X) {F : SlashOracle} {p : Nat}
    (hs : StopsAt S X p) :
    slashValue S X F = true ↔ F p = true ∧ ∃ y, Fails S X p y ∧ inValue y = true := by
  unfold slashValue
  simp only [farthest_eq S X hX hs, Bool.and_eq_true, List.any_eq_true, mem_fails_iff S X hX hs]

/-- **markup.error.expression-runs-on**: where the text at `a` has no prefix that parses as an
    expression and the source text stops there, the code is `js_parse_error`, unless the parse
    fails at a `/>` as in the exception (`F a`) and the expression is in an attribute or directive
    value. -/
theorem expression_runs_on (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {F : SlashOracle} {a : Nat} (h : AtExpression S X a) (hw : ¬ WsAt S a)
    (he : X .expression a = none) (hs : StopsAt S X a) (ho : OneError S X D a 4)
    (hF : F a = true → ∀ y, Fails S X a y → inValue y = false) :
    markupSyntaxCode S X XTs D F = some "js_parse_error" := by
  have hc := expression_error hX XTs h hw he hs ho
  unfold markupSyntaxCode
  rw [ite_eq_right, hc]
  rintro ⟨-, h'⟩
  obtain ⟨h1, y, h2, h3⟩ := (slashValue_iff hX hs).mp h'
  rw [hF h1 y h2] at h3; cases h3

/-- **markup.error.expression-runs-on, the exception**: in the value of an attribute or directive,
    where the parse of the expression fails at the `/>` of a self-closing tag (`F a`), the code is
    `expected_token`, with the retry of notation.syntax-error.ts-retry. -/
theorem value_self_closing (hX : ExtSound External.mayBeEmpty S X) (XTs : Option Ext) {D : DeclOracle}
    {F : SlashOracle} {s i a Δ} (h : Reaches S X s (.ref NT.AttributeValueExpression) i Δ)
    (hi : S[i]? = some 123) (hw : WsRun S (i + 1) a) (he : X .expression a = none)
    (hs : StopsAt S X a) (ho : OneError S X D a 4)
    (ht : ∀ x ∈ s, x.1 ≠ NT.RegularElementTextareaContent) (hF : F a = true) :
    markupSyntaxCode S X XTs D F = some (withRetry S X XTs "expected_token") := by
  have hc := expression_error hX XTs (atExpression_value h hi hw) hw.2.2 he hs ho
  refine ite_eq_left ⟨hc, (slashValue_iff hX hs).mpr ⟨hF, ?_⟩⟩
  have hf := (((h.call rule_valueExpression).next (match_one hi Δ)).next (match_ws hw Δ)).first.fails
    (.ext he)
  have hp : parserExternal .expression = true := rfl
  rw [hp, ite_eq_left rfl, extFailPos_eq hw.2.2] at hf
  obtain ⟨L, hf⟩ := hf
  refine ⟨_, hf, ?_⟩
  simp only [inValue, beq_self_eq_true, Bool.true_and, Bool.not_eq_true', List.any_eq_false,
    beq_iff_eq]
  exact fun x hx => ht x hx

end SvelteSyntax.Pkg02Markup01
