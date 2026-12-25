/-
  Annex D.4 (SvelteSyntax), work package 00-front-05: **notation.external.module-goal**. The recognizer `ecmaExt` takes every
  answer from the parser for the *Module* goal symbol, whose code is strict mode code (ECMA-262 11.2.2). A text
  that this parser rejects and that the parser for the *Script* goal symbol accepts (`StrictError`), as `010` or a `with`
  statement, is rejected with `js_parse_error`, wherever ECMAScript is embedded.
-/
import SvelteSyntax.Pkg00Front05Req

namespace SvelteSyntax.Pkg00Front05

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg00Front04 (firstCode noteCode Code TsNodes BadExpression bad_expression
  PatternPlace bad_parameters Reads declaration_code ErrorAt Condition TagCondition js_parse_error_default)
open SvelteSyntax.Pkg10TemplateTags01 (Parser ParametersBy DeclarationsBy tagExt_spec WordAt Balanced)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead)
open SvelteSyntax.Pkg02Markup01 (Reaches)

variable {Es : Ecmas} {S : Array Nat} {ts : Bool} {X : Ext} {D : DeclOracle} {XTs : Option Ext} {T : TsNodes} {κ : Kind}
  {i j k q e t u v w p : Nat}

/-- **A text of embedded ECMAScript that is an error only in strict mode code**: the parser for the *Script* goal symbol accepts
    it at `i`, and the parser for the *Module* goal symbol does not. For a collection, a pattern, formal parameters, a
    declaration and a script the external nonterminal reads other productions than *Expression*. -/
inductive StrictError (Es : Ecmas) (ts : Bool) (S : Array Nat) : External → Nat → Prop
  | expression {i f r : Nat} {m : Node} : Parsed (Es .script ts).assignment S i m f r →
      (∀ m f r, ¬ Parsed (Es .module ts).assignment S i m f r) → StrictError Es ts S .expression i
  | collection {i e : Nat} {m : Node} : EachRead (Es .script ts).assignment S i m e →
      (∀ m e, ¬ EachRead (Es .module ts).assignment S i m e) → StrictError Es ts S .eachBlockExpression i
  | pattern {i e : Nat} : Bind (Es .script ts) S .pattern i e → (∀ e, ¬ Bind (Es .module ts) S .pattern i e) →
      StrictError Es ts S .pattern i
  | parameters {i e : Nat} : ((Es .script ts).parser S).parameters i = some e → ((Es .module ts).parser S).parameters i = none →
      StrictError Es ts S .snippetParameters i
  | declaration {i e p : Nat} : ((Es .script ts).parser S).statement i = .declaration e →
      ((Es .module ts).parser S).statement i = .fails p → p < S.size → StrictError Es ts S .lexicalDeclaration i
  | program {i k : Nat} : externalProgram (Es .script ts) S i = some k → externalProgram (Es .module ts) S i = none →
      StrictError Es ts S .program i

/-- The external nonterminal fails on such a text (a parameter list is after the `(`, sec-externalsnippetparameters). -/
theorem StrictError.none {y : External} (h : StrictError Es ts S y i) (hy : y ≠ .snippetParameters) (hi : i ≤ S.size) :
    ecmaExt Es S ts X y i = none := by
  cases h with
  | expression _ h => exact no_expression hi h
  | collection _ h =>
    rw [ecmaExt_each]
    cases h' : eachExpression (Es .module ts).assignment S i with
    | none => rfl
    | some p => exact absurd ((eachExpression_iff hi).mp h') (h _ _)
  | pattern h' h =>
    refine no_binding ?_ h
    cases h' with
    | object h => exact .inl h
    | array h => exact .inr h
  | parameters => exact absurd rfl hy
  | declaration _ h =>
    have := (tagExt_spec S ts ((Es .module ts).parser S) (inner (Es .module ts) S ts X)).2.1 i
    show Pkg10TemplateTags01.tagExt _ _ _ _ _ _ = _
    rw [this]
    unfold Pkg10TemplateTags01.externalLexicalDeclaration
    rw [h]
    split
    · rfl
    · split <;> rfl
  | program _ h =>
    have : ecmaExt Es S ts X .program i = guardExt S (inner (Es .module ts) S ts X) .program i := rfl
    rw [this]
    unfold guardExt
    have : inner (Es .module ts) S ts X .program i = externalProgram (Es .module ts) S i := rfl
    rw [this, h]

/-- **The places of embedded ECMAScript** in a component where a text begins at `q`, with the external nonterminal that reads it: a
    plain expression tag; after the name of a block tag, in the key of an each block and after the name of a special tag
    (`BadExpression`, for any text there that does not match); a destructuring pattern, whose brackets match; the
    parameters of a snippet, whose parentheses match; a declaration tag; and any place that Match reaches (`Reaches`), as a
    script, an attribute value, a spread attribute or an attachment, when no other error condition is at the same position
    (sec-grammar-notation-syntax-errors: with more than one error condition, the code is that of one of them). -/
inductive Embedded (Es : Ecmas) (S : Array Nat) (ts : Bool) (X : Ext) (D : DeclOracle) : External → Nat → Prop
  | expressionTag {t u : Nat} {κ : Kind} : Open S (ecmaExt Es S ts X) D t κ → ExprTagAt S (ecmaExt Es S ts X) D t u → u < S.size →
      Embedded Es S ts X D .expression u
  | tag {t q : Nat} {y : External} : y = .expression ∨ y = .eachBlockExpression → q ≤ S.size →
      (ecmaExt Es S ts X y q = none → BadExpression S (ecmaExt Es S ts X) D t) → Embedded Es S ts X D y q
  | pattern {t q k : Nat} : PatternPlace S (ecmaExt Es S ts X) D t q → BracketAt S q (.closed k) → Embedded Es S ts X D .pattern q
  | parameters {t u v w e : Nat} {κ : Kind} : Open S (ecmaExt Es S ts X) D t κ → SnippetTag S t u →
      NameRead S (ecmaExt Es S ts X) u v → ParenAt S ts v w → S[w]? = some 40 → Balanced S (w + 1) e → S[e]? = some 41 →
      Embedded Es S ts X D .snippetParameters (w + 1)
  | declaration {t u : Nat} {κ : Kind} : D = ((Es .module ts).parser S).declOracle → Open S (ecmaExt Es S ts X) D t κ →
      S[t]? = some 123 → WsRun S (t + 1) u → Reads S (ecmaExt Es S ts X) ((Es .module ts).parser S) →
      WordAt S (ecmaExt Es S ts X) u "let" ∨ WordAt S (ecmaExt Es S ts X) u "const" ∨ WordAt S (ecmaExt Es S ts X) u "type" →
      Embedded Es S ts X D .lexicalDeclaration u
  | reached {s : List (Nat × Nat)} {Δ : Env} {y : External} {q : Nat} : Reaches S (ecmaExt Es S ts X) s (.ext y) q Δ → q ≤ S.size →
      y = .program ∨ y = .expression ∨ y = .eachBlockExpression → ErrorAt S (ecmaExt Es S ts X) D (extFailPos S q) →
      (∀ c, Condition S (ecmaExt Es S ts X) ts (extFailPos S q) c ∨ TagCondition S (ecmaExt Es S ts X) (extFailPos S q) c →
        c = "js_parse_error") → Embedded Es S ts X D y q

/-- **notation.external.module-goal**: at every place of embedded ECMAScript (`Embedded`), a text that is an error only in strict mode code
    (`StrictError`: the parser for *Script* accepts it) is rejected with `js_parse_error`, for every source text
    and every parser; and the parser for *Script* is never asked: two families of parsers with the same parsers for
    *Module* give the same recognizer. -/
theorem module_goal (hS : ∀ (i c : Nat), S[i]? = some c → c < 0x110000) {y : External} (h : StrictError Es ts S y q)
    (hp : Embedded Es S ts X D y q) (hts : XTs.isNone = ts) :
    noteCode S (ecmaExt Es S ts X) XTs T D = some "js_parse_error" ∧
      ∀ Es' : Ecmas, (∀ ts, Es' .module ts = Es .module ts) → ecmaExt Es' S ts X = ecmaExt Es S ts X := by
  refine ⟨?_, fun Es' h => by unfold ecmaExt; rw [h]⟩
  cases hp with
  | expressionTag ho ht hu =>
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    exact expression_tag_bad ht.brace ht.space ht.marker ecmaExt_answers ho ht.noDecl ht.noError (h.none (by simp) (Nat.le_of_lt hu)) hu
  | tag hy hq hb =>
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    exact bad_expression ecmaExt_answers (hb (h.none (by rcases hy with rfl | rfl <;> simp) hq))
  | pattern hp hb =>
    cases h with
    | pattern h1 h2 =>
      refine pattern_invalid hS hp ?_ h2 hb hts
      cases h1 with
      | object h => exact .inl h
      | array h => exact .inr h
  | parameters ho ht hn hw h40 hb he =>
    cases h with
    | parameters _ h2 =>
      refine js_note ?_
      rintro _ rfl
      rw [hts]
      exact bad_parameters ecmaExt_answers (tagExt_spec S ts _ _).2.2.1 ho ht hn hw h40 hb he h2
  | declaration hD ho hb hw hr hword =>
    subst hD
    cases h with
    | declaration _ h2 h3 =>
      refine js_note ?_
      rintro _ rfl
      rw [hts]
      exact (declaration_code ecmaExt_answers (tagExt_spec S ts _ _).2.1 hr ho hb hw hword h2).2 h3
  | reached h1 hq hy hE hu =>
    refine js_note ?_
    rintro _ rfl
    rw [hts]
    exact js_parse_error_default ecmaExt_answers.sound h1 hy (h.none (by rcases hy with rfl | rfl | rfl <;> simp) hq) hE hu

end SvelteSyntax.Pkg00Front05
