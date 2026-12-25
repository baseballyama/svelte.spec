/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the codes of sec-grammar-notation-syntax-errors,
  sec-identifier-syntax-errors, sec-bracket-matching, sec-externalpattern and
  sec-externalsnippetparameters at the places of the grammar where the construct is required, for every
  source text and inside every open construct (`Open`, sec-blocks-syntax-errors), whatever follows. The
  statements are about `firstCode`; `Code.of` and `noteCode_spec` give the code after
  notation.syntax-error.ts-retry.

  Where a block tag, a special tag or a declaration tag is being read, these theorems need no hypothesis on
  other errors. For the other places see `Pkg00Front04Default`.
-/
import SvelteSyntax.Pkg00Front04Tag
import SvelteSyntax.Pkg10TemplateTags02Snippet

namespace SvelteSyntax.Pkg00Front04

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser ParametersBy ParameterListAt Balanced
  externalSnippetParameters_iff)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead Spaced paren_none paren_run no_name reserved_at_word
  list_code open_code)

variable {S : Array Nat} {X : Ext} {D : DeclOracle} {i j k n pm t u v w q e p : Nat} {c : String} {Γ : Env}
  {ts : Bool} {κ : Kind} {P : Parser} {o : BracketEnd}

/-- A rejection for every second match, as a value of `firstCode`. -/
theorem place (hA : Answers S X) (h : ∀ XTs : Option Ext, XTs.isNone = ts → Rejected S X XTs D c pm)
    (hk : keep.contains c = true ∨ (pm < S.size ∧ c = "unexpected_eof") := by exact .inl rfl) :
    firstCode S X ts D = some c := firstCode_of hA.sound (h _ self_isNone) hk

/-! ## notation.syntax-error.expected-whitespace -/

/-- **The places that require `__`** in the opening tag of a block, in a clause and in a special tag
    (sec-blocks-syntax, sec-each-block-syntax, sec-await-block-syntax, sec-snippet-block-syntax,
    sec-special-tags): after the name of the block, after `as`, after `then` and `catch` with a value, and
    after `@html`, `@render` and `@const`. -/
inductive SpacePlace (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) : Nat → Prop
  | block {κ : Kind} {u : Nat} {kw : List Nat} {y : External} : Open S X D t κ → Tag S t u 35 → ExprTag kw y →
      litAt S false kw u = true → SpacePlace S X D t (u + kw.length)
  | snippet {κ : Kind} {u : Nat} : Open S X D t κ → SnippetTag S t u → SpacePlace S X D t (u + 8)
  | context {κ : Kind} {u i : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → litAt S false [97, 115] i = true → SpacePlace S X D t (i + 2)
  | value {κ : Kind} {u i : Nat} {kw : List Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kAwait u = true →
      ExprRead S X .expression (u + 6) i → kw = kThen' ∨ kw = kCatch' → litAt S false kw i = true →
      S[i + kw.length]? ≠ some 125 → SpacePlace S X D t (i + kw.length)
  | thenTag {u : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitThen → Tag S t u 58 →
      litAt S false kThen u = true → S[u + 5]? ≠ some 125 → SpacePlace S X D t (u + 5)
  | catchTag {u : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitCatch → Tag S t u 58 →
      litAt S false kCatch u = true → S[u + 6]? ≠ some 125 → SpacePlace S X D t (u + 6)
  | special {κ : Kind} {u k : Nat} {w : String} : Open S X D t κ → Tag S t u 64 → Spaced k w →
      hasAt S (u + 1) w = true → SpacePlace S X D t (u + 1 + w.length)

/-- **notation.syntax-error.expected-whitespace**: where `__` is required and the next code point is not white space,
    or the source text ends, the code is `expected_whitespace`, whatever follows. -/
theorem missing_whitespace (hA : Answers S X) (h : SpacePlace S X D t p) (hw : ¬ WsAt S p) :
    firstCode S X ts D = some "expected_whitespace" := by
  have hrun : ∀ {p}, ¬ WsAt S p → ∀ e, WsRun S p e → e = p := by
    intro p hw e he
    rcases Nat.lt_or_eq_of_le he.1 with h | h
    · exact absurd (he.2.1 p (Nat.le_refl _) h) hw
    · exact h.symm
  cases h with
  | block ho ht hk hl => exact place hA fun _ _ => expression_unreadable hA ho ht hk hl (.ws hw)
  | snippet ho ht =>
    exact firstCode_blk hA.sound (Pkg10TemplateTags02.snippet_whitespace hA ho ht hw) rfl
  | context ho ht hl he has => exact place hA fun _ _ => each_opening hA ho ht hl he (.context has (.ws hw))
  | value ho ht hl he hk hkw h125 =>
    exact place hA fun _ _ => await_opening hA ho ht hl he
      (.value hk hkw (fun e he => by rw [hrun hw e he]; exact h125) (.ws hw))
  | thenTag ho hL ht hl h125 =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact place hA fun _ _ => then_tag hA hx hL ht.brace ht.space hl (.value h125 (.ws hw))
  | catchTag ho hL ht hl h125 =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact place hA fun _ _ => catch_tag hA hx hL ht.brace ht.space hl (.value h125 (.ws hw))
  | special ho ht hk hs => exact firstCode_blk hA.sound (Pkg10TemplateTags02.name_whitespace hA ho ht hk hs hw) rfl

/-! ## notation.identifier.error-expected, notation.identifier.error-reserved -/

/-- **The places that require `Identifier`** in block tags: the index of an each block
    (sec-each-block-syntax) and the name of a snippet (sec-snippet-block-syntax). -/
inductive NamePlace (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) : Nat → Prop
  | index {κ : Kind} {u i e v q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → ContextRead S X i e → WsRun S e v → S[v]? = some 44 →
      WsRun S (v + 1) q → NamePlace S X D t q
  | snippet {κ : Kind} {u q : Nat} : Open S X D t κ → SnippetTag S t u → u + 8 < q → WsRun S (u + 8) q →
      NamePlace S X D t q

theorem missing_name (hA : Answers S X) (h : NamePlace S X D t q) (hi : IdentCode S X q [] c) :
    firstCode S X ts D = some c := by
  have hk : keep.contains c = true := by cases hi <;> rfl
  cases h with
  | index ho ht hl he hc hv h44 hq =>
    exact place hA (fun _ _ => each_opening hA ho ht hl he (.index hc hv h44 hq hi)) (.inl hk)
  | snippet ho ht hlt hq => exact place hA (fun _ _ => snippet_opening hA ho ht.tag ht.lit (.name hlt hq hi)) (.inl hk)

/-- **notation.identifier.error-expected** and **notation.identifier.error-reserved**: where `Identifier` is
    required and no `IdentifierStart` matches (also at the end of the source text), the code is
    `expected_identifier`; where one of the 48 template reserved words is the whole name, it is
    `unexpected_reserved_word`. -/
theorem identifier_codes (hA : Answers S X) (hU : Unicode S X) (h : NamePlace S X D t q) :
    (isIdentifierStartAt S X q = false → firstCode S X ts D = some "expected_identifier") ∧
      ∀ w ∈ Pkg00Front02.reservedWords, WordAt S X q w → firstCode S X ts D = some "unexpected_reserved_word" :=
  ⟨fun hs => missing_name hA h (no_name hU hs), fun _ hw hr => missing_name hA h (.reserved (reserved_at_word hU hw hr))⟩

/-! ## @Pattern -/

/-- **The places that require `@Pattern`** (sec-external-pattern): the context of an each block, and the value of `then`
    and `catch`, in the opening tag of an await block or in a clause. In the opening tag, `}` after `then`
    or `catch` is not a value. The pattern of `{@const` (sec-special-tags), where the source text does not end before it. -/
inductive PatternPlace (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) : Nat → Prop
  | context {κ : Kind} {u i q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → litAt S false [97, 115] i = true → i + 2 < q →
      WsRun S (i + 2) q → PatternPlace S X D t q
  | value {p q : Nat} : ValuePlace S X D t p → p < q → WsRun S p q → (∀ u, Tag S t u 35 → S[q]? ≠ some 125) →
      PatternPlace S X D t q
  | constTag {κ : Kind} {u q : Nat} : Open S X D t κ → Tag S t u 64 → hasAt S (u + 1) "const" = true → u + 6 < q →
      WsRun S (u + 6) q → q < S.size → PatternPlace S X D t q

/-- The code of a pattern that is not read is that of ExternalPattern (sec-externalpattern). -/
theorem bad_pattern (hA : Answers S X) (hU : Unicode S X) (h : PatternPlace S X D t q) (hx : X .pattern q = none)
    (hc : PatternCode S X q c) : firstCode S X ts D = some c := by
  have hk : keep.contains c = true ∨ (q < S.size ∧ c = "unexpected_eof") := by
    cases hc with
    | bracket h h' h'' =>
      have h1 := extCode_keep (S := S) (X := X) (ts := ts) (y := .pattern) (by simp [tagExternals]) q
      rw [PatternCode.eq hA hU (.bracket h h' h'')] at h1
      exact h1.imp_right fun h2 => ⟨(Array.getElem?_eq_some_iff.mp h).1, h2⟩
    | _ => exact .inl rfl
  cases h with
  | context ho ht hl he has hlt hq => exact place hA (fun _ _ => each_pattern hA hU ho ht hl he has hlt hq hx hc) hk
  | value hv hlt hq h125 => exact place hA (fun _ _ => await_pattern hA hU hv hlt hq h125 hx hc) hk
  | constTag ho ht hw hlt hq hs =>
    rw [← hc.eq hA hU]
    exact special_parse hA ho ht hw (.pattern hlt hq hx) hs

/-- `@Pattern` begins where an identifier can start, at `{` or at `[` (sec-externalpattern steps 1 and 2). -/
def PatternBegins (S : Array Nat) (X : Ext) : Prop :=
  ∀ i j, X .pattern i = some j → isIdentifierStartAt S X i = true ∨ S[i]? = some 123 ∨ S[i]? = some 91

/-- **notation.external.pattern.error-expected**: a pattern that begins with a code point that cannot start an
    identifier and is not `{` or `[` (or is missing at the end of the source text) is rejected with
    `expected_pattern`. `PatternBegins`: `@Pattern` matches no such text (steps 1 and 2). -/
theorem pattern_expected (hA : Answers S X) (hU : Unicode S X) (hP : PatternBegins S X) (h : PatternPlace S X D t q)
    (hs : isIdentifierStartAt S X q = false) (h1 : S[q]? ≠ some 123) (h2 : S[q]? ≠ some 91) :
    firstCode S X ts D = some "expected_pattern" := by
  have hn : NoName S X q := by
    apply Classical.byContradiction
    intro hn
    rw [(start_iff hU).mpr hn] at hs; cases hs
  have hx : X .pattern q = none := by
    cases hx : X .pattern q with
    | none => rfl
    | some j =>
      rcases hP q j hx with h | h | h
      · rw [h] at hs; cases hs
      · exact absurd h h1
      · exact absurd h h2
  exact bad_pattern hA hU h hx (.expected hn h1 h2)

/-- **notation.external.pattern.error-bracket**, **notation.external.pattern.error-unterminated**,
    **notation.external.bracket-matching.unterminated-string** and **notation.syntax-error.js-parse-error** for a
    pattern: `{` or `[` at `q`, and the text from there is not a pattern of the ECMAScript parser. Bracket matching
    ends in exactly one way (`Brackets`), which gives the code: at a closing bracket that is not the
    partner of the open one, `expected_token`; at the end of the source text with a bracket open,
    `unexpected_eof`; at the end of the source text inside a string or template literal,
    `unterminated_string_constant`; at the partner of the first bracket, `js_parse_error`. -/
theorem pattern_brackets (hA : Answers S X) (hU : Unicode S X) (h : PatternPlace S X D t q) (hx : X .pattern q = none)
    (h1 : S[q]? = some 123 ∨ S[q]? = some 91) :
    ∃ o, BracketAt S q o ∧ (∀ o', BracketAt S q o' → o' = o) ∧
      (o = .mismatch → firstCode S X ts D = some "expected_token") ∧
      (o = .unclosed → firstCode S X ts D = some "unexpected_eof") ∧
      (o = .inLiteral → firstCode S X ts D = some "unterminated_string_constant") ∧
      ∀ k, o = .closed k → firstCode S X ts D = some "js_parse_error" := by
  obtain ⟨o, ho⟩ : ∃ o, BracketAt S q o := by
    rcases h1 with h1 | h1
    · exact BracketAt.exists h1 (.inl rfl)
    · exact BracketAt.exists h1 (.inr rfl)
  have key : firstCode S X ts D = some o.code := bad_pattern hA hU h hx ho.pattern
  refine ⟨o, ho, fun o' ho' => ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨d, hd, -, hb⟩ := ho.read
    obtain ⟨d', hd', -, hb'⟩ := ho'.read
    rw [hd] at hd'; cases hd'
    have e1 := hb.scan (S.size + 1) (by omega)
    rw [hb'.scan (S.size + 1) (by omega)] at e1
    cases o <;> cases o' <;> simp_all [BracketEnd.result]
  · rintro rfl; exact key
  · rintro rfl; exact key
  · rintro rfl; exact key
  · rintro k rfl; exact key

/-- **notation.external.bracket-matching.unterminated-string** in the type parameters of a snippet, which bracket
    matching reads with the single pair `<>` when [TS] is true (sec-externalsnippetparameters step 2). -/
theorem type_parameters_literal (hA : Answers S X) (hP : ParametersBy S true X P) (ho : Open S X D t κ) (h : SnippetTag S t u)
    (hn : NameRead S X u v) (h60 : S[v]? = some 60) (hb : Brackets S (v + 1) [.angle] .inLiteral) :
    firstCode S X true D = some "unterminated_string_constant" := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx : X .snippetParameters v = none := by
    cases hx : X .snippetParameters v with
    | none => rfl
    | some e =>
      rw [hP, externalSnippetParameters_iff] at hx
      rcases hx with ⟨h6, -⟩ | ⟨-, c, h6, -⟩
      · exact absurd ⟨rfl, h60⟩ h6
      · rw [hb.scan (S.size + 1) (by omega)] at h6; cases h6
  refine place (pm := v) hA fun XTs hts => ?_
  have hr := snippet_opening (XTs := XTs) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rwa [hts, typeParams_code h60 hb (.inr rfl)] at hr

/-! ## notation.syntax-error.js-parse-error -/

/-- **The places in block tags and special tags that require an expression** that the ECMAScript parser does not read at `q`
    (sec-blocks-syntax): after the name of the block, in `{:else if`, and in the key of an each block; and those in
    special tags (sec-special-tags): after the name of `{@html`, `{@render` and `{@debug`, and after the `=` of `{@const`. -/
inductive BadExpression (S : Array Nat) (X : Ext) (D : DeclOracle) (t : Nat) : Prop
  | block {κ : Kind} {u q : Nat} {kw : List Nat} {y : External} : Open S X D t κ → Tag S t u 35 → ExprTag kw y →
      litAt S false kw u = true → u + kw.length < q → WsRun S (u + kw.length) q → X y q = none → BadExpression S X D t
  | elseIf {u w q : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true → WsRun S (u + 5) w →
      u + 5 < w → litAt S false [105, 102] w = true → w + 2 < q → WsRun S (w + 2) q → X .expression q = none →
      BadExpression S X D t
  | key {κ : Kind} {u i e f v q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → ContextRead S X i e → IndexRead S X e f → WsRun S f v →
      S[v]? = some 40 → WsRun S (v + 1) q → X .expression q = none → BadExpression S X D t
  | special {κ : Kind} {u k q : Nat} {w : String} : Open S X D t κ → Tag S t u 64 → hasAt S (u + 1) w = true →
      SpecialParse S X u k w .expression q → q < S.size → BadExpression S X D t

/-- **notation.syntax-error.js-parse-error**: where the ECMAScript parser rejects the text of a required
    expression, the code is `js_parse_error`, whatever the text is. -/
theorem bad_expression (hA : Answers S X) (h : BadExpression S X D t) : firstCode S X ts D = some "js_parse_error" := by
  cases h with
  | block ho ht hk hl hlt hq hx => exact place hA fun _ _ => expression_unreadable hA ho ht hk hl (.expr hlt hq hx)
  | elseIf ho ht hl hw hlt hl2 h1 h2 hx =>
    exact place hA fun _ _ => elseif_expression hA ho ht hl hw hlt hl2
      (.inl (h2.2.1 _ (Nat.le_refl _) h1)) (.inl (.expr h1 h2 hx))
  | key ho ht hl he hc hi hv h40 hq hx => exact place hA fun _ _ => each_opening hA ho ht hl he (.key hc hi hv h40 hq hx)
  | special ho ht hw hr hq => exact special_parse hA ho ht hw hr hq

/-- **notation.syntax-error.js-parse-error** for `@SnippetParameters`: a parameter list from `(` to the `)` that
    closes it, which the ECMAScript parser rejects. -/
theorem bad_parameters (hA : Answers S X) (hP : ParametersBy S ts X P) (ho : Open S X D t κ) (h : SnippetTag S t u)
    (hn : NameRead S X u v) (hw : ParenAt S ts v w) (h40 : S[w]? = some 40) (hb : Balanced S (w + 1) e)
    (he : S[e]? = some 41) (hbad : P.parameters (w + 1) = none) : firstCode S X ts D = some "js_parse_error" := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx := paren_none hP hw (by
    rintro e' ⟨m, h6, -, h7, -⟩
    obtain rfl := h6.unique (paren_run hw)
    rw [hbad] at h7; cases h7)
  refine place (pm := v) hA fun XTs hts => ?_
  have hr := snippet_opening (XTs := XTs) (D := D) hA ho h.tag h.lit (.params h1 h2 h3 h4 h5 hx)
  rwa [hts, list_code hw h40 hb he] at hr

/-! ## notation.syntax-error.expected-token -/

/-- **The places in tags where a literal terminal is required and absent** (sec-blocks-syntax, sec-special-tags,
    sec-expression-tag-syntax, sec-declaration-tag-syntax): the `)` that
    ends the key of an each block; the `}` after the key; the `}` after the expression of `{#if` and `{#key`; the
    `}` after the parameter list of a snippet; the `)` of a parameter list and its `(`; the `}` after the
    name in a closing tag; the literals after the expression, the context or the index of an each block and
    after the expression or the value of an await block; the `}` of an expression tag, of a special tag, of a declaration
    tag and of the tags `{:else if`, `{:then` and `{:catch`; the `=` of `{@const`. -/
inductive Absent (S : Array Nat) (X : Ext) (D : DeclOracle) (ts : Bool) (t : Nat) : Prop
  | keyParen {κ : Kind} {u i e f v i₁ i₂ q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → ContextRead S X i e → IndexRead S X e f → WsRun S f v →
      S[v]? = some 40 → WsRun S (v + 1) i₁ → X .expression i₁ = some i₂ → WsRun S i₂ q → S[q]? ≠ some 41 →
      Absent S X D ts t
  | each {κ : Kind} {u i q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kEach u = true →
      ExprRead S X .eachBlockExpression (u + 5) i → EachBad S X ts i q "expected_token" → Absent S X D ts t
  | await {κ : Kind} {u i q : Nat} : Open S X D t κ → Tag S t u 35 → litAt S false kAwait u = true →
      ExprRead S X .expression (u + 6) i → AwaitBad S X ts i q "expected_token" → Absent S X D ts t
  | brace {κ : Kind} {u q : Nat} {kw : List Nat} : Open S X D t κ → Tag S t u 35 → kw = kIf ∨ kw = kKey →
      litAt S false kw u = true → ExprRead S X .expression (u + kw.length) q → S[q]? ≠ some 125 → Absent S X D ts t
  | parenthesis {κ : Kind} {u v w : Nat} : Open S X D t κ → SnippetTag S t u → NameRead S X u v → ParenAt S ts v w →
      X .snippetParameters v = none → S[w]? ≠ some 40 ∨ (S[w]? = some 40 ∧ ¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) →
      Absent S X D ts t
  | snippetBrace {κ : Kind} {u v e w : Nat} : Open S X D t κ → SnippetTag S t u → NameRead S X u v →
      X .snippetParameters v = some e → WsRun S e w → S[w]? ≠ some 125 → Absent S X D ts t
  | close {κ : Kind} {u q : Nat} : Open S X D t κ → κ.isBlock = true → Tag S t u 47 → S[u + 1]? ≠ some 47 →
      S[u + 1]? ≠ some 42 → CloseBad S u (closerOf κ).2 q → Absent S X D ts t
  | expressionTag {κ : Kind} {u e v : Nat} : Open S X D t κ → S[t]? = some 123 → WsRun S (t + 1) u →
      (∀ m, m = 35 ∨ m = 58 ∨ m = 64 ∨ m = 47 → S[u]? ≠ some m) → X .lexicalDeclaration u = none →
      Int.declFailCodeInt S X D u = none → X .expression u = some e → WsRun S e v → S[v]? ≠ some 125 →
      (v < S.size → ExpressionEnd S v) → Absent S X D ts t
  | specialTag {κ : Kind} {u k v d : Nat} {w : String} : Open S X D t κ → Tag S t u 64 → hasAt S (u + 1) w = true →
      SpecialRead S X u k w v d → S[v]? ≠ some d → (v < S.size → ExpressionEnd S v) → Absent S X D ts t
  | declarationTag {κ : Kind} {u e v : Nat} : Open S X D t κ → S[t]? = some 123 → WsRun S (t + 1) u →
      X .lexicalDeclaration u = some e → WsRun S e v → S[v]? ≠ some 125 →
      (∀ e' v', X .expression u = some e' → WsRun S e' v' → v' < v ∧ S[v']? ≠ some 125) →
      (v < S.size → ExpressionEnd S v) → Absent S X D ts t
  | elseIf {u w q : Nat} : OpenAt S X D t .ifMain → Tag S t u 58 → litAt S false kElse u = true → WsRun S (u + 5) w →
      u + 5 < w → litAt S false [105, 102] w = true → ExprRead S X .expression (w + 2) q → S[q]? ≠ some 125 →
      Absent S X D ts t
  | thenValue {u i e v : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitThen → Tag S t u 58 →
      litAt S false kThen u = true → u + 5 < i → WsRun S (u + 5) i → X .pattern i = some e → WsRun S e v →
      S[v]? ≠ some 125 → Absent S X D ts t
  | catchValue {u i e v : Nat} {L : Level} : OpenAt S X D t L → L = .awaitBoth ∨ L = .awaitCatch → Tag S t u 58 →
      litAt S false kCatch u = true → u + 6 < i → WsRun S (u + 6) i → X .pattern i = some e → WsRun S e v →
      S[v]? ≠ some 125 → Absent S X D ts t

/-- **notation.syntax-error.expected-token**: where a literal terminal is required after the start of a tag or a
    bracket and is absent, the code is `expected_token`, before notation.syntax-error.ts-retry. -/
theorem absent_literal (hA : Answers S X) (h : Absent S X D ts t) : firstCode S X ts D = some "expected_token" := by
  cases h with
  | keyParen ho ht hl he h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact place hA fun _ _ => each_opening hA ho ht hl he (.keyEnd h1 h2 h3 h4 h5 h6 h7 h8)
  | each ho ht hl he h => exact place hA fun _ hts => each_opening hA ho ht hl he (by rw [hts]; exact h)
  | await ho ht hl he h => exact place hA fun _ hts => await_opening hA ho ht hl he (by rw [hts]; exact h)
  | brace ho ht hk hl he h => exact place hA fun _ _ => expression_extra hA ho ht hk hl he h
  | @parenthesis κ u v w ho ht hn hw hx h =>
    obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
    refine place (pm := v) hA fun XTs hts => ?_
    have hr := snippet_opening (XTs := XTs) (D := D) hA ho ht.tag ht.lit (.params h1 h2 h3 h4 h5 hx)
    rw [hts] at hr
    rcases h with h | ⟨h40, h⟩
    · rwa [params_code hw (.inl h)] at hr
    · rwa [open_code hw h40 h] at hr
  | snippetBrace ho ht hn hx hw h =>
    obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
    exact place hA fun _ _ => snippet_opening hA ho ht.tag ht.lit (.rest h1 h2 h3 h4 h5 hx hw h)
  | close ho hk ht h1 h2 h => exact place hA fun _ _ => close_mismatch hA ho hk ht h1 h2 h
  | expressionTag ho hb hw hm hx hd he hv h125 hE => exact expression_tag_end hA ho hb hw hm hx hd he hv h125 hE
  | specialTag ho ht hw hr hd hE => exact special_token hA ho ht hw hr hd hE
  | declarationTag ho hb hw hx hv h125 he hE => exact declaration_tag_end hA ho hb hw hx hv h125 he hE
  | @elseIf u w q ho ht hl hw hlt hl2 he h125 =>
    have h1 : WsAt S (w + 2) := by obtain ⟨a, b, h1, h2, -⟩ := he.read; exact h2.2.1 _ (Nat.le_refl _) h1
    exact place hA fun _ _ => elseif_expression hA ho ht hl hw hlt hl2 (.inl h1) (.inr ⟨rfl, he, h125⟩)
  | thenValue ho hL ht hl h1 h2 h3 h4 h5 =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact place hA fun _ _ => then_tag hA hx hL ht.brace ht.space hl (.extra h1 h2 h3 h4 h5)
  | catchValue ho hL ht hl h1 h2 h3 h4 h5 =>
    obtain ⟨Γ, j₀, hx⟩ := ho
    exact place hA fun _ _ => catch_tag hA hx hL ht.brace ht.space hl (.extra h1 h2 h3 h4 h5)

/-- **The end of the source text inside a block tag** (block.eof-in-tag, `Pkg09ControlFlow01.EofIn`): also after `{:else`, in a
    clause keyword and in the name of a closing tag, the code is that of the missing part. -/
theorem unfinished_tag {b : Bool} (hA : Answers S X) (hU : Unicode S X) (h : EofIn S X D ts t b c) (hk : keep.contains c = true) :
    firstCode S X ts D = some c := by
  obtain ⟨pm, h⟩ := eof_in_tag (XTs := self ts X) hA hU (by rw [self_isNone]; exact h)
  exact firstCode_of hA.sound h (.inl hk)

/-! ## @SnippetParameters -/

/-- **notation.external.snippet-parameters.no-strings**: where the name of a snippet block is read, `(` follows, the
    ECMAScript parser reads formal parameters after it up to a `)` that ends at `e` (step 4), and `}` follows,
    the opening tag is read to that `}`, for every text between the parentheses: there is no condition on
    the parentheses in it, so one inside a literal or a comment is not counted. `SnippetBlock` then
    matches exactly when its content and its closing tag do. -/
theorem parameters_not_counted (hP : ParametersBy S ts X P) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (h40 : S[v]? = some 40) (hp : P.parameters (v + 1) = some e) (he : v < e ∧ e ≤ S.size) (hw : WsRun S e w)
    (h125 : S[w]? = some 125) (Γ : Env) :
    X .snippetParameters v = some e ∧
      ∀ r, Match grammar S X (.seq (.ref NT.Fragment) (.ref NT.SnippetBlockClose)) (w + 1) Γ r →
        Match grammar S X (.ref NT.SnippetBlock) t Γ (r.map fun p => (p.1, Γ)) := by
  obtain ⟨i₁, q, h1, h2, h3, h4, h5⟩ := hn
  have hx : X .snippetParameters v = some e := by
    rw [hP, externalSnippetParameters_iff]
    refine .inl ⟨fun h => ?_, v, ⟨Nat.le_refl _, fun _ h1 h2 => by omega, h5.2.2⟩, h40, hp, he⟩
    rw [h40] at h; exact absurd h.2 (by simp)
  refine ⟨hx, fun r hr => ?_⟩
  have ws : ∀ {a b}, WsRun S a b → Match grammar S X (.ref 0) a Γ (some (b, Γ)) := fun hw =>
    (jws (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) hw trivial (by simp)).run
  have hreq : Match grammar S X (.ref 1) (u + 8) Γ (some (i₁, Γ)) :=
    (jreq (P := fun _ _ _ => True) (T := fun _ _ _ => True) (stk := []) (h := false) h2 h1 trivial (by simp)).run
  have hext : Match grammar S X (.ext .snippetParameters) v Γ (some (e, Γ)) := by
    have := ext_run (S := S) (X := X) (x := .snippetParameters) (i := v) (Γ := Γ)
    rwa [hx] at this
  exact .ref r87 (.seqOk (lit1_run h.tag.brace) (.seqOk (ws h.tag.space) (.seqOk (lit_run h.lit) (.seqOk hreq
    (.seqOk (plain_some rfl h3 Γ) (.seqOk (ws h5) (.seqOk hext (.seqOk (ws hw) (.seqOk (lit1_run h125) hr)))))))))

/-- The code of the rejection of a parameter list does depend on the count of steps 5 and 6, which does not see
    literals (sec-externalsnippetparameters): only when the parser rejects it. -/
theorem rejected_parameters_counted (hw : ParenAt S ts v w) (h40 : S[w]? = some 40) :
    (∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41 ∧ extCode S X ts .snippetParameters v = "js_parse_error") ∨
      ((¬ ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41) ∧ extCode S X ts .snippetParameters v = "expected_token") := by
  by_cases h : ∃ e, Balanced S (w + 1) e ∧ S[e]? = some 41
  · obtain ⟨e, h1, h2⟩ := h; exact .inl ⟨e, h1, h2, list_code hw h40 h1 h2⟩
  · exact .inr ⟨h, open_code hw h40 h⟩

/-- **notation.external.snippet-parameters.no-ts-type-parameters**: when [TS] is false, in every open construct, `<`
    after the name of a snippet block is not accepted, whatever follows it, also when the text there is a
    type parameter list. The code is `js_parse_error` when notation.syntax-error.ts-retry applies
    (`Typed`: the second match reads TypeScript syntax outside the type parameters) and
    `expected_token` otherwise. -/
theorem no_type_parameters {XT : Ext} {T : TsNodes} (hA : Answers S X) (hT : ExtSound External.mayBeEmpty S XT)
    (hP : ParametersBy S false X P) (ho : Open S X D t κ) (h : SnippetTag S t u) (hn : NameRead S X u v)
    (h60 : S[v]? = some 60) :
    X .snippetParameters v = none ∧ firstCode S X false D = some "expected_token" ∧
      (Typed S XT T → noteCode S X (some XT) T D = some "js_parse_error") ∧
      (¬ Typed S XT T → noteCode S X (some XT) T D = some "expected_token") := by
  have hw : ParenAt S false v v := .plain (.inr rfl) (by obtain ⟨_, _, _, _, _, _, h5⟩ := hn; exact h5.2.2)
  have hx : X .snippetParameters v = none := paren_none hP hw (by
    rintro e ⟨m, h6, h7, -⟩
    obtain rfl := h6.unique (paren_run hw)
    rw [h60] at h7; cases h7)
  have h1 : firstCode S X false D = some "expected_token" :=
    absent_literal hA (.parenthesis ho h hn hw hx (.inl (by rw [h60]; simp)))
  have key := (noteCode_spec (XTs := some XT) hA.sound (by rintro _ ⟨⟩; exact hT) T D).2 _ h1
  exact ⟨hx, h1, fun h => key.1 ⟨.inl rfl, _, rfl, h⟩, fun h => key.2 (by rintro ⟨-, _, ⟨⟩, h'⟩; exact h h')⟩

end SvelteSyntax.Pkg00Front04
