/-
  Annex D.4 (SvelteSyntax), work package 00-front-04: the hypotheses of the theorems of this package
  hold for concrete source texts, at the component root and inside an open block, and the theorems
  give the codes of these texts.

  The external nonterminals are those of the small language of `Pkg09ControlFlow01.Examples`: `a` is
  the only expression and pattern, `()` the only parameter list. For the theorems of
  `Pkg00Front04Default` the error conditions of a source text are computed from the run (`conditionCodes`).
-/
import SvelteSyntax.Pkg00Front04Command
import SvelteSyntax.Pkg10TemplateTags02Examples

namespace SvelteSyntax.Pkg00Front04.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.RowsFail SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg09ControlFlow01 SvelteSyntax.Pkg09ControlFlow01.Examples
open SvelteSyntax.Pkg10TemplateTags01 (WordAt Parser tagExt Balanced TypeScriptText)
open SvelteSyntax.Pkg10TemplateTags02 (SnippetTag NameRead)
open SvelteSyntax.Pkg02Markup01 (Fails StopsAt Reaches NoDeclError runL_step mem_fails_iff)

variable {S : Array Nat} {X : Ext} {ts : Bool} {D : DeclOracle} {i j p t u : Nat} {c s : String}

local macro "dk" : term => `(by decide +kernel)

theorem not_ws' (h : isWs (cpAt S i) = false) : ¬ WsAt S i := fun hw => by rw [isWs_cpAt.mpr hw] at h; cases h

abbrev first (s : String) (ts : Bool := false) : Option String := firstCode (src s) (exX (src s)) ts exD

theorem root (s : String) : OpenAt (src s) (exX (src s)) exD 0 .root := openRoot _

theorem read {y : External} (i₁ : Nat) (h : p < i₁ ∧ skipWsFrom S S.size p = i₁ ∧ ∃ i₂, i₂ = i₁ + 1 ∧ exX S y i₁ = some i₂ ∧
    skipWsFrom S S.size i₂ = i) : ExprRead S (exX S) y p i := by
  obtain ⟨h1, h2, i₂, -, h3, h4⟩ := h
  exact ⟨i₁, i₂, h1, runOf h2, h3, runOf h4⟩

/-! ## The places -/

/-- notation.syntax-error.expected-whitespace: `{#if}` -/
example : first "{#if}" = some "expected_whitespace" :=
  missing_whitespace (exA _) (.block (u := 1) (root _).kind (tagOf dk dk dk) .ifTag dk) (not_ws' dk)

/-- notation.syntax-error.expected-whitespace, after `as`: `{#each a as{}}` -/
example : first "{#each a as{}}" = some "expected_whitespace" :=
  missing_whitespace (exA _) (.context (u := 1) (i := 9) (root _).kind (tagOf dk dk dk) dk
    (read 7 ⟨dk, dk, 8, rfl, dk, dk⟩) dk) (not_ws' dk)

/-- notation.syntax-error.expected-whitespace, a special tag at the end of the source text: `{@html` -/
example : first "{@html" = some "expected_whitespace" :=
  missing_whitespace (exA _) (.special (u := 1) (root _).kind (tagOf dk dk dk) .html dk) (not_ws' dk)

theorem index (h : ((src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35) ∧
    litAt (src s) false kEach 1 = true ∧ (exX (src s) .eachBlockExpression 7 = some 8 ∧ skipWsFrom (src s) (src s).size 6 = 7 ∧
      skipWsFrom (src s) (src s).size 8 = 8) ∧ (src s)[8]? = some 44 ∧ skipWsFrom (src s) (src s).size 9 = 9) :
    NamePlace (src s) (exX (src s)) exD 0 9 :=
  .index (u := 1) (v := 8) (root _).kind (tagOf h.1.1 h.1.2.1 h.1.2.2) h.2.1 (read 7 ⟨dk, h.2.2.1.2.1, 8, rfl, h.2.2.1.1, h.2.2.1.2.2⟩)
    (.absent (by rw [h.2.2.2.1]; simp)) (runOf h.2.2.1.2.2) h.2.2.2.1 (runOf h.2.2.2.2)

/-- notation.identifier.error-expected: `{#each a,1}` -/
example : first "{#each a,1}" = some "expected_identifier" :=
  (identifier_codes (exA _) (exU _) (index dk)).1 dk

/-- notation.identifier.error-reserved: `{#each a,if}` -/
example : first "{#each a,if}" = some "unexpected_reserved_word" :=
  (identifier_codes (exA _) (exU _) (index dk)).2 "if" dk ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp dk, dk⟩

theorem context (h : ((src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35) ∧
    litAt (src s) false kEach 1 = true ∧ (exX (src s) .eachBlockExpression 7 = some 8 ∧ skipWsFrom (src s) (src s).size 6 = 7 ∧
      skipWsFrom (src s) (src s).size 8 = 9) ∧ litAt (src s) false [97, 115] 9 = true ∧ skipWsFrom (src s) (src s).size 11 = 12) :
    PatternPlace (src s) (exX (src s)) exD 0 12 :=
  .context (u := 1) (i := 9) (root _).kind (tagOf h.1.1 h.1.2.1 h.1.2.2) h.2.1 (read 7 ⟨dk, h.2.2.1.2.1, 8, rfl, h.2.2.1.1, h.2.2.1.2.2⟩)
    h.2.2.2.1 dk (runOf h.2.2.2.2)

theorem begins (S : Array Nat) : PatternBegins S (exX S) := by
  intro i j h
  left
  unfold exX at h
  simp only at h
  split at h
  · cases h
  · obtain ⟨-, c, hc, h2⟩ := oneOf_some h
    rw [beq_iff_eq] at h2; subst h2
    unfold isIdentifierStartAt
    rw [cpAt_some hc]; rfl

/-- notation.external.pattern.error-expected: `{#each a as 1}` -/
example : first "{#each a as 1}" = some "expected_pattern" :=
  pattern_expected (exA _) (exU _) (begins _) (context dk) dk dk dk

/-- The end of bracket matching, computed (sec-bracket-matching). -/
theorem bracketsOf {o : BracketEnd} {k : Nat} {f : BracketFrame} (hf : isBracket f = true)
    (h : bracketScan S (S.size + 1) k [f] = o.result) : Brackets S k [f] o := by
  obtain ⟨o', ho⟩ := Brackets.total S _ k [f] (Nat.le_refl _) (by simp) (by simpa using hf)
  have h' := ho.scan (S.size + 1) (by omega)
  rw [h] at h'
  have : o' = o := by cases o <;> cases o' <;> simp_all [BracketEnd.result]
  exact this ▸ ho

/-- The code of a bracketed pattern, from the end of bracket matching. -/
theorem bracket_code {o : BracketEnd} (hp : PatternPlace (src s) (exX (src s)) exD 0 12)
    (h : exX (src s) .pattern 12 = none ∧ (src s)[12]? = some 91 ∧
      bracketScan (src s) ((src s).size + 1) 13 [.bracket 91] = o.result) : first s = some o.code := by
  obtain ⟨o', ho, hu, -⟩ := pattern_brackets (ts := false) (exA _) (exU _) hp h.1 (.inr h.2.1)
  have hb : BracketAt (src s) 12 o := ⟨91, h.2.1, .inr rfl, bracketsOf rfl h.2.2⟩
  exact bad_pattern (exA _) (exU _) hp h.1 hb.pattern

/-- notation.external.pattern.error-bracket: `{#each a as [a)}` -/
example : first "{#each a as [a)}" = some "expected_token" := bracket_code (o := .mismatch) (context dk) dk

/-- notation.external.pattern.error-unterminated: `{#each a as [a` -/
example : first "{#each a as [a" = some "unexpected_eof" := bracket_code (o := .unclosed) (context dk) dk

/-- notation.external.bracket-matching.unterminated-string: `{#each a as ["]}` -/
example : first "{#each a as [\"]}" = some "unterminated_string_constant" := bracket_code (o := .inLiteral) (context dk) dk

/-- notation.syntax-error.js-parse-error, a pattern: `{#each a as []}` -/
example : first "{#each a as []}" = some "js_parse_error" := bracket_code (o := .closed 13) (context dk) dk

/-- notation.syntax-error.js-parse-error, an expression in an open block: `{#key a}{#if 1}` -/
example : first "{#key a}{#if 1}" = some "js_parse_error" :=
  bad_expression (t := 8) (exA _) (.block (u := 9) (q := 13) (openedAt 6 .key dk).kind (tagOf dk dk dk) .ifTag dk dk (runOf dk) dk)

/-- notation.syntax-error.expected-token, the `)` of the key: `{#each a (a}` -/
example : first "{#each a (a}" = some "expected_token" :=
  absent_literal (exA _) (.keyParen (u := 1) (i := 9) (v := 9) (i₁ := 10) (i₂ := 11) (q := 11) (root _).kind (tagOf dk dk dk) dk
    (read 7 ⟨dk, dk, 8, rfl, dk, dk⟩) (.absent dk) (.absent (v := 9) (runOf dk) dk) (runOf dk) dk (runOf dk) dk (runOf dk) dk)

theorem well {v : Nat} (h : tagAt S v = none ∧ cpAt S (v - 1) ≠ 60) : ExpressionEnd S v :=
  ⟨fun _ _ ht => (by rw [h.1] at ht; cases ht), h.2⟩

/-- notation.syntax-error.expected-token, the `}` of an expression tag: `{a a}` -/
example : first "{a a}" = some "expected_token" :=
  absent_literal (exA _) (.expressionTag (u := 1) (e := 2) (v := 3) (root _).kind dk (runOf dk)
    (by rintro m (rfl | rfl | rfl | rfl) <;> exact dk) dk dk dk (runOf dk) dk (fun _ => well dk))

/-- notation.syntax-error.expected-token, the `}` of an expression tag at the end of the source text: `{a` -/
example : first "{a" = some "expected_token" :=
  absent_literal (exA _) (.expressionTag (u := 1) (e := 2) (v := 2) (root _).kind dk (runOf dk)
    (by rintro m (rfl | rfl | rfl | rfl) <;> exact dk) dk dk dk (runOf dk) dk (fun _ => well dk))

/-- notation.syntax-error.expected-token, the `}` of a special tag and the `=` and `}` of `{@const`: `{@html a a}`,
    `{@const a a}`, `{@const a=a a}`, `{@debug a a}` -/
example : first "{@html a a}" = some "expected_token" :=
  absent_literal (exA _) (.specialTag (u := 1) (v := 9) (root _).kind (tagOf dk dk dk) dk
    (.expression (a := 7) (e := 8) (.inl ⟨rfl, rfl⟩) dk (runOf dk) dk (runOf dk)) dk (fun _ => well dk))

example : first "{@const a a}" = some "expected_token" :=
  absent_literal (exA _) (.specialTag (u := 1) (v := 10) (root _).kind (tagOf dk dk dk) dk
    (.equals (a := 8) (e := 9) dk (runOf dk) dk (runOf dk)) dk (fun _ => well dk))

example : first "{@const a=a a}" = some "expected_token" :=
  absent_literal (exA _) (.specialTag (u := 1) (v := 12) (root _).kind (tagOf dk dk dk) dk
    (.init (a := 8) (e := 9) (m := 9) (b := 10) (f := 11) dk (runOf dk) dk (runOf dk) dk (runOf dk) dk (runOf dk)) dk
    (fun _ => well dk))

/-- The same at the end of the source text: `{@render a` -/
example : first "{@render a" = some "expected_token" :=
  absent_literal (exA _) (.specialTag (u := 1) (v := 10) (root _).kind (tagOf dk dk dk) dk
    (.expression (a := 9) (e := 10) (.inr ⟨rfl, rfl⟩) dk (runOf dk) dk (runOf dk)) dk (fun _ => well dk))

/-- notation.syntax-error.js-parse-error, the expression of a special tag: `{@html 1}`, `{@const a=1}` -/
example : first "{@html 1}" = some "js_parse_error" :=
  bad_expression (exA _) (.special (u := 1) (q := 7) (root _).kind (tagOf dk dk dk) dk
    (.expression (.inl ⟨rfl, rfl⟩) dk (runOf dk) dk) dk)

example : first "{@const a=1}" = some "js_parse_error" :=
  bad_expression (exA _) (.special (u := 1) (q := 10) (root _).kind (tagOf dk dk dk) dk
    (.init (a := 8) (e := 9) (m := 9) dk (runOf dk) dk (runOf dk) dk (runOf dk) dk) dk)

/-- notation.external.pattern.error-expected, in `{@const`: `{@const 1}` -/
example : first "{@const 1}" = some "expected_pattern" :=
  pattern_expected (exA _) (exU _) (begins _) (.constTag (u := 1) (q := 8) (root _).kind (tagOf dk dk dk) dk dk (runOf dk) dk)
    dk dk dk

/-- notation.syntax-error.expected-token at the end of the source text in a block tag: `{#if a}{:else` -/
example : first "{#if a}{:else" = some "expected_token" :=
  unfinished_tag (exA _) (exU _) (.elseEnd (t := 7) (u := 8) (openedAt 5 .ifTag dk) (.inl rfl) (tagOf dk dk dk) dk (runOf dk)) rfl

/-! ## Declarations and snippet signatures -/

/-- A parser that fails in every statement at `q` and reads one parameter list, from `k` to `e`
    (sec-external-nonterminals-ecmascript-parser). -/
def exP (q k e : Nat) : Parser where
  statement _ := .fails q
  typeParameters _ _ := true
  parameters i := if i = k then some e else none

abbrev exT (ts : Bool) (P : Parser) (s : String) : Ext := tagExt (src s) ts P (exX (src s))

theorem exT_answers (ts : Bool) (P : Parser) (s : String) : Answers (src s) (exT ts P s) :=
  Pkg10TemplateTags02.tag_answers _ _ _ _

theorem declaration (q : Nat) (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ hasAt (src s) 1 "let" = true ∧
      isIdentifierPartAt (src s) (exT false (exP q 0 0) s) 4 = false ∧ 1 < (src s).size ∧
      ∀ i < (src s).size, exT false (exP q 0 0) s .expression i = none) :
    (((src s).size ≤ q → firstCode (src s) (exT false (exP q 0 0) s) false (exP q 0 0).declOracle = some "unexpected_eof") ∧
      (q < (src s).size → firstCode (src s) (exT false (exP q 0 0) s) false (exP q 0 0).declOracle = some "js_parse_error")) := by
  have hA := exT_answers false (exP q 0 0) s
  refine declaration_code (t := 0) (u := 1) hA (Pkg10TemplateTags01.tagExt_spec _ _ _ _).2.1 ?_ ⟨.root, [], 0, .root, rfl⟩ h.1 (runOf h.2.1)
    (.inl ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp h.2.2.1, h.2.2.2.1⟩) rfl
  intro i e v _ he
  have := hA.sound .expression i e he
  have hm := this.2.2
  simp [External.mayBeEmpty] at hm
  rw [h.2.2.2.2.2 i (by omega)] at he; cases he

/-- notation.external.lexical-declaration.eof: `{let x =` with a failure at the end of the source text -/
example : firstCode (src "{let x =") (exT false (exP 8 0 0) "{let x =") false (exP 8 0 0).declOracle = some "unexpected_eof" :=
  (declaration 8 dk).1 dk

/-- notation.external.lexical-declaration.error: `{let x = )}` with a failure at `)` -/
example : firstCode (src "{let x = )}") (exT false (exP 9 0 0) "{let x = )}") false (exP 9 0 0).declOracle = some "js_parse_error" :=
  (declaration 9 dk).2 dk

theorem snippet (h : (src s)[0]? = some 123 ∧ skipWsFrom (src s) (src s).size 1 = 1 ∧ (src s)[1]? = some 35 ∧
    hasAt (src s) 2 "snippet" = true) : SnippetTag (src s) 0 1 := ⟨tagOf h.1 h.2.1 h.2.2.1, h.2.2.2⟩

theorem matchOf' {s : String} {X : Ext} {e : Expr} {Γ : Env} {r : Option (Nat × Env)}
    (h : ((interp grammar (src s) X 60 e i Γ).map fun r => r.map fun p => (p.1, p.2.1)) = some r) :
    Match grammar (src s) X e i Γ r := by
  cases hi : interp grammar (src s) X 60 e i Γ with
  | none => rw [hi] at h; cases h
  | some r' =>
    rw [hi] at h
    cases r' with
    | none => cases h; exact interp_sound_match hi
    | some p => obtain ⟨a, b, c⟩ := p; cases h; exact interp_sound_match hi

/-- notation.external.bracket-matching.unterminated-string, in type parameters with [TS] true: `{#snippet a<"` -/
example : firstCode (src "{#snippet a<\"") (exT true (exP 0 0 0) "{#snippet a<\"") true exD = some "unterminated_string_constant" :=
  type_parameters_literal (t := 0) (u := 1) (v := 11) (exT_answers _ _ _) (Pkg10TemplateTags01.tagExt_spec _ _ _ _).2.2.1
    ⟨.root, [], 0, .root, rfl⟩ (snippet dk) ⟨10, 11, dk, runOf dk, matchOf' dk, dk, runOf dk⟩ dk (bracketsOf rfl dk)

/-- notation.external.snippet-parameters.no-strings: `{#snippet a(")")}{/snippet}`, where the parser reads the
    parameters up to the second `)` -/
example : Match grammar (src "{#snippet a(\")\")}{/snippet}") (exT false (exP 0 12 16) "{#snippet a(\")\")}{/snippet}")
    (.ref NT.SnippetBlock) 0 [] (some (27, [])) :=
  (parameters_not_counted (t := 0) (u := 1) (v := 11) (e := 16) (w := 16) (ts := false) (Pkg10TemplateTags01.tagExt_spec _ _ _ _).2.2.1
    (snippet dk) ⟨10, 11, dk, runOf dk, matchOf' dk, dk, runOf dk⟩ dk dk dk (runOf dk) dk []).2 (some (27, [])) (matchOf' dk)

/-- notation.syntax-error.js-parse-error, `@SnippetParameters`: `{#snippet a(1)}` -/
example : firstCode (src "{#snippet a(1)}") (exT false (exP 0 0 0) "{#snippet a(1)}") false exD = some "js_parse_error" :=
  bad_parameters (t := 0) (u := 1) (v := 11) (w := 11) (e := 13) (exT_answers _ _ _) (Pkg10TemplateTags01.tagExt_spec _ _ _ _).2.2.1
    ⟨.root, [], 0, .root, rfl⟩ (snippet dk) ⟨10, 11, dk, runOf dk, matchOf' dk, dk, runOf dk⟩
    (.plain (v := 11) (.inl dk) (not_ws' dk)) dk (.other (c := 49) dk dk dk dk .nil) dk dk

/-- notation.identifier.error-expected and notation.identifier.error-reserved, the name of a snippet block:
    `{#snippet 1}`, `{#snippet if}` -/
example : first "{#snippet 1}" = some "expected_identifier" :=
  (identifier_codes (exA _) (exU _) (.snippet (u := 1) (q := 10) (root _).kind (snippet dk) dk (runOf dk))).1 dk

example : first "{#snippet if}" = some "unexpected_reserved_word" :=
  (identifier_codes (exA _) (exU _) (.snippet (u := 1) (q := 10) (root _).kind (snippet dk) dk (runOf dk))).2 "if" dk
    ⟨(Pkg10TemplateTags01.hasAt_iff _ _ _).mp dk, dk⟩

/-- The answers with [TS] true for `{#snippet a<a>(a)}{/snippet}`. -/
abbrev exTS : String := "{#snippet a<a>(a)}{/snippet}"

/-- The TypeScript syntax of `exTS`, when the parser gives the nodes `l` for the signature. -/
def exNodes (l : List (Nat × Nat)) : TsNodes := fun x a b => if x = .snippetParameters ∧ a = 11 ∧ b = 17 then l else []

/-- The names of some external nonterminals (sec-external-nonterminals). -/
def extName : External → String
  | .expression => "Expression"
  | .eachBlockExpression => "EachBlockExpression"
  | .pattern => "Pattern"
  | .snippetParameters => "SnippetParameters"
  | .lexicalDeclaration => "LexicalDeclaration"
  | .program => "Program"
  | _ => ""

/-- The external nonterminals of a match, with the names of `extName` (sec-match). -/
def treeOf (r : Option (Option (Nat × Env × List PNode))) : Option (Option (Nat × List (String × Nat × Nat))) :=
  r.map fun r => r.map fun p => (p.1, (p.2.2.flatMap extLeaves).map fun l => (extName l.1, l.2))

theorem exTS_tree : treeOf (interp grammar (src exTS) (exT true (exP 0 15 17) exTS) (fuel (src exTS).size) (.ref goal) 0 []) =
    some (some (28, [("", 10, 11), ("SnippetParameters", 11, 17)])) := by decide +kernel

/-- **`exTS` is matched with [TS] true**, and its external nonterminals are those of `exTS_tree`: `Typed` holds exactly
    when a node of the signature is after its type parameters. -/
theorem exTS_typed (l : List (Nat × Nat)) :
    Typed (src exTS) (exT true (exP 0 15 17) exTS) (exNodes l) ↔ ∃ n ∈ l, 13 < n.1 := by
  have hi := exTS_tree
  unfold treeOf at hi
  cases h1 : interp grammar (src exTS) (exT true (exP 0 15 17) exTS) (fuel (src exTS).size) (.ref goal) 0 [] with
  | none => rw [h1] at hi; cases hi
  | some r =>
    rw [h1] at hi
    cases r with
    | none => cases hi
    | some p =>
      obtain ⟨j, Γ, F⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
      obtain ⟨rfl, hF⟩ := hi
      have hm := interp_sound h1
      have hbr : Brackets (src exTS) 12 [.angle] (.closed 13) := bracketsOf rfl (by decide +kernel)
      constructor
      · rintro ⟨Γ', F', hF', x, a, b, h2, h3⟩
        have he : some (some ((src exTS).size, Γ', F')) = some (some (28, Γ, F)) := by
          obtain ⟨n, hn⟩ := interp_complete hF'
          have h4 := hn _ (Nat.le_max_left n (fuel (src exTS).size))
          rw [interp_mono h1 (Nat.le_max_right n (fuel (src exTS).size))] at h4
          exact h4.symm
        simp only [Option.some.injEq, Prod.mk.injEq] at he
        obtain ⟨-, -, rfl⟩ := he
        have h2 := List.mem_map_of_mem (f := fun l : External × Nat × Nat => (extName l.1, l.2)) h2
        rw [hF] at h2
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h2
        rcases h2 with ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩
        rotate_left
        · obtain rfl : x = .snippetParameters := by cases x <;> first | rfl | exact absurd hx (by decide)
          revert h3; intro h3
          cases h3 with
          | node h _ => exact absurd (show (src exTS)[11]? = some 60 by decide +kernel) (h.resolve_left (by simp))
          | signature _ hb hn hk =>
            have e1 := hb.scan ((src exTS).size + 1) (by omega)
            rw [hbr.scan ((src exTS).size + 1) (by omega)] at e1
            simp only [BracketEnd.result, BracketResult.close.injEq] at e1
            subst e1
            exact ⟨_, by simpa [exNodes] using hn, hk⟩
        · cases h3 with
          | node _ h => simp [exNodes] at h
          | signature h _ _ _ => exact absurd h (by decide +kernel)
      · rintro ⟨n, hn, hk⟩
        exact ⟨Γ, F, hm, .snippetParameters, 11, 17, by
          obtain ⟨⟨x, l⟩, hl, he⟩ := List.mem_map.mp (hF ▸ (by simp) : ("SnippetParameters", 11, 17) ∈
            (F.flatMap extLeaves).map fun l => (extName l.1, l.2))
          simp only [Prod.mk.injEq] at he
          obtain ⟨hx, rfl⟩ := he
          obtain rfl : x = .snippetParameters := by cases x <;> first | rfl | exact absurd hx (by decide)
          exact hl,
          .signature (s := n.1) (e := n.2) (by decide +kernel) hbr (by simpa [exNodes] using hn) hk⟩

theorem exTS_code (T : TsNodes) :
    let r := noteCode (src exTS) (exT false (exP 0 15 17) exTS) (some (exT true (exP 0 15 17) exTS)) T exD
    let y := Typed (src exTS) (exT true (exP 0 15 17) exTS) T
    (y → r = some "js_parse_error") ∧ (¬ y → r = some "expected_token") :=
  (no_type_parameters (t := 0) (u := 1) (v := 11) (exT_answers _ _ _) (exT_answers _ _ _).sound
    (Pkg10TemplateTags01.tagExt_spec _ _ _ _).2.2.1 ⟨.root, [], 0, .root, rfl⟩ (snippet dk)
    ⟨10, 11, dk, runOf dk, matchOf' dk, dk, runOf dk⟩ dk).2.2

/-- notation.syntax-error.ts-retry, notation.external.snippet-parameters.no-ts-type-parameters: TypeScript syntax in the
    parameters gives `js_parse_error` (as in `{#snippet f<T>(a: T)}`), and in the type parameters alone it does not
    (as in `{#snippet f<T>(a)}`) -/
example : noteCode (src exTS) (exT false (exP 0 15 17) exTS) (some (exT true (exP 0 15 17) exTS)) (exNodes [(12, 13), (15, 16)]) exD =
    some "js_parse_error" := (exTS_code _).1 ((exTS_typed _).mpr dk)

example : noteCode (src exTS) (exT false (exP 0 15 17) exTS) (some (exT true (exP 0 15 17) exTS)) (exNodes [(12, 13)]) exD =
    some "expected_token" := (exTS_code _).2 (by rw [exTS_typed]; decide +kernel)

end SvelteSyntax.Pkg00Front04.Examples
