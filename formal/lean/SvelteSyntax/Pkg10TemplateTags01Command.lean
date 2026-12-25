/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the command `svelte-model
  template-tags`. It is `ast` with `@LexicalDeclaration` and `@SnippetParameters` computed by the
  algorithms of sec-externallexicaldeclaration and sec-externalsnippetparameters from the results of
  the ECMAScript and TypeScript parsers (`tagExt`), so that the theorems of this package speak about
  what it writes: `tagCore_accepted`, `tagCore_typeParameters` and `tagCore_annotation`.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.RowsAst
import SvelteSyntax.Pkg10TemplateTags01Types
import SvelteSyntax.Pkg10TemplateTags01Strip

namespace SvelteSyntax.Pkg10TemplateTags01

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Full SvelteSyntax.Pkg00Front01 Lean

/-- One result of parsing a StatementListItem (sec-externallexicaldeclaration step 3): its start, its
    kind (`declaration`, `expressionStatement`, `other` or `fails`) and the end of the declaration or
    the position of the failure. -/
structure StatementEntry where
  start : Nat
  kind : String
  pos : Option Nat
deriving FromJson

/-- The results of the parser for one [TS] (sec-external-nonterminals-ecmascript-parser): the
    statements; the start and end of the type parameter lists; the start (after `(`) and end of the
    parameter lists; and the ranges of the type annotations of the parameters, where the `?` of an
    optional parameter belongs to its annotation. -/
structure ParserTable where
  statements : List StatementEntry
  typeParameters : List (Nat × Nat)
  parameters : List (Nat × Nat)
  annotations : List (Nat × Nat)
deriving FromJson

/-- The parser that a table defines (sec-external-nonterminals-ecmascript-parser). A position without
    a statement in the table is a failure there. -/
def ParserTable.parser (T : ParserTable) : Parser where
  statement i := match T.statements.find? (·.start == i) with
    | some e =>
      if e.kind == "declaration" then .declaration (e.pos.getD i)
      else if e.kind == "expressionStatement" then .expressionStatement
      else if e.kind == "other" then .other
      else .fails (e.pos.getD i)
    | none => .fails i
  typeParameters a b := T.typeParameters.contains (a, b)
  parameters k := T.parameters.lookup k

/-- One input of `template-tags`: the source text, [TS], the answers of the other external
    nonterminals for [TS] and for [TS] true, and the results of the parsers. -/
structure TagItem where
  source : String
  ts : Bool
  externals : List ExternalEntry
  externalsTs : Option (List ExternalEntry)
  parser : ParserTable
  parserTs : ParserTable
deriving FromJson

/-- The input of `template-tags`. -/
structure TagInput where
  items : List TagItem
deriving FromJson

/-- **What `template-tags` computes** (sec-grammar-notation-goal, sec-grammar-notation-syntax-errors):
    `astCore` with the recognizer `tagExt` for [TS] and, when [TS] is false, for the second match
    with [TS] true. -/
def tagCore (C : Build.Ctx) (P PT : Parser) (X XT : Ext) : Except (Option Errors.SyntaxError) Component :=
  RowsAst.astCore C (tagExt C.S C.ts P X) (tagExt C.S true PT XT) P.declOracle

/-- The output of `template-tags` for one item: the component, and its fragment without types
    (`stripTypes`, snippet.syntax.type-parameters), or the syntax error. -/
def runTag (it : TagItem) : Except String Json := do
  let S : Array Nat := (preprocess (stringToCps it.source)).source.toArray
  if let some msg := it.externals.findSome? (entryError S) then throw msg
  let syn : SyntaxTable := { externals := it.externals, fragments := [] }
  let C : Build.Ctx := { S, ts := it.ts, refs := [], topLevel := syn.toJsSyntax.topLevel }
  match tagCore C it.parser.parser it.parserTs.parser (tableExt S it.externals)
      (tableExt S (it.externalsTs.getD it.externals)) with
  | .ok c => return Json.mkObj [("ok", true), ("component", toJson c),
      ("untyped", toJson (stripTypes C it.parser.annotations c.fragment))]
  | .error err => return Json.mkObj [("ok", false), ("error", toJson err)]

/-- `svelte-model template-tags` (sec-annex-d-core-executable). -/
def templateTagsCommand : SvelteCore.Command where
  name := "template-tags"
  summary := "as ast, with declaration tags and snippet signatures read from the results of the ECMAScript parser (chapter 10, Annex D.4); input {items: [{source, ts, externals, externalsTs?, parser, parserTs}]}, a parser is {statements: [{start, kind, pos?}], typeParameters: [[start, end]], parameters: [[start, end]], annotations: [[start, end]]}"
  run j := do
    let inp : TagInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runTag)

/-! ## The theorems on the command -/

/-- **An accepted construct in the command** (html-tag.syntax, render.syntax, const.syntax, debug.syntax,
    decl.syntax, decl.syntax.not-declaration, snippet.syntax): for all results of the parsers and
    all answers of the other external nonterminals, where the top level of the component comes to a
    construct that is accepted (`Reads`), the command constructs a component if and only if the
    rest of the source text is matched, and it does when the construct is the last one. -/
theorem tagCore_accepted (C : Build.Ctx) (P PT : Parser) (X XT : Ext) {i j : Nat} {F : Forest}
    (hr : Reads C.S (tagExt C.S C.ts P X) [] i j F) (hi : C.S[i]? = some 123)
    (h : Reached C.S (tagExt C.S C.ts P X) i) :
    ((∃ c, tagCore C P PT X XT = .ok c) ↔ RestMatches C.S (tagExt C.S C.ts P X) j) ∧
      (j = C.S.size → ∃ c, tagCore C P PT X XT = .ok c) := by
  have hX := (tagExt_spec C.S C.ts P X).1
  have key : (∃ c, tagCore C P PT X XT = .ok c) ↔
      Int.syntaxErrorInt C.S (tagExt C.S C.ts P X) none P.declOracle = none := by
    rw [Int.syntaxErrorInt_none_iff _ _ _ _ hX, ← Build.construct_iff C _ hX]
    unfold tagCore RowsAst.astCore
    cases Build.construct C (tagExt C.S C.ts P X) with
    | none => simp
    | some c => simp
  obtain ⟨h1, h2⟩ := hr.accepted hi h hX none P.declOracle
  exact ⟨key.trans h1, fun e => key.mpr (h2 e)⟩

/-- The command reports the code of `Int.syntaxErrorInt` (sec-grammar-notation-syntax-errors). -/
theorem tagCore_error (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext)
    {e : Errors.SyntaxError} (h : Int.syntaxErrorInt C.S (tagExt C.S false P X)
      (some (tagExt C.S true PT XT)) P.declOracle = some e) : tagCore C P PT X XT = .error (some e) := by
  have hX := (tagExt_spec C.S false P X).1
  have hc : Build.construct C (tagExt C.S false P X) = none := by
    cases hc : Build.construct C (tagExt C.S false P X) with
    | none => rfl
    | some c =>
      have := (Build.construct_iff C _ hX).mp (by simp [hc])
      rw [(Int.syntaxErrorInt_none_iff _ _ _ _ hX).mpr this] at h
      cases h
  unfold tagCore RowsAst.astCore
  simp only [hts, hc, Bool.false_eq_true, ite_false, h]

/-- **Type parameters with [TS] false in the command** (snippet.syntax.type-parameters): for all results
    of the parsers, a source text that begins with text and a snippet block with `<` after the name
    is rejected, with `js_parse_error` when the source text contains other TypeScript syntax and
    `expected_token` otherwise. -/
theorem tagCore_typeParameters (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext) {i k : Nat}
    (htext : ∀ m, m < i → C.S[m]? ≠ some 60 ∧ C.S[m]? ≠ some 123)
    (ho : ∀ Γ, ∃ N, SnippetOpen C.S (tagExt C.S false P X) Γ i k N) (hk : C.S[k]? = some 60) :
    ∃ e, tagCore C P PT X XT = .error (some e) ∧ e.pos = k ∧
      (TypeScriptText C.S (tagExt C.S false P X) (tagExt C.S true PT XT) → e.code = "js_parse_error") ∧
      (¬ TypeScriptText C.S (tagExt C.S false P X) (tagExt C.S true PT XT) →
        e.code = "expected_token") := by
  obtain ⟨h1, h2, h3, h4⟩ := tagExt_spec C.S false P X
  obtain ⟨e, he, h⟩ := typeParameters_first h1 (tagExt_spec C.S true PT XT).1 h4 h3 h2 htext ho hk P.declOracle
  exact ⟨e, tagCore_error C hts P PT X XT he, h⟩

/-- **A parameter type annotation with [TS] false in the command** (snippet.syntax.type-parameters): for
    all results of the parsers, a source text that begins with text and a snippet block whose
    parenthesized signature the ECMAScript parser rejects is rejected with `js_parse_error`. -/
theorem tagCore_annotation (C : Build.Ctx) (hts : C.ts = false) (P PT : Parser) (X XT : Ext) {i k e : Nat}
    (htext : ∀ m, m < i → C.S[m]? ≠ some 60 ∧ C.S[m]? ≠ some 123)
    (ho : ∀ Γ, ∃ N, SnippetOpen C.S (tagExt C.S false P X) Γ i k N) (hk : C.S[k]? = some 40)
    (hb : Balanced C.S (k + 1) e) (he : C.S[e]? = some 41) (hn : P.parameters (k + 1) = none) :
    ∃ r, tagCore C P PT X XT = .error (some r) ∧ r.pos = k ∧ r.code = "js_parse_error" := by
  obtain ⟨h1, h2, h3, h4⟩ := tagExt_spec C.S false P X
  have hw : WsRun C.S k k := by
    obtain ⟨N, -, _, _, _, -, -, -, -, h⟩ := ho []
    exact ⟨Nat.le_refl _, fun m h1 h2 => by omega, h.2.2⟩
  obtain ⟨r, hr, h⟩ := annotation_first h1 (tagExt_spec C.S true PT XT).1 h4 h3 h2 htext ho hk hb he
    (by rintro e' ⟨m, h5, -, h6, -⟩; obtain rfl := h5.unique hw; rw [hn] at h6; cases h6) P.declOracle
  exact ⟨r, tagCore_error C hts P PT X XT hr, h⟩

end SvelteSyntax.Pkg10TemplateTags01
