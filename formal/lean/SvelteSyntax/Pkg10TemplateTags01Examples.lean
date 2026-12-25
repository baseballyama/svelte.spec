/-
  Annex D.4 (SvelteSyntax), work package 10-template-tags-01: the hypotheses of the theorems hold
  for concrete source texts, so that no theorem is empty. The parsers and the other external
  nonterminals are small tables.

  See spec/93-annex-d-formal/04-syntax.md.
-/
import SvelteSyntax.Pkg10TemplateTags01Reject

namespace SvelteSyntax.Pkg10TemplateTags01.Examples

open SvelteCore SvelteSyntax SvelteSyntax.Generated SvelteSyntax.Errors SvelteSyntax.Full
  SvelteSyntax.Pkg00Front01 SvelteSyntax.Pkg10TemplateTags01

/-- The code points of a source text. -/
def src (s : String) : Array Nat := (cps s).toArray

/-- A parser from tables (as `ParserTable.parser`). -/
def parserOf (statements : List (Nat × Statement)) (types : List (Nat × Nat))
    (params : List (Nat × Nat)) : Parser where
  statement i := (statements.lookup i).getD (.fails i)
  typeParameters a b := types.contains (a, b)
  parameters k := params.lookup k

/-- The external nonterminal `x` matches the ranges `l`. -/
def only (x : External) (l : List (Nat × Nat)) : Ext := fun y i => if y == x then l.lookup i else none

theorem ws {S : Array Nat} {a b : Nat} (h : skipWsFrom S S.size a = b) : WsRun S a b :=
  h ▸ skipWs_run S S.size a (Nat.sub_le _ _)

theorem at' {S : Array Nat} {i : Nat} {s : String} (h : hasAt S i s = true) : TextAt S i s :=
  (hasAt_iff S i s).mp h

/-! ## The template tags (html-tag.syntax, render.syntax, const.syntax, debug.syntax) -/

example : Form (src "{@html a}") (only .expression [(7, 8)]) [] htmlParts 0 9 [.ext .expression 7 8] :=
  ⟨1, [], _, ⟨at' (by decide), by decide, rfl⟩, ⟨1, [], _, ⟨ws (by decide), rfl⟩, ⟨6, [], _,
    ⟨at' (by decide), by decide, rfl⟩, ⟨7, [], _, ⟨⟨ws (by decide), by decide⟩, rfl⟩, ⟨8, [_], [], ⟨by decide, rfl⟩,
      ⟨8, [], _, ⟨ws (by decide), rfl⟩, ⟨9, [], [], ⟨at' (by decide), by decide, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

example : Form (src "{ @render f() }") (only .expression [(10, 13)]) [] renderParts 0 15
    [.ext .expression 10 13] :=
  ⟨1, [], _, ⟨at' (by decide), by decide, rfl⟩, ⟨2, [], _, ⟨ws (by decide), rfl⟩, ⟨9, [], _,
    ⟨at' (by decide), by decide, rfl⟩, ⟨10, [], _, ⟨⟨ws (by decide), by decide⟩, rfl⟩, ⟨13, [_], [], ⟨by decide, rfl⟩,
      ⟨14, [], _, ⟨ws (by decide), rfl⟩, ⟨15, [], [], ⟨at' (by decide), by decide, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-- The pattern and the initializer of a const tag. -/
def constExt : Ext := fun y i =>
  if y == .pattern then [(8, 9)].lookup i else if y == .expression then [(12, 13)].lookup i else none

example : Form (src "{@const x = 1}") constExt [] constParts 0 14 [.ext .pattern 8 9, .ext .expression 12 13] :=
  ⟨1, [], _, ⟨at' (by decide), by decide, rfl⟩, ⟨1, [], _, ⟨ws (by decide), rfl⟩, ⟨7, [], _,
    ⟨at' (by decide), by decide, rfl⟩, ⟨8, [], _, ⟨⟨ws (by decide), by decide⟩, rfl⟩, ⟨9, [_], _, ⟨by decide, rfl⟩,
      ⟨10, [], _, ⟨ws (by decide), rfl⟩, ⟨11, [], _, ⟨at' (by decide), by decide, rfl⟩, ⟨12, [], _, ⟨ws (by decide), rfl⟩,
        ⟨13, [_], [], ⟨by decide, rfl⟩, ⟨13, [], _, ⟨ws (by decide), rfl⟩, ⟨14, [], [], ⟨at' (by decide), by decide, rfl⟩,
          ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

example : DebugForm (src "{@debug}") (only .expression []) [] 0 8 [] :=
  .inl ⟨1, [], _, ⟨at' (by decide), by decide, rfl⟩, ⟨1, [], _, ⟨ws (by decide), rfl⟩, ⟨7, [], _,
    ⟨at' (by decide), by decide, rfl⟩, ⟨7, [], _, ⟨ws (by decide), rfl⟩, ⟨8, [], [], ⟨at' (by decide), by decide, rfl⟩,
      ⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

/-! ## Declaration tags (decl.syntax, decl.syntax.not-declaration) -/

/-- The source text `{let x = 1}`: the parser reads a declaration from 1 to 10. -/
example : DeclTagAt (src "{let x = 1}") (only .expression []) (parserOf [(1, .declaration 10)] [] []) 0 1 10 11 := by
  refine ⟨by decide, ws (by decide), .inl ⟨at' (by decide), by decide⟩, rfl, by decide, by decide, 10,
    ws (by decide), by decide, rfl⟩

/-- `{type = 1}` is not a declaration, because the parser reads an expression statement, and is an
    expression tag. -/
example : NotDeclaration (src "{type = 1}") (only .expression [(1, 9)])
      (parserOf [(1, .expressionStatement)] [] []) 1 ∧
    ExprTagAt (src "{type = 1}") (only .expression [(1, 9)]) 0 1 9 10 :=
  ⟨.inr rfl, by decide, ws (by decide), by unfold Reserved; decide, by decide, 9, ws (by decide), by decide, rfl⟩

/-- `{letter}` does not begin with the word `let`. -/
example : NotDeclaration (src "{letter}") (tagExt (src "{letter}") false (parserOf [] [] []) (only .expression [(1, 7)]))
      (parserOf [] [] []) 1 := by
  left
  rintro (⟨h, h'⟩ | ⟨h, _⟩ | ⟨h, _⟩)
  · exact absurd h' (by decide)
  · exact absurd ((hasAt_iff _ _ _).mpr h) (by decide)
  · exact absurd ((hasAt_iff _ _ _).mpr h) (by decide)

/-! ## Snippet blocks (snippet.syntax, snippet.syntax.type-parameters) -/

/-- A name with a letter `f` at `a` (sec-identifier-syntax). -/
theorem open_of {s : String} {P : Parser} {i h a k : Nat} {X : Ext} {N : Forest} (Γ : Env)
    (h1 : (src s)[i]? = some 123) (h2 : skipWsFrom (src s) (src s).size (i + 1) = h)
    (h3 : hasAt (src s) h "#snippet" = true) (h4 : skipWsFrom (src s) (src s).size (h + 8) = a) (h5 : h + 8 < a)
    (h6 : interp grammar (src s) (tagExt (src s) false P X) 60 (.ref NT.Identifier) a Γ = some (some (a + 1, Γ, N)))
    (h7 : skipWsFrom (src s) (src s).size (a + 1) = k) :
    SnippetOpen (src s) (tagExt (src s) false P X) Γ i k N :=
  ⟨h1, h, a, a + 1, ws h2, at' h3, ⟨ws h4, h5⟩, interp_sound h6, ws h7⟩

set_option maxRecDepth 20000 in
/-- `{#snippet f<T>(a)}{/snippet}` with [TS] false satisfies the hypotheses of
    `typeParameters_first`; its code is `expected_token` or `js_parse_error`. -/
example (X XT : Ext) (PT P : Parser) :
    ∃ e, Int.syntaxErrorInt (src "{#snippet f<T>(a)}{/snippet}")
      (tagExt (src "{#snippet f<T>(a)}{/snippet}") false P X)
      (some (tagExt (src "{#snippet f<T>(a)}{/snippet}") true PT XT)) P.declOracle = some e ∧ e.pos = 11 := by
  obtain ⟨h1, h2, h3, h4⟩ := tagExt_spec (src "{#snippet f<T>(a)}{/snippet}") false P X
  obtain ⟨e, he, hp, -⟩ := typeParameters_first (i := 0) (k := 11) h1
    (tagExt_spec _ true PT XT).1 h4 h3 h2 (fun m hm => absurd hm (Nat.not_lt_zero m))
    (fun Γ => ⟨_, open_of (h := 1) (a := 10) Γ (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by decide)⟩) (by decide) P.declOracle
  exact ⟨e, he, hp⟩

set_option maxRecDepth 20000 in
/-- `{#snippet f(a: b)}` with [TS] false is rejected with `js_parse_error`, when the ECMAScript parser
    rejects the parameters. -/
example (X XT : Ext) (PT : Parser) :
    ∃ e, Int.syntaxErrorInt (src "{#snippet f(a: b)}{/snippet}")
      (tagExt (src "{#snippet f(a: b)}{/snippet}") false (parserOf [] [] []) X)
      (some (tagExt (src "{#snippet f(a: b)}{/snippet}") true PT XT)) (parserOf [] [] []).declOracle = some e ∧
      e.pos = 11 ∧ e.code = "js_parse_error" := by
  obtain ⟨h1, h2, h3, h4⟩ := tagExt_spec (src "{#snippet f(a: b)}{/snippet}") false (parserOf [] [] []) X
  refine annotation_first (i := 0) (k := 11) (e := 16) h1
    (tagExt_spec _ true PT XT).1 h4 h3 h2 (fun m hm => absurd hm (Nat.not_lt_zero m))
    (fun Γ => ⟨_, open_of (h := 1) (a := 10) Γ (by decide) (by decide) (by decide) (by decide) (by decide) rfl
      (by decide)⟩) (by decide) ?_ (by decide) ?_ (parserOf [] [] []).declOracle
  · exact .other (c := 97) (by decide) (by decide) (by decide) (by decide)
      (.other (c := 58) (by decide) (by decide) (by decide) (by decide)
        (.other (c := 32) (by decide) (by decide) (by decide) (by decide)
          (.other (c := 98) (by decide) (by decide) (by decide) (by decide) .nil)))
  · rintro e' ⟨m, -, -, h, -⟩
    simp [parserOf] at h

/-- The tables for `{#snippet f<T>(a)}{/snippet}` with [TS] true. -/
def typed : Ext := tagExt (src "{#snippet f<T>(a)}{/snippet}") true (parserOf [] [(11, 14)] [(15, 17)])
  (fun _ _ => none)

/-- With [TS] true the signature `<T>(a)` matches, and the parser with [TS] false reads the same
    parameter list, so the second match gives no `js_parse_error` for it. -/
example : typed .snippetParameters 11 = some 17 ∧
    containsTs (src "{#snippet f<T>(a)}{/snippet}") (tagExt (src "{#snippet f<T>(a)}{/snippet}") false
      (parserOf [] [] [(15, 17)]) (fun _ _ => none)) (.snippetParameters, 11, 17) = false := by decide +kernel

/-- `TypeScriptText` by the interpreter. -/
theorem text_of {S : Array Nat} {X XT : Ext} {n : Nat}
    (h : (match interp grammar S XT n (.ref goal) 0 [] with
      | some (some (j, _, ts)) => j == S.size && (ts.flatMap extLeaves).any (containsTs S X)
      | _ => false) = true) : TypeScriptText S X XT := by
  split at h
  · rename_i j Γ ts hi
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨l, h1, h2⟩ := List.any_eq_true.mp h
    exact ⟨Γ, ts, interp_sound hi, l, h1, h2⟩
  · cases h

/-- The parser with [TS] false does not read `(a: T)`, so `{#snippet f<T>(a: T)}` has TypeScript text
    besides its type parameters. -/
example : TypeScriptText (src "{#snippet f<T>(a: T)}{/snippet}")
    (tagExt (src "{#snippet f<T>(a: T)}{/snippet}") false (parserOf [] [] []) (fun _ _ => none))
    (tagExt (src "{#snippet f<T>(a: T)}{/snippet}") true (parserOf [] [(11, 14)] [(15, 20)]) (fun _ _ => none)) := by
  exact text_of (n := fuel 32) (by decide +kernel)

set_option maxRecDepth 20000 in
/-- With [TS] true the whole block is accepted (`typeScript_accepted`): the rest after the
    signature is the end of the opening tag, an empty body and the closing tag. -/
example : SnippetRest (src "{#snippet f<T>(a)}{/snippet}") typed [] 17 28
    [.node NT.Fragment 18 18 [], .node NT.SnippetBlockClose 18 28 []] := by
  exact ((seqOf_iff _ _ _ _).mp (interp_sound (n := 400) (Γ := []) (r := some (28, [], _)) (by with_unfolding_all rfl))).2

set_option maxRecDepth 20000 in
/-- After an item of the top level, the text `ab`, the block `{#snippet f<T>(a)}{/snippet}` with [TS]
    false is rejected (`tagCore_rejected`), for all parsers. -/
example (P PT : Parser) (X XT : Ext) (C : Build.Ctx) (hS : C.S = src "ab{#snippet f<T>(a)}{/snippet}")
    (hts : C.ts = false) : ∃ e, tagCore C P PT X XT = .error (some e) := by
  obtain ⟨S, ts, refs, topLevel⟩ := C
  simp only at hS hts
  subst hS; subst hts
  have hO := open_of (s := "ab{#snippet f<T>(a)}{/snippet}") (P := P) (X := X) (i := 2) (h := 3) (a := 12)
    (k := 13) [] (by decide) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
  exact tagCore_rejected _ rfl P PT X XT (.step .start (interp_sound (n := 60) (r := some (2, [], _))
    (by with_unfolding_all rfl)).toMatch) hO (.inl
    (show (src "ab{#snippet f<T>(a)}{/snippet}")[13]? = some 60 by decide))

end SvelteSyntax.Pkg10TemplateTags01.Examples
