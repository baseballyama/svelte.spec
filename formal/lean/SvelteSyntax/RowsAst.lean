/-
  Annex D.4 (SvelteSyntax), rows 00, 02 and Annex C: the command `svelte-model ast` with the
  classifier of sec-annex-d-syntax-errors-int.

  `ast` is the front end of the differential test of the static semantics
  (`tools/lean-check-diff.js`, sec-annex-d-static-differential). It used to give the code of a
  syntax error with the first classifier `Errors.syntaxError`, which does not model
  `element_invalid_closing_tag_autoclosed` (html.autoclose.end-tag-error-autoclosed), the codes
  of bracket matching (`unterminated_string_constant`, sec-grammar-notation-syntax-errors), the
  second case of decl.invalid-type, the *IdentifierPart* rule of steps 1 and 2 of
  ExternalLexicalDeclaration (sec-externallexicaldeclaration) and the precedence of the
  continuation tags of each and await blocks (each.continuation-precedence,
  await.continuation-precedence). This command constructs the abstract syntax exactly as before
  (`Build.construct`, sec-grammar-notation-abstract-syntax) and gives the code of a syntax error
  with `Int.syntaxErrorInt`, the classifier of `ast-int` and `ast-full`, whose failures are those
  that `RowsFail.runL_recorded` characterizes. It reads the input of `ast` and, optionally, the
  answers of the declaration oracle of `ast-full` (`declarations`, sec-externallexicaldeclaration);
  without them no failure of `@LexicalDeclaration` has an answer of the oracle.

  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-rows-failures).
-/
import SvelteSyntax.SyntaxFullCommand

namespace SvelteSyntax.RowsAst

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- **The front end of `ast`** (sec-grammar-notation-goal, sec-grammar-notation-abstract-syntax,
    sec-grammar-notation-syntax-errors): the abstract syntax of `Build.construct` when the grammar
    matches the whole source text [[Source]] (`C.S`), and otherwise the result of
    `Int.syntaxErrorInt`, with the answers `XTs` for [TS] true when [TS] is false
    (notation.syntax-error.ts-retry) and the answers `D` of the declaration oracle
    (sec-externallexicaldeclaration). `runAst` writes this result as JSON, and
    `SvelteStatic.earlyInt` composes it with `check`. -/
def astCore (C : Build.Ctx) (X XTs : Ext) (D : DeclOracle) :
    Except (Option Errors.SyntaxError) Component :=
  match Build.construct C X with
  | some c => .ok c
  | none => .error (Int.syntaxErrorInt C.S X (if C.ts then none else some XTs) D)

/-- **`ast` reports a syntax error exactly for the source texts that the grammar does not match,
    and then always with a code** (sec-grammar-notation-goal, notation.grammar.whole-input,
    sec-grammar-notation-syntax-errors): for answers of the external nonterminals that respect
    sec-external-nonterminals-conventions, `astCore` is an error exactly when Match of `Component`
    at 0 does not end at the end of [[Source]], and the error is then a syntax error (`some`). -/
theorem astCore_error_iff (C : Build.Ctx) (X XTs : Ext) (D : DeclOracle)
    (hX : ExtSound External.mayBeEmpty C.S X) :
    ((∃ e, astCore C X XTs D = .error e) ↔
      ¬ ∃ Γ, Match Generated.grammar C.S X (.ref Generated.goal) 0 [] (some (C.S.size, Γ))) ∧
    ∀ e, astCore C X XTs D = .error e → e.isSome := by
  have hiff := Build.construct_iff C X hX
  have hnone := Int.syntaxErrorInt_none_iff C.S X (if C.ts then none else some XTs) D hX
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨e, he⟩ hm
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hiff.mpr hm)
    unfold astCore at he
    rw [hc] at he
    cases he
  · intro hn
    cases hc : Build.construct C X with
    | some c => exact absurd (hiff.mp (by simp [hc])) hn
    | none => exact ⟨_, by unfold astCore; rw [hc]⟩
  · intro e he
    unfold astCore at he
    cases hc : Build.construct C X with
    | some c => rw [hc] at he; cases he
    | none =>
      rw [hc] at he
      simp only [Except.error.injEq] at he
      rw [← he]
      cases hs : Int.syntaxErrorInt C.S X (if C.ts then none else some XTs) D with
      | some _ => rfl
      | none =>
        have hm := hnone.mp hs
        exact absurd (hiff.mpr hm) (by simp [hc])

/-- The output of `ast` for one item (sec-grammar-notation-goal, sec-annex-d-syntax-ast): the
    result of `astCore` as JSON, with the end of the match of the grammar. -/
def runAst (refs : NamedRefs) (it : AstFullItem) : Except String Json := do
  let input : List Nat ←
    match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let pre := preprocess input
  let S : Array Nat := pre.source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let X := tableExt S es
  let ts := it.ts.getD false
  let syn : SyntaxTable := { externals := es, fragments := it.fragments.getD [] }
  let C : Build.Ctx := { S, ts, refs, topLevel := syn.toJsSyntax.topLevel }
  let r := interp Generated.grammar S X (Generated.fuel S.size) (.ref Generated.goal) 0 []
  let stop : Json := match r with
    | some (some (j, _, _)) => toJson j
    | _ => Json.null
  let XTs := tableExt S (it.externalsTs.getD es)
  let D := declOracleOf (it.declarations.getD [])
  match astCore C X XTs D with
  | .ok c =>
    return Json.mkObj [("ok", true), ("end", stop), ("length", toJson S.size),
      ("component", toJson c)]
  | .error err =>
    return Json.mkObj [("ok", false), ("end", stop), ("length", toJson S.size),
      ("component", Json.null), ("error", toJson err)]

/-- `svelte-model ast` (sec-annex-d-core-executable): preprocess, match the grammar and construct
    the abstract syntax, or report the code of `Int.syntaxErrorInt`. -/
def astCommand : SvelteCore.Command where
  name := "ast"
  summary := "preprocess, match the grammar and construct the abstract syntax, or report the code of syntaxErrorInt (Annex D.4); input {namedReferences?, items: [{source | units, externals, externalsTs?, ts?, fragments?, declarations?}]}"
  run j := do
    let inp : AstFullInput ← fromJson? j
    let refs : NamedRefs := (inp.namedReferences.getD []).map fun (n, c) => (stringToCps n, c)
    return Json.arr (← inp.items.toArray.mapM (runAst refs))

end SvelteSyntax.RowsAst
