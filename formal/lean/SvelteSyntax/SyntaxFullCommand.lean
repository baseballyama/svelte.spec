/-
  Annex D.4 (SvelteSyntax): the command `svelte-model ast-full`: as `ast`
  (sec-annex-d-syntax-ast), with the style sheets of the top-level `style` elements constructed
  (`constructFull`, sec-style-sheet-abstract-syntax) and the code of a syntax error given by the
  classifier `Int.syntaxErrorInt` (sec-grammar-notation-syntax-errors, with each.continuation-precedence,
  await.continuation-precedence and the IdentifierPart rule of sec-externallexicaldeclaration;
  sec-annex-d-syntax-errors-int), which refines `syntaxErrorFull` and also reads the declaration
  oracle (`DeclOracle`, sec-externallexicaldeclaration).
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-ast).
-/
import SvelteSyntax.Ast
import SvelteSyntax.SyntaxFullErrors
import SvelteSyntax.SyntaxIntErrors
import SvelteSyntax.SyntaxFullSheet

namespace SvelteSyntax.Full

open SvelteCore SvelteSyntax Lean

/-- One answer of the declaration oracle (sec-externallexicaldeclaration): the start of the failed
    `@LexicalDeclaration`, how it failed (`parser`, `expressionStatement` or `otherStatement`) and,
    for `parser`, the position at which the ECMAScript parser failed, in code point offsets of
    [[Source]]. -/
structure DeclEntry where
  start : Nat
  kind : String
  pos : Option Nat
deriving FromJson

/-- The declaration oracle that a list of answers defines; a position without an answer has none
    (sec-externallexicaldeclaration). -/
def declOracleOf (es : List DeclEntry) : DeclOracle := fun i =>
  (es.find? (·.start == i)).bind fun e =>
    if e.kind == "parser" then some (.parser (e.pos.getD 0))
    else if e.kind == "expressionStatement" then some .expressionStatement
    else if e.kind == "otherStatement" then some .otherStatement
    else none

/-- One input of `ast-full`: the fields of `ast` (`AstItem`) and the answers of the declaration
    oracle for [TS] (`declarations`). -/
structure AstFullItem where
  source : Option String
  units : Option (List Nat)
  externals : Option (List ExternalEntry)
  externalsTs : Option (List ExternalEntry)
  ts : Option Bool
  fragments : Option (List FragmentEntry)
  declarations : Option (List DeclEntry)
deriving FromJson

/-- The input of `ast-full` (as `AstInput`). -/
structure AstFullInput where
  namedReferences : Option (List (String × Nat))
  namedReferencesTwo : Option (List (String × Nat × Nat))
  items : List AstFullItem
deriving FromJson

/-- The output of `ast-full` for one item (sec-annex-d-syntax-ast): as `runAst`, with the style
    sheets constructed and the code of `Int.syntaxErrorInt`. -/
def runAstFull (refs : NamedRefs) (it : AstFullItem) : Except String Json := do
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
  match constructFull C X with
  | some c =>
    return Json.mkObj [("ok", true), ("end", stop), ("length", toJson S.size),
      ("component", toJson c)]
  | none =>
    let esTs := it.externalsTs.getD es
    let XTs := tableExt S esTs
    let D := declOracleOf (it.declarations.getD [])
    let err := SvelteSyntax.Int.syntaxErrorInt S X (if ts then none else some XTs) D
    return Json.mkObj [("ok", false), ("end", stop), ("length", toJson S.size),
      ("component", Json.null), ("error", toJson err)]

/-- `svelte-model ast-full` (sec-annex-d-core-executable). -/
def astFullCommand : SvelteCore.Command where
  name := "ast-full"
  summary := "as ast, with the style sheets constructed and the complete classifier of syntax errors (Annex D.4); input {namedReferences?, namedReferencesTwo?, items: [{source | units, externals, externalsTs?, ts?, fragments?, declarations?}]}"
  run j := do
    let inp : AstFullInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    return Json.arr (← inp.items.toArray.mapM (runAstFull refs))

end SvelteSyntax.Full
