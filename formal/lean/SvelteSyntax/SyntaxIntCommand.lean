/-
  Annex D.4 (SvelteSyntax): the command `svelte-model ast-int`: as `ast-full`
  (sec-annex-d-syntax-ast), with the code of a syntax error given by `syntaxErrorInt`
  (SyntaxIntErrors.lean): the steps 1 and 2 of ExternalLexicalDeclaration with *IdentifierPart*
  (sec-externallexicaldeclaration) and the precedence of the continuation tags of each and await
  blocks (each.continuation-precedence, await.continuation-precedence).
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-ast).
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.SyntaxIntErrors

namespace SvelteSyntax.Int

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The output of `ast-int` for one item (sec-annex-d-syntax-ast): as `runAstFull`, with the code
    of `syntaxErrorInt` (sec-grammar-notation-syntax-errors). -/
def runAstInt (refs : NamedRefs) (it : AstFullItem) : Except String Json := do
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
    let err := syntaxErrorInt S X (if ts then none else some XTs) D
    return Json.mkObj [("ok", false), ("end", stop), ("length", toJson S.size),
      ("component", Json.null), ("error", toJson err)]

/-- `svelte-model ast-int` (sec-annex-d-core-executable). -/
def astIntCommand : SvelteCore.Command where
  name := "ast-int"
  summary := "as ast-full, with the steps 1 and 2 of ExternalLexicalDeclaration ended by IdentifierPart and the precedence of the continuation tags of each and await blocks (Annex D.4); input as ast-full"
  run j := do
    let inp : AstFullInput ← fromJson? j
    let refs : NamedRefs := (inp.namedReferences.getD []).map fun (n, c) => (stringToCps n, c)
    return Json.arr (← inp.items.toArray.mapM (runAstInt refs))

end SvelteSyntax.Int
