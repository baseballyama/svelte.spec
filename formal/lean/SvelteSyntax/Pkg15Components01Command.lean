/-
  Annex D.4 (SvelteSyntax), work package 15-components-01: the command `svelte-model ast-component`:
  the syntax error of a source text with the codes of `syntaxErrorCmp`
  (`Pkg15Components01Classify.lean`, sec-component-elements-syntax), with the input of `ast-int`
  (sec-annex-d-syntax-ast). The generator tools/lean-packages/15-components-01.js runs it.
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.Pkg15Components01Classify

namespace SvelteSyntax.Pkg15Components01

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The output of `ast-component` for one item: whether the grammar matches the source text, and
    otherwise its syntax error (`syntaxErrorCmp`, sec-grammar-notation-syntax-errors). -/
def runComponent (it : AstFullItem) : Except String Json := do
  let input : List Nat ←
    match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let S : Array Nat := (preprocess input).source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let XTs := tableExt S (it.externalsTs.getD es)
  let D := declOracleOf (it.declarations.getD [])
  match syntaxErrorCmp S (tableExt S es) (if it.ts.getD false then none else some XTs) D with
  | none => return Json.mkObj [("ok", true)]
  | some e => return Json.mkObj [("ok", false), ("error", toJson e)]

/-- `svelte-model ast-component` (sec-annex-d-core-executable). -/
def astComponentCommand : SvelteCore.Command where
  name := "ast-component"
  summary := "the syntax error of a source text, with the codes of component elements read from the frames of the failures (sec-component-elements-syntax, Annex D.4); input as ast-int, output [{ok, error?}]"
  run j := do
    let inp : AstFullInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runComponent)

end SvelteSyntax.Pkg15Components01
