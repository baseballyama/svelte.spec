/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-01: the command `svelte-model ast-blocks`:
  the syntax error of a source text with the codes of `syntaxErrorBlk`
  (`Pkg09ControlFlow01Classify.lean`, sec-blocks-syntax-errors), with the input of `ast-int`
  (sec-annex-d-syntax-ast). The generator tools/lean-packages/09-control-flow-01.js runs it.
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.Pkg09ControlFlow01Classify

namespace SvelteSyntax.Pkg09ControlFlow01

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The output of `ast-blocks` for one item: whether the grammar matches the source text, and
    otherwise its syntax error (`syntaxErrorBlk`, sec-grammar-notation-syntax-errors). -/
def runBlocks (it : AstFullItem) : Except String Json := do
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
  match syntaxErrorBlk S (tableExt S es) (if it.ts.getD false then none else some XTs) D with
  | none => return Json.mkObj [("ok", true)]
  | some e => return Json.mkObj [("ok", false), ("error", toJson e)]

/-- `svelte-model ast-blocks` (sec-annex-d-core-executable). -/
def astBlocksCommand : SvelteCore.Command where
  name := "ast-blocks"
  summary := "the syntax error of a source text, with the codes at block tags read from the frames of the failures (sec-blocks-syntax-errors, Annex D.4); input as ast-int, output [{ok, error?}]"
  run j := do
    let inp : AstFullInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runBlocks)

end SvelteSyntax.Pkg09ControlFlow01
