/-
  Annex D.4 (SvelteSyntax), work package 09-control-flow-02: the command
  `svelte-model ast-continuations`:
  the syntax error of a source text with the codes of `syntaxErrorCont`
  (`Pkg09ControlFlow02Classify.lean`, sec-if-block-syntax-errors, sec-each-block-syntax-errors,
  sec-await-block-syntax-errors), with the input of `ast-int`
  (sec-annex-d-syntax-ast). The generator tools/lean-packages/09-control-flow-02.js runs it.
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.Pkg09ControlFlow02Classify

namespace SvelteSyntax.Pkg09ControlFlow02

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The output of `ast-continuations` for one item: whether the grammar matches the source text, and
    otherwise its syntax error (`syntaxErrorCont`, sec-grammar-notation-syntax-errors). -/
def runContinuations (it : AstFullItem) : Except String Json := do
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
  match syntaxErrorCont S (tableExt S es) (if it.ts.getD false then none else some XTs) D with
  | none => return Json.mkObj [("ok", true)]
  | some e => return Json.mkObj [("ok", false), ("error", toJson e)]

/-- `svelte-model ast-continuations` (sec-annex-d-core-executable). -/
def astContinuationsCommand : SvelteCore.Command where
  name := "ast-continuations"
  summary := "the syntax error of a source text, with the codes at the continuation tags of if, each and await blocks read from the frames of the failures (sec-if-block-syntax-errors, sec-each-block-syntax-errors, sec-await-block-syntax-errors, Annex D.4); input as ast-int, output [{ok, error?}]"
  run j := do
    let inp : AstFullInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runContinuations)

end SvelteSyntax.Pkg09ControlFlow02
