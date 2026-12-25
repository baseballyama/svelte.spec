/-
  Annex D.4 (SvelteSyntax), work package 02-markup-01: the command `svelte-model syntax-code`, which
  writes the code of the syntax error of a source text (`markupSyntaxCode`,
  sec-grammar-notation-syntax-errors), the definition of the theorems of
  `Pkg02Markup01SelfClosing.lean` over `syntaxCode`, that of `Pkg02Markup01Codes.lean`,
  `Pkg02Markup01Tags.lean` and `Pkg02Markup01Ends.lean`. The generator
  tools/lean-packages/02-markup-01.js takes the expected codes from it.
-/
import SvelteSyntax.SyntaxFullCommand
import SvelteSyntax.Pkg02Markup01SelfClosing

namespace SvelteSyntax.Pkg02Markup01

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean

/-- The output of `syntax-code` for one item of `ast-full` (sec-annex-d-syntax-ast): the code of the
    syntax error of the preprocessed source text, or null if there is none
    (sec-grammar-notation-syntax-errors). The answers of the external nonterminals are those of the
    item, which `tableExt` checks (sec-external-nonterminals-conventions); `slash` has the
    positions where the parse of an expression fails at a `/>` (`SlashOracle`); `code` is the
    classifier. -/
def runSyntaxCode (it : AstFullItem) (slash : List Nat)
    (code : Array Nat → Ext → Option Ext → DeclOracle → SlashOracle → Option String := markupSyntaxCode) :
    Except String Json := do
  let input : List Nat ←
    match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let S : Array Nat := (preprocess input).source.toArray
  let es := it.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let XTs := if it.ts.getD false then none else some (tableExt S (it.externalsTs.getD es))
  return toJson (code S (tableExt S es) XTs (declOracleOf (it.declarations.getD []))
    slash.contains)

/-- `svelte-model syntax-code` (sec-annex-d-core-executable): input as `ast-full`, output an array
    of the codes. An item can have `selfClosing`, the positions of the expressions whose parse fails at
    the `/>` of a self-closing tag (markup.error.expression-runs-on). -/
def syntaxCodeCommand : SvelteCore.Command where
  name := "syntax-code"
  summary := "the code of the syntax error of each source text, or null (sec-grammar-notation-syntax-errors, Annex D.4); input as ast-full, with an optional `selfClosing` of the items"
  run j := do
    let items ← (← j.getObjVal? "items").getArr?
    return Json.arr (← items.mapM fun x => do
      let slash : Option (List Nat) ← x.getObjValAs? _ "selfClosing"
      runSyntaxCode (← fromJson? x) (slash.getD []))

end SvelteSyntax.Pkg02Markup01
