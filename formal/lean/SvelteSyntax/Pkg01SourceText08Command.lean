/-
  Annex D.4 (SvelteSyntax), work package 01-source-text-08: the command `svelte-model component-front`, which runs `front` on
  source texts: [TS], the code of the syntax error, and the abstract syntax. The input gives the answers of the parsers for both
  values of [TS] and does not say which one counts. The generator tools/lean-packages/01-source-text-08.js runs it.
-/
import SvelteSyntax.Pkg01SourceText08Bom
import SvelteSyntax.Pkg00Front04Command

namespace SvelteSyntax.Pkg01SourceText08

open SvelteCore SvelteSyntax SvelteSyntax.Full Lean
open SvelteSyntax.Pkg00Front04 (TypedEntry nodesOf)

/-- One input of `component-front`: the source text as a string or as UTF-16 code units, the answers of the external nonterminals with
    [TS] false (`externals`) and true (`externalsTs`), the TypeScript syntax in what they match with [TS] true (`typed`), and the
    declarations that the parsers reject. -/
structure FrontItem where
  source : Option String
  units : Option (List Nat)
  externals : List ExternalEntry
  externalsTs : List ExternalEntry
  typed : List TypedEntry
  declarations : List DeclEntry
  declarationsTs : List DeclEntry
deriving FromJson

/-- The parsers that the tables of an item define. -/
def FrontItem.parsers (it : FrontItem) (S : Array Nat) : Parsers where
  ext ts := tableExt S (if ts then it.externalsTs else it.externals)
  nodes := nodesOf it.typed
  decl ts := declOracleOf (if ts then it.declarationsTs else it.declarations)
  topLevel _ := []

/-- **The hypothesis `Sound` of the theorems holds for the command**, for all tables (sec-external-nonterminals-conventions). -/
theorem parsers_sound (it : FrontItem) : Sound it.parsers := fun S _ => guardExt_sound S _

/-- The output for one item. -/
def runFront (refs : NamedRefs) (it : FrontItem) : Except String Json := do
  let input : List Nat ← match it.units, it.source with
    | some us, _ => pure (utf16ToCps us)
    | none, some s => pure (stringToCps s)
    | none, none => throw "an item needs `source` or `units`"
  let S := (preprocess input).source.toArray
  if let some msg := (it.externals ++ it.externalsTs).findSome? (entryError S) then throw msg
  let o := front it.parsers refs input
  return Json.mkObj [("ts", toJson o.ts), ("length", toJson o.source.size), ("code", toJson o.code), ("component", toJson o.component)]

/-- The input of `component-front`. -/
structure FrontInput where
  namedReferences : Option (List (String × Nat))
  namedReferencesTwo : Option (List (String × Nat × Nat))
  items : List FrontItem
deriving FromJson

/-- `svelte-model component-front` (sec-annex-d-core-executable). -/
def componentFrontCommand : SvelteCore.Command where
  name := "component-front"
  summary := "[TS] by IsTypeScriptSource, the code of the syntax error and the abstract syntax of a component (sec-source-preprocessing, sec-typescript-parameter, Annex D.4); input {namedReferences?, namedReferencesTwo?, items: [{source | units, externals, externalsTs, typed, declarations, declarationsTs}]}; output [{ts, length, code, component}]"
  run j := do
    let inp : FrontInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    return Json.arr (← inp.items.toArray.mapM (runFront refs))

end SvelteSyntax.Pkg01SourceText08
