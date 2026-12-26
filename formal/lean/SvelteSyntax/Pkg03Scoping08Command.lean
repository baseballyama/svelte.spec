/-
  Annex D.4 (SvelteSyntax), work package 03-scoping-08: the command `svelte-model typescript-source`, which runs
  `Pkg03Scoping08.codeOf`: [TS] of a source text and the code of its syntax error, from the answers of the ECMAScript
  parser and of the TypeScript parser by the grammar alone and from what the early errors speak about.

  The generator tools/lean-packages/03-scoping-08.js supplies the answers and compares the results with
  the reference.
-/
import SvelteSyntax.Pkg03Scoping08

namespace SvelteSyntax.Pkg03Scoping08

open SvelteCore SvelteSyntax Lean
open SvelteSyntax.Pkg00Front04 (TypedEntry nodesOf)
open SvelteSyntax.Pkg10TemplateTags01 (ParserTable)
open SvelteSyntax.Pkg10TemplateTags02 (sourceOf)

/-- What the parser found in the text that `ext` matches from `start` to `end` by the grammar alone
    (sec-external-nonterminals-ecmascript-parser). -/
structure FoundEntry where
  ext : External
  start : Nat
  «end» : Nat
  found : List Found
deriving FromJson

/-- The answers of one parser as tables (sec-external-nonterminals-ecmascript-parser). -/
structure SideTable where
  externals : List ExternalEntry
  parser : ParserTable
  found : List FoundEntry
deriving FromJson

/-- The parser that the tables define. -/
def SideTable.side (S : Array Nat) (t : SideTable) : Side where
  ext := tableExt S t.externals
  parser := t.parser.parser
  found x a b := (t.found.filter fun e => e.ext == x && e.start == a && e.end == b).flatMap (·.found)

/-- One input of `typescript-source`: a source text, the answers of the two parsers, and the TypeScript syntax in each match
    of the TypeScript parser (notation.syntax-error.ts-retry). -/
structure SourceItem where
  source : String
  js : SideTable
  ts : SideTable
  typed : List TypedEntry
deriving FromJson

/-- The input of `typescript-source`. -/
structure SourceInput where
  items : List SourceItem
deriving FromJson

/-- The output of `typescript-source` for one item (`isTsSource`, `codeOf`, `blockCodeOf`). -/
def runSource (it : SourceItem) : Except String Json := do
  let S := sourceOf it.source
  if let some msg := (it.js.externals ++ it.ts.externals).findSome? (entryError S) then throw msg
  let js := it.js.side S
  let ts := it.ts.side S
  let kind := toJson (isTsSource it.source)
  match blockCodeOf it.source js ts with
  | some "block_unexpected_close" =>
    return Json.mkObj [("ts", kind), ("ok", false), ("code", "block_unexpected_close")]
  | _ =>
    match ← codeOf it.source js ts (nodesOf it.typed) with
    | none => return Json.mkObj [("ts", kind), ("ok", true)]
    | some c => return Json.mkObj [("ts", kind), ("ok", false), ("code", toJson c)]

/-- `svelte-model typescript-source` (sec-annex-d-core-executable). -/
def sourceCommand : SvelteCore.Command where
  name := "typescript-source"
  summary := "[TS] of a source text and the code of its syntax error, with the early errors of ECMA-262 (chapter 03, Annex D.4); input {items: [{source, js: {externals, parser, found}, ts: {...}, typed}]}; output [{ts, ok, code?}]"
  run j := do
    let inp : SourceInput ← fromJson? j
    return Json.arr (← inp.items.toArray.mapM runSource)

end SvelteSyntax.Pkg03Scoping08
