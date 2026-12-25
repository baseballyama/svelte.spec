/-
  Annex D.4 (SvelteSyntax): the command `svelte-model ast`: preprocess a source text
  (sec-preprocesscomponentsource), match the grammar (sec-grammar-notation-goal) and construct the
  abstract syntax (`SvelteSyntax.Build.construct`, sec-grammar-notation-abstract-syntax), or report
  the code of the syntax error (`SvelteSyntax/Errors.lean`, sec-grammar-notation-syntax-errors).
  See spec/93-annex-d-formal/04-syntax.md (sec-annex-d-syntax-ast).
-/
import SvelteSyntax.Parse
import SvelteSyntax.BuildFacts
import SvelteSyntax.Preprocess
import SvelteSyntax.Errors

namespace SvelteSyntax

open SvelteCore Lean

/-- One input of `ast`: the source text before preprocessing, as a string (`source`) or as UTF-16
    code units (`units`, for a source text that is not well-formed UTF-16,
    sec-source-text-encoding); the answers of the external nonterminals at the positions where they
    are tried, in code point offsets of [[Source]] (`externals`), for [TS] and, for the code of a
    syntax error (notation.syntax-error.ts-retry), for [TS] true (`externalsTs`); the parse
    parameter [TS] (`ts`, IsTypeScriptSource, an ECMAScript regular expression and therefore an
    answer of the JavaScript oracle); and the facts of the syntax oracle for the program fragments
    (`fragments`, `SvelteCore.FragmentEntry`: the top-level statements of a script). -/
structure AstItem where
  source : Option String
  units : Option (List Nat)
  externals : Option (List ExternalEntry)
  externalsTs : Option (List ExternalEntry)
  ts : Option Bool
  fragments : Option (List FragmentEntry)
deriving FromJson

/-- The named character reference table (sec-decodecharacterreferences) from the input of the
    commands: the names whose replacement has one code point, and those whose replacement has two. -/
def refsOf (one : Option (List (String × Nat))) (two : Option (List (String × Nat × Nat))) :
    NamedRefs :=
  (one.getD []).map (fun (n, c) => (stringToCps n, [c])) ++
    (two.getD []).map fun (n, a, b) => (stringToCps n, [a, b])

/-- The input of `ast`: the named character reference table as pairs (name, code point) and
    triples (name, first and second code point) (sec-decodecharacterreferences), and the items. -/
structure AstInput where
  namedReferences : Option (List (String × Nat))
  namedReferencesTwo : Option (List (String × Nat × Nat))
  items : List AstItem
deriving FromJson

/-- The output of `ast` for one item: whether the source text is matched by the grammar, the end
    of the match of `Component`, the length of [[Source]] in code points, the abstract syntax
    (when matched), and the syntax error (when not matched) (sec-grammar-notation-goal, sec-annex-d-syntax-ast). -/
def runAst (refs : NamedRefs) (it : AstItem) : Except String Json := do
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
  match (Build.forestOf S.size r).bind (Build.build C) with
  | some c =>
    return Json.mkObj [("ok", true), ("end", stop), ("length", toJson S.size),
      ("component", toJson c)]
  | none =>
    let esTs := it.externalsTs.getD es
    let XTs := tableExt S esTs
    let err := Errors.syntaxError S X (if ts then none else some XTs)
    return Json.mkObj [("ok", false), ("end", stop), ("length", toJson S.size),
      ("component", Json.null), ("error", toJson err)]

/-- `svelte-model ast` (sec-annex-d-core-executable). -/
def astCommand : SvelteCore.Command where
  name := "ast"
  summary := "preprocess, match the grammar and construct the abstract syntax (Annex D.4); input {namedReferences?, namedReferencesTwo?, items: [{source | units, externals, externalsTs?, ts?, fragments?}]}"
  run j := do
    let inp : AstInput ← fromJson? j
    let refs := refsOf inp.namedReferences inp.namedReferencesTwo
    return Json.arr (← inp.items.toArray.mapM (runAst refs))

end SvelteSyntax
