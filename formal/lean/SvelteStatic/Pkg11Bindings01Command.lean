/-
  Annex D.3 (SvelteStatic), work package 11-bindings-01: the subcommand `bind-syntax` of
  `svelte-model`.

  Input: one object, or an array of objects, with the fields `front` (an item of `ast`: the source
  text and the answers of the external nonterminals), `syntax`, `static` and `options` (as for
  `check`), and optionally `state` (a `BStore`) and `program` (pairs of the index of a `bind:`
  directive, in the order of the walk of `check`, and the value that it assigns). The component is
  constructed from the source text by `construct`, the function of the theorems of
  SvelteSyntax/Pkg11Bindings01Doc.lean, and checked by `check`.

  Output: `{"ok": false}` for a source text that the grammar does not match, and otherwise
  `{"ok": true, "diagnostics", "binds": [{"name", "modifiers", "expression"}], "runs"}`, where
  `runs` is `runBinds`: the values that the directives read at the start and after each step.
-/
import SvelteStatic.Pkg11Bindings01
import SvelteStatic.Command
import SvelteSyntax.Ast

namespace SvelteStatic.Pkg11Bindings01

open SvelteCore SvelteSyntax

/-- One input of `bind-syntax` (sec-annex-d-core-executable). -/
structure BindInput where
  front : AstItem
  «syntax» : SyntaxTable
  «static» : StaticTable
  options : CheckOptions
  state : Option BStore
  program : Option (List (Nat × BVal))
deriving Lean.FromJson

/-- The output of `bind-syntax` for one input. -/
def runBindOne (j : Lean.Json) : Except String Lean.Json := do
  let i : BindInput ← Lean.fromJson? j
  let some src := i.front.source | throw "`front` needs `source`"
  let S : Array Nat := (preprocess (stringToCps src)).source.toArray
  let es := i.front.externals.getD []
  if let some msg := es.findSome? (entryError S) then throw msg
  let front : SyntaxTable := { externals := es, fragments := i.front.fragments.getD [] }
  let C : Build.Ctx :=
    { S, ts := i.front.ts.getD false, refs := [], topLevel := front.toJsSyntax.topLevel }
  let some c := SvelteSyntax.Build.construct C (tableExt S es) | return Lean.Json.mkObj [("ok", false)]
  let syn := i.«syntax».toJsSyntax
  let st := i.«static».toJsStatic
  let ds := check syn st i.options c
  let bs := (mkCtx syn st i.options c).binds.map (fun b => b.d)
  let runs := match i.state with
    | some σ => runBinds syn bs (i.program.getD []) σ
    | none => []
  return Lean.Json.mkObj [("ok", true),
    ("diagnostics", Lean.Json.arr (ds.map Diagnostic.toJson).toArray),
    ("binds", Lean.Json.arr (bs.map (fun (d : SvelteCore.Directive) => Lean.Json.mkObj
      [("name", d.name), ("modifiers", Lean.toJson d.modifiers),
       ("expression", Lean.toJson ((SvelteSyntax.Pkg11Bindings01.bindingExpression d).map
         (fun (e : Js) => e.text)))])).toArray),
    ("runs", Lean.toJson runs)]

/-- The subcommand `bind-syntax` (sec-bind-directive-syntax, sec-annex-d-core-executable). -/
def bindSyntaxCommand : Command where
  name := "bind-syntax"
  summary := "the bind: directives of a source text: the construction, the diagnostics, and a run " ++
    "of the bindings (input: {front, syntax, static, options, state, program} or an array of them)"
  run j := match j with
    | .arr xs => do
      let outs ← xs.toList.mapM (fun x => match runBindOne x with
        | .ok o => pure o
        | .error e => pure (Lean.Json.mkObj [("error", Lean.Json.str e)]))
      return Lean.Json.arr outs.toArray
    | _ => runBindOne j

end SvelteStatic.Pkg11Bindings01
