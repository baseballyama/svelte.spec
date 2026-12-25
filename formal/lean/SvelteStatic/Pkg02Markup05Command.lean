/-
  Annex D.3 (SvelteStatic), work package 02-markup-05: the subcommand `check-ignores` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: one object, or an array of objects, with the fields of the input of `check-unified` and `js`
  (`JsFacts`: the comments, the spans of the nodes and the literals of all the JavaScript of the
  component). Output: `mode`; `diagnostics`, the list `checkIgnores`; and `spansNested`
  (`SpansNested`, a hypothesis of `nodeIgnored_iff` and `not_siblings`).
-/
import SvelteStatic.Pkg02Markup05Reqs
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg02Markup05

open SvelteCore SvelteStatic.Unified SvelteStatic.Es SvelteStatic.A11y

/-- The output of `check-ignores` for one input (sec-annex-d-core-executable). -/
def runIgnoresOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let js : JsFacts ← Lean.fromJson? (← j.getObjVal? "js")
  let u : UInput :=
    ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx i.component).mode),
     ("diagnostics", Lean.Json.arr ((checkIgnores u js i.component).map UDiag.toJson).toArray),
     ("spansNested", Lean.toJson (spansNestedB (stOf u) i.component))]

/-- The subcommand `check-ignores` (sec-annex-d-core-executable). -/
def checkIgnoresCommand : Command where
  name := "check-ignores"
  summary := "check-unified with the svelte-ignore comments and the bidirectional control " ++
    "characters decided on the source text and the syntax of the JavaScript (input: the fields of " ++
    "check-unified and js, or an array of them)"
  run := runEach runIgnoresOne

end SvelteStatic.Pkg02Markup05
