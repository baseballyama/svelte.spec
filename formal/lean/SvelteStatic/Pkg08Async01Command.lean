/-
  Annex D.5 (SvelteStatic), package 08-async-01: the subcommand `pkg-08-async-01` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: one object, or an array of objects, in the form of `check-unified` (a component) or, when it
  has the field `roots`, in the form of `check-module-unified` (a Svelte module). Output:
  `{"mode", "diagnostics", "firstAwait", "otherAwait", "missingTrees"}`: the diagnostics of
  `checkAsync` (`checkAsyncModule`), the code of the first error of the rules for `await`, the codes
  of these rules that the unified check reports (to compare the two), and the texts of the template
  expressions for which the input has no syntax tree (a caller must reject an input with one).
-/
import SvelteStatic.Pkg08Async01
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg08Async01

open SvelteCore SvelteStatic.Es SvelteStatic.A11y SvelteStatic.Unified

/-- The input of `check-unified` (sec-annex-d-static-unified). -/
def readComponent (j : Lean.Json) : Except String (UInput × Component) := do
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
  return (⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩, i.component)

/-- The output for the diagnostics `ds`, with the diagnostics `other` of the unified check. -/
def output (mode : Lean.Json) (ds other : List UDiag) (missing : List String) : Lean.Json :=
  Lean.Json.mkObj
    [("mode", mode),
     ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray),
     ("firstAwait", ((firstAwait ds).map (fun d => Lean.Json.str d.code.name)).getD Lean.Json.null),
     ("otherAwait", Lean.toJson ((other.filter isAwaitDiag).map (·.code.name)).eraseDups),
     ("missingTrees", Lean.toJson missing)]

/-- `checkAsync` for one component (sec-async-enabling-early-errors). -/
def runComponent (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readComponent j
  let missing := (templateExprs (u.ctx c).frags).filter (fun fk => ((treesOf u.groups).tmpl fk.1.js).isEmpty)
  return output (Lean.toJson (u.ctx c).mode) (checkAsync u c) (checkUnifiedFull u c)
    (missing.map (·.1.js.text))

/-- `checkAsyncModule` for one Svelte module (async.enable.required-derived). -/
def runModule (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let co : OptValue ← fieldD j "compileOptions" (.object [])
  let filtered : List String ← fieldD j "filtered" []
  return output (Lean.Json.str "runes") (checkAsyncModule m side co filtered)
    (checkModuleFull m side co filtered) []

/-- The subcommand `pkg-08-async-01` (sec-annex-d-core-executable). -/
def command : Command where
  name := "pkg-08-async-01"
  summary := "static semantics with the rules for await (IsSuspendingAwait) decided on the syntax " ++
    "trees (input: that of check-unified or check-module-unified, or an array of them)"
  run := runEach fun j => match j.getObjVal? "roots" with
    | .ok _ => runModule j
    | .error _ => runComponent j

end SvelteStatic.Pkg08Async01
