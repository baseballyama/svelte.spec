/-
  Annex D.5 (SvelteStatic), package 06-props-01: the subcommand `check-placement` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-placement).

  Input: one object, or an array of objects. An object with the field `roots` is a Svelte module,
  with the fields of the input of `check-module-unified`; any other object is a component, with the
  fields of the input of `check-unified`. The trees may have annotated declarator targets
  (`annotated`, `Pkg06Props01Decl.lean`) and `ExportNamedDeclaration` nodes.
  Output: `{"diagnostics", "treesWellFormed", "treesShaped", "oracle"}`: `checkPlaced` or `checkModulePlaced` on the
  trees without the annotations; `treesWF` of the groups (the hypothesis `TreesWF` of the theorems
  for one call); `shaped` of the trees (the hypothesis `Shaped` of the theorems about which calls are
  rune calls); and the placement codes that the unified check decides from the oracle, which the
  generator of the tests compares with those of the trees. For a component also `mode` and
  `customElement` (`isCE`).
-/
import SvelteStatic.Pkg06Props01Refs
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg06Props01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y

/-- The diagnostics as JSON (sec-annex-d-static-executable). -/
def diagsJson (ds : List UDiag) : Lean.Json := .arr (ds.map UDiag.toJson).toArray

/-- The input of `check-placement` for a component: that of `check-unified`, without the annotations
    of the declarator targets, and the component. -/
def readComponent (j : Lean.Json) : Except String (UInput × Component) := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  return (eraseInput
    { groups := gs, «syntax» := i.«syntax», «static» := i.«static», codes := codes.toJsCodes,
      compileOptions := co, filtered, side }, i.component)

/-- The output of `check-placement` for a component. -/
def runComponent (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readComponent j
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx c).mode),
     ("customElement", Lean.toJson (compEnv u c).ce),
     ("diagnostics", diagsJson (checkPlaced u c)),
     ("oracle", diagsJson ((checkUnifiedFull u c).filter (fun d => isPlacementU d.code))),
     ("treesWellFormed", Lean.toJson (treesWF (toGroups u.groups))),
     ("treesShaped", Lean.toJson (u.groups.all (fun g => shaped g.roots)))]

/-- The output of `check-placement` for a Svelte module. -/
def runModule (j : Lean.Json) : Except String Lean.Json := do
  let m0 : ModuleInput ← Lean.fromJson? j
  let m : ModuleInput := { m0 with roots := eraseAnnL m0.roots }
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let co : OptValue ← fieldD j "compileOptions" (.object [])
  let filtered : List String ← fieldD j "filtered" []
  return Lean.Json.mkObj
    [("diagnostics", diagsJson (checkModulePlaced m side co filtered)),
     ("oracle", diagsJson ((checkModuleFull m side co filtered).filter (fun d => isPlacementU d.code))),
     ("treesWellFormed", Lean.toJson (treesWF [⟨m.roots, m.span⟩])),
     ("treesShaped", Lean.toJson (shaped m.roots))]

/-- The subcommand `check-placement` (sec-annex-d-static-placement). -/
def checkPlacementCommand : Command where
  name := "check-placement"
  summary := "check-unified and check-module-unified with the placement of the runes of chapter 06 " ++
    "decided over the ECMAScript syntax trees (input: the fields of check-unified, or of " ++
    "check-module-unified for a Svelte module, or an array of them)"
  run := runEach (fun j => match j.getObjVal? "roots" with
    | .ok _ => runModule j
    | .error _ => runComponent j)

end SvelteStatic.Pkg06Props01
