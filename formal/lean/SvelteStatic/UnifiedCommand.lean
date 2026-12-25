/-
  Annex D.5 (SvelteStatic): the subcommands `check-unified` and `check-module-unified` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-static-unified).

  `check-unified`: one object, or an array of objects, with the fields of the input of `check`
  (`component`, `syntax`, `static`, `options`), of `check-codes` (`codes`, `compileOptions`,
  `filtered`), of `check-ext` (`es`, the groups with their places), of `a11y` (`renderer`,
  `text`), and `side` (the side table of SvelteStatic/UnifiedModule.lean). Output:
  `{"mode", "diagnostics": [{"code", "severity", "span"}], "treesWellFormed"}`: `checkUnifiedFull`,
  every compile code that SvelteStatic decides for a component, and `treesWF` of the groups (the
  hypothesis `TreesWF` of UnifiedWF.lean, checked on every input). With `ast-int` (SvelteSyntax),
  which constructs the component from the source text or gives the code of its syntax error, the
  composition is `earlyUnified` (UnifiedEarly.lean).

  `check-module-unified`: a Svelte module as for `check-module` (`roots`, `span`, `exports`) with
  `experimentalAsync`, `side`, `compileOptions` (an `OptValue`) and `filtered` (the warning codes
  that `warningFilter` filters); output `{"diagnostics": [...]}` (`checkModuleFull`).
-/
import SvelteStatic.LateCommand
import SvelteStatic.UnifiedFull
import SvelteStatic.UnifiedScopes
import SvelteStatic.UnifiedWF
import SvelteStatic.UnifiedEarly
import SvelteStatic.CodesCommand
import SvelteStatic.EsCodesCommand

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es SvelteStatic.A11y

/-- A field of a JSON object, or a default when it is absent or null (sec-annex-d-core-executable). -/
def fieldD {α : Type} [Lean.FromJson α] (j : Lean.Json) (k : String) (d : α) : Except String α :=
  match j.getObjVal? k with
  | .ok Lean.Json.null | .error _ => pure d
  | .ok v => Lean.fromJson? v

/-- The output of `check-unified` for one input (sec-annex-d-static-unified). -/
def runUnifiedOne (j : Lean.Json) : Except String Lean.Json := do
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
  let u : UInput :=
    ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩
  let ds := unifiedLate u i.component
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx i.component).mode),
     ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray),
     ("treesWellFormed", Lean.toJson (treesWF (toGroups gs)))]

/-- The output of `check-module-unified` for one input (sec-annex-d-static-unified). -/
def runModuleUnifiedOne (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  let a : Bool ← fieldD j "experimentalAsync" false
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let co : OptValue ← fieldD j "compileOptions"
    (.object (if a then [⟨"experimental", .object [⟨"async", .bool true⟩]⟩] else []))
  let filtered : List String ← fieldD j "filtered" []
  return Lean.Json.mkObj
    [("diagnostics", Lean.Json.arr ((moduleFullLate m side co filtered).map UDiag.toJson).toArray)]

/-- The subcommand `check-unified` (sec-annex-d-static-unified). -/
def checkUnifiedCommand : Command where
  name := "check-unified"
  summary := "every compile code that the static models decide for a component, on the oracle " ++
    "of the scope analysis (input: the fields of check, check-codes, check-ext and a11y, and " ++
    "side; or an array of them)"
  run := runEach runUnifiedOne

/-- The subcommand `check-module-unified` (sec-annex-d-static-unified). -/
def checkModuleUnifiedCommand : Command where
  name := "check-module-unified"
  summary := "every compile code that the static models decide for a Svelte module (input: " ++
    "{roots, span, exports, experimentalAsync, side, compileOptions, filtered} or an array of them)"
  run := runEach runModuleUnifiedOne

end SvelteStatic.Unified
