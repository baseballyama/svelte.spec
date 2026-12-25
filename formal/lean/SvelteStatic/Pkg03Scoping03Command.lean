/-
  Annex D.5 (SvelteStatic), package 03-scoping-03: the subcommand `check-assignments` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: an object, or an array of objects. A Svelte module is `{"roots": [Es]}`, with the syntax
  trees of its statements. A component has the fields of the input of `check-ext` (`component`,
  `syntax`, `static`, `options`, `es`), from which the mode is determined, and `trees`: the syntax
  trees of the statements of its scripts and of the JavaScript fragments of its template, in which
  TypeScript wrappers are `node`s. Output: `{"mode": ..., "diagnostics": [{code, span, severity}]}`,
  the result of `checkComponent` or `checkModule`, or `{"error": message}`.
-/
import SvelteStatic.Pkg03Scoping03Component
import SvelteStatic.Pkg05DerivedEffects01Command
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg03Scoping03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-- The output of the command. (sec-annex-d-core-executable) -/
def output (mode : SvelteStatic.Mode) (ds : List UDiag) : Lean.Json :=
  Lean.Json.mkObj [("mode", Lean.toJson mode),
    ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray)]

/-- The output of the command for one input: the result of `checkModule` or `checkComponent`, the
    functions that the theorems of the package are about. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  match j.getObjVal? "roots" with
  | .ok v =>
    let roots : List Es ← Lean.fromJson? v
    return output .runes (← checkModule roots)
  | .error _ =>
    let i : CheckInput ← Lean.fromJson? j
    let gs : List PlacedGroup ← fieldD j "es" []
    let trees : List Es ← fieldD j "trees" []
    let u : UInput :=
      { groups := gs, «syntax» := i.«syntax», «static» := i.«static», codes := {},
        compileOptions := i.options.toCompile }
    return output (u.ctx i.component).mode (← checkComponent u (treesIn trees) i.component)

/-- The subcommand `check-assignments`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "check-assignments"
  summary := "the early errors of assignments (sec-assignments-early-errors) in a component or a " ++
    "Svelte module, from its ECMAScript syntax trees (input: {roots}, or the fields of check-ext " ++
    "and trees; or an array of them)"
  run := runEach runOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg03Scoping03
