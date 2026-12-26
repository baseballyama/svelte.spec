/-
  Annex D.12 (SvelteElements), package 01-source-text-09: the subcommand `pkg-01-source-text-09` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, in the form of `check-unified` (a component). Output:
  `{"mode", "diagnostics", "error"}`: the mode, `diagnostics`, and the code of `optionsError`, the
  error of `<svelte:options>` that the component is rejected with, or `null`. The command fails if the
  warnings `options_missing_custom_element` of `diagnostics` are not those of `Pkg00Front07.compile`:
  no theorem relates the two (`diagnostics`).
-/
import SvelteElements.Pkg01SourceText09
import SvelteStatic.Pkg08Async01Command

namespace SvelteElements.Pkg01SourceText09

open SvelteCore SvelteStatic SvelteStatic.Unified SvelteStatic.Es

/-- The places of the warnings `options_missing_custom_element`, as text. -/
def missingPlaces (ds : List UDiag) : List String :=
  (ds.filter fun d => decide (d.code = missing)).map fun d => d.toJson.compress

/-- The output for one component (options.element.check-order for `error`). -/
def runComponent (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← Pkg08Async01.readComponent j
  if missingPlaces (diagnostics u c) != missingPlaces (Pkg00Front07.compile u c).diagnostics then
    throw "options_missing_custom_element: diagnostics and compile differ"
  return Lean.Json.mkObj
    [("mode", Lean.toJson (Pkg00Front07.compile u c).mode),
     ("diagnostics", Lean.Json.arr ((diagnostics u c).map UDiag.toJson).toArray),
     ("error", ((optionsError u c).map (fun d => Lean.Json.str (UDiag.ofX d).code.name)).getD
       Lean.Json.null)]

/-- The subcommand `pkg-01-source-text-09` (sec-annex-d-core-executable). -/
def command : Command where
  name := "pkg-01-source-text-09"
  summary := "the svelte:options element (sec-svelte-options): mode, diagnostics, and the error of the " ++
    "element that a component is rejected with (input: that of check-unified, or an array of them)"
  run := runEach runComponent

end SvelteElements.Pkg01SourceText09
