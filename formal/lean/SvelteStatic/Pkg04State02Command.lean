/-
  Annex D.5 (SvelteStatic), package 04-state-02: the subcommand `pkg-04-state-02` of
  `svelte-model` (sec-annex-d-core-executable).

  The input is that of `pkg-05-derived-effects-01`: an object, or an array of objects; a Svelte
  module is `{"roots": [Es]}`, and a component `{"component": Component, "trees": [Es], "runes":
  Bool or null}`. Output: `{"diagnostics": [{code, span, severity}]}`, the result of `checkTs`, or
  `{"error": message}`.
-/
import SvelteStatic.Pkg04State02
import SvelteStatic.Pkg05DerivedEffects01Command

namespace SvelteStatic.Pkg04State02

open SvelteCore SvelteStatic.Es

/-- The output of the command for one input: the result of `checkTs`, the function that the
    theorems of the package are about. (sec-annex-d-core-executable) -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let i : Pkg05DerivedEffects01.Input ← Lean.fromJson? j
  let ds ← checkTs (← i.prog)
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map Unified.UDiag.toJson).toArray)]

/-- The subcommand `pkg-04-state-02`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "pkg-04-state-02"
  summary := "the placement of $state, $state.raw, $state.snapshot and $state.eager and the " ++
    "exports of state variables in a Svelte module or a component, from its ECMAScript syntax " ++
    "trees (input: {roots} or {component, trees, runes})"
  run := runEach runOne

/-- The commands of the package. (sec-annex-d-core-executable) -/
def commands : List Command := [command]

end SvelteStatic.Pkg04State02
