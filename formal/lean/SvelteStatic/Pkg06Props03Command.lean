/-
  Annex D.5 (SvelteStatic), package 06-props-03: the subcommand `check-props` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: an object, or an array of objects, with the fields of the input of `check-placement` for a
  component (the abstract syntax, the syntax table and the compile options), `trees`: the syntax trees
  of the scripts' statements and of the JavaScript fragments of the template, as for
  `pkg-05-derived-effects-01`, and `keys`: the keys of the properties of the object patterns that are
  not computed. Output: `{"diagnostics": [{code, span, severity}]}`, the result of `checkComponent`, or
  `{"error": message}`.
-/
import SvelteStatic.Pkg06Props03
import SvelteStatic.Pkg05DerivedEffects01Command
import SvelteStatic.Pkg06Props01Command

namespace SvelteStatic.Pkg06Props03

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The output of the command for one input: the result of `checkComponent`, the function that the
    theorems of the package are about. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← Pkg06Props01.readComponent j
  let trees : List Es ← fieldD j "trees" []
  let keys : List KeyEntry ← fieldD j "keys" []
  let ds ← checkComponent (Pkg06Props01.xctx u c) (Pkg05DerivedEffects01.treesIn trees) keys
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray)]

/-- The subcommand `check-props`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "check-props"
  summary := "the early errors of the target of a props declaration, of the members of the props " ++
    "object and of the $props.id() binding, and the warnings of props declarations, of a component " ++
    "(input: the fields of check-placement, trees and keys)"
  run := runEach runOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg06Props03
