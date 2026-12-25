/-
  Annex D.5 (SvelteStatic), package 04-state-03: the subcommand `pkg-04-state-03` of `svelte-model`
  (sec-annex-d-core-executable).

  Input: an object, or an array of objects. A Svelte module is `{"roots": [Es]}`; a component is
  `{"component": Component, "trees": [Es], "runes": Bool or null}` (as for
  `pkg-05-derived-effects-01`). `run` is a list of evaluations of assignments
  (`{sp, inProxy, cur, rhs}`), and `dev` whether the source is compiled in development mode.
  TypeScript wrappers are erased first (sec-typescript-erasure). Output: `{"diagnostics": [{code, span,
  severity}], "stale": [span]}`: the results of `check` and of `Source.staleWarnings`, or
  `{"error": message}`.
-/
import SvelteStatic.Pkg04State03Component
import SvelteStatic.Pkg05DerivedEffects01Command

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01

/-- The input of the command (sec-annex-d-core-executable). -/
structure Input where
  roots : Option (List Es) := none
  component : Option Component := none
  trees : Option (List Es) := none
  runes : Option Bool := none
  dev : Option Bool := none
  run : Option (List Exec) := none
deriving Lean.FromJson

/-- The source of an input. (sec-annex-d-static-es) -/
def Input.source (i : Input) : Except String Source :=
  match i.roots, i.component with
  | some rs, _ => .ok (moduleSource (rs.map erase))
  | none, some c => .ok (componentSource (fun j => (treesIn (i.trees.getD []) j).map erase) i.runes c)
  | none, none => .error "expected roots or component"

/-- The output of the command for one input: the results of `check` and `Source.staleWarnings`, the
    functions that the theorems of the package are about. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let i : Input ← Lean.fromJson? j
  let u ← i.source
  let ds ← check u
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map Unified.UDiag.toJson).toArray),
    ("stale", Lean.toJson (u.staleWarnings (i.dev.getD false) (i.run.getD [])))]

/-- The subcommand `pkg-04-state-03`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "pkg-04-state-03"
  summary := "the warnings about state and the assignments that cause assignment_value_stale, from " ++
    "the ECMAScript syntax trees of a source (input: {roots} or {component, trees, runes}, dev, run)"
  run := runEach runOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg04State03
