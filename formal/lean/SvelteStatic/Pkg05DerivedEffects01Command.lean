/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the subcommand
  `pkg-05-derived-effects-01` of `svelte-model` (sec-annex-d-core-executable).

  Input: an object, or an array of objects. A Svelte module is `{"roots": [Es]}`, with the syntax
  trees of its statements. A component is `{"component": Component, "trees": [Es], "runes":
  Bool or null}`: its abstract syntax (`SvelteCore.Component`), the syntax trees of its scripts'
  statements and of the JavaScript fragments of its template, and the compile option `runes`.
  TypeScript wrappers and `export` declarations stay in the trees as `node`s. Output:
  `{"diagnostics": [{code, span, severity}]}`, the result of `checkTs`, or `{"error": message}`.
-/
import SvelteStatic.Pkg05DerivedEffects01Component
import SvelteStatic.EsCodesCommand

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es

/-- The trees of a JavaScript fragment: those whose span is within its span (a parenthesized
    template expression contains its parentheses, sec-external-nonterminals-parse-expression). -/
def treesIn (trees : List Es) (j : Js) : List Es :=
  trees.filter (fun e => Es.within j.span e.span)

/-- The input of the command (sec-annex-d-core-executable). -/
structure Input where
  roots : Option (List Es) := none
  component : Option Component := none
  trees : Option (List Es) := none
  runes : Option Bool := none
deriving Lean.FromJson

/-- The program of an input. (sec-annex-d-static-es) -/
def Input.prog (i : Input) : Except String Prog :=
  match i.roots, i.component with
  | some rs, _ => .ok (moduleProg rs)
  | none, some c => .ok (componentProg (treesIn (i.trees.getD [])) i.runes c)
  | none, none => .error "expected roots or component"

/-- The output of the command for one input: the result of `checkTs`, the function that the
    theorems of the package are about. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let i : Input ← Lean.fromJson? j
  let ds ← checkTs (← i.prog)
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map Unified.UDiag.toJson).toArray)]

/-- The subcommand `pkg-05-derived-effects-01`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "pkg-05-derived-effects-01"
  summary := "the early errors and warnings of $derived and $effect in a Svelte module or a " ++
    "component, from its ECMAScript syntax trees (input: {roots} or {component, trees, runes})"
  run := runEach runOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg05DerivedEffects01
