/-
  Annex D.5 (SvelteStatic), package 04-state-04: the subcommand `pkg-04-state-04` of
  `svelte-model` (sec-annex-d-core-executable).

  The input is that of `pkg-04-state-02`: an object, or an array of objects; a Svelte module is
  `{"roots": [Es]}`, and a component `{"component": Component, "trees": [Es], "runes": Bool or
  null}`. Output: `{"diagnostics": [{code, span, severity}], "classes": [{name, own, reads}]}`: the
  result of `checkTs`; and for every class of the program its name, the own properties of a new
  instance on the client (`ownKeys`) and what a member access to each of its public state fields
  reads (`readOf`: `state` for the state field, `own` for an own property that hides it). Or
  `{"error": message}`.
-/
import SvelteStatic.Pkg04State04
import SvelteStatic.Pkg04State02Command

namespace SvelteStatic.Pkg04State04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg05DerivedEffects01

/-- The effective `runes` option of an input (sec-svelte-options). -/
def optionOf (i : Input) : Option Bool :=
  match i.component with
  | some c => runesOption (treesIn (i.trees.getD [])) i.runes c
  | none => none

/-- The JSON form of what a member access reads. (state.field.predeclared) -/
def Read.str : Read → String
  | .own => "own"
  | .state => "state"
  | .other => "other"

/-- The property name of a key of `publicName`. (state.field.duplicate-member-distinct-names) -/
def shown (n : String) : String :=
  match n.toList with
  | '\\' :: l => String.ofList l
  | _ => n

/-- The instances of the classes of a program. (sec-state-fields-runtime-client) -/
def classesJson (p : Prog) : List Lean.Json :=
  p.nodes.filterMap fun
    | .cls _ nm _ ms _ => some (Lean.Json.mkObj [
        ("name", Lean.Json.str ((nm.head?.map (·.name)).getD "")),
        ("own", Lean.toJson ((ownKeys p ms).map shown)),
        ("reads", Lean.Json.mkObj ((stateDecls p ms).filterMap (fun (n, _) =>
          if n.startsWith "#" then none else some (shown n, Lean.Json.str (readOf p ms n).str))))])
    | _ => none

/-- The output of the command for one input: the result of `checkTs`, the function that the theorems
    of the package are about. (sec-annex-d-core-executable) -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  let i : Input ← Lean.fromJson? j
  let p ← i.prog
  let ds ← checkTs (optionOf i) p
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray),
    ("classes", Lean.Json.arr (classesJson p.erase).toArray)]

/-- The subcommand `pkg-04-state-04`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "pkg-04-state-04"
  summary := "the static errors of state fields and of duplicate class members in a Svelte module " ++
    "or a component, and the own properties of the instances of its classes, from its ECMAScript " ++
    "syntax trees (input: {roots} or {component, trees, runes})"
  run := runEach runOne

/-- The commands of the package. (sec-annex-d-core-executable) -/
def commands : List Command := [command]

end SvelteStatic.Pkg04State04
