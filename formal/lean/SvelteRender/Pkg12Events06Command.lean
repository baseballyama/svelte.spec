/-
  Annex D.6 (SvelteRender), work package 12-events-06: the subcommand `component-events` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: `{"program": [[name, {"declared": [...], "body": [...]}], ...], "root": name,
  "events": [[id, type], ...]}`. Output: the rendered nodes, and for each event the labels that it
  records and the nodes after it. All flags start as false.
-/
import SvelteRender.Pkg12Events06

namespace SvelteRender.Pkg12Events06

open Lean (Json)

mutual

/-- A rendered node as JSON: a text, or an element with its identity, the names of its handlers and
    its content. -/
def Out.json : Out → Json
  | .text s => .mkObj [("text", .str s)]
  | .el id hs kids => .mkObj [("id", .str id),
      ("handlers", .arr (hs.map fun q => Json.str q.1).toArray), ("kids", .arr (outsJson kids).toArray)]

/-- A list of rendered nodes as JSON. -/
def outsJson : List Out → List Json
  | [] => []
  | n :: ns => n.json :: outsJson ns

end

/-- The input of the command. -/
structure RunInput where
  program : Program
  root : String
  events : List (String × String)
deriving Lean.FromJson

/-- The bound on the depth of component instances. -/
def maxDepth : Nat := 100

/-- The subcommand `component-events` (sec-annex-d-core-executable). -/
def componentEventsCommand : SvelteCore.Command where
  name := "component-events"
  summary := "client: functions passed to components as on-prefixed props, and events of the " ++
    "elements that the components render (input: {program, root, events})"
  run j := do
    let i : RunInput ← Lean.fromJson? j
    let fl := fun _ => false
    return .mkObj
      [("nodes", .arr (outsJson (renderComp i.program fl maxDepth i.root [])).toArray),
       ("steps", .arr ((run i.program maxDepth i.root fl i.events).map fun r => Json.mkObj
          [("calls", Lean.toJson r.1), ("nodes", .arr (outsJson r.2).toArray)]).toArray)]

end SvelteRender.Pkg12Events06
