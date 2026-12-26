/-
  Annex D.6 (SvelteRender), package 15-components-07: the command `context-run`, which executes a program
  (`play`) and prints what its labelled calls give, in the order of the execution
  (sec-annex-d-core-executable).
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components06Command
import SvelteRender.Pkg15Components07

namespace SvelteRender.Pkg15Components07.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)
open SvelteRender.Pkg15Components06.Cmd (outJson)

deriving instance FromJson for Query
deriving instance FromJson for Hook
deriving instance FromJson for EKind
deriving instance FromJson for Stmt
deriving instance FromJson for Event

/-- The input for one program (sec-annex-d-render-executable): `server`, `async` (sec-setcontext) and the
    events; the fields that are left out are false. -/
structure Input where
  server : Option Bool
  async : Option Bool
  events : List Event
deriving FromJson

/-- The number of steps that an event may take. The command fails when an event needs more. -/
def limit : Nat := 100000

/-- The command on one program: the log, a list of labels with results. -/
def runProgram (j : Json) : Except String Json := do
  let p ← (fromJson? j : Except String Input)
  let s := play ⟨p.server.getD false, p.async.getD false⟩ limit p.events
  unless s.code.isEmpty do throw "the program does not end"
  return Json.arr (s.log.map fun e => Json.arr #[toJson e.1, outJson e.2]).toArray

/-- `svelte-model context-run` (sec-annex-d-core-executable): an array of programs. -/
def command : SvelteCore.Command where
  name := "context-run"
  summary := "the results of context and lifecycle functions called during initialization, in reactions that run again, in event handlers and in mounted trees (play; Annex D.6); input an array of programs"
  run j := do
    let ps ← (fromJson? j : Except String (List Json))
    return Json.arr (← ps.mapM runProgram).toArray

end SvelteRender.Pkg15Components07.Cmd
