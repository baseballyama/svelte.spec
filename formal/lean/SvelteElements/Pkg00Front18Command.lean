/-
  Annex D.12 (SvelteElements), work package 00-front-18: the commands `export-requirements`, which prints what each export
  must do in each runtime (`required`) and the binding that an import gives (`importOf`), and
  `server-contexts`, which runs a program of the server (`srun`)
  (conformance.runtime.exports, sec-annex-d-core-executable).
-/
import SvelteElements.Pkg00Front18
import SvelteRender.Pkg15Components06Command
import SvelteSSR.Pkg00Front18

namespace SvelteElements.Pkg00Front18.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)
open SvelteStdlib.Pkg00Front10
open SvelteElements.Pkg00Front10 (Side)
open SvelteSSR.Pkg00Front18 (SNode sflatL srun)
open SvelteRender.Pkg15Components06.Cmd (outJson cellJson)

/-- One export (conformance.runtime.exports): what is required, and the module and the name of its binding. -/
def exportJson (cs : List String) (e : Export) : Json :=
  Json.mkObj ([("spec", Json.str e.spec), ("name", Json.str e.name), ("type", Json.str e.type), ("ids", toJson e.ids)] ++
    match importOf reference cs e.spec e.name with
    | some b => [("module", Json.str b.mod), ("local", Json.str b.name)]
    | none => [])

/-- `svelte-model export-requirements` (conformance.runtime.exports). -/
def exportsCommand : SvelteCore.Command where
  name := "export-requirements"
  summary := "the exports of the public modules in the client and in the server runtime, with the requirements that specify each and its binding (required, importOf; Annex D.12); input null"
  run _ := .ok <| Json.mkObj [("client", Json.arr ((required .client).map (exportJson (Side.least .client))).toArray),
    ("server", Json.arr ((required .server).map (exportJson (Side.least .server))).toArray)]

deriving instance FromJson for SNode

/-- `svelte-model server-contexts` (sec-context-server): an array of programs, each a list of nodes. -/
def contextsCommand : SvelteCore.Command where
  name := "server-contexts"
  summary := "the results of the context functions and of createContext in a program of component instances and render calls on the server (srun; Annex D.12); input an array of programs"
  run j := do
    let ps ← (fromJson? j : Except String (List (List SNode)))
    return Json.arr (ps.map fun p =>
      let s := srun (sflatL p)
      Json.mkObj [("log", Json.arr (s.log.map outJson).toArray), ("heap", Json.arr (s.heap.map cellJson).toArray)]).toArray

/-- The commands of this package (sec-annex-d-core-executable). -/
def commands : List SvelteCore.Command := [exportsCommand, contextsCommand]

end SvelteElements.Pkg00Front18.Cmd
