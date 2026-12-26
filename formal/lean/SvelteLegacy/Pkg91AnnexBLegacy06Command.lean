/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-06): the subcommand `legacy-reactive-body` of
  `svelte-model` (sec-annex-d-core-executable). It runs `App.mount`, `App.event` and `App.server`, on
  which the theorems of `Pkg91AnnexBLegacy06Run` are stated.

  Input: { "app": App, "events": [[i, statement], ...] }: the application, and for each event the
  instance of the handler and its body; or an array of such inputs, for which the output is the array
  of the outputs.
  Output: { "error": code } when OrderReactiveStatements reports a cycle, and otherwise
  { "implicit": [[name, ...], ...], "deps": [[[name, ...], ...], ...], "order": [[n, ...], ...],
    "phases": [{ "logs", "shown", "settled", "err" }, ...], "server": { "logs", "shown" } }
  with, for every instance, the implicitly declared names, the dependencies of its reactive
  statements in source order, and the order in which they run; one phase for `mount` and one for each
  event: the console output (for the server with ["T", i] where the template of instance i is
  evaluated), the values that the template of each instance shows, whether the
  flush finished, and the error thrown. A value is a number, "undefined" or "NaN".
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteLegacy.Pkg91AnnexBLegacy06Run

namespace SvelteLegacy.Pkg91AnnexBLegacy06

open Lean (Json FromJson ToJson toJson)

deriving instance FromJson for Sc
deriving instance FromJson for Val
deriving instance FromJson for Expr
deriving instance FromJson for Cond
deriving instance FromJson for Tgt
deriving instance FromJson for Stmt
deriving instance FromJson for Decl
deriving instance FromJson for Comp
deriving instance FromJson for Pass
deriving instance FromJson for Inst
deriving instance FromJson for App

/-- The input of `legacy-reactive-body`. -/
structure Input where
  app : App
  events : List (Nat × Stmt)
deriving FromJson

/-- A value as JSON. -/
def Val.json : Val → Json
  | .sc .undef => Json.str "undefined"
  | .sc .nan => Json.str "NaN"
  | .sc (.num n) => toJson n
  | .obj _ => Json.str "object"

/-- The console output of a list of events, as JSON. -/
def logsJson (T : List Ev) : Json :=
  Json.arr ((logsOf T).map fun p => Json.arr #[toJson p.1, p.2.json]).toArray

/-- The console output of the server, as JSON, with ["T", i] where the template of instance `i` is
    evaluated. -/
def serverLogsJson (T : List Ev) : Json :=
  Json.arr (T.filterMap fun
    | .log _ k v => some (Json.arr #[toJson k, v.json])
    | .template i _ => some (Json.arr #[Json.str "T", toJson i])
    | _ => none).toArray

/-- One phase of the output: the events since the state `st0`. -/
def App.phase (app : App) (n0 : Nat) (st : St) : Json :=
  Json.mkObj [
    ("logs", logsJson (st.trace.drop n0)),
    ("shown", Json.arr (app.ids.map fun i =>
      Json.arr ((app.shown i st.env).map Val.json).toArray).toArray),
    ("settled", toJson (!app.pending st)),
    ("err", toJson st.err)]

/-- The most batches of a flush that the command runs. -/
def fuel : Nat := 12

/-- The output for one input. -/
def runInput (inp : Input) : Except String Json := do
  let app := inp.app
  match app.ids.findSome? fun i => match orderReactiveStatements (app.rstmts i) with
      | .error e => some e
      | .ok _ => none with
  | some e => pure (Json.mkObj [("error", Json.str e)])
  | none =>
    if !app.ok || !(inp.events.all fun e => app.closed e.1 e.2 && !e.2.calls.any fun f =>
        ((app.comp e.1).procs.lookup f).isNone) then throw "the application is outside the model (App.ok)"
    let st0 := app.mount fuel
    let (_, phases) := inp.events.foldl (fun (acc : St × List Json) e =>
      let st := app.event fuel acc.1 e.1 e.2
      (st, acc.2 ++ [app.phase acc.1.trace.length st])) (st0, [app.phase 0 st0])
    pure <| Json.mkObj [
      ("implicit", toJson (app.ids.map fun i => (app.comp i).implicit)),
      ("deps", toJson (app.ids.map fun i => (app.rstmts i).map (·.deps))),
      ("order", toJson (app.ids.map fun i => (app.order i).map (·.id))),
      ("phases", Json.arr phases.toArray),
      ("server", Json.mkObj [
        ("logs", serverLogsJson app.server.trace),
        ("shown", Json.arr (app.server.trace.filterMap fun
          | .template _ vs => some (Json.arr (vs.map Val.json).toArray)
          | _ => none).toArray)])]

/-- `svelte-model legacy-reactive-body`. -/
def runBodies (j : Json) : Except String Json := do
  match j with
  | .arr js =>
    let outs ← js.mapM fun j => do runInput (← FromJson.fromJson? j)
    pure (Json.arr outs)
  | _ => runInput (← FromJson.fromJson? j)

/-- The subcommand `legacy-reactive-body`. -/
def legacyReactiveBody : SvelteCore.Command :=
  { name := "legacy-reactive-body",
    summary := "reactive statements with their bodies, stores and props in a chain of legacy components (sec-legacy-reactive-declarations)",
    run := runBodies }

end SvelteLegacy.Pkg91AnnexBLegacy06
