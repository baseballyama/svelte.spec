/-
  Annex D (SvelteLegacy, area "el-int"): the subcommand `legacy-el-int` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-legacy-el-int). The input is an object whose `kind`
  selects the model:

  - `server`: { count, tokens, n, fuel, reg } → { html, log }: the server rendering
    (SvelteLegacy/ELIntServer.lean, `rTop`) of the recursive legacy component whose template is
    given in the prefix encoding of `legacy-self` and whose script registers the lifecycle
    callbacks `reg` (a list of [kind, id] with kind one of beforeUpdate, afterUpdate, onMount,
    onDestroy) for every value of the prop; `html` is the HTML (null when the recursion needs more
    than `fuel` nested instances) and `log` the `onDestroy` callbacks in the order RenderComponent
    calls them: the post order of the instance tree of the specification (`iTop`, theorem
    `server_order`: the order in which `visit` runs them), each as "i:n:id", with `i` the number
    of its instance in the order the instance scripts run (`numI`, the pre-order), `n` the prop of
    the instance and `id` the identifier of the callback.
-/
import SvelteCore.Command
import SvelteLegacy.ELIntServer
import SvelteLegacy.LegacyFullCommand

namespace SvelteLegacy.ELIntCmd

open Lean SvelteLegacy.LegacyFull SvelteLegacy.LegacyFull.ELIntServer

/-- A registration [kind, id] (sec-annex-d-legacy-el-int). -/
def lcbOf (j : Json) : Except String LCb := do
  match j with
  | .arr #[k, i] =>
    let id ← i.getNat?
    match ← k.getStr? with
    | "beforeUpdate" => pure (.beforeUpdate id)
    | "afterUpdate" => pure (.afterUpdate id)
    | "onMount" => pure (.onMount id)
    | "onDestroy" => pure (.onDestroy id)
    | s => throw s!"unknown lifecycle function {s}"
  | _ => throw "invalid registration"

def server (j : Json) : Except String Json := do
  let count ← j.getObjValAs? Nat "count"
  let tokens ← j.getObjValAs? (List Json) "tokens"
  let n ← j.getObjValAs? Int "n"
  let fuel ← j.getObjValAs? Nat "fuel"
  let regJ ← j.getObjValAs? (List Json) "reg"
  let reg ← regJ.mapM lcbOf
  let some (tpl, []) := nodesOf (tokens.length + 1) count tokens | throw "invalid template"
  match ELIntServer.rTop tpl (fun _ => reg) fuel n, ELIntServer.iTop tpl (fun _ => reg) fuel n with
  | some r, some t =>
    let log := ELIntServer.post (ELIntServer.numI t 0).1
    pure (Json.mkObj [("html", Json.str (ELIntServer.ser r)),
      ("log", Json.arr (log.toArray.map fun x => Json.str s!"{x.1}:{x.2.1}:{x.2.2}"))])
  | _, _ => pure (Json.mkObj [("html", Json.null), ("log", Json.arr #[])])

def elIntCmd (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "kind" with
  | "server" => server j
  | k => throw s!"unknown kind {k}"

/-- The subcommand `legacy-el-int` (sec-annex-d-legacy-el-int). -/
def legacyElInt : SvelteCore.Command :=
  { name := "legacy-el-int",
    summary := "the models of SvelteLegacy/ELInt*.lean: server rendering of svelte:self with lifecycle callbacks",
    run := elIntCmd }

end SvelteLegacy.ELIntCmd
