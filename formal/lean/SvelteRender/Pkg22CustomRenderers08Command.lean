/-
  Annex D.6 (SvelteRender), package "22-custom-renderers-08": the subcommand `render-pkg-22-custom-renderers-08` of
  `svelte-model` (tools/lean-packages/22-custom-renderers-08.js): events in DOM content that is rendered into the containers of
  crossings (`CPage.step`).

  Input (JSON): a list of programs `{ "delay": bool, "steps": [<step>, ...] }`. A step is one of `event-timing`
  (`SvelteRender/Pkg12Events05Command.lean`), `["container", key]`, `["connect", key, <target>]` or `["disconnect", key]`.
  Output for each program: `{ "fires": [{ "type", "seen": [label, ...] }, ...], "finished": bool }`, the dispatches in order
  with the labels of the handlers that they call.
-/
import SvelteRender.Pkg12Events05Command
import SvelteRender.Pkg22CustomRenderers08Events

namespace SvelteRender.Pkg22CustomRenderers08.Cmd

open Lean SvelteRender.Pkg12Events05 SvelteRender.Pkg12Events05.Cmd

/-- An operation (`COp`). -/
def cop (j : Json) : Except String COp := do
  let a ← j.getArr?
  match ← (← part a 0).getStr? with
  | "container" => return .container (← (← part a 1).getNat?)
  | "connect" => return .connect (← (← part a 1).getNat?) (← target (← part a 2))
  | "disconnect" => return .disconnect (← (← part a 1).getNat?)
  | _ => return .op (← op j)

/-- Whether an operation names nodes and components that exist. -/
def possibleC (P : CPage) : COp → Bool
  | .op o => possible P.page o
  | .container _ => true
  | .connect k tg => (P.box k).isSome && (P.page.world.m.node tg).isSome
  | .disconnect k => (P.box k).isSome

/-- One program: `CPage.step` for each step, with a fuel of 100 rounds for a Flush. -/
def runOne (j : Json) : Except String Json := do
  let d := flag j "delay"
  let P ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (init := CPage.init) fun P j => do
    let o ← cop j
    if possibleC P o then return P.step (fun _ => d) 100 o else throw s!"not possible: {j.compress}"
  return Json.mkObj [
    ("fires", toJson (P.page.world.m.out.map fun f => Json.mkObj [("type", toJson f.type), ("seen", toJson (f.seen.map fun c => c.1.h.lab))])),
    ("finished", toJson P.page.world.finished)]

/-- The subcommand `render-pkg-22-custom-renderers-08` (sec-annex-d-render-executable). -/
def command : SvelteCore.Command where
  name := "render-pkg-22-custom-renderers-08"
  summary := "events in DOM content that is rendered into containers of crossings, connected to the document or not (SvelteRender/Pkg22CustomRenderers08*.lean)"
  run j := do return .arr (← (← j.getArr?).mapM runOne)

end SvelteRender.Pkg22CustomRenderers08.Cmd
