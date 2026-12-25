/-
  Annex D.6 (SvelteRender), package 13-transitions-01: the subcommand `motion-else` of `svelte-model`
  (sec-annex-d-core-executable), which runs the machine of `MotionUnits.lean` for templates whose
  each blocks may have an `{:else}` fragment (`Pkg13Transitions01Else.lean`, animate.else-fallback).

  Input: that of the subcommand `motion-units` without "restore", where a node { "each": id,
    "var": v, "body": [node] } may also have "else": [node].
  Output: { "ops": [op, ...], "logs": [[label, time, entry], ...], "unfixed": [label, ...] } in the format of `motion-units`.
-/
import SvelteRender.MotionUnitsCommand
import SvelteRender.Pkg13Transitions01Else

namespace SvelteRender
namespace Pkg13Transitions01
namespace Cmd

open Lean
open SvelteRender.Motion.Cmd (ratJ getNat getBoolD getCfg)
open SvelteRender.MotionU
open SvelteRender.MotionU.Cmd (getNatO getDir getFn getWrites obs untilT label entryJ)

/-- A node of the input template, nested at most `fuel` levels deep (each.fallback). -/
def getENode : Nat → Json → Except String ENode
  | 0, _ => throw "template nested too deeply"
  | fuel + 1, j => do
  let list (k : String) : Except String (List ENode) := match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM (getENode fuel)
    | .error _ => pure []
  let dirs : Except String (List UDir) := match j.getObjValAs? (Array Json) "dirs" with
    | .ok a => a.toList.mapM getDir
    | .error _ => pure []
  if let .ok id := j.getObjVal? "el" then
    return .el (← getNat id) (← dirs) (← getNatO j "anim") (← getNatO j "td") (← list "kids")
  if let .ok id := j.getObjVal? "if" then
    return .ifb (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "kids")
  if let .ok id := j.getObjVal? "key" then
    return .keyb (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "kids")
  if let .ok id := j.getObjVal? "each" then
    let fallback : Option (List ENode) ← match j.getObjVal? "else" with
      | .ok _ => some <$> list "else"
      | .error _ => pure none
    return .each (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "body") fallback
  if let .ok id := j.getObjVal? "dyn" then
    return .dyn (← getNat id) (← getNat (← j.getObjVal? "var")) (← dirs) (← getNatO j "td")
      (← list "kids")
  if let .ok _ := j.getObjVal? "later" then return .later (← list "later")
  if let .ok _ := j.getObjVal? "nested" then return .nested
  throw "unknown node"

/-- The subcommand `motion-else`: `mount` and the steps of `run` (animate.else-fallback). -/
def elseCmd (j : Json) : Except String Json := do
  let prog ← (← j.getObjValAs? (Array Json) "prog").toList.mapM (getENode 64)
  let cfgs ← (← j.getObjValAs? (Array Json) "cfgs").toList.mapM getCfg
  let fns ← match j.getObjValAs? (Array Json) "fns" with
    | .ok a => a.toList.mapM getFn
    | .error _ => pure []
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let steps ← j.getObjValAs? (Array Json) "steps"
  let C : UCtx Rat := { prog := lowerL prog, cfgs, fns, restoreAfterNested := false }
  let mut S := mount C (lowerWrites env) intro
  let mut ops : List Json := [Json.mkObj (("mount", Json.bool true) :: obs C S)]
  for st in steps do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      let ws ← getWrites a
      S := stepU C S (lowerStep (.write ws))
      ops := ops ++ [Json.mkObj (("set", toJson (ws.map (fun (v, x) => (v, x)))) :: obs C S)]
    else if let .ok _ := st.getObjVal? "resolve" then
      S := stepU C S (lowerStep .resolve)
      ops := ops ++ [Json.mkObj (("resolve", Json.bool true) :: obs C S)]
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "until")
      if T < S.now then throw "time goes backwards"
      let (S', acc) := untilT C T 1000 S []
      S := S'
      ops := ops ++ acc
  let logs := S.log.map (fun (el, t, e) => Json.arr #[Json.str (label S el), ratJ t, entryJ e])
  let unfixed := S.unfixed.map (fun el => Json.str (label S el))
  return Json.mkObj [("ops", Json.arr ops.toArray), ("logs", Json.arr logs.toArray),
    ("unfixed", Json.arr unfixed.toArray)]

/-- The subcommand `motion-else` (sec-animate-directive, animate.else-fallback). -/
def elseCommand : SvelteCore.Command :=
  { name := "motion-else",
    summary := "run transitions and animations of templates whose each blocks have an else fragment",
    run := elseCmd }

end Cmd
end Pkg13Transitions01
end SvelteRender
