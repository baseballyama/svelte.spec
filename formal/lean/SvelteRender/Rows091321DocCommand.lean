/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the subcommand `motion-frames-ids` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-render-rows-091321-doc-tests), which
  runs the machine of removable units (`MotionUnits.lean`) over the rationals with the animation
  frames of `Rows091321Frame.lean`, as `motion-frames` does, and reports the identity of the
  element instances in the document after each step.

  Input: that of `motion-frames` (`Rows091321Command.lean`).
  Output: { "ops": [ { "ids": [[label, iid], ...] }, ... ] }, one entry for the mount and one per
  step, listing every element instance in the document (sec-outros: also those of units being
  removed) with its label (`label`) and its instance number. An instance number is never reused,
  so two steps show the same DOM node exactly when they list the same instance number
  (each.keyed.reuse, key.change, svelte-element.tag-change, transition.outro.resume).
-/
import SvelteRender.Rows091321Command

namespace SvelteRender
namespace MotionU
namespace Rows091321
namespace DocCmd

open Lean
open SvelteRender.Motion.Cmd (getCfg getBoolD)
open SvelteRender.MotionU.Cmd (getNode getFn getWrites label)

/-- The element instances of the document with their labels (sec-instantiatefragment). -/
def idsJ (S : UState Rat) : Json :=
  Json.arr (S.els.map (fun iid => Json.arr #[Json.str (label S iid), toJson iid])).toArray

/-- The subcommand `motion-frames-ids` (sec-annex-d-render-rows-091321-doc-tests): `mount`, then
    flushes (sec-flush), animation frames (`frameF`) and settlements of `later` content, with
    the element instances after each step. -/
def idsCmd (j : Json) : Except String Json := do
  let prog ← (← j.getObjValAs? (Array Json) "prog").toList.mapM (getNode 64)
  let cfgs ← (← j.getObjValAs? (Array Json) "cfgs").toList.mapM getCfg
  let fns ← match j.getObjValAs? (Array Json) "fns" with
    | .ok a => a.toList.mapM getFn
    | .error _ => pure []
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let steps ← j.getObjValAs? (Array Json) "steps"
  let C : UCtx Rat := { prog, cfgs, fns, restoreAfterNested := getBoolD j "restore" }
  let mut S := mount C env intro
  let mut ops : List Json := [Json.mkObj [("ids", idsJ S)]]
  for st in steps do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else if let .ok _ := st.getObjVal? "resolve" then
      S := resolve C S
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame")
      if T < S.now then throw "time goes backwards"
      S := frameF C S T
    ops := ops ++ [Json.mkObj [("ids", idsJ S)]]
  return Json.mkObj [("ops", Json.arr ops.toArray)]

/-- The subcommand `motion-frames-ids` (sec-annex-d-render-rows-091321-doc-tests). -/
def idsCommand : SvelteCore.Command :=
  { name := "motion-frames-ids",
    summary := "run removable units with frames at their clock time and report the element instances after each step",
    run := idsCmd }

end DocCmd
end Rows091321
end MotionU
end SvelteRender
