/-
  Annex D.6 (SvelteRender), work package 13-transitions-11: the subcommand `transition-stop` of `svelte-model`
  (sec-annex-d-core-executable), which runs the machine of `Pkg13Transitions05.lean` over the rationals.

  Input: that of `transition-styles`, and "unmount": [time, ...], optional: after the steps the component is unmounted (`unmount`), and then there are
  animation frames at these times.
  Output: that of `transition-reversal` with
    "stopped": [[[run, held], ...], ...]   for `mount` and each step, the runs that were in progress and that the destruction of their content aborted in this
                                   step (transition.stop), and whether their manager held them as [[IntroRun]] or [[OutroRun]]: a run
                                   that it does not hold is one that a waiting run was to replace;
    "unmounted": with "unmount" in the input, for the unmount and for each frame after it, {"stopped": as above, "entries": the number of entries that the
                                   log got (the calls and events of all runs), "elements": as in `transition-reversal`}.
-/
import SvelteRender.Pkg13Transitions07Command
import SvelteRender.Pkg13Transitions11Reqs

namespace SvelteRender.Pkg13Transitions11

open Lean
open SvelteRender.MotionU.Cmd (getNode getWrites getFn)
open SvelteRender.Pkg13Transitions05

/-- The runs of `S'` whose content is not in the tree, which had neither finished nor, in the state `S` before the step, been aborted. -/
def stoppedOf (S S' : St Rat) : List (Nat × Bool) :=
  let ms := mL S'.u.tree
  (List.range S'.u.runs.length).filterMap (fun r => match S'.u.run? r with
    | some x => match x.mgr with
      | some m =>
        if ms.contains m || (S.u.run? r).any (·.aborted) || x.phase matches .fin then none
        else some (r, (S'.u.mgr? m).any (fun y => y.introRun == some r || y.outroRun == some r))
      | none => none
    | none => none)

/-- The output of `transition-stop` for one input. -/
def runStop (j : Json) : Except String Json := do
  let out ← Pkg13Transitions07.runReversal j
  let arr {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) :=
    match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM f
    | .error _ => pure []
  let C : Ctx Rat := {
    prog := ← arr "prog" (getNode 64)
    raws := ← arr "raws" Pkg13Transitions03.getRaw
    fns := ← arr "fns" getFn
    kf := fun _ => 1 }
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let json (l : List (Nat × Bool)) : Json := Json.arr (l.map (fun (r, b) => Json.arr #[toJson r, Json.bool b])).toArray
  let mut S := mount C env true
  let mut res := #[json (stoppedOf S S)]
  for st in (← arr "steps" pure) do
    let S0 := S
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else
      S := frame C S (← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame"))
    res := res.push (json (stoppedOf S0 S))
  let out := out.setObjVal! "stopped" (Json.arr res)
  let .ok times := j.getObjValAs? (Array Json) "unmount" | return out
  let after (S S' : St Rat) : Json := Json.mkObj [("stopped", json (stoppedOf S S')), ("entries", toJson (S'.log.length - S.log.length)),
    ("elements", Pkg13Transitions07.elementsJ S')]
  let mut un := #[after S (unmount S)]
  S := unmount S
  for t in times do
    let S0 := S
    S := frame C S (← SvelteStdlib.Cmd.getRat t)
    un := un.push (after S0 S)
  return out.setObjVal! "unmounted" (Json.arr un)

/-- The subcommand `transition-stop` (sec-annex-d-core-executable). -/
def stopCommand : SvelteCore.Command where
  name := "transition-stop"
  summary := "the output of transition-reversal with the runs that the destruction of their content aborts " ++
    "(input: that of transition-styles, or an array)"
  run j := match j with
    | .arr xs => do return Json.arr (← xs.toList.mapM runStop).toArray
    | _ => runStop j

end SvelteRender.Pkg13Transitions11
