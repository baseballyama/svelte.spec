/-
  Annex D.6 (SvelteRender), area rows-09-13-21: the subcommand `motion-frames` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-render-rows-091321-executable), which runs the machine
  of removable units (`MotionUnits.lean`) over the rationals with the animation frames of
  `Rows091321Frame.lean` (`frameF`: the due runs are processed at the time of the frame).

  Input: that of `motion-units` (`MotionUnitsCommand.lean`), except for the steps:
    step = { "set": [[v, val], ...] }   a flush that writes variables
         | { "frame": T }               one animation frame at clock time T (T ≥ the clock)
         | { "resolve": true }          the promises of `later` content settle
  Output: that of `motion-units`; an entry of "dues" gives the time of the frame that processed
  the run (or of the flush, for a run without delay), and an entry of "runs" has four more
  fields: the index of the counterpart (or null), the clock time of the step that requested the
  run (0 for `mount`, k for the k-th step), and the start time, the duration (sec-startrun steps 3
  and 4) and the index of the step of its animation when it played at the end of a step (or null).
-/
import SvelteRender.Rows091321Frame
import SvelteRender.MotionUnitsCommand

namespace SvelteRender
namespace MotionU
namespace Rows091321
namespace Cmd

open Lean
open SvelteRender.Motion.Cmd (ratJ getCfg getBoolD)
open SvelteRender.MotionU.Cmd (getNode getFn getWrites obs entryJ label)

/-- The subcommand `motion-frames` (sec-annex-d-render-rows-091321-executable): `mount`, then
    flushes, animation frames (`frameF`, sec-runtransition step 6.a.iii, sec-startrun steps 7 to 10,
    sec-finishrun, transition.run.tick) and settlements of `later` content, with the observation
    after each step. -/
def framesCmd (j : Json) : Except String Json := do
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
  let mut ops : List Json := [Json.mkObj (("mount", Json.bool true) :: obs C S)]
  let mut flushDues : List Nat := List.range S.dues.length
  -- the step that requested each run, and the timing of each run that played and its step
  let mut req : Array Nat := (Array.range S.runs.length).map (fun _ => 0)
  let mut tms : Array (Option (Rat × Rat × Nat)) := (Array.range S.runs.length).map (fun _ => none)
  let mut k : Nat := 0
  for st in steps do
    k := k + 1
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      let ws ← getWrites a
      let n0 := S.dues.length
      S := flush C S ws
      flushDues := flushDues ++ (List.range (S.dues.length - n0)).map (· + n0)
      ops := ops ++ [Json.mkObj (("set", toJson (ws.map (fun (v, x) => (v, x)))) :: obs C S)]
    else if let .ok _ := st.getObjVal? "resolve" then
      let n0 := S.dues.length
      S := resolve C S
      flushDues := flushDues ++ (List.range (S.dues.length - n0)).map (· + n0)
      ops := ops ++ [Json.mkObj (("resolve", Json.bool true) :: obs C S)]
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame")
      if T < S.now then throw "time goes backwards"
      S := frameF C S T
      ops := ops ++ [Json.mkObj (("tick", ratJ T) :: obs C S)]
    for _ in [req.size:S.runs.length] do
      req := req.push k
      tms := tms.push none
    for i in [0:S.runs.length] do
      match S.runs[i]?, tms[i]? with
      | some x, some none =>
        match x.phase with
        | .play tm => tms := tms.set! i (some (tm.start, tm.dur, k))
        | _ => pure ()
      | _, _ => pure ()
  let logs := S.log.map (fun (el, t, e) => Json.arr #[Json.str (label S el), ratJ t, entryJ e])
  let dues := (List.range S.dues.length).zip S.dues |>.map (fun (i, (r, t, cp)) =>
    Json.arr #[toJson r, Json.str (match S.run? r with
    | some x => label S x.el | none => ""), ratJ t, Json.bool cp, Json.bool (flushDues.contains i)])
  let runs := (List.range S.runs.length).zip S.runs |>.map (fun (i, x) => Json.arr #[Json.str (label S x.el), Json.bool x.intro,
    Json.bool (match x.cp with
      | some c => match S.run? c with
        | some y => match y.phase with | .fin => false | _ => true
        | none => false
      | none => false), Json.bool x.mgr.isNone, toJson x.cfg,
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.global | none => false),
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.isIn | none => false),
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.isOut | none => false),
    (match x.cp with | some c => toJson c | none => Json.null),
    toJson (req.getD i 0),
    (match tms.getD i none with | some (a, _, _) => ratJ a | none => Json.null),
    (match tms.getD i none with | some (_, d, _) => ratJ d | none => Json.null),
    (match tms.getD i none with | some (_, _, j) => toJson j | none => Json.null)])
  let starts := S.starts.map (fun (el, t) => Json.arr #[Json.str (label S el), ratJ t])
  let reuses := S.reuses.map (fun (el, t) => Json.arr #[Json.str (label S el), ratJ t])
  let unfixed := S.unfixed.map (fun el => Json.str (label S el))
  return Json.mkObj [("ops", Json.arr ops.toArray), ("logs", Json.arr logs.toArray),
    ("dues", Json.arr dues.toArray), ("runs", Json.arr runs.toArray),
    ("reuses", Json.arr reuses.toArray), ("starts", Json.arr starts.toArray), ("unfixed", Json.arr unfixed.toArray)]

/-- The subcommand `motion-frames` (sec-annex-d-render-rows-091321-executable). -/
def framesCommand : SvelteCore.Command :=
  { name := "motion-frames",
    summary := "run transitions of removable units with animation frames that process due runs at the frame time",
    run := framesCmd }

end Cmd
end Rows091321
end MotionU
end SvelteRender
