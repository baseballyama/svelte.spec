/-
  Annex D.6 (SvelteRender), work package 13-transitions-05: the subcommand `transition-log` of
  `svelte-model` (sec-annex-d-core-executable), which runs the machine of `Pkg13Transitions05.lean` over the
  rationals.

  Input: { "prog": [node, ...], "raws": [cfg, ...], "fns": [fn, ...], "env": [[v, val], ...], "intro": b,
           "steps": [step, ...] }
  where `prog` (without `dyn`, `later` and `nested`), `fns` and `env` are those of `motion-units`, `raws` those of
  `transition-calls`, and
    step = { "set": [[v, val], ...] }   a flush that writes variables
         | { "frame": T }               one animation frame at clock time T (T ≥ the clock)
  An `animate:` directive gives the index of a configuration.

  Output: { "ops": [[entry, ...], ...], "runs": [run, ...], "failed": b }, one element of "ops" for `mount` and one for each
  step, with what the runs do in it, in order: an entry is [run, time, name, ...] with the names
    "request" | "begin" ev | "tick" kind t u | "css" kind t u | "keys" t1 target d | "finish" ev
  where ev is null for an animation, a kind is a name of `TickKind` or `CssKind`, and "keys" stands for the calls of
  `css` for the keyframes of a run of duration d (their number is implementation-defined). A run is
  { "el": label, "dir": 0 (in), 1 (out), 2 (both) or 3 (animate), "intro": b, "cfg": i, "deferred": b, "cp": run or null }.
  The number of keyframes is that of the reference, ⌈d / (1000 / 60)⌉.
-/
import SvelteRender.Pkg13Transitions05
import SvelteRender.Pkg13Transitions03Command

namespace SvelteRender.Pkg13Transitions05

open Lean
open SvelteRender.MotionU.Cmd (getNode getWrites getFn label)
open SvelteRender.Motion.Cmd (getNat getBoolD ratJ)

/-- The name of a transition event. -/
def EvName.str : EvName → String
  | .introstart => "introstart" | .introend => "introend" | .outrostart => "outrostart" | .outroend => "outroend"

/-- An event of the output. -/
def evJ : Option EvName → Json
  | none => Json.null
  | some e => Json.str e.str

/-- The name of a kind of call of `tick`. -/
def TickKind.str : TickKind → String
  | .init => "init" | .frame => "frame" | .final => "final" | .reset => "reset"

/-- The entries of the output. The calls for keyframes follow the start event directly: the first gives the
    group, with the timing that the run has. -/
def entriesJ (S : St Rat) : Bool → List (Ent Rat) → List Json
  | _, [] => []
  | inKeys, e :: rest =>
    let j (xs : List Json) := Json.arr (toJson e.run :: ratJ e.time :: xs).toArray
    match e.act with
    | .request .. => j [Json.str "request"] :: entriesJ S false rest
    | .begin ev => j [Json.str "begin", evJ ev] :: entriesJ S false rest
    | .finish ev => j [Json.str "finish", evJ ev] :: entriesJ S false rest
    | .tick k t u => j [Json.str "tick", Json.str k.str, ratJ t, ratJ u] :: entriesJ S false rest
    | .css .init t u => j [Json.str "css", Json.str "init", ratJ t, ratJ u] :: entriesJ S false rest
    | .css .still t u => j [Json.str "css", Json.str "still", ratJ t, ratJ u] :: entriesJ S false rest
    | .css .key t _ =>
      if inKeys then entriesJ S true rest
      else
        -- the first keyframe has t1 + Δ × easing(0), which is t1 for the easing functions of the input
        match S.u.run? e.run with
        | some x =>
          let g := MotionU.Rows091321.tgt x
          j [Json.str "keys", ratJ t, ratJ g, ratJ ((if g - t < 0 then t - g else g - t))] :: entriesJ S true rest
        | none => entriesJ S true rest

/-- A run of the output. -/
def runJ (S : St Rat) (r : Nat) (x : MotionU.URun Rat) : Json :=
  let dir : Nat := match x.mgr.bind S.u.mgr? with
    | some y => if y.dir.isIn then (if y.dir.isOut then 2 else 0) else 1
    | none => 3
  let deferred := (S.sub r).any (fun e => match e.act with | .request _ _ _ d => d | _ => false)
  Json.mkObj [("el", Json.str (label S.u x.el)), ("dir", toJson dir), ("intro", Json.bool x.intro), ("cfg", toJson x.cfg),
    ("deferred", Json.bool deferred), ("cp", match x.cp with | some c => toJson c | none => Json.null)]

/-- The output of `transition-log` for one input. -/
def runLog (j : Json) : Except String Json := do
  let arr {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) :=
    match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM f
    | .error _ => pure []
  let C : Ctx Rat := {
    prog := ← arr "prog" (getNode 64)
    raws := ← arr "raws" Pkg13Transitions03.getRaw
    fns := ← arr "fns" getFn
    kf := fun d => ((d * 60 / 1000).ceil - 1).toNat }
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let mut S := mount C env intro
  let mut lens := [0, S.log.length]
  for st in (← arr "steps" pure) do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "frame")
      if T < S.u.now then throw "time goes backwards"
      S := frame C S T
    lens := lens ++ [S.log.length]
  let ops := (lens.zip (lens.drop 1)).map (fun (a, b) =>
    Json.arr (entriesJ S false ((S.log.drop a).take (b - a))).toArray)
  return Json.mkObj [("ops", Json.arr ops.toArray),
    ("runs", Json.arr ((List.range S.u.runs.length).zip S.u.runs |>.map (fun (r, x) => runJ S r x)).toArray),
    ("failed", Json.bool S.u.failed)]

/-- The subcommand `transition-log` (sec-annex-d-core-executable). -/
def logCommand : SvelteCore.Command where
  name := "transition-log"
  summary := "the calls of css and tick and the transition events of every transition run of a template on a fake " ++
    "clock (input: {prog, raws, fns, env, intro, steps} or an array)"
  run j := match j with
    | .arr xs => do return Json.arr (← xs.toList.mapM runLog).toArray
    | _ => runLog j

end SvelteRender.Pkg13Transitions05
