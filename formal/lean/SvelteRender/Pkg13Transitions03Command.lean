/-
  Annex D.6 (SvelteRender), work package 13-transitions-03: the subcommand `transition-calls` of
  `svelte-model` (sec-annex-d-core-executable), which runs the machine of `Pkg13Transitions03.lean` over the
  rationals.

  Input: { "prog": [node, ...], "raws": [cfg, ...], "fns": [[ret, ...], ...], "pars": [exp, ...],
           "globs": [exp, ...], "locs": [exp, ...], "env": [[v, val], ...], "intro": b, "steps": [step, ...] }
  where `prog`, `env` and `steps` (`set` and `until`) are those of `motion-units`, the parameter `par`
  of a directive is an index into `pars`, and
    cfg = null | { "delay": n?, "duration": n?, "easing": name?, "css": b?, "tick": b? }
          (null: undefined or null; an absent property is absent or undefined)
    ret = { "plain": i } | { "in": i, "out": i } | { "throws": true }
    exp = { "lit": val } | { "src": v } | { "der": d } | { "loc": d } | { "add": [exp, exp] }

  Every transition function adds a property `used` to an object that it gets as second argument.

  Output: { "ops": [{ "calls": [entry, ...], "events": [[label, time, name], ...], "present": [label, ...],
  "failed": b }, ...] }, one element for `mount` and one for each step: what the step adds to
  the history, in order: ["call", label, f, arg, direction, inDoc] where arg is a value, or
  { "id": n, "props": [[name, val], ...] } for an object that was created for the call, and ["deferred", label, "in" | "out"]; the transition events; the elements in the
  document afterwards.
-/
import SvelteRender.Pkg13Transitions03
import SvelteRender.MotionUnitsCommand

namespace SvelteRender.Pkg13Transitions03

open Lean
open SvelteRender.MotionU (UState UNode)
open SvelteRender.MotionU.Cmd (getNode getVal getWrites label)
open SvelteRender.Motion.Cmd (getNat getBoolD ratJ)

/-- A configuration of the input. -/
def getRaw (j : Json) : Except String (Option (Raw Rat)) := do
  if j.isNull then return none
  let num (k : String) : Except String (Option Rat) := match j.getObjVal? k with
    | .ok v => some <$> SvelteStdlib.Cmd.getRat v
    | .error _ => pure none
  let easing ← match j.getObjValAs? String "easing" with
    | .ok n => match SvelteStdlib.Cmd.easingFn n with
      | some e => pure (some e)
      | none => throw s!"unknown easing {n}"
    | .error _ => pure none
  return some { delay := ← num "delay", duration := ← num "duration", easing,
                css := getBoolD j "css", tick := getBoolD j "tick" }

/-- A result of a transition function. -/
def getRet (j : Json) : Except String Ret := do
  if let .ok i := j.getObjVal? "plain" then return .plain (← getNat i)
  if let .ok i := j.getObjVal? "in" then return .deferred (← getNat i) (← getNat (← j.getObjVal? "out"))
  if getBoolD j "throws" then return .throws
  throw "unknown result"

/-- A parameters expression, nested at most `fuel` levels deep. -/
def getPExp : Nat → Json → Except String PExp
  | 0, _ => throw "expression nested too deeply"
  | n + 1, j => do
    if let .ok v := j.getObjVal? "lit" then return .lit (← getVal v)
    if let .ok v := j.getObjVal? "src" then return .src (← getNat v)
    if let .ok v := j.getObjVal? "der" then return .der (← getNat v)
    if let .ok v := j.getObjVal? "loc" then return .loc (← getNat v)
    if let .ok v := j.getObjVal? "add" then
      return .add (← getPExp n (← v.getArrVal? 0)) (← getPExp n (← v.getArrVal? 1))
    throw "unknown expression"

/-- The function of a derived: an expression without `loc`. -/
def toDExp : PExp → Except String DExp
  | .lit v => pure (.lit v)
  | .src v => pure (.src v)
  | .der d => pure (.der d)
  | .loc _ => throw "a derived reads a derived of removable content"
  | .add a b => do return .add (← toDExp a) (← toDExp b)

/-- An entry of the history that a component can observe. -/
def entryJ (S : St Rat) : Ev → List Json
  | .call _ c => [Json.arr #[Json.str "call", Json.str (label S.u c.el), toJson c.fn,
      (match c.arg with | .val v => toJson v | .obj id => Json.mkObj [("id", toJson id), ("props", toJson c.props)]),
      Json.str (match c.dir with | .both => "both" | .in_ => "in" | .out => "out"), Json.bool c.inDoc]]
  | .deferred r intro _ => [Json.arr #[Json.str "deferred",
      Json.str (((S.u.run? r).map (fun x => label S.u x.el)).getD ""), Json.str (if intro then "in" else "out")]]
  | _ => []

/-- What a step adds to the history and to the log of events of `S0`. -/
def stepJ (S0 S : St Rat) : Json :=
  let new := (S.hist.take (S.hist.length - S0.hist.length)).reverse
  let events := (S.u.log.drop S0.u.log.length).filterMap (fun (el, t, e) => match e with
    | .event n => some (Json.arr #[Json.str (label S.u el), ratJ t, Json.str n])
    | .tick p => some (Json.arr #[Json.str (label S.u el), ratJ t, Json.str s!"tick {p}"])
    | _ => none)
  Json.mkObj [("calls", Json.arr (new.flatMap (entryJ S)).toArray), ("events", Json.arr events.toArray),
    ("present", toJson ((S.u.els.map (label S.u)).mergeSort (fun a b => decide (a ≤ b)))),
    ("failed", Json.bool S.u.failed)]

/-- Animation frames at every due time up to `T`, then at `T` (at most `fuel` frames). -/
def untilT (C : Ctx Rat) (T : Rat) : Nat → St Rat → St Rat
  | 0, S => S
  | fuel + 1, S =>
    match MotionU.nextDue S.u T with
    | some (_, d) => if S.u.now < d && d < T then untilT C T fuel (frame C S d) else frame C S T
    | none => frame C S T

/-- The output of `transition-calls` for one input. -/
def runCalls (j : Json) : Except String Json := do
  let arr {α : Type} (k : String) (f : Json → Except String α) : Except String (List α) :=
    match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM f
    | .error _ => pure []
  let C : Ctx Rat := {
    prog := ← arr "prog" (getNode 64)
    raws := ← arr "raws" getRaw
    fns := ← arr "fns" (fun j => do (← j.getArr?).toList.mapM getRet)
    pars := ← arr "pars" (getPExp 64)
    globs := ← arr "globs" (fun j => do toDExp (← getPExp 64 j))
    locs := ← arr "locs" (fun j => do toDExp (← getPExp 64 j))
    restoreAfterNested := getBoolD j "restore"
    writes := ← arr "fns" (fun _ => pure [("used", [1])]) }
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let mut S := mount C env intro
  let mut ops := [stepJ (init intro) S]
  for st in (← arr "steps" pure) do
    let S0 := S
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      S := flush C S (← getWrites a)
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "until")
      if T < S.u.now then throw "time goes backwards"
      S := untilT C T 1000 S
    ops := ops ++ [stepJ S0 S]
  return Json.mkObj [("ops", Json.arr ops.toArray)]

/-- The subcommand `transition-calls` (sec-annex-d-core-executable). -/
def callsCommand : SvelteCore.Command where
  name := "transition-calls"
  summary := "the calls of transition functions and deferred configurations of a template on a fake clock " ++
    "(input: {prog, raws, fns, pars, globs, locs, env, intro, steps} or an array)"
  run j := match j with
    | .arr xs => do return Json.arr (← xs.toList.mapM runCalls).toArray
    | _ => runCalls j

end SvelteRender.Pkg13Transitions03
