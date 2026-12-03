/-
  Annex D.6 (SvelteRender), area render-motion: the subcommand `motion` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-render-motion), which runs the machine of
  `MotionMachine.lean` over the rationals.

  Input: { "prog": [node, ...], "cfgs": [cfg, ...], "steps": [step, ...] } where
    node = { "el": id, "dirs": [{ "in": b, "out": b, "global": b, "cfg": i }], "kids": [node] }
         | { "if": id, "var": v, "kids": [node] }
    cfg  = { "delay": n, "duration": n, "easing": name, "css": b, "tick": b }
           (n an integer or [num, den]; name an easing function of svelte/easing without `Math`)
    step = { "set": [v, b] }      a flush that sets the condition variable v
         | { "until": T }         animation frames at the clock time of every start and end of a
                                  run up to T, then a frame at T
  Every condition is false at the mount; "intro" (default true) is the intro option of `mount` or
  `hydrate` (sec-transition-intro-option), which decides whether the intros of elements at the top
  level of the template play.
  Input with "lib": { "lib": name, "ts": [t, ...], ...host values } evaluates the `css` of a
  function of svelte/transition or svelte/animate (MotionLib.lean) at the progress values `ts`:
    "fade" { "o" }, "fly" { "o", "x", "y", "opacity" }, "scale" { "o", "start", "opacity" },
    "blur" { "o", "amount", "opacity" }, "draw" { "len" }, "flip" { "from": [l, t, w, h],
    "to": [l, t, w, h], "ox", "oy", "cw", "ch", "zoom" }; output { "values": [[n, ...], ...] }
    with the numbers of the declarations at each progress, and for "flip" also "d2", the square
    of the length of the translation (the argument of the duration function, squared).
  Output: { "ops": [op, ...], "logs": [[el, time, entry], ...], "starts": [[el, time], ...],
    "dues": [[run, el, time, cp, flush], ...], "runs": [[el, intro, reverses], ...],
    "reuses": [[el, time], ...] }
    where each op is { "tick": time } or { "set": [v, b] } with the observation after it:
    "present" (the elements in the document), "inert" and "styled" (the elements with styles of a
    transition) and "blocks" (the state of each instantiated block: on, off or leaving); an entry
    is "call", an event name, or ["tick", progress]; "starts" are the clock times at which runs
    started, and "dues" the starts and ends of runs that the clock triggered (`cp`: a start that
    reads the progress of a counterpart that plays; `flush`: processed in the flush of an update or
    of the mount, not in an animation frame), "runs" the element and direction of each run and
    whether it reverses a run of the same manager that had not finished (sec-transition-reversal),
    and "reuses" the outros of `out:` directives that reuse the configuration of an aborted outro
    (Annex E, sec-annex-e-transitions-list). Times and progress
    values are exact rationals written "num/den" (or an integer).
-/
import SvelteCore.Command
import SvelteRender.MotionMachine
import SvelteRender.MotionLib
import SvelteStdlib.CommandMotion

namespace SvelteRender
namespace Motion
namespace Cmd

open Lean

/-- A rational as "num/den", or the integer (sec-annex-d-render-motion-executable). -/
def ratJ (q : Rat) : Json :=
  if q.den == 1 then Json.str (toString q.num) else Json.str s!"{q.num}/{q.den}"

/-- A natural number of the input (sec-annex-d-render-motion-executable). -/
def getNat (j : Json) : Except String Nat := do
  match j.getNat? with
  | .ok n => return n
  | .error e => throw e

/-- A Boolean field of the input, false when absent (sec-annex-d-render-motion-executable). -/
def getBoolD (j : Json) (k : String) : Bool :=
  match j.getObjValAs? Bool k with
  | .ok b => b
  | .error _ => false

/-- A rational field of the input, 0 when absent: the defaults of `delay` and `duration` (transition.config.defaults). -/
def getRatD (j : Json) (k : String) : Except String Rat :=
  match j.getObjVal? k with
  | .ok v => SvelteStdlib.Cmd.getRat v
  | .error _ => return 0

/-- A transition directive of the input template (sec-transition-directive-static-semantics, sec-annex-d-render-motion-executable). -/
def getDir (j : Json) : Except String TDir := do
  return { isIn := getBoolD j "in", isOut := getBoolD j "out", global := getBoolD j "global",
           cfg := ← getNat (← j.getObjVal? "cfg") }

/-- A node of the input template: an element or an `#if` block (sec-annex-d-render-motion-executable),
    nested at most `fuel` levels deep. -/
def getNode : Nat → Json → Except String TNode
  | 0, _ => throw "template nested too deeply"
  | fuel + 1, j => do
  let kids ← match j.getObjValAs? (Array Json) "kids" with
    | .ok a => a.toList.mapM (getNode fuel)
    | .error _ => pure []
  match j.getObjVal? "el" with
  | .ok id =>
    let dirs ← match j.getObjValAs? (Array Json) "dirs" with
      | .ok a => a.toList.mapM getDir
      | .error _ => pure []
    return .el (← getNat id) dirs kids
  | .error _ =>
    return .ifb (← getNat (← j.getObjVal? "if")) (← getNat (← j.getObjVal? "var")) kids

/-- A configuration of the input (sec-transition-configuration), with an easing function of svelte/easing (sec-svelte-easing). -/
def getCfg (j : Json) : Except String (Config Rat) := do
  let name := (j.getObjValAs? String "easing").toOption.getD "linear"
  let some e := SvelteStdlib.Cmd.easingFn name | throw s!"unknown easing {name}"
  return { delay := ← getRatD j "delay", duration := ← getRatD j "duration", easing := e,
           css := getBoolD j "css", tick := getBoolD j "tick" }

/-- The observation after a step: elements in the document, inert elements (transition.outro.inert), elements with transition styles (transition.run.css, transition.run.fill) and block states (sec-annex-d-render-motion-executable). -/
def obs (S : MSt Rat) : List (String × Json) :=
  let ids (l : List Nat) : Json := Json.arr ((l.mergeSort (· ≤ ·)).map (fun n => toJson n)).toArray
  let bs := S.blks.map (fun (b, st) => Json.arr #[toJson b, Json.str (match st with
    | .on => "on" | .off => "off" | .leaving _ => "leaving")])
  [("present", ids S.els), ("inert", ids S.inert), ("styled", ids (styledEls S)),
   ("blocks", Json.arr bs.toArray)]

/-- Animation frames at every due time up to `T`, then at `T` (at most `fuel` frames;
    transition.run.delay, sec-startrun step 10, sec-annex-d-render-motion-executable). -/
def untilT (C : MCtx Rat) (T : Rat) : Nat → MSt Rat → List Json → MSt Rat × List Json
  | 0, S, acc => (S, acc)
  | fuel + 1, S, acc =>
    match nextDue S T with
    | some (_, d) =>
      if S.now < d && d < T then
        let S := frame C S d
        untilT C T fuel S (acc ++ [Json.mkObj (("tick", ratJ d) :: obs S)])
      else
        let S := frame C S T
        (S, acc ++ [Json.mkObj (("tick", ratJ T) :: obs S)])
    | none =>
      let S := frame C S T
      (S, acc ++ [Json.mkObj (("tick", ratJ T) :: obs S)])

/-- A rational host value of the input of the mode `lib` (sec-annex-d-render-motion-executable). -/
def getR (j : Json) (k : String) : Except String Rat := do
  SvelteStdlib.Cmd.getRat (← j.getObjVal? k)

/-- A rectangle [left, top, width, height] of the input of the mode `lib` (sec-applyanimation). -/
def getRect (j : Json) (k : String) : Except String (Rect Rat) := do
  let a ← j.getObjValAs? (Array Json) k
  let g (i : Nat) : Except String Rat := do SvelteStdlib.Cmd.getRat (← a[i]?.elim (.error "rect") .ok)
  return ⟨← g 0, ← g 1, ← g 2, ← g 3⟩

/-- The mode `lib` of `motion` (sec-annex-d-render-motion-executable): the numbers of the `css`
    of a function of svelte/transition (sec-svelte-transition) or of `flip` (sec-animate-flip) at
    the given progress values (MotionLib.lean). -/
def libCmd (j : Json) (name : String) : Except String Json := do
  let ts ← (← j.getObjValAs? (Array Json) "ts").toList.mapM SvelteStdlib.Cmd.getRat
  let row (l : List Rat) : Json := Json.arr (l.map ratJ).toArray
  match name with
  | "fade" =>
    let o ← getR j "o"
    return Json.mkObj [("values", Json.arr (ts.map (fun t => row [fadeCss o t])).toArray)]
  | "fly" =>
    let o ← getR j "o"; let x ← getR j "x"; let y ← getR j "y"; let op ← getR j "opacity"
    return Json.mkObj [("values", Json.arr (ts.map (fun t =>
      let (a, b, c) := flyCss o x y op t; row [a, b, c])).toArray)]
  | "scale" =>
    let o ← getR j "o"; let st ← getR j "start"; let op ← getR j "opacity"
    return Json.mkObj [("values", Json.arr (ts.map (fun t =>
      let (a, b) := scaleCss o st op t; row [a, b])).toArray)]
  | "blur" =>
    let o ← getR j "o"; let am ← getR j "amount"; let op ← getR j "opacity"
    return Json.mkObj [("values", Json.arr (ts.map (fun t =>
      let (a, b) := blurCss o am op t; row [a, b])).toArray)]
  | "draw" =>
    let len ← getR j "len"
    return Json.mkObj [("values", Json.arr (ts.map (fun t =>
      let (a, b) := drawCss len t; row [a, b])).toArray)]
  | "flip" =>
    let f : FlipIn Rat := ⟨← getRect j "from", ← getRect j "to", ← getR j "ox", ← getR j "oy",
      ← getR j "cw", ← getR j "ch", ← getR j "zoom"⟩
    let dx := flipDx f
    let dy := flipDy f
    return Json.mkObj [("values", Json.arr (ts.map (fun t =>
      row [(1 - t) * dx, (1 - t) * dy, t + (1 - t) * flipDsx f, t + (1 - t) * flipDsy f])).toArray),
      ("d2", ratJ (dx * dx + dy * dy))]
  | _ => throw s!"unknown lib function {name}"

/-- The subcommand `motion` (sec-annex-d-render-motion-executable): runs the machine on a template and steps, or the mode `lib`. -/
def motionCmd (j : Json) : Except String Json := do
  if let .ok name := j.getObjValAs? String "lib" then return ← libCmd j name
  let prog ← (← j.getObjValAs? (Array Json) "prog").toList.mapM (getNode 64)
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let cfgs ← (← j.getObjValAs? (Array Json) "cfgs").toList.mapM getCfg
  let steps ← j.getObjValAs? (Array Json) "steps"
  let C : MCtx Rat := { prog, cfgs }
  let mut S := mount C intro
  let mut ops : List Json := []
  -- the entries of `dues` made by the settling of a flush (runs without delay) rather than by
  -- an animation frame
  let mut flushDues : List Nat := List.range S.dues.length
  for st in steps do
    match st.getObjValAs? (Array Json) "set" with
    | .ok a =>
      let v ← getNat (← a[0]?.elim (.error "set") .ok)
      let b ← (← a[1]?.elim (.error "set") .ok).getBool?
      let n0 := S.dues.length
      S := setVar C S v b
      flushDues := flushDues ++ (List.range (S.dues.length - n0)).map (· + n0)
      ops := ops ++ [Json.mkObj (("set", Json.arr #[toJson v, Json.bool b]) :: obs S)]
    | .error _ =>
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "until")
      if T < S.now then throw "time goes backwards"
      let (S', acc) := untilT C T 1000 S []
      S := S'
      ops := ops ++ acc
  let logs := S.log.map (fun (el, t, e) => Json.arr #[toJson el, ratJ t, match e with
    | .call => Json.str "call"
    | .event n => Json.str n
    | .tick p => Json.arr #[Json.str "tick", ratJ p]])
  let starts := S.log.filterMap (fun (el, t, e) => match e with
    | .event n => if n == "introstart" || n == "outrostart" then some (Json.arr #[toJson el, ratJ t]) else none
    | _ => none)
  let dues := (List.range S.dues.length).zip S.dues |>.map (fun (i, (r, t, cp)) =>
    Json.arr #[toJson r, toJson (match S.run? r with
    | some x => elOf S x.mgr | none => 0), ratJ t, Json.bool cp, Json.bool (flushDues.contains i)])
  -- each run: its element, whether it is an intro, and whether it reverses a run of the same
  -- manager that had not finished when it was requested (sec-transition-reversal)
  let runs := S.runs.map (fun x => Json.arr #[toJson (elOf S x.mgr), Json.bool x.intro,
    Json.bool (match x.cp with
      | some c => match S.run? c with
        | some y => match y.phase with | .fin => false | _ => true
        | none => false
      | none => false)])
  let reuses := S.reuses.map (fun (el, t) => Json.arr #[toJson el, ratJ t])
  return Json.mkObj [("ops", Json.arr ops.toArray), ("logs", Json.arr logs.toArray),
    ("starts", Json.arr starts.toArray), ("dues", Json.arr dues.toArray),
    ("runs", Json.arr runs.toArray), ("reuses", Json.arr reuses.toArray)]

/-- The subcommand `motion` (sec-annex-d-render-motion). -/
def motionCommand : SvelteCore.Command :=
  { name := "motion",
    summary := "run transitions of elements in nested #if blocks on a fake clock and log their calls, events and ticks",
    run := motionCmd }

end Cmd
end Motion
end SvelteRender
