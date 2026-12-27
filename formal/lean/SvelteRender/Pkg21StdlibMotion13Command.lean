/-
  Annex D.6 (SvelteRender): the subcommand `events-on` of `svelte-model` (sec-annex-d-core-executable): what a
  program with `on` of `svelte/events` does, step by step (`SvelteRender/Pkg21StdlibMotion13.lean`).

  Input (JSON): { "top": [node, ...], "fns": [<function>, ...], "steps": [<step>, ...] }; `top` are the
  document element and the body. A function is { "body": [<statement>, ...], "stop": bool, "imm": bool,
  "throws": bool, "prevent": bool }, all optional; its number is its position.
  A statement: ["get", signal], ["on", target, type, function, <options>],
  ["listen", target, type, function, <options>], ["off", number of a call of `on`], ["abort", signal],
  ["dispatch", target, type, { "bubbles": bool, "cancelable": bool, "composed": bool }] (absent: true).
  <options>: { "capture": bool, "once": bool, "passive": bool, "signal": number }, all optional.
  A step: ["create"], ["target"], ["attachShadow", host, closed], ["insert", node, parent], ["remove", node],
  ["disable", node, bool], ["register", type], ["mount", node], ["unmount", node],
  ["delegate", node, type, function or null], ["run", [<statement>, ...]], ["effect", [<statement>, ...]],
  ["set", signal]. Nodes and other targets are numbered in the order of their creation from 2; 0 is the
  document, 1 the Window.

  Output: { "steps": [{ "calls": [{ "fn", "this", "args", "type", "reaction", "effect" }, ...], "runs":
  [effect, ...], "dispatches": [{ "event", "defaultPrevented" }, ...] }, ...] }: what each step added; events
  are numbered from 0 in the order of their creation, and `dispatches` is in the order in which they end.
  It is an error if a program needs more than 20 nested dispatches.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg21StdlibMotion13

namespace SvelteRender.Pkg21StdlibMotion13.Cmd

open Lean SvelteRender.Pkg12Events01 SvelteRender.Pkg21StdlibMotion13

/-- An optional member of an object. -/
def opt {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok x => some <$> f x
  | .error _ => pure none

/-- An optional boolean member. -/
def flag (j : Json) (k : String) (dflt : Bool) : Except String Bool :=
  (·.getD dflt) <$> opt j k (·.getBool?)

/-- An options object. -/
def optsOfJson (j : Json) : Except String Opts :=
  return ⟨← flag j "capture" false, ← flag j "once" false, ← opt j "passive" (·.getBool?),
    ← opt j "signal" (·.getNat?)⟩

/-- The element `i` of an array. -/
def part (a : Array Json) (i : Nat) : Except String Json := match a[i]? with
  | some x => pure x
  | none => throw s!"missing part {i}: {(Json.arr a).compress}"

/-- A statement. -/
def actOf (j : Json) : Except String Act := do
  let a ← j.getArr?
  let nat (i : Nat) := do (← part a i).getNat?
  let str (i : Nat) := do (← part a i).getStr?
  match ← str 0 with
  | "get" => return .get (← nat 1)
  | "on" => return .on (← nat 1) (← str 2) (← nat 3) (← optsOfJson (← part a 4))
  | "listen" => return .listen (← nat 1) (← str 2) (← nat 3) (← optsOfJson (← part a 4))
  | "off" => return .off (← nat 1)
  | "abort" => return .abort (← nat 1)
  | "dispatch" =>
    let o ← part a 3
    return .dispatch { type := ← str 2, target := ← nat 1, bubbles := ← flag o "bubbles" true,
                       composed := ← flag o "composed" true, cancelable := ← flag o "cancelable" true }
  | k => throw s!"unknown statement {k}"

/-- Statements. -/
def actsOf (j : Json) : Except String (List Act) := do (← j.getArr?).toList.mapM actOf

/-- A step. -/
def stepOf (j : Json) : Except String Step := do
  let a ← j.getArr?
  let nat (i : Nat) := do (← part a i).getNat?
  let str (i : Nat) := do (← part a i).getStr?
  let bool (i : Nat) := do (← part a i).getBool?
  match ← str 0 with
  | "create" => return .create
  | "target" => return .target
  | "attachShadow" => return .attachShadow (← nat 1) (← bool 2)
  | "insert" => return .insert (← nat 1) (← nat 2)
  | "remove" => return .remove (← nat 1)
  | "disable" => return .disable (← nat 1) (← bool 2)
  | "register" => return .register (← str 1)
  | "mount" => return .mount (← nat 1)
  | "unmount" => return .unmount (← nat 1)
  | "delegate" => match ← part a 3 with
    | .null => return .delegate (← nat 1) (← str 2) none
    | f => return .delegate (← nat 1) (← str 2) (some (← f.getNat?))
  | "run" => return .run (← actsOf (← part a 1))
  | "effect" => return .effect (← actsOf (← part a 1))
  | "set" => return .set (← nat 1)
  | k => throw s!"unknown step {k}"

/-- A function of user code. -/
def fnOf (j : Json) : Except String (List Act × Eff × Bool) :=
  return ((← opt j "body" actsOf).getD [],
    ⟨← flag j "stop" false, ← flag j "imm" false, ← flag j "throws" false⟩, ← flag j "prevent" false)

/-- What a step added to the world. -/
def added (w w' : W) : Json :=
  .mkObj [
    ("calls", .arr ((w'.trace.drop w.trace.length).map fun o => Json.mkObj
      [("fn", toJson o.call.h.fn), ("this", toJson o.this), ("args", toJson o.args), ("type", toJson o.type),
       ("reaction", toJson o.reaction), ("effect", toJson o.effect)]).toArray),
    ("runs", toJson (w'.runs.drop w.runs.length)),
    ("dispatches", .arr ((w'.done.drop w.done.length).map fun r => Json.mkObj
      [("event", toJson r.ev), ("defaultPrevented", toJson r.canceled)]).toArray)]

/-- The results of the steps (`wstep`). -/
def results (P : Prog) : List Step → W → List Json
  | [], _ => []
  | s :: ss, w => added w (wstep P 20 w s) :: results P ss (wstep P 20 w s)

/-- `events-on` (sec-annex-d-core-executable). -/
def command : SvelteCore.Command where
  name := "events-on"
  summary := "the calls, effect runs and defaultPrevented of a program with on of svelte/events"
  run j := do
    let top ← (← (← j.getObjVal? "top").getArr?).toList.mapM (·.getNat?)
    let fns ← (← (← j.getObjVal? "fns").getArr?).mapM fnOf
    let steps ← (← (← j.getObjVal? "steps").getArr?).toList.mapM stepOf
    let get (f : Nat) : List Act × Eff × Bool := fns[f]?.getD ([], {}, false)
    let P : Prog := ⟨fun f => (get f).1, fun f => (get f).2.1, fun f => (get f).2.2, top⟩
    if (wsteps P {} (steps.map fun s => (20, s))).oof then throw "too many nested dispatches"
    return Json.mkObj [("steps", .arr (results P steps {}).toArray)]

end SvelteRender.Pkg21StdlibMotion13.Cmd
