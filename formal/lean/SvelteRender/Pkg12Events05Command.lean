/-
  Annex D.6 (SvelteRender): the subcommand `event-timing` of `svelte-model` (sec-annex-d-core-executable):
  mounted components whose event attributes are attached, delayed and removed
  (`SvelteRender/Pkg12Events05.lean`).

  Input (JSON): { "delay": bool, "steps": [<step>, ...] }. `delay`: whether the implementation delays the
  listeners of all types that it may delay (event.managed.pointer-timing). A step is an array whose first
  element is its kind: ["host", key], ["mount", <fragment>, <target>], ["hydrate", <fragment>, <target>],
  ["unmount", i], ["set", s, bool], ["microtask"], ["flush"],
  ["fire", <target>, type, bubbles, <property> or null], ["on", <target>, type, capture, label], ["off", i].
  A target is "window", "document", "body" or the key of an element.
  A fragment is an array of nodes: ["el", { "key", "media", "attrs", "binds", "acts" }, <fragment>],
  ["special", object, <attributes>], ["comp", throws, <fragment>], ["if", s, <fragment>, <fragment>],
  ["fail"], ["mismatch"]. An attribute is { "name", "lab", "stop"?, "imm"? }, a binding
  { "types", "sig" }, an action ["fire", type, bubbles] or ["on", type, capture, label].

  Output: { "fires": [{ "by": bool, "type": string, "seen": [[label, [<the variables 0 to 3>]], ...] }, ...],
  "errors": n, "mounts": n, "broken": bool, "finished": bool }: the dispatches in order, whether an action
  made them, their types, and the handlers called with the state that they saw. A step on an unknown target is an error.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events05

namespace SvelteRender.Pkg12Events05.Cmd

open Lean SvelteRender.Pkg12Events05

/-- A part of an array. -/
def part (a : Array Json) (i : Nat) : Except String Json := match a[i]? with
  | some x => pure x
  | none => throw s!"missing part {i}: {(Json.arr a).compress}"

/-- An optional flag. -/
def flag (j : Json) (k : String) : Bool := match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => false

/-- An optional list. -/
def list {α : Type} (j : Json) (k : String) (f : Json → Except String α) : Except String (List α) :=
  match j.getObjVal? k with
  | .ok x => do (← x.getArr?).toList.mapM f
  | .error _ => pure []

/-- An event attribute (`At`). -/
def attr (j : Json) : Except String At := do
  return ⟨← (← j.getObjVal? "name").getStr?, ← (← j.getObjVal? "lab").getNat?,
    { stop := flag j "stop", imm := flag j "imm" }⟩

/-- A step of an action (`Act`). -/
def act (j : Json) : Except String Act := do
  let a ← j.getArr?
  match ← (← part a 0).getStr? with
  | "fire" => return .fire (← (← part a 1).getStr?) (← (← part a 2).getBool?)
  | "on" => return .on (← (← part a 1).getStr?) (← (← part a 2).getBool?) (← (← part a 3).getNat?)
  | k => throw s!"unknown action {k}"

/-- An element (`ElD`). -/
def elem (j : Json) : Except String ElD := do
  return { key := ← (← j.getObjVal? "key").getNat?, media := flag j "media", attrs := ← list j "attrs" attr,
           binds := ← list j "binds" fun b => do
             return ⟨← list b "types" (·.getStr?), ← (← b.getObjVal? "sig").getNat?⟩,
           acts := ← list j "acts" act }

/-- The object of a special element (`Obj`). -/
def object : String → Except String Obj
  | "window" => pure .window
  | "document" => pure .document
  | "body" => pure .body
  | s => throw s!"unknown object {s}"

/-- A fragment (`Tm`). -/
partial def fragment (j : Json) : Except String Tm := do
  let nodes := (← j.getArr?).toList
  nodes.foldrM (init := Tm.nil) fun n rest => do
    let a ← n.getArr?
    match ← (← part a 0).getStr? with
    | "el" => return .el (← elem (← part a 1)) (← fragment (← part a 2)) rest
    | "special" => do
      let o ← object (← (← part a 1).getStr?)
      let as ← (← (← part a 2).getArr?).toList.mapM attr
      return .special o as rest
    | "comp" => return .comp (← (← part a 1).getBool?) (← fragment (← part a 2)) rest
    | "if" => return .ifb (← (← part a 1).getNat?) (← fragment (← part a 2)) (← fragment (← part a 3)) rest
    | "fail" => return .fail rest
    | "mismatch" => return .mismatch rest
    | k => throw s!"unknown node {k}"

/-- A target (`Tg`). -/
def target (j : Json) : Except String Tg := match j with
  | .str s => return .obj (← object s)
  | j => return .key (← j.getNat?)

/-- An operation (`WOp`). -/
def op (j : Json) : Except String WOp := do
  let a ← j.getArr?
  let nat (i : Nat) := do (← part a i).getNat?
  let str (i : Nat) := do (← part a i).getStr?
  let bool (i : Nat) := do (← part a i).getBool?
  match ← str 0 with
  | "host" => return .host (← nat 1)
  | "mount" => return .mount (← fragment (← part a 1)) (← target (← part a 2))
  | "hydrate" => return .hydrate (← fragment (← part a 1)) (← target (← part a 2))
  | "unmount" => return .unmount (← nat 1)
  | "set" => return .set (← nat 1) (← bool 2)
  | "microtask" => return .microtask
  | "flush" => return .flush
  | "fire" => return .fire (← target (← part a 1)) (← str 2) (← bool 3) (a[4]?.bind (·.getBool?.toOption))
  | "on" => return .on (← target (← part a 1)) (← str 2) (← bool 3) (← nat 4)
  | "off" => return .off (← nat 1)
  | k => throw s!"unknown step {k}"

/-- Whether the operation names nodes, mounted components and listeners that exist, and components that the
    compiler accepts. -/
def possible (P : Page) : WOp → Bool
  | .mount c tg | .hydrate c tg => c.ok && ((P.world.m.node tg).map P.hosts.contains).getD false
  | .unmount i => i < P.world.mounts.length
  | .fire tg .. | .on tg .. => (P.world.m.node tg).isSome
  | .off i => i < P.world.m.handles.length
  | _ => true

/-- One step of the input: `Page.step`, with a fuel of 100 rounds for a Flush. -/
def runStep (dl : String → Bool) (P : Page) (j : Json) : Except String Page := do
  let o ← op j
  if possible P o then return P.step dl 100 o else throw s!"not possible: {j.compress}"

/-- `event-timing` (sec-annex-d-core-executable). -/
def eventTiming : SvelteCore.Command where
  name := "event-timing"
  summary := "listeners of event attributes that are added, delayed and removed by mounts, updates and unmounts"
  run j := do
    let d := flag j "delay"
    let P ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (runStep fun _ => d) Page.init
    return Json.mkObj [
      ("fires", toJson (P.world.m.out.map fun f => Json.mkObj [("by", toJson f.by_.isSome),
        ("type", toJson f.type),
        ("seen", toJson (f.seen.map fun c => (c.1.h.lab, [0, 1, 2, 3].map c.2)))])),
      ("errors", toJson P.world.errors), ("mounts", toJson P.world.mounts.length),
      ("broken", toJson P.world.broken), ("finished", toJson P.world.finished)]

end SvelteRender.Pkg12Events05.Cmd
