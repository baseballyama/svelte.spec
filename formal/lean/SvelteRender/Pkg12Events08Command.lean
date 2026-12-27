/-
  Annex D.6 (SvelteRender): the subcommand `event-teardown` of `svelte-model` (sec-annex-d-core-executable):
  mounted components with spread attributes, `svelte:element`, special elements and blocks, whose event
  attributes gain, lose and change their handlers in updates (`SvelteRender/Pkg12Events08.lean`).

  Input (JSON): { "delay": bool, "steps": [<step>, ...] }. `delay`: whether the implementation delays the
  listeners of all types that it may delay (event.managed.pointer-timing). A step is an array whose first
  element is its kind: ["host", key], ["mount", <fragment>, <target>], ["hydrate", <fragment>, <target>],
  ["unmount", i], ["set", s, bool], ["microtask"], ["flush"], ["fire", <target>, type, bubbles],
  ["on", <target>, type, capture, <handler>], ["off", i]. A target is "window", "document", "body" or the key
  of an element. A handler is { "lab", "stop"?, "imm"?, "sets"? }, where `sets` is a list of [s, bool].

  A fragment is an array of nodes: ["el", { "key", "tag", "attrs" or "merged", "acts" }, <fragment>],
  ["special", object, <attributes>], ["blk", <keys>, { <key>: <fragment>, ... }], ["comp", throws, <fragment>],
  ["fail"], ["mismatch"]. An attribute is a handler with a "name". `merged` is a list of objects
  { "if"?: [s, bool], "attrs": [...] } in source order, which are left out when the variable `s` has the other
  value; an attribute in it can have "when": [s, bool], and is null when `s` has the other value. The keys of a
  block are a list of [s or null, bool, key]: the key is present when `s` has the value.
  An action is ["fire", type, bubbles] or ["on", type, capture, <handler>].

  Output: { "fires": [{ "type": string, "seen": [label, ...] }, ...], "errors": n, "mounts": n, "broken": bool,
  "finished": bool }: the dispatches in order, with the handlers called. A step on an unknown target is an error.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events05Command
import SvelteRender.Pkg12Events08

namespace SvelteRender.Pkg12Events08.Cmd

open Lean SvelteRender.Pkg12Events08
open SvelteRender.Pkg12Events05.Cmd (part flag list object)

/-- A condition on a state variable: [s, bool], or [null, bool], which always holds. -/
def cond (j : Json) : Except String ((Nat → Bool) → Bool) := do
  let a ← j.getArr?
  match ← part a 0 with
  | .null => return fun _ => true
  | s => do
    let s ← s.getNat?
    let b ← (← part a 1).getBool?
    return fun σ => σ s == b

/-- An optional condition. -/
def condOf (j : Json) (k : String) : Except String ((Nat → Bool) → Bool) := match j.getObjVal? k with
  | .ok c => cond c
  | .error _ => pure fun _ => true

/-- A handler (`Fn`). -/
def fn (j : Json) : Except String Fn := do
  let sets ← list j "sets" fun e => do
    let a ← e.getArr?
    return (← (← part a 0).getNat?, ← (← part a 1).getBool?)
  return ⟨← (← j.getObjVal? "lab").getNat?, { stop := flag j "stop", imm := flag j "imm" }, sets⟩

/-- An event attribute. -/
def attr (j : Json) : Except String (String × Fn) := do return (← (← j.getObjVal? "name").getStr?, ← fn j)

/-- One object of a merged object: its event handlers in a state. -/
def piece (j : Json) : Except String ((Nat → Bool) → Merged) := do
  let c ← condOf j "if"
  let as ← list j "attrs" fun a => do return (← attr a, ← condOf a "when")
  return fun σ => if c σ then as.map fun a => (a.1.1, if a.2 σ then some a.1.2 else none) else []

/-- The merged object: the last value of a key counts (attr.spread.merge). -/
def merge (ps : List ((Nat → Bool) → Merged)) (σ : Nat → Bool) : Merged := (ps.flatMap (· σ)).reverse

/-- A step of an action (`Act`). -/
def act (j : Json) : Except String Act := do
  let a ← j.getArr?
  match ← (← part a 0).getStr? with
  | "fire" => return .fire (← (← part a 1).getStr?) (← (← part a 2).getBool?)
  | "on" => return .on (← (← part a 1).getStr?) (← (← part a 2).getBool?) (← fn (← part a 3))
  | k => throw s!"unknown action {k}"

/-- An element (`ElD`). -/
def elem (j : Json) : Except String ElD := do
  let attrs ← match j.getObjVal? "merged" with
    | .ok _ => do pure (Attrs.merged (merge (← list j "merged" piece)))
    | .error _ => do pure (Attrs.plain (← list j "attrs" attr))
  return { key := ← (← j.getObjVal? "key").getNat?, tag := ← (← j.getObjVal? "tag").getStr?, attrs,
           acts := ← list j "acts" act }

/-- The keys of a block. -/
def keysOf (j : Json) : Except String Keys := do
  let ks ← (← j.getArr?).toList.mapM fun e => do return (← cond e, ← (← part (← e.getArr?) 2).getStr?)
  return fun σ => (ks.filter fun k => k.1 σ).map (·.2)

/-- A fragment (`Tm`). -/
partial def fragment (j : Json) : Except String Tm := do
  let nodes := (← j.getArr?).toList
  nodes.foldrM (init := Tm.nil) fun n rest => do
    let a ← n.getArr?
    match ← (← part a 0).getStr? with
    | "el" => return .el (← elem (← part a 1)) (← fragment (← part a 2)) rest
    | "special" => do
      let o ← object (← (← part a 1).getStr?)
      return .special o (← (← (← part a 2).getArr?).toList.mapM attr) rest
    | "blk" => do
      let ks ← keysOf (← part a 1)
      let bs ← (← (← part a 2).getObj?).toList.mapM fun e => do return (e.1, ← fragment e.2)
      return .blk ks (fun k => (bs.lookup k).getD .nil) rest
    | "comp" => return .comp (← (← part a 1).getBool?) (← fragment (← part a 2)) rest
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
  | "fire" => return .fire (← target (← part a 1)) (← str 2) (← bool 3)
  | "on" => return .on (← target (← part a 1)) (← str 2) (← bool 3) (← fn (← part a 4))
  | "off" => return .off (← nat 1)
  | k => throw s!"unknown step {k}"

/-- Whether the operation names nodes, mounted components and listeners that exist. -/
def possible (W : World) : WOp → Bool
  | .mount _ tg | .hydrate _ tg | .fire tg .. | .on tg .. => (W.m.node tg).isSome
  | .unmount i => i < W.mounts.length
  | .off i => i < W.m.handles.length
  | _ => true

/-- One step of the input: `stepW`, with a fuel of 100 rounds for a Flush. -/
def runStep (dl : String → Bool) (W : World) (j : Json) : Except String World := do
  let o ← op j
  if possible W o then return stepW dl 100 W o else throw s!"not possible: {j.compress}"

/-- `event-teardown` (sec-annex-d-core-executable). -/
def eventTeardown : SvelteCore.Command where
  name := "event-teardown"
  summary := "managed listeners of media and special elements, with spread attributes and svelte:element, over updates and destruction"
  run j := do
    let d := flag j "delay"
    let W ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM (runStep fun _ => d) World.init
    return Json.mkObj [
      ("fires", toJson (W.m.out.map fun f => Json.mkObj [("type", toJson f.type), ("seen", toJson f.seen)])),
      ("errors", toJson W.errors), ("mounts", toJson W.mounts.length),
      ("broken", toJson W.broken), ("finished", toJson W.finished)]

end SvelteRender.Pkg12Events08.Cmd
