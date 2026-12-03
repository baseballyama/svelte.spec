/-
  Annex D.12 (SvelteElements), area "r19": the subcommand `elements-r19` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-elements-r19). It runs `orun` of `R19Once.lean` on an
  element of a class without props (the component and the oracle of `CEIntCommand.lean`).

  Input: { "ops": [op, ...] } with op one of
    { "op": "connect" } | { "op": "disconnect" }                 insert the element into the document or
                                                                 remove it (sec-host-connected,
                                                                 sec-host-disconnected)
    { "op": "settle" }                                           run its microtasks
    { "op": "add" | "addOnce" | "remove", "t": t, "l": l, "c": capture }
                                                                 addEventListener (with { once: true }
                                                                 for addOnce) and removeEventListener
    { "op": "dom", "t": t }                                      a DOM event of type t dispatched on the element
    { "op": "domIn", "t": t, "b": bubbles }                      a composed DOM event of type t dispatched
                                                                 on a node of the shadow tree (the same
                                                                 calls on the element, `domFire_path`)
    { "op": "comp", "t": t }                                     a component event of type t dispatched by the instance
  Output: { "results": [[l, ...], ...] }: for each `dom`, `domIn` and `comp`, the listeners of the
  element called, in order.
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.CEIntCommand
import SvelteElements.R19Once

namespace SvelteElements.R19.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.CE.R19 SvelteElements.Concrete SvelteElements.CEInt.Cmd

/-- One operation of `orun` on the class of `CEIntCommand.lean` (sec-annex-d-elements-r19); an
    exception of the model is reported as an error. -/
def step1 (s : OHost Val) (o : OOp Val) : Except String (OHost Val × List Nat) :=
  match ostep comp0 oracle [] false s o with
  | .ok r => .ok r
  | .error e => .error ("exception " ++ e.show)

/-- Run the pending microtasks of the element, at most `k` of them (sec-custom-element-lifecycle:
    the creation and destruction microtasks of sec-host-connected and sec-host-disconnected, and
    flushes). -/
def settle : Nat → OHost Val → Except String (OHost Val)
  | 0, s => pure s
  | k + 1, s =>
    if s.x.h.queue.isEmpty then pure s
    else do settle k (← step1 s (.op .microtask)).1

/-- The subcommand's function: parse the program, run it from a new element with no shadow root
    configuration given (sec-createcustomelementclass), and report the calls of each dispatch
    (sec-annex-d-elements-r19). -/
def run (j : Json) : Except String Json := do
  let ops ← j.getObjValAs? (List Json) "ops"
  let rec go (s : OHost Val) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      let t := (o.getObjValAs? String "t").toOption.getD ""
      let l := (o.getObjValAs? Nat "l").toOption.getD 0
      let c := (o.getObjValAs? Bool "c").toOption.getD false
      match ← o.getObjValAs? String "op" with
      | "connect" => go (← step1 s (.op .connect)).1 os
      | "disconnect" => go (← step1 s (.op .disconnect)).1 os
      | "settle" => go (← settle (2 * s.x.h.queue.length + 4) s) os
      | "add" => go (← step1 s (.op (.add t l c))).1 os
      | "addOnce" => go (← step1 s (.addOnce t l c)).1 os
      | "remove" => go (← step1 s (.op (.remove t l c))).1 os
      | "dom" | "domIn" =>
        let r ← step1 s (.domFire t)
        return Json.arr (r.2.map fun (n : Nat) => Json.num (n : JsonNumber)).toArray :: (← go r.1 os)
      | "comp" =>
        let r ← step1 s (.compFire t)
        return Json.arr (r.2.map fun (n : Nat) => Json.num (n : JsonNumber)).toArray :: (← go r.1 os)
      | other => throw s!"unknown op {other}"
  let out ← go (OHost.new .absent false) ops
  return Json.mkObj [("results", Json.arr out.toArray)]

/-- The subcommand `elements-r19` (sec-annex-d-elements-r19). -/
def elementsR19 : SvelteCore.Command where
  name := "elements-r19"
  summary := "listeners added with once on a custom element host: DOM dispatches and component dispatches (SvelteElements/R19Once.lean), sec-annex-d-elements-r19"
  run := run

end SvelteElements.R19.Cmd
