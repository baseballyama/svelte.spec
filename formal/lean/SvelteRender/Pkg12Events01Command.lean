/-
  Annex D.6 (SvelteRender): the subcommand `event-document` of `svelte-model`
  (sec-annex-d-core-executable): events dispatched in a document with delegation roots
  (`SvelteRender/Pkg12Events01.lean`).

  Input (JSON): { "steps": [<step>, ...] }, where a step is an array whose first element is its kind.
  Operations (`Op`): ["create"], ["attachShadow", host, closed], ["insert", node, parent],
  ["remove", node], ["disable", node, bool], ["native", node, type, capture, <handler>],
  ["managed", node, type, capture, <handler>], ["register", type],
  ["delegate", node, type, <handler> or null], ["mount", node], ["unmount", node].
  A dispatch: ["dispatch", event, node, type, composed, bubbles], where `event` is the number of the
  Event object: the slots of the object are those that its previous dispatch left.
  A handler is { "name": string, "stop": bool, "imm": bool, "throws": bool }, the flags optional.
  The nodes are numbered in the order of `create` and `attachShadow` from 2; 0 is the document, 1 the
  Window.

  Output: { "logs": [[[name, node], ...], ...] }, the calls of each dispatch in order. An operation
  that is not possible (`Op.ok`) is an error.
  See spec/93-annex-d-formal/06-render.md.
-/
import SvelteCore.Command
import SvelteRender.Pkg12Events01

namespace SvelteRender.Pkg12Events01.Cmd

open Lean SvelteRender.Pkg12Events01

/-- A handler of the generated tests: its name in the log and what it does to the dispatch
    (sec-event-delegation). -/
structure H where
  name : String
  eff : Eff

/-- The state of a run: the document, the slots of each Event object, the logs
    (event.delegate.redispatch). -/
structure RSt where
  doc : Doc H := Doc.init
  slots : List (Nat × Slots) := []
  logs : List (List (String × Nat)) := []

/-- A handler from its JSON form. -/
def handler (j : Json) : Except String H := do
  let flag (k : String) : Bool := match j.getObjVal? k with
    | .ok (.bool b) => b
    | _ => false
  return ⟨← (← j.getObjVal? "name").getStr?, { stop := flag "stop", imm := flag "imm", throws := flag "throws" }⟩

/-- Performs an operation, which must be possible (`Op.ok`). -/
def perform (st : RSt) (o : Op H) (j : Json) : Except String RSt :=
  if o.ok st.doc then .ok { st with doc := step st.doc o } else .error s!"not possible: {j.compress}"

/-- One step of the input (`step`, `dispatch`). -/
def runStep (st : RSt) (j : Json) : Except String RSt := do
  let a ← j.getArr?
  let at' (i : Nat) : Except String Json := match a[i]? with
    | some x => pure x
    | none => throw s!"missing part {i}: {j.compress}"
  let nat (i : Nat) := do (← at' i).getNat?
  let str (i : Nat) := do (← at' i).getStr?
  let bool (i : Nat) := do (← at' i).getBool?
  match ← str 0 with
  | "create" => perform st .create j
  | "attachShadow" => perform st (.attachShadow (← nat 1) (← bool 2)) j
  | "insert" => perform st (.insert (← nat 1) (← nat 2)) j
  | "remove" => perform st (.remove (← nat 1)) j
  | "disable" => perform st (.disable (← nat 1) (← bool 2)) j
  | "native" => perform st (.native (← nat 1) (← str 2) (← bool 3) (← handler (← at' 4))) j
  | "managed" => perform st (.managed (← nat 1) (← str 2) (← bool 3) (← handler (← at' 4))) j
  | "register" => perform st (.register (← str 1)) j
  | "delegate" => do
    let h ← match ← at' 3 with
      | .null => pure none
      | h => some <$> handler h
    perform st (.delegate (← nat 1) (← str 2) h) j
  | "mount" => perform st (.mount (← nat 1)) j
  | "unmount" => perform st (.unmount (← nat 1)) j
  | "dispatch" => do
    let ev ← nat 1
    let r := dispatch (st.doc.env H.eff (← str 3) (← bool 4) (← nat 2)) (← bool 5)
      ((st.slots.lookup ev).getD {})
    return { st with
      slots := (ev, r.slots) :: st.slots
      logs := st.logs ++ [r.log.map fun c => (c.h.name, c.node)] }
  | k => throw s!"unknown step {k}"

/-- `event-document` (sec-annex-d-core-executable). -/
def eventDocument : SvelteCore.Command where
  name := "event-document"
  summary := "event delegation in a document with several delegation roots and shadow trees"
  run j := do
    let st ← (← (← j.getObjVal? "steps").getArr?).toList.foldlM runStep {}
    return Json.mkObj [("logs", toJson st.logs)]

end SvelteRender.Pkg12Events01.Cmd
