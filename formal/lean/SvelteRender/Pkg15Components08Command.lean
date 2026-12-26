/-
  Annex D.6 (SvelteRender), package 15-components-08: the command `lifecycle-run`, which executes the events
  of a page (`stepW`) and prints its log and its document after each event (sec-annex-d-core-executable).
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components08

namespace SvelteRender.Pkg15Components08.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)

deriving instance FromJson for Op
deriving instance FromJson for Ret
deriving instance FromJson for Stmt
deriving instance FromJson for Dir
deriving instance FromJson for Tmpl

/-- An event of the input (sec-annex-d-render-executable): as `Event`, but the instance of an event handler is
    given by its place, which starts with the number of the `mount` call. -/
inductive Input where
  | mount (props : List Nat) (script : List Stmt) (body : List Tmpl)
  | unmount (k : Nat) (outro : Bool)
  | act (path : List Nat) (ops : List Op)
  | flush
  | finish
deriving FromJson

/-- The newest instance at the place `p`. See sec-annex-d-render-executable. -/
def newest (s : St) (p : List Nat) : Option Nat :=
  ((List.range s.made.length).filter fun n => s.made[n]?.any fun m => m.isInst && m.path = p).getLast?

/-- The event of the model for an event of the input. See sec-annex-d-render-executable. -/
def Input.event (s : St) : Input → Except String Event
  | .mount p ss b => .ok (.mount p ss b)
  | .unmount k o => .ok (.unmount k o)
  | .act p ops => match newest s p with
    | some n => .ok (.act n ops)
    | none => .error s!"no instance at {p}"
  | .flush => .ok .flush
  | .finish => .ok .finish

/-- The number of batches that a flush may have (batch.depth-limit). -/
def limit : Nat := 1000

/-- The place of a node. See sec-annex-d-render-executable. -/
def place (s : St) (n : Nat) : Json := toJson ((s.made[n]?.map (·.path)).getD [])

/-- A line of the log that user code prints: a callback, a teardown, or a read. The function of the effect of
    `onDestroy` prints nothing when it runs (sec-ondestroy). -/
def line (s : St) : Ev → Option Json
  | .run k c => match (s.made[k.n]?).bind (·.wants k.r) with
    | some d => if d.kind = .onDestroy then none else some (Json.arr #["run", place s k.n, toJson k.r, toJson c])
    | none => none
  | .clean k c => some (Json.arr #["clean", place s k.n, toJson k.r, toJson c])
  | .val n i v => some (Json.arr #["read", place s n, toJson i, toJson v])
  | _ => none

/-- The events one after the other: the lines and the places of the nodes in the document after each.
    See sec-annex-d-render-executable. -/
def play : List Input → World → Except String (List Json)
  | [], _ => .ok []
  | i :: is, w => do
    let ev ← i.event w.s
    match stepW limit w ev with
    | none => throw "effect_update_depth_exceeded"
    | some w' =>
      let lines := (w'.s.log.drop w.s.log.length).filterMap (line w'.s)
      let rest ← play is w'
      return Json.mkObj [("log", Json.arr lines.toArray), ("doc", Json.arr (w'.s.doc.map (place w'.s)).toArray)] :: rest

/-- `svelte-model lifecycle-run` (sec-annex-d-core-executable): an array of programs, each a list of events. -/
def command : SvelteCore.Command where
  name := "lifecycle-run"
  summary := "the callbacks of onMount, onDestroy, $effect, actions and attachments, the values that they read, and the document after each event of a page (stepW; Annex D.6); input an array of lists of events"
  run j := do
    let ps ← (fromJson? j : Except String (List (List Input)))
    return Json.arr (← ps.mapM fun p => do return Json.arr (← play p {}).toArray).toArray

end SvelteRender.Pkg15Components08.Cmd
