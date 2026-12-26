/-
  Annex D.6 (SvelteRender), package 15-components-09: the command `mount-run`, which executes the events of a page
  with targets (`step`) and prints the child nodes of the targets, the log and the promises after each event
  (sec-annex-d-core-executable).
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components08Command
import SvelteRender.Pkg15Components09

namespace SvelteRender.Pkg15Components09.Cmd

open Lean (Json FromJson ToJson fromJson? toJson)
open SvelteRender.Pkg15Components08 (Op Stmt Tmpl Ev Made)
open SvelteRender.Pkg15Components08.Cmd

deriving instance FromJson for Export

/-- A value of the input (sec-annex-d-render-executable): as `Arg`, but an instance is given by its place, which
    starts with 0 for the root instance. -/
inductive Val where
  | ret (k : Nat)
  | inst (k : Nat) (path : List Nat)
  | plain (i : Nat)
  | prim
deriving FromJson

/-- A child node of the input: as `Nd`, but a node of a root is given by its place.
    See sec-annex-d-render-executable. -/
inductive Node where
  | user (i : Nat)
  | srv (i : Nat)
  | own (k : Nat) (path : List Nat)
deriving FromJson

/-- An event of the input: as `Event`; `look` asks for objects and changes nothing.
    See sec-annex-d-render-executable. -/
inductive Input where
  | put (t : Nat) (x : Node) (b : Option Node)
  | take (t : Nat) (x : Node)
  | mount (k t : Nat) (a : Option Node) (props : List Nat) (script : List Stmt) (body : List Tmpl) (x : Exports)
  | hydrate (k t : Nat) (props : List Nat) (script : List Stmt) (body : List Tmpl) (x : Exports)
  | plain (i : Nat)
  | unmount (v : Val) (outro : Bool)
  | call (v : Val) (name : String)
  | look (vs : List Val)
  | flush
  | finish
deriving FromJson

/-- The newest node of the root `k` at the place `path`. See sec-annex-d-render-executable. -/
def nodeAt (p : Page) (k : Nat) (path : List Nat) : Except String Nat := do
  let some r := p.roots.find? (·.key = k) | throw s!"no root {k}"
  match ((List.range r.w.s.made.length).filter fun n => r.w.s.made[n]?.any fun m => m.path = path).getLast? with
  | some n => return n
  | none => throw s!"no node at {path} of the root {k}"

/-- The value of the model for a value of the input. See sec-annex-d-render-executable. -/
def Val.arg (p : Page) : Val → Except String Arg
  | .ret k => return .ret k
  | .inst k path => return .inst k (← nodeAt p k path)
  | .plain i => return .plain i
  | .prim => return .prim

/-- The child node of the model for a node of the input. See sec-annex-d-render-executable. -/
def Node.nd (p : Page) : Node → Except String Nd
  | .user i => return .user i
  | .srv i => return .srv i
  | .own k path => return .own k (← nodeAt p k path)

/-- The event of the model. See sec-annex-d-render-executable. -/
def Input.event (p : Page) : Input → Except String (Option Event)
  | .put t x b => return some (.put t (← x.nd p) (← b.mapM (·.nd p)))
  | .take t x => return some (.take t (← x.nd p))
  | .mount k t a ps ss b x => return some (.mount k t (← a.mapM (·.nd p)) ps ss b x)
  | .hydrate k t ps ss b x => return some (.hydrate k t ps ss b x)
  | .plain i => return some (.plain i)
  | .unmount v o => return some (.unmount (← v.arg p) o)
  | .call v name => return some (.call (← v.arg p) name)
  | .look _ => return none
  | .flush => return some .flush
  | .finish => return some .finish

/-- The created nodes of the root `k`. See sec-annex-d-render-executable. -/
def madeOf (p : Page) (k : Nat) : List Made := ((p.roots.find? (·.key = k)).map (·.w.s.made)).getD []

/-- The place of a node of the root `k`. See sec-annex-d-render-executable. -/
def placeOf (p : Page) (k n : Nat) : Json := toJson (((madeOf p k)[n]?.map (·.path)).getD [])

/-- A child node of a target; anchors and the auxiliary nodes are `extra`. See sec-annex-d-render-executable. -/
def ndJson (p : Page) : Nd → Json
  | .user i => Json.arr #["user", toJson i]
  | .srv i => Json.arr #["srv", toJson i]
  | .own k n => Json.arr #["own", toJson k, placeOf p k n]
  | .cut .. | .aux _ => Json.arr #["extra"]

/-- What user code prints for an entry of the log, or the warning. The function of the effect of `onDestroy` prints
    nothing when it runs (sec-ondestroy). -/
def line (p : Page) : Out → Option Json
  | .warn => some (Json.arr #["warn"])
  | .got v => some (Json.arr #["got", toJson v])
  | .ev k (.run key _) => match ((madeOf p k)[key.n]?).bind (·.wants key.r) with
    | some d => if d.kind = .onDestroy then none else some (Json.arr #["run", toJson k, placeOf p k key.n, toJson key.r])
    | none => none
  | .ev k (.clean key _) => some (Json.arr #["clean", toJson k, placeOf p k key.n, toJson key.r])
  | .ev k (.val n i v) => some (Json.arr #["read", toJson k, placeOf p k n, toJson i, toJson v])
  | .ev _ _ => none

/-- An object of a `look`: its number and its names, or null. See sec-annex-d-render-executable. -/
def objJson (p : Page) (v : Arg) : Json :=
  match p.ref v, p.obj v with
  | some i, some (.exports _ _ names) => Json.mkObj [("ref", toJson i), ("names", toJson (names.map (·.1)))]
  | some i, some .plain => Json.mkObj [("ref", toJson i), ("names", Json.arr #[])]
  | _, _ => Json.null

/-- The objects of a `look`. See sec-annex-d-render-executable. -/
def looks (p : Page) : Input → Except String Json
  | .look vs => do return Json.arr (← vs.mapM fun v => return objJson p (← v.arg p)).toArray
  | _ => return Json.null

/-- The events one after the other: the targets, the new lines of the log and the promises after each.
    See sec-annex-d-render-executable. -/
def play (dev : Bool) (targets : Nat) : List Input → Page → Except String (List Json)
  | [], _ => return []
  | i :: is, p => do
    let look ← looks p i
    let q ← match ← i.event p with
      | none => pure p
      | some e => match step dev limit p e with
        | none => throw s!"the event is not possible ({is.length} events before the end)"
        | some q => pure q
    let out := Json.mkObj [
      ("kids", Json.arr ((List.range targets).map fun t => Json.arr ((q.kids t).map (ndJson q)).toArray).toArray),
      ("log", Json.arr ((q.log.drop p.log.length).filterMap (line q)).toArray),
      ("proms", toJson q.proms), ("look", look)]
    return out :: (← play dev targets is q)

/-- A program of the input. See sec-annex-d-render-executable. -/
structure Program where
  dev : Bool
  targets : Nat
  events : List Input
deriving FromJson

/-- `svelte-model mount-run` (sec-annex-d-core-executable): an array of programs. -/
def command : SvelteCore.Command where
  name := "mount-run"
  summary := "the child nodes of the targets, the log and the promises after each event of a page: mount with and without anchor, hydrate, unmount, uses of exports, flushes (step; Annex D.6); input an array of { dev, targets, events }"
  run j := do
    let ps ← (fromJson? j : Except String (List Program))
    return Json.arr (← ps.mapM fun p => do return Json.arr (← play p.dev p.targets p.events {}).toArray).toArray

end SvelteRender.Pkg15Components09.Cmd
