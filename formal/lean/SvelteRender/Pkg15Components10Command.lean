/-
  Annex D.6 (SvelteRender), work package 15-components-10: the subcommand `component-motion` of `svelte-model`, which
  runs pages of `Pkg15Components10.lean` over the rationals.

  Input: a list of { "root": [node], "cfgs": [[delay, duration], ...], "fns": [cfg, ...], "init": [[v, val], ...],
    "intro": b, "events": [event, ...] } where
    node = { "el": n, "dirs": [dir], "text": ref, "kids": [node] } | { "if": ref, "kids": [node] }
         | { "comp": n, "args": [ref], "tmpl": [node] } | { "dyn": n, "value": ref, "args": [ref], "cands": [[node]] }
    ref = v (a state variable) | { "prop": i };  dir = { "in": b, "out": b, "global": b, "fn": i }
    event = { "set": [[v, val], ...] } | { "frame": T } | "unmount";  val = [] | [n]
  Output: for each page, the observation after `mount` and after each event: { "dom": the shown elements in document
    order as "n=text(content)", "binds": for each component element, the ordinal of the instance (in the order of
    creation) that its `bind:this` holds, or null, "log": the entries since the last observation, as [id, entry] with
    the id 2n of the element n or 2n + 1 of an instance of the component element n, "promise": whether the promise of
    `unmount` is resolved, or null, "outros": the elements of the outros that hold a removal }.
-/
import SvelteCore.Command
import SvelteRender.Pkg15Components10

namespace SvelteRender.Pkg15Components10.Cmd

open Lean
open SvelteRender.MotionU

/-- An expression. -/
def getRef (j : Json) : Except String Ref :=
  match j.getNat? with
  | .ok v => pure (.var v)
  | .error _ => return .prop (← j.getObjValAs? Nat "prop")

/-- A Boolean field, false when it is missing. -/
def flag (j : Json) (k : String) : Bool := (j.getObjValAs? Bool k).toOption.getD false

/-- The number of the variable of the machine that holds the function `i`; these variables are never written. -/
def fnVar (i : Nat) : Nat := 1001 + i

/-- A transition directive. -/
def getDir (j : Json) : Except String UDir := do
  return { isIn := flag j "in", isOut := flag j "out", global := flag j "global",
           fnVar := fnVar (← j.getObjValAs? Nat "fn"), parVar := none }

/-- An array field, empty when it is missing. -/
def arr (j : Json) (k : String) : List Json := ((j.getObjValAs? (Array Json) k).toOption.getD #[]).toList

/-- A node, nested at most `fuel` levels deep. -/
def getNode : Nat → Json → Except String CNode
  | 0, _ => throw "template nested too deeply"
  | fuel + 1, j => do
    if let .ok n := j.getObjValAs? Nat "el" then
      return .el n (← (arr j "dirs").mapM getDir) (← getRef (← j.getObjVal? "text")) (← (arr j "kids").mapM (getNode fuel))
    if let .ok c := j.getObjVal? "if" then
      return .ifb (← getRef c) (← (arr j "kids").mapM (getNode fuel))
    if let .ok n := j.getObjValAs? Nat "comp" then
      return .comp n (← (arr j "args").mapM getRef) (← (arr j "tmpl").mapM (getNode fuel))
    let n ← j.getObjValAs? Nat "dyn"
    let cands ← (arr j "cands").mapM (fun c => do (← c.getArr?).toList.mapM (getNode fuel))
    return .dyn n (← getRef (← j.getObjVal? "value")) (← (arr j "args").mapM getRef) cands

/-- Writes of variables. -/
def getWrites (js : List Json) : Except String (List (Nat × Val)) :=
  js.mapM (fun w => do return (← (← w.getArrVal? 0).getNat?, ← fromJson? (← w.getArrVal? 1)))

/-- An event. -/
def getEvent (j : Json) : Except String (Event Rat) := do
  if let .ok s := j.getStr? then
    if s == "unmount" then return .unmount
    throw s!"unknown event {s}"
  if let .ok T := j.getObjValAs? Nat "frame" then return .frame (T : Rat)
  return .set (← getWrites (arr j "set"))

mutual
/-- The elements in document order. -/
def domL (p : Page Rat) : List INode → String
  | [] => ""
  | .el iid _ kids :: rest =>
    let id := (infoOf p.S iid).1
    (if id % 2 == 1 then domL p kids
     else s!"{id / 2}={((p.texts iid).map toString).foldl (· ++ ·) ""}({domL p kids})") ++ domL p rest
  | .slot _ us :: rest => domU p us ++ domL p rest
/-- The elements of units. -/
def domU (p : Page Rat) : List IUnit → String
  | [] => ""
  | .mk _ _ _ kids :: rest => domL p kids ++ domU p rest
end

/-- The instances of components in the order of their creation. -/
def instances (S : UState Rat) : List Nat := (List.range S.info.length).filter (fun i => (infoOf S i).1 % 2 == 1)

/-- The numbers of the component elements that had an instance. -/
def numbers (S : UState Rat) : List Nat := ((instances S).map (fun i => (infoOf S i).1 / 2)).eraseDups

/-- An entry of the log. -/
def entry : ULog Rat → Option String
  | .call _ _ _ _ => some "call"
  | .event n => some n
  | .teardown _ => some "teardown"
  | _ => none

/-- The observation of a page after a step from a log of `n` entries. -/
def obs (n : Nat) (p : Page Rat) : Json :=
  let S := p.S
  let log := (S.log.drop n).filterMap (fun (iid, _, e) => (entry e).map (fun s => toJson ((infoOf S iid).1, s)))
  let binds := (numbers S).filter (· ≠ 0) |>.map (fun k => toJson (k, (p.binds k).map (fun i => (instances S).idxOf i)))
  let outros := S.runs.filterMap (fun x => match x.pend with
    | some q => if x.active && !x.aborted && (match x.phase with | .fin => false | _ => true) &&
        ((S.pends[q]?).map (·.live)).getD false then some ((infoOf S x.el).1 / 2) else none
    | none => none)
  Json.mkObj [("dom", domL p S.tree), ("binds", Json.arr binds.toArray), ("log", Json.arr log.toArray),
    ("promise", toJson p.prom), ("outros", toJson outros)]

/-- Runs one page. -/
def runPage (j : Json) : Except String Json := do
  let root ← (arr j "root").mapM (getNode 64)
  let cfgs ← (arr j "cfgs").mapM (fun c => do
    return (⟨((← (← c.getArrVal? 0).getNat?) : Nat), ((← (← c.getArrVal? 1).getNat?) : Nat), id, false, false⟩ : Motion.Config Rat))
  let fns ← (arr j "fns").mapM (·.getNat?)
  let P : Prog Rat := ⟨root, cfgs, fns.map ([·])⟩
  let init ← getWrites (arr j "init")
  let init := init ++ (List.range fns.length).map (fun i => (fnVar i - 1, [i]))
  let p0 := mounted P init ((j.getObjValAs? Bool "intro").toOption.getD true)
  let (_, out) ← (arr j "events").foldlM (fun (p, out) e => do
    let q := step P p (← getEvent e)
    return (q, out ++ [obs p.S.log.length q])) (p0, [obs 0 p0])
  return Json.arr out.toArray

/-- The subcommand `component-motion`. -/
def command : SvelteCore.Command :=
  { name := "component-motion",
    summary := "run pages of components with dynamic component elements, transitions and unmount with an outro",
    run := fun j => do return Json.arr (← (← j.getArr?).mapM runPage) }

end SvelteRender.Pkg15Components10.Cmd
