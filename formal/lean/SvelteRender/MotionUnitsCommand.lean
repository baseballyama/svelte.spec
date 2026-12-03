/-
  Annex D.6 (SvelteRender), area render-motion-units: the subcommand `motion-units` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-render-motion-units), which runs the
  machine of `MotionUnits.lean` over the rationals.

  Input: { "prog": [node, ...], "cfgs": [cfg, ...], "fns": [fn, ...], "env": [[v, val], ...],
           "intro": b, "restore": b, "steps": [step, ...] } where
    node = { "el": id, "dirs": [dir], "anim": i?, "td": v?, "kids": [node] }
         | { "if": id, "var": v, "kids": [node] } | { "key": id, "var": v, "kids": [node] }
         | { "each": id, "var": v, "body": [node] }
         | { "dyn": id, "var": v, "dirs": [dir], "td": v?, "kids": [node] }
         | { "later": [node] } | { "nested": true }
    dir  = { "in": b, "out": b, "global": b, "fn": v, "par": v? }   (variables of the function
           reference and of the parameter)
    fn   = { "throws": b, "deferred": b, "cfgs": [i, ...] }         (configuration per parameter)
    cfg  = { "delay": n, "duration": n, "easing": name, "css": b, "tick": b }
    val  = [n, ...]
    step = { "set": [[v, val], ...] }   a flush that writes variables
         | { "until": T }               animation frames at every start and end of a run up to T,
                                        then at T
         | { "resolve": true }          the promises of `later` content settle
  "intro" (default true) is the intro option of `mount`; "restore" (default false, the
  reference) is the implementation-defined value of IntrosEnabled after a nested `mount`.
  Output: { "ops": [op, ...], "logs": [[label, time, entry], ...], "dues": [[run, label, time,
    cp, flush], ...], "runs": [[label, intro, reverses, anim, cfg, global, in, out], ...],
    "reuses": [[label, time], ...], "unfixed": [label, ...] } where each op is the step
    with the observation after it: "present", "inert", "styled" (elements with styles of a
    transition), "fixed" (fixed items of animated each blocks), "failed" (the boundary shows its
    `failed` snippet), "frozen" (variables of blocks inside content being removed) and "waiting"
    (elements of finished each items that wait for their outro group); a run gives the index of
    its configuration and the [[Global]], [[Intro]] and [[Outro]] of the directive of its manager
    (false for an animation); a label is "e<id>" followed by "-<key>" for each enclosing each
    item, key block and `<svelte:element>` tag; an entry is ["call", f, par, direction] (par is
    null when the directive has no parameters), ["deferred", "in"|"out"], an event name,
    ["tick", p], ["anim", fromTop, toTop] or ["teardown", val]. Times and progress values are
    exact rationals "num/den" (or an integer).
-/
import SvelteCore.Command
import SvelteRender.MotionUnits
import SvelteRender.MotionCommand

namespace SvelteRender
namespace MotionU
namespace Cmd

open Lean
open SvelteRender.Motion.Cmd (ratJ getNat getBoolD getCfg)

/-- A value (sec-annex-d-render-motion-units-executable). -/
def getVal (j : Json) : Except String Val := do
  (← j.getArr?).toList.mapM getNat

/-- An optional natural number field. -/
def getNatO (j : Json) (k : String) : Except String (Option Nat) :=
  match j.getObjVal? k with
  | .ok v => do return some (← getNat v)
  | .error _ => return none

/-- A transition directive of the input (sec-transition-directive-static-semantics). -/
def getDir (j : Json) : Except String UDir := do
  return { isIn := getBoolD j "in", isOut := getBoolD j "out", global := getBoolD j "global",
           fnVar := ← getNat (← j.getObjVal? "fn"), parVar := ← getNatO j "par" }

/-- A transition function of the input (sec-transition-functions). -/
def getFn (j : Json) : Except String UFn := do
  let cfgs ← match j.getObjValAs? (Array Json) "cfgs" with
    | .ok a => a.toList.mapM getNat
    | .error _ => pure [0]
  return { throws := getBoolD j "throws", deferred := getBoolD j "deferred", cfgs }

/-- A node of the input template, nested at most `fuel` levels deep. -/
def getNode : Nat → Json → Except String UNode
  | 0, _ => throw "template nested too deeply"
  | fuel + 1, j => do
  let list (k : String) : Except String (List UNode) := match j.getObjValAs? (Array Json) k with
    | .ok a => a.toList.mapM (getNode fuel)
    | .error _ => pure []
  let dirs : Except String (List UDir) := match j.getObjValAs? (Array Json) "dirs" with
    | .ok a => a.toList.mapM getDir
    | .error _ => pure []
  if let .ok id := j.getObjVal? "el" then
    return .el (← getNat id) (← dirs) (← getNatO j "anim") (← getNatO j "td") (← list "kids")
  if let .ok id := j.getObjVal? "if" then
    return .ifb (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "kids")
  if let .ok id := j.getObjVal? "key" then
    return .keyb (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "kids")
  if let .ok id := j.getObjVal? "each" then
    return .each (← getNat id) (← getNat (← j.getObjVal? "var")) (← list "body")
  if let .ok id := j.getObjVal? "dyn" then
    return .dyn (← getNat id) (← getNat (← j.getObjVal? "var")) (← dirs) (← getNatO j "td")
      (← list "kids")
  if let .ok _ := j.getObjVal? "later" then return .later (← list "later")
  if let .ok _ := j.getObjVal? "nested" then return .nested
  throw "unknown node"

/-- The label of an element instance: its template id and the keys of the enclosing items. -/
def label (S : UState Rat) (iid : Nat) : String :=
  let (id, path, _) := infoOf S iid
  path.foldl (fun s k => s ++ "-" ++ toString k) ("e" ++ toString id)

mutual
/-- The variables of the blocks nested in content that is being removed, which the model does not
    update (for the generator of tests). -/
def frozenL (S : UState Rat) (inL : Bool) : List UNode → List INode → List Nat
  | [], _ => []
  | .el _ _ _ _ kidsT :: restT, .el _ _ kids :: rest => frozenL S inL kidsT kids ++ frozenL S inL restT rest
  | .ifb _ v kidsT :: restT, .slot _ us :: rest => frozenU S inL v kidsT us ++ frozenL S inL restT rest
  | .keyb _ v kidsT :: restT, .slot _ us :: rest => frozenU S inL v kidsT us ++ frozenL S inL restT rest
  | .each _ v kidsT :: restT, .slot _ us :: rest => frozenU S inL v kidsT us ++ frozenL S inL restT rest
  | .later kidsT :: restT, .slot _ us :: rest =>
    us.foldl (fun acc u => acc ++ frozenL S (inL || u.st != .on) kidsT u.kids) [] ++ frozenL S inL restT rest
  | .dyn _ v _ _ kidsT :: restT, .slot _ us :: rest =>
    (if inL then [v] else []) ++
    us.foldl (fun acc u => acc ++ match u.kids with
      | [.el _ _ ks] => frozenL S (inL || u.st != .on) kidsT ks
      | _ => []) [] ++ frozenL S inL restT rest
  | _ :: restT, _ :: rest => frozenL S inL restT rest
  | _ :: _, [] => []
/-- The frozen variables of a block and of its units. -/
def frozenU (S : UState Rat) (inL : Bool) (v : Nat) (kidsT : List UNode) (us : List IUnit) : List Nat :=
  (if inL then [v] else []) ++ us.foldl (fun acc u => acc ++ frozenL S (inL || u.st != .on) kidsT u.kids) []
end

mutual
/-- The element instances of content. -/
def elsL : List INode → List Nat
  | [] => []
  | .el iid _ kids :: rest => iid :: elsL kids ++ elsL rest
  | .slot _ us :: rest => elsU us ++ elsL rest
/-- The element instances of units. -/
def elsU : List IUnit → List Nat
  | [] => []
  | .mk _ _ _ kids :: rest => elsL kids ++ elsU rest
end

mutual
/-- The element instances of the items of each blocks that are finished but stay in the document
    because another item of their outro group is not finished (transition.outro.each-group; for
    the citations of the generator of tests). -/
def waitingL (S : UState Rat) : List INode → List Nat
  | [] => []
  | .el _ _ kids :: rest => waitingL S kids ++ waitingL S rest
  | .slot _ us :: rest => waitingU S us ++ waitingL S rest
/-- The waiting items among units. -/
def waitingU (S : UState Rat) : List IUnit → List Nat
  | [] => []
  | .mk k st g kids :: rest =>
    (if g.isSome && unitDone S (.mk k st g kids) then elsL kids else waitingL S kids) ++ waitingU S rest
end

/-- The observation after a step (sec-annex-d-render-motion-units-executable). -/
def obs (C : UCtx Rat) (S : UState Rat) : List (String × Json) :=
  let ls (l : List Nat) : Json :=
    Json.arr (((l.map (label S)).mergeSort (fun a b => decide (a ≤ b))).map Json.str).toArray
  [("present", ls S.els), ("inert", ls S.inert), ("styled", ls (styledEls S)),
   ("fixed", ls S.fixed), ("failed", Json.bool S.failed),
   ("frozen", toJson (frozenL S false C.prog S.tree)), ("waiting", ls (waitingL S S.tree))]

/-- Animation frames at every due time up to `T`, then at `T` (at most `fuel` frames). -/
def untilT (C : UCtx Rat) (T : Rat) : Nat → UState Rat → List Json → UState Rat × List Json
  | 0, S, acc => (S, acc)
  | fuel + 1, S, acc =>
    match nextDue S T with
    | some (_, d) =>
      if S.now < d && d < T then
        let S := frame C S d
        untilT C T fuel S (acc ++ [Json.mkObj (("tick", ratJ d) :: obs C S)])
      else
        let S := frame C S T
        (S, acc ++ [Json.mkObj (("tick", ratJ T) :: obs C S)])
    | none =>
      let S := frame C S T
      (S, acc ++ [Json.mkObj (("tick", ratJ T) :: obs C S)])

/-- A log entry as JSON. -/
def entryJ : ULog Rat → Json
  | .call f p i o => Json.arr #[Json.str "call", toJson f, toJson p,
      Json.str (if i && o then "both" else if i then "in" else "out")]
  | .deferred i => Json.arr #[Json.str "deferred", Json.str (if i then "in" else "out")]
  | .event n => Json.str n
  | .tick p => Json.arr #[Json.str "tick", ratJ p]
  | .anim a b => Json.arr #[Json.str "anim", toJson a, toJson b]
  | .teardown v => Json.arr #[Json.str "teardown", toJson v]

/-- The writes of a step. -/
def getWrites (a : Array Json) : Except String (List (Nat × Val)) :=
  a.toList.mapM (fun w => do
    let v ← getNat (← w.getArrVal? 0)
    let x ← getVal (← w.getArrVal? 1)
    return (v, x))

/-- The subcommand `motion-units` (sec-annex-d-render-motion-units-executable). -/
def unitsCmd (j : Json) : Except String Json := do
  let prog ← (← j.getObjValAs? (Array Json) "prog").toList.mapM (getNode 64)
  let cfgs ← (← j.getObjValAs? (Array Json) "cfgs").toList.mapM getCfg
  let fns ← match j.getObjValAs? (Array Json) "fns" with
    | .ok a => a.toList.mapM getFn
    | .error _ => pure []
  let env ← match j.getObjValAs? (Array Json) "env" with
    | .ok a => getWrites a
    | .error _ => pure []
  let intro := match j.getObjValAs? Bool "intro" with | .ok b => b | .error _ => true
  let steps ← j.getObjValAs? (Array Json) "steps"
  let C : UCtx Rat := { prog, cfgs, fns, restoreAfterNested := getBoolD j "restore" }
  let mut S := mount C env intro
  let mut ops : List Json := [Json.mkObj (("mount", Json.bool true) :: obs C S)]
  let mut flushDues : List Nat := List.range S.dues.length
  for st in steps do
    if let .ok a := st.getObjValAs? (Array Json) "set" then
      let ws ← getWrites a
      let n0 := S.dues.length
      S := flush C S ws
      flushDues := flushDues ++ (List.range (S.dues.length - n0)).map (· + n0)
      ops := ops ++ [Json.mkObj (("set", toJson (ws.map (fun (v, x) => (v, x)))) :: obs C S)]
    else if let .ok _ := st.getObjVal? "resolve" then
      let n0 := S.dues.length
      S := resolve C S
      flushDues := flushDues ++ (List.range (S.dues.length - n0)).map (· + n0)
      ops := ops ++ [Json.mkObj (("resolve", Json.bool true) :: obs C S)]
    else
      let T ← SvelteStdlib.Cmd.getRat (← st.getObjVal? "until")
      if T < S.now then throw "time goes backwards"
      let (S', acc) := untilT C T 1000 S []
      S := S'
      ops := ops ++ acc
  let logs := S.log.map (fun (el, t, e) => Json.arr #[Json.str (label S el), ratJ t, entryJ e])
  let dues := (List.range S.dues.length).zip S.dues |>.map (fun (i, (r, t, cp)) =>
    Json.arr #[toJson r, Json.str (match S.run? r with
    | some x => label S x.el | none => ""), ratJ t, Json.bool cp, Json.bool (flushDues.contains i)])
  let runs := S.runs.map (fun x => Json.arr #[Json.str (label S x.el), Json.bool x.intro,
    Json.bool (match x.cp with
      | some c => match S.run? c with
        | some y => match y.phase with | .fin => false | _ => true
        | none => false
      | none => false), Json.bool x.mgr.isNone, toJson x.cfg,
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.global | none => false),
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.isIn | none => false),
    Json.bool (match x.mgr.bind S.mgr? with | some y => y.dir.isOut | none => false)])
  let starts := S.starts.map (fun (el, t) => Json.arr #[Json.str (label S el), ratJ t])
  let reuses := S.reuses.map (fun (el, t) => Json.arr #[Json.str (label S el), ratJ t])
  let unfixed := S.unfixed.map (fun el => Json.str (label S el))
  return Json.mkObj [("ops", Json.arr ops.toArray), ("logs", Json.arr logs.toArray),
    ("dues", Json.arr dues.toArray), ("runs", Json.arr runs.toArray),
    ("reuses", Json.arr reuses.toArray), ("starts", Json.arr starts.toArray), ("unfixed", Json.arr unfixed.toArray)]

/-- The subcommand `motion-units` (sec-annex-d-render-motion-units). -/
def unitsCommand : SvelteCore.Command :=
  { name := "motion-units",
    summary := "run transitions and animations of #if, #each, #key and svelte:element units on a fake clock",
    run := unitsCmd }

end Cmd
end MotionU
end SvelteRender
