/-
  Annex D.12 (SvelteElements), package "19-custom-elements-05": the subcommand
  `elements-pkg-19-custom-elements-05`, which runs `runE` of `Pkg19CustomElements05.lean` (mode
  `instance`) and `runDoc` and `emit` of `Pkg19CustomElements05Events.lean` (mode `events`) step by step
  on the concrete values of `Pkg19CustomElements03Command.lean`. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-05` compare the results with the reference.
-/
import SvelteElements.Pkg19CustomElements05
import SvelteElements.Pkg19CustomElements05Events
import SvelteElements.Pkg19CustomElements05Fallback
import SvelteElements.Pkg19CustomElements03Command

namespace SvelteElements.Pkg19CustomElements05

open Lean SvelteElements SvelteElements.CE SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03

/-- A value of the input (`Val.ofCode`). -/
def valField (j : Json) (k : String) : Except String TVal := do
  return ⟨← Val.ofCode (← j.getObjValAs? String k), false⟩

/-- The oracle of a scenario: `oracleOf`; for props that are a state proxy, the sources of the props
    record have StrictEquals (sec-createstateproxy) instead of SafeEquals. -/
def oracleE (P : PComp TVal) (stateful : Bool) : Oracle TVal :=
  let O := oracleOf P
  if stateful then { O with safeEq := (oracleT oracleA).sameValue } else O

/-- Parse a component. -/
def parseComp (j : Json) : Except String (EComp TVal) := do
  let config ← (arrField j "config").mapM fun c => do
    let ty ← match ← optStr c "type" with
      | some t => (parseType t).map some
      | none => pure none
    return ({ name := ← c.getObjValAs? String "name", attr := ← optStr c "attribute",
              reflect := optBool c "reflect", type := ty } : ConfigProp)
  let declared ← (arrField j "declared").mapM fun d => do
    let fb ← match ← optStr d "fallback" with
      | some code => (Val.ofCode code).map some
      | none => pure none
    return (← d.getObjValAs? String "name", fb, optBool d "bindable")
  let bools ← (arrField j "boolBindings").mapM fun b => b.getStr?
  let effects ← (arrField j "effects").mapM fun e => do
    return ({ reads := ← (arrField e "reads").mapM fun b => b.getStr?, eager := optBool e "eager" } : Eff)
  let exports ← (arrField j "exports").mapM fun e => do
    let name ← e.getObjValAs? String "name"
    match ← optStr e "prop" with
    | some p => return (name, (.prop p : Export TVal))
    | none =>
      let v ← valField e "init"
      return (name, .var (fun _ => v) (optBool e "settable"))
  return { defs := propsDefinition config (declared.map (·.1)) (fun n => bools.contains n)
           declared := declared.map (·.1)
           fallback := fun n => ((declared.find? (·.1 == n)).bind (·.2.1)).map (⟨·, false⟩)
           low := lower, runes := !optBool j "legacy"
           bindable := (declared.filter (·.2.2)).map (·.1)
           proxy := proxyT
           effects, exports, custom := !optBool j "ordinary", accessorsOption := optBool j "accessors" }

/-- A step of a scenario: a step of a program, `settle`, which lets every pending microtask run, or a
    change of the value of one fallback expression (`changeFallbacks`). -/
inductive Step where
  | prog (s : EStep TVal)
  | settle
  | fallback (name : String) (v : TVal)

/-- Parse a step. -/
def parseEStep (j : Json) : Except String Step := do
  let name := j.getObjValAs? String "name"
  match ← j.getObjValAs? String "op" with
  | "setAttr" => return .prog (.attr (← name) (some (← j.getObjValAs? String "value")))
  | "removeAttr" => return .prog (.attr (← name) none)
  | "elem" => return .prog (.elem (← name) (← valField j "value"))
  | "obj" => return .prog (.obj (← name) (← valField j "value"))
  | "assign" => return .prog (.assign (← name) (← valField j "value"))
  | "export" => return .prog (.export (← name) (← valField j "value"))
  | "record" => return .prog (.record (← name) (← valField j "value"))
  | "connect" => return .prog .connect
  | "disconnect" => return .prog .disconnect
  | "micro" => return .prog .micro
  | "flush" => return .prog .flush
  | "settle" => return .settle
  | "fallback" => return .fallback (← name) (← valField j "value")
  | o => throw s!"unknown step {o}"

/-- Run every pending microtask, one at a time. -/
def settleE (K : EComp TVal) (O : Oracle TVal) : Nat → ESt TVal → Except TVal (ESt TVal)
  | 0, z => pure z
  | k + 1, z => if z.x.h.queue.isEmpty then pure z else do settleE K O k (← runE K O z [.micro])

/-- What a test observes after a step: what `read` gives for the names `names` (a read of the derived
    of a declared prop is part of the program), what the DOM of the instance shows for the declared
    props (null without an instance), and the runs of the effects since `seen`, each with the number of
    the effect and the values that it saw. -/
def observeE (K : EComp TVal) (O : Oracle TVal) (read : ESt TVal → String → TVal) (names : List String)
    (seen : Nat) (z : ESt TVal) : Json × ESt TVal :=
  let runs := (z.log.take (z.log.length - seen)).reverse
  let (vals, z') := names.foldl (fun (acc : List Json × ESt TVal) n =>
    (acc.1 ++ [pair n (read acc.2 n).val.show],
      if K.isDeclared n then readE K O acc.2 n else acc.2)) ([], z)
  (Json.mkObj
    [("values", Json.arr vals.toArray),
     ("shown", match z.x.h.inst with
        | none => Json.null
        | some i => Json.arr (K.declared.map fun n =>
            pair n ((getAttr n i.shown).getD ⟨.undef, false⟩).val.show).toArray),
     ("attrs", Json.arr ((sortPairs z.x.h.attrs).map fun (k, v) => pair k v).toArray),
     ("runs", Json.arr (runs.map fun r => Json.mkObj [("effect", Json.num r.eff),
        ("saw", Json.arr (r.saw.map fun (d, _, v) => pair d v.val.show).toArray)]).toArray)], z')

/-- The run of a scenario, observed after each step; `read` for the component at that time. -/
def runScenarioE (O : Oracle TVal) (read : EComp TVal → ESt TVal → String → TVal)
    (names : List String) : EComp TVal → ESt TVal → List Step → List Json
  | _, _, [] => []
  | K, z, s :: rest =>
    let r := match s with
      | .prog s => (runE K O z [s]).map (K, ·)
      | .settle => (settleE K O (2 * z.x.h.queue.length + 2) z).map (K, ·)
      | .fallback n v =>
        let g := fun m => if m = n then v else (K.fallback m).getD O.undefined
        .ok (K.withFallbacks O g, changeFallbacks K O g z)
    match r with
    | .ok (K, y) =>
      let (o, z') := observeE K O (read K) names z.log.length y
      o :: runScenarioE O read names K z' rest
    | .error e => [Json.mkObj [("error", Json.str ("exception " ++ e.val.show))]]

/-- The own properties of an object: name, whether it has a getter and a setter, `enumerable`. -/
def objJson (o : Obj) : Json :=
  Json.arr ((sortPairs o).map fun (n, d) => Json.arr #[Json.str n, Json.bool d.get.isSome,
    Json.bool d.set.isSome, Json.bool d.enumerable]).toArray

/-- The mode `instance`: a host (without `mount`), whose properties are read, or a mounted instance,
    whose object is read. -/
def runInstance (j : Json) : Except String Json := do
  let K ← parseComp j
  let steps ← (arrField j "steps").mapM parseEStep
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  let out (l : List Json) := Json.mkObj
    [("object", objJson (returned K)), ("prototype", objJson (proto K)), ("steps", Json.arr l.toArray)]
  match j.getObjVal? "mount" with
  | .ok m =>
    let stateful := optBool m "stateful"
    let O := oracleE K.toPComp stateful
    let props ← (arrField m "props").mapM fun p => do
      return (← p.getObjValAs? String "name", ← valField p "value")
    match mountE K.bare O stateful props with
    | .error e => return Json.mkObj [("error", Json.str ("exception " ++ e.val.show))]
    | .ok z =>
      let (o, z') := observeE K.bare O (getObj K.bare O) names 0 z
      return out (o :: runScenarioE O (getObj · O) names K.bare z' steps)
  | .error _ =>
    let O := oracleE K.toPComp false
    return out (runScenarioE O (elemGet · O) names K ESt.new steps)

/-- A step of the mode `events`. -/
inductive DocStep where
  | op (o : DocOp)
  | emit (e : Emission TVal)

/-- Parse a step of the mode `events`. -/
def parseDocStep (j : Json) : Except String DocStep := do
  let n ← j.getObjValAs? Nat "node"
  match ← j.getObjValAs? String "op" with
  | "add" => return .op (.add n (← j.getObjValAs? String "type") (← j.getObjValAs? Nat "listener"))
  | "remove" => return .op (.remove n (← j.getObjValAs? String "type") (← j.getObjValAs? Nat "listener"))
  | "create" => return .op (.create n)
  | "destroy" => return .op (.destroy n)
  | "component" => return .emit (.component n (← j.getObjValAs? String "type") (← valField j "detail"))
  | "dom" => return .emit (.dom n (← j.getObjValAs? String "type") (← valField j "detail") (optBool j "bubbles"))
  | o => throw s!"unknown step {o}"

/-- The mode `events`: the calls of each emission. -/
def runEvents (j : Json) : Except String Json := do
  let nodes ← (arrField j "nodes").mapM fun n => do
    return (optBool n "host", ← (arrField n "path").mapM fun p => p.getNat?)
  let T : Tree := { isHost := fun n => (nodes[n]?).any (·.1), path := fun n => (nodes[n]?).elim [] (·.2) }
  let O := oracleT oracleA
  let steps ← (arrField j "steps").mapM parseDocStep
  let (_, out) := steps.foldl (fun (acc : Doc × List Json) s => match s with
    | .op o => (runDoc T acc.1 [o], acc.2 ++ [Json.null])
    | .emit e => (acc.1, acc.2 ++ [Json.arr ((emit O T acc.1 e).map fun c =>
        Json.mkObj [("node", Json.num c.node), ("listener", Json.num c.listener),
          ("custom", Json.bool c.event.custom), ("type", Json.str c.event.type),
          ("detail", Json.str c.event.detail.val.show), ("bubbles", Json.bool c.event.bubbles),
          ("cancelable", Json.bool c.event.cancelable)]).toArray])) (Doc.new, [])
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-- The JSON front end (sec-annex-d-elements-executable). -/
def runPkg (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "mode" with
  | "instance" => runInstance j
  | "events" => runEvents j
  | m => throw s!"unknown mode {m}"

/-- The subcommand `elements-pkg-19-custom-elements-05` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-05"
  summary := "the object of an instance of a custom element component, its accessors, effects and exports, and component events in a document (SvelteElements/Pkg19CustomElements05.lean, Pkg19CustomElements05Events.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements05
