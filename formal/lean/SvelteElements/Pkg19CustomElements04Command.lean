/-
  Annex D.12 (SvelteElements), package "19-custom-elements-04": the subcommand
  `elements-pkg-19-custom-elements-04`, which runs `runL` of `Pkg19CustomElements04.lean` step by
  step on the concrete values of `Pkg19CustomElements03Command.lean`. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-04` compare its results with the reference.
-/
import SvelteElements.Pkg19CustomElements04
import SvelteElements.Pkg19CustomElements03Command

namespace SvelteElements.Pkg19CustomElements04

open Lean SvelteElements SvelteElements.CE SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03

/-- A step of a scenario (sec-annex-d-elements-executable): steps of a program; a property set before
    the element is upgraded; or the first pending microtask alone, which is the creation in full
    (`createL`), with a slot snippet or without, when it is one. -/
inductive XStep where
  | prog (ss : List (LStep TVal))
  | own (name : String) (v : TVal)
  | create (snip : Option TVal)

/-- The slot snippet of the executable, which has no functions: the generator reads this String as a
    function (sec-annex-d-elements-tests). -/
def snippet : TVal := ⟨.str "<slot>", false⟩

/-- ToBoolean (ECMA-262). -/
def truthyT (v : TVal) : Bool :=
  match v.val with
  | .undef | .null | .nan => false
  | .bool b => b
  | .int n => n != 0
  | .str s => s != ""
  | .arr _ => true

/-- Parse a step (sec-annex-d-elements-executable). -/
def parseXStep (j : Json) : Except String XStep := do
  match ← j.getObjValAs? String "op" with
  | "create" => return .create (if optBool j "slot" then some snippet else none)
  | "own" =>
    let v ← Val.ofCode (← j.getObjValAs? String "value")
    return .own (← j.getObjValAs? String "name") ⟨v, false⟩
  | _ => return .prog ((← parsePStep j).map .op)

/-- Run a step of a scenario (sec-annex-d-elements-executable). -/
def runX (P : PComp TVal) (z : LHost TVal) : XStep → Except TVal (LHost TVal)
  | .prog ss => runL P (oracleOf P) z ss
  | .own n v => pure ({ z.1 with h := { z.1.h with own := setAttr n v z.1.h.own } }, z.2)
  | .create snip =>
    match z.1.h.queue with
    | .create :: ts =>
      createL P (oracleOf P) truthyT snip ({ z.1 with h := { z.1.h with queue := ts } }, z.2)
    | _ => runL P (oracleOf P) z [.micro]

/-- What a test observes after a step (sec-annex-d-elements-tests): the attributes, the DOM of the
    instance, and the properties `names` as ce.prop.get requires them of the log (`required`).
    The reads are part of the program. -/
def observeL (P : PComp TVal) (z : LHost TVal) (names : List String) :
    Except TVal (Json × LHost TVal) := do
  let content : Json := match z.1.h.inst with
    | none => Json.null
    | some i => Json.mkObj
      [("gen", Json.num i.gen),
       ("values", Json.arr (P.declared.map fun n =>
          pair n ((getAttr n i.shown).getD ⟨.undef, false⟩).val.show).toArray),
       ("rest", Json.arr ((sortPairs (i.shown.filter fun (k, _) => !P.isDeclared k)).map
          fun (k, v) => pair k v.val.show).toArray)]
  let (props, z') ← names.foldlM (fun (acc : List Json × LHost TVal) n => do
    let y ← runL P (oracleOf P) acc.2 [.op (.read n)]
    pure (acc.1 ++ [pair n (required P (oracleOf P) acc.2 n).val.show], y)) ([], z)
  pure (Json.mkObj
    [("attrs", Json.arr ((sortPairs z.1.h.attrs).map fun (k, v) => pair k v).toArray),
     ("content", content),
     ("props", Json.arr props.toArray)], z')

/-- The run of a scenario: the program `runL` of the steps, observed after each step. -/
def runScenarioL (P : PComp TVal) (names : List String) :
    LHost TVal → List XStep → List Json
  | _, [] => []
  | z, ss :: rest =>
    match (do observeL P (← runX P z ss) names) with
    | .ok (o, z') => o :: runScenarioL P names z' rest
    | .error e => [Json.mkObj [("error", Json.str ("exception " ++ e.val.show))]]

/-- The JSON front end (sec-annex-d-elements-executable). -/
def runPkg (j : Json) : Except String Json := do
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
  let defs := propsDefinition config (declared.map (·.1)) (fun n => bools.contains n)
  let P : PComp TVal :=
    { defs, declared := declared.map (·.1),
      fallback := fun n => ((declared.find? (·.1 == n)).bind (·.2.1)).map (⟨·, false⟩),
      low := lower, runes := !optBool j "legacy",
      bindable := (declared.filter (·.2.2)).map (·.1),
      proxy := proxyT }
  let steps ← (arrField j "steps").mapM parseXStep
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  return Json.mkObj
    [("definition", Json.arr (defs.map defJson).toArray),
     ("steps", Json.arr (runScenarioL P names (PHost.new, []) steps).toArray)]

/-- The subcommand `elements-pkg-19-custom-elements-04` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-04"
  summary := "runs of a custom element host: properties, attribute changes, reflection, reconnection (SvelteElements/Pkg19CustomElements04.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements04
