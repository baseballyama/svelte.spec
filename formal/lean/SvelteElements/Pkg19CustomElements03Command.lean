/-
  Annex D.12 (SvelteElements), package "19-custom-elements-03": the subcommand
  `elements-pkg-19-custom-elements-03`, which runs `runP` of `Pkg19CustomElements03.lean` step by
  step on the concrete values of `Concrete.lean`. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-03` compare its results with the reference.
-/
import SvelteElements.Pkg19CustomElements03
import SvelteElements.Command

namespace SvelteElements.Pkg19CustomElements03

open Lean SvelteElements SvelteElements.CE SvelteElements.Concrete SvelteElements.Cmd

/-- JSON.parse for the values of `Concrete.jsonParse` and arrays of them, without a comma or a
    bracket in a String (sec-annex-d-elements-executable). -/
def jsonParseA (s : String) : Except Val Val :=
  let cs := ((s.toList.dropWhile isWs).reverse.dropWhile isWs).reverse
  if cs.head? == some '[' && cs.getLast? == some ']' && cs.length ≥ 2 then
    let inner := (cs.drop 1).dropLast
    if inner.all isWs then .ok (.arr [])
    else ((String.ofList inner).splitOn ",").mapM Concrete.jsonParse |>.map Val.arr
  else Concrete.jsonParse s

/-- The concrete oracle with arrays (sec-annex-d-elements-executable). -/
def oracleA : Oracle Val := { oracle with jsonParse := jsonParseA }

/-- A value of the executable with a mark for the state proxy that MaybeProxy gives for an array
    (sec-propvalue). A state proxy is another object than its source. -/
structure TVal where
  val : Val
  proxied : Bool := false

/-- An oracle on marked values: every operation looks at the value only
    (sec-annex-d-elements-executable). -/
def oracleT (O : Oracle Val) : Oracle TVal where
  undefined := ⟨O.undefined, false⟩
  null := ⟨O.null, false⟩
  bool b := ⟨O.bool b, false⟩
  str s := ⟨O.str s, false⟩
  asBool v := O.asBool v.val
  isUndefined v := O.isUndefined v.val
  isNullish v := O.isNullish v.val
  toNumber s := ⟨O.toNumber s, false⟩
  toString v := match O.toString v.val with | .ok s => .ok s | .error e => .error ⟨e, false⟩
  jsonParse s := match O.jsonParse s with | .ok v => .ok ⟨v, false⟩ | .error e => .error ⟨e, false⟩
  jsonStringify v := match O.jsonStringify v.val with | .ok s => .ok s | .error e => .error ⟨e, false⟩
  sameValue a b := O.sameValue a.val b.val
  safeEq a b := O.safeEq a.val b.val

/-- MaybeProxy (sec-propvalue): an array becomes a state proxy. -/
def proxyT (v : TVal) : TVal := match v.val with | .arr _ => { v with proxied := true } | _ => v

/-- The oracle for a component: `sameValue` is the equality of the derived of a prop, StrictEquals in
    runes mode and SafeEquals in legacy mode (sec-createlegacyprop step 6). -/
def oracleOf (P : PComp TVal) : Oracle TVal :=
  oracleT (if P.runes then oracleA else { oracleA with sameValue := safeEq })

/-- String.prototype.toLowerCase as the input gives it: a table for the names of the component, the
    ASCII lowercasing for other Strings (sec-createcustomelementclass step 2). -/
def lowOf (table : List (String × String)) (s : String) : String :=
  (table.lookup s).getD (lower s)

/-- Parse a step (sec-annex-d-elements-executable). `move` is a disconnection followed by a
    connection (ce.lifecycle.move). -/
def parsePStep (j : Json) : Except String (List (PStep TVal)) := do
  let op ← j.getObjValAs? String "op"
  let val := do return (⟨← Val.ofCode (← j.getObjValAs? String "value"), false⟩ : TVal)
  match op with
  | "setAttr" =>
    return [.attr (← j.getObjValAs? String "name") (some (← j.getObjValAs? String "value"))]
  | "removeAttr" => return [.attr (← j.getObjValAs? String "name") none]
  | "setProp" => return [.setProp (← j.getObjValAs? String "name") (← val)]
  | "assign" => return [.assign (← j.getObjValAs? String "name") (← val)]
  | "connect" => return [.connect]
  | "disconnect" => return [.disconnect]
  | "move" => return [.disconnect, .connect]
  | "settle" => return [.settle]
  | "flush" => return [.flush]
  | o => throw s!"unknown step {o}"

/-- What a test observes after a step (sec-annex-d-elements-tests): the attributes, the DOM of the
    instance, and the properties `names`, whose reads (`PStep.read`) are part of the program. -/
def observeP (P : PComp TVal) (x : PHost TVal) (names : List String) :
    Except TVal (Json × PHost TVal) := do
  let content : Json := match x.h.inst with
    | none => Json.null
    | some i => Json.mkObj
      [("gen", Json.num i.gen),
       ("values", Json.arr (P.declared.map fun n =>
          pair n ((getAttr n i.shown).getD ⟨.undef, false⟩).val.show).toArray),
       ("rest", Json.arr ((sortPairs (i.shown.filter fun (k, _) => !P.isDeclared k)).map
          fun (k, v) => pair k v.val.show).toArray)]
  let (props, x') ← names.foldlM (fun (acc : List Json × PHost TVal) n => do
    let y ← runP P (oracleOf P) acc.2 [.read n]
    pure (acc.1 ++ [pair n (getPropP P (oracleOf P) acc.2 n).val.show], y)) ([], x)
  pure (Json.mkObj
    [("attrs", Json.arr ((sortPairs x.h.attrs).map fun (k, v) => pair k v).toArray),
     ("content", content),
     ("bound", Json.arr (if x.h.inst.isSome then x.bound.map Json.str else []).toArray),
     ("props", Json.arr props.toArray),
     ("proxied", Json.arr ((names.filter fun n => (getPropP P (oracleOf P) x n).proxied).map
        Json.str).toArray)], x')

/-- The run of a scenario: the program `runP` of the steps, observed after each step. -/
def runScenario (P : PComp TVal) (names : List String) :
    PHost TVal → List (List (PStep TVal)) → List Json
  | _, [] => []
  | x, ss :: rest =>
    match (do observeP P (← runP P (oracleOf P) x ss) names) with
    | .ok (o, x') => o :: runScenario P names x' rest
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
  let table ← (arrField j "lower").mapM fun p => match p with
    | .arr #[.str a, .str b] => return (a, b)
    | _ => throw "bad lower entry"
  let defs := propsDefinition config (declared.map (·.1)) (fun n => bools.contains n)
  let P : PComp TVal :=
    { defs, declared := declared.map (·.1),
      fallback := fun n => ((declared.find? (·.1 == n)).bind (·.2.1)).map (⟨·, false⟩),
      low := lowOf table, runes := !optBool j "legacy",
      bindable := (declared.filter (·.2.2)).map (·.1),
      proxy := proxyT }
  let steps ← (arrField j "steps").mapM parsePStep
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  return Json.mkObj
    [("definition", Json.arr (defs.map defJson).toArray),
     ("observedAttributes", Json.arr ((observedL P.low defs).map Json.str).toArray),
     ("steps", Json.arr (runScenario P names PHost.new steps).toArray)]

/-- The subcommand `elements-pkg-19-custom-elements-03` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-03"
  summary := "props definition, attribute names, conversions and props record of a custom element host (SvelteElements/Pkg19CustomElements03.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements03
