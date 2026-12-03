/-
  Annex D.12 (SvelteElements): the subcommand `elements` of `svelte-model`
  (sec-annex-d-core-executable).

  Input, one of:

    { "mode": "host",
      "config": [{ "name": "a", "attribute": "x" | null, "reflect": true, "type": "Number" | null }],
      "declared": [{ "name": "a", "fallback": <value code> | null }],
      "boolBindings": ["a"],             -- names bound to a Boolean literal (step 2.c)
      "steps": [{ "op": "setAttr", "name": "a", "value": "1" } | { "op": "removeAttr", "name": "a" }
               | { "op": "setProp", "name": "a", "value": <value code> } | { "op": "connect" }
               | { "op": "disconnect" } | { "op": "move" } | { "op": "settle" } | { "op": "flush" }],
      "observe": ["a", "zz"] }

    { "mode": "tree", "template": [<template node>], "steps": [[["x", <value code>], ...], ...] }

  Value codes are those of `Val.ofCode`. Output, for `host`: the props definition, the observed
  attributes and, after each step, the attributes of the element (sorted), the content of the
  instance (null without one; otherwise its generation, the shown values of the declared props
  and of the other props), and the values of the observed properties; for `tree`: for each step,
  the serialization of the visible tree as the custom renderer and as the DOM hold it.
  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-executable).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.Concrete

namespace SvelteElements.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.Concrete

/-- An optional String field (sec-annex-d-elements-executable). -/
def optStr (j : Json) (k : String) : Except String (Option String) :=
  match j.getObjVal? k with
  | .ok .null => .ok none
  | .ok v => v.getStr?.map some
  | .error _ => .ok none

/-- An optional Boolean field, false when absent (sec-annex-d-elements-executable). -/
def optBool (j : Json) (k : String) : Bool :=
  match j.getObjVal? k with
  | .ok (.bool b) => b
  | _ => false

/-- An array field, empty when absent (sec-annex-d-elements-executable). -/
def arrField (j : Json) (k : String) : List Json :=
  match j.getObjVal? k with
  | .ok (.arr a) => a.toList
  | _ => []

/-- The `type` of a prop configuration (sec-props-definition). -/
def parseType : String → Except String PType
  | "String" => .ok .string
  | "Number" => .ok .number
  | "Boolean" => .ok .boolean
  | "Array" => .ok .array
  | "Object" => .ok .object
  | t => .error s!"unknown prop type {t}"

/-- A step of a host scenario (sec-annex-d-elements-executable). -/
inductive Step where
  | setAttr (name value : String)
  | removeAttr (name : String)
  | setProp (name : String) (v : Val)
  | connect
  | disconnect
  | move
  | settle
  | flush

/-- Parse a step (sec-annex-d-elements-executable). -/
def parseStep (j : Json) : Except String Step := do
  let op ← j.getObjValAs? String "op"
  match op with
  | "setAttr" => return .setAttr (← j.getObjValAs? String "name") (← j.getObjValAs? String "value")
  | "removeAttr" => return .removeAttr (← j.getObjValAs? String "name")
  | "setProp" => return .setProp (← j.getObjValAs? String "name") (← Val.ofCode (← j.getObjValAs? String "value"))
  | "connect" => return .connect
  | "disconnect" => return .disconnect
  | "move" => return .move
  | "settle" => return .settle
  | "flush" => return .flush
  | o => throw s!"unknown step {o}"

/-- Run a step (sec-annex-d-elements-hosts). `move` is a disconnection followed by a connection
    in the same task (ce.lifecycle.move). -/
def runStep (C : Comp Val) (h : Host Val) : Step → Except Val (Host Val)
  | .setAttr n s => setAttribute C oracle h n s
  | .removeAttr n => removeAttribute C oracle h n
  | .setProp n v => setProp C oracle h n v
  | .connect => pure (connect h)
  | .disconnect => pure (disconnect h)
  | .move => pure (connect (disconnect h))
  | .settle => settle C oracle h
  | .flush => flushSync C oracle h

/-- A JSON pair (sec-annex-d-elements-executable). -/
def pair (k v : String) : Json := Json.arr #[Json.str k, Json.str v]

/-- What a test observes of a host after a step (sec-annex-d-elements-tests): the attributes,
    the content of the shadow root, and the properties `names`, read in order (`readProp`). Returns
    the host after the reads. -/
def observeHost (C : Comp Val) (h : Host Val) (names : List String) : Json × Host Val :=
  let content : Json := match h.inst with
    | none => Json.null
    | some i => Json.mkObj
      [("gen", Json.num i.gen),
       ("values", Json.arr (C.declared.map fun n => pair n (instGet C oracle i.shown n).show).toArray),
       ("rest", Json.arr ((sortPairs (i.shown.filter fun (k, _) => !C.isDeclared k)).map
          fun (k, v) => pair k v.show).toArray)]
  let (props, h') := names.foldl (fun (acc : List Json × Host Val) n =>
    (acc.1 ++ [pair n (getProp C oracle acc.2 n).show], readProp C oracle acc.2 n)) ([], h)
  (Json.mkObj
    [("attrs", Json.arr ((sortPairs h.attrs).map fun (k, v) => pair k v).toArray),
     ("content", content),
     ("props", Json.arr props.toArray)], h')

/-- The JSON of a PropDefinition Record (sec-props-definition). -/
def defJson (d : PropDef) : Json :=
  Json.mkObj [("name", Json.str d.name),
    ("attribute", match d.attr with | some a => Json.str a | none => Json.null),
    ("reflect", Json.bool d.reflect),
    ("type", match d.type with
      | some .string => Json.str "String" | some .number => Json.str "Number"
      | some .boolean => Json.str "Boolean" | some .array => Json.str "Array"
      | some .object => Json.str "Object" | none => Json.null)]

/-- The `host` mode (sec-annex-d-elements-executable). -/
def runHost (j : Json) : Except String Json := do
  let config ← (arrField j "config").mapM fun c => do
    let name ← c.getObjValAs? String "name"
    let attr ← optStr c "attribute"
    let ty ← match ← optStr c "type" with
      | some t => (parseType t).map some
      | none => pure none
    return ({ name, attr, reflect := optBool c "reflect", type := ty } : ConfigProp)
  let declared ← (arrField j "declared").mapM fun d => do
    let name ← d.getObjValAs? String "name"
    let fb ← match ← optStr d "fallback" with
      | some code => (Val.ofCode code).map some
      | none => pure none
    return (name, fb)
  let bools ← (arrField j "boolBindings").mapM fun b => b.getStr?
  let defs := propsDefinition config (declared.map (·.1)) (fun n => bools.contains n)
  let C : Comp Val := { defs, declared := declared.map (·.1), fallback := fun n => (declared.lookup n).join }
  let steps ← (arrField j "steps").mapM parseStep
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  let rec go (h : Host Val) : List Step → List Json
    | [] => []
    | s :: ss => match runStep C h s with
      | .ok h' => let (o, h'') := observeHost C h' names; o :: go h'' ss
      | .error e => [Json.mkObj [("error", Json.str ("exception " ++ e.show))]]
  return Json.mkObj
    [("definition", Json.arr (defs.map defJson).toArray),
     ("observedAttributes", Json.arr ((observed defs).map Json.str).toArray),
     ("steps", Json.arr (go Host.new steps).toArray)]

/-- An expression of the template language (sec-annex-d-elements-executable). -/
def parseExpr (j : Json) : Except String TExpr :=
  match j.getObjVal? "var" with
  | .ok (.str x) => .ok (.var x)
  | _ => do return .lit (← Val.ofCode (← j.getObjValAs? String "lit"))

/-- A template node, with a bound on the depth (sec-annex-d-elements-executable). -/
def parseTpl : Nat → Json → Except String Tpl
  | 0, _ => .error "template too deep"
  | k + 1, j => do
    match j.getObjVal? "el" with
    | .ok (.str name) =>
      let attrs ← (arrField j "attrs").mapM fun a => match a with
        | .arr #[.str n, e] => do return (n, ← parseExpr e)
        | _ => throw "bad attribute"
      return .el name attrs (← (arrField j "children").mapM (parseTpl k))
    | _ =>
    match j.getObjVal? "text" with
    | .ok (.arr ps) => return .text (← ps.toList.mapM parseExpr)
    | _ =>
    match j.getObjVal? "if" with
    | .ok (.str x) =>
      return .ifb x (← (arrField j "yes").mapM (parseTpl k)) (← (arrField j "no").mapM (parseTpl k))
    | _ =>
    match j.getObjVal? "each" with
    | .ok (.str x) => return .each x (← (arrField j "body").mapM (parseTpl k))
    | _ => throw "bad template node"

/-- The `tree` mode (sec-annex-d-elements-executable). -/
def runTree (j : Json) : Except String Json := do
  let tpl ← (arrField j "template").mapM (parseTpl 64)
  let steps ← (arrField j "steps").mapM fun s => match s with
    | .arr vars => vars.toList.mapM fun v => match v with
      | .arr #[.str x, .str code] => do return (x, ← Val.ofCode code)
      | _ => throw "bad scope entry"
    | _ => throw "bad step"
  let out := steps.map fun sc =>
    let ts := denoteL sc tpl
    Json.mkObj [("custom", Json.str (serL false ts)), ("dom", Json.str (serL true ts))]
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-- The subcommand `elements` (sec-annex-d-elements-executable). -/
def elements : SvelteCore.Command where
  name := "elements"
  summary := "custom element hosts (mode host) and renderer trees (mode tree), sec-annex-d-elements"
  run j := match j.getObjVal? "mode" with
    | .ok (.str "host") => runHost j
    | .ok (.str "tree") => runTree j
    | _ => .error "expected mode \"host\" or \"tree\""

end SvelteElements.Cmd
