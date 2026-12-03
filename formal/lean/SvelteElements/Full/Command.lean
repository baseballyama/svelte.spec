/-
  Annex D.12 (SvelteElements): the subcommand `elements-full` of `svelte-model`
  (sec-annex-d-core-executable), which runs the models of custom elements beyond props and of
  custom renderers beyond the renderer interface for the generated tests
  (sec-annex-d-elements-full-tests). Input: one object with a field `mode`:

    { "mode": "host", <the fields of `elements` mode host>,
      "pre": { "attrs": [["a", "1"]], "own": [["a", <value code>]] } }
        -- an element created before its class is defined, connected, then upgraded; steps may
        -- also be { "op": "selfAssign", "name": "a", "value": <value code> }
    { "mode": "events", "ops": [{ "op": "add" | "remove", "t": "a", "l": 1 } | { "op": "create" }
                                | { "op": "fire" | "dom", "t": "a" }] }
    { "mode": "slots", "shadow": true, "template": [{ "name": "a", "fallback": ["x"] }],
      "children": [{ "slot": "a" | null } | "text" | "comment"] }
    { "mode": "data", "defined": true, "setters": ["a"], "spread": false,
      "steps": [[["a", <data code>], ...], ...] }
    { "mode": "revents", "attrs": ["onclick"], "spread": ["onfoo"],
      "steps": [{ "onclick": 1 | null, ... }, ...] }
    { "mode": "static", "custom": true, "css": false, "constructs": ["htmlTag", ...] }
    { "mode": "select", "option": { "kind": "absent" | "true" | "false" | "string" | "fn" | "other",
      "value": "x", "result": { "kind": "string" | "null" | "other", "value": "x" } },
      "attr": { "kind": "absent" | "string" | "null", "value": "x" } }

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-full-executable).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.Command
import SvelteElements.Full.Own
import SvelteElements.Full.Events
import SvelteElements.Full.Slots
import SvelteElements.Full.Data
import SvelteElements.Full.REvents
import SvelteElements.Full.Select

namespace SvelteElements.Full.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete
open SvelteElements.Cmd (optStr optBool arrField parseType pair defJson)

/-! ## Hosts: upgrade, the component's own assignments, exports -/

/-- A step of a host scenario of this command (sec-annex-d-elements-full-executable): the steps of
    `elements`, and an assignment by the component to its declared prop. -/
inductive HStep where
  | base (s : SvelteElements.Cmd.Step)
  | selfAssign (name : String) (v : Val)

/-- Parse a step (sec-annex-d-elements-full-executable). -/
def parseHStep (j : Json) : Except String HStep := do
  let op ← j.getObjValAs? String "op"
  if op == "selfAssign" then
    return .selfAssign (← j.getObjValAs? String "name") (← Val.ofCode (← j.getObjValAs? String "value"))
  else return .base (← SvelteElements.Cmd.parseStep j)

/-- Run a step, with step 9 of connectedCallback in creations and own properties shadowing the
    accessors (sec-annex-d-elements-full). -/
def runHStep (C : Comp Val) (h : Host Val) : HStep → Except Val (Host Val)
  | .base (.setAttr n s) => setAttribute C oracle h n s
  | .base (.removeAttr n) => removeAttribute C oracle h n
  | .base (.setProp n v) => setPropU C oracle h n v
  | .base .connect => pure (connect h)
  | .base .disconnect => pure (disconnect h)
  | .base .move => pure (connect (disconnect h))
  | .base .settle => settleU C oracle h
  | .base .flush => flushSync C oracle h
  | .selfAssign n v => pure (selfAssign C oracle h n v)

/-- What a test observes after a step: as `observeHost` of `elements`, with own properties read
    first, and whether the export getter returns the instance's export (ce.class.exports). -/
def observeU (C : Comp Val) (h : Host Val) (names : List String) : Json × Host Val :=
  let content : Json := match h.inst with
    | none => Json.null
    | some i => Json.mkObj
      [("gen", Json.num i.gen),
       ("values", Json.arr (C.declared.map fun n => pair n (instGet C oracle i.shown n).show).toArray),
       ("rest", Json.arr ((sortPairs (i.shown.filter fun (k, _) => !C.isDeclared k)).map
          fun (k, v) => pair k v.show).toArray)]
  let (props, h') := names.foldl (fun (acc : List Json × Host Val) n =>
    (acc.1 ++ [pair n (getPropU C oracle acc.2 n).show],
      if (getAttr n acc.2.own).isSome then acc.2 else readProp C oracle acc.2 n)) ([], h)
  (Json.mkObj
    [("attrs", Json.arr ((sortPairs h.attrs).map fun (k, v) => pair k v).toArray),
     ("content", content),
     ("export", Json.bool h.inst.isSome),
     ("own", Json.arr ((sortPairs (h.own.filter fun (k, _) => (defOf C.defs k).isSome)).map
        fun (k, _) => Json.str k).toArray),
     ("props", Json.arr props.toArray)], h')

/-- The `host` mode (sec-annex-d-elements-full-executable). -/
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
  let steps ← (arrField j "steps").mapM parseHStep
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  let pre ← j.getObjVal? "pre"
  let attrs ← (arrField pre "attrs").mapM fun a => match a with
    | .arr #[.str n, .str v] => pure (lower n, v)
    | _ => throw "bad pre attribute"
  let own ← (arrField pre "own").mapM fun a => match a with
    | .arr #[.str n, .str v] => do return (n, ← Val.ofCode v)
    | _ => throw "bad pre property"
  let rec go (h : Host Val) : List HStep → List Json
    | [] => []
    | s :: ss => match runHStep C h s with
      | .ok h' => let (o, h'') := observeU C h' names; o :: go h'' ss
      | .error e => [Json.mkObj [("error", Json.str ("exception " ++ e.show))]]
  let start : List Json := match upgrade C oracle attrs own true with
    | .ok h => let (o, h') := observeU C h names; o :: go h' steps
    | .error e => [Json.mkObj [("error", Json.str ("exception " ++ e.show))]]
  return Json.mkObj
    [("definition", Json.arr (defs.map defJson).toArray),
     ("observedAttributes", Json.arr ((observed defs).map Json.str).toArray),
     ("steps", Json.arr start.toArray)]

/-! ## Events of hosts -/

/-- The `events` mode: after each `fire` (a component event) and `dom` (a DOM event on the
    element), the listeners called, by the corrected algorithm (`removeReq`, what the requirements
    of sec-custom-element-events say) and by the algorithm as written (`removeSpec`). -/
def runEvents (j : Json) : Except String Json := do
  let ops ← (arrField j "ops").mapM fun o => do
    let op ← o.getObjValAs? String "op"
    match op with
    | "add" => return Sum.inl (EvOp.add (← o.getObjValAs? String "t") (← o.getObjValAs? Nat "l"))
    | "remove" => return Sum.inl (EvOp.remove (← o.getObjValAs? String "t") (← o.getObjValAs? Nat "l"))
    | "create" => return Sum.inl EvOp.create
    | "fire" => return Sum.inr (true, ← o.getObjValAs? String "t")
    | "dom" => return Sum.inr (false, ← o.getObjValAs? String "t")
    | _ => throw s!"unknown op {op}"
  let step (h : EvHost) (rm : EvHost → String → Nat → EvHost) : EvOp → EvHost
    | .add t l => addL h t l
    | .remove t l => rm h t l
    | .create => createE h
  let rec go (hr hs : EvHost) : List (EvOp ⊕ (Bool × String)) → List Json
    | [] => []
    | .inl op :: rest => go (step hr removeReq op) (step hs removeSpec op) rest
    | .inr (comp, t) :: rest =>
      let r : List Nat := if comp then dispatchC hr t else dispatchDom hr t
      let s : List Nat := if comp then dispatchC hs t else dispatchDom hs t
      Json.mkObj [("called", Json.arr (r.map fun (l : Nat) => toJson l).toArray),
                  ("asWritten", Json.arr (s.map fun (l : Nat) => toJson l).toArray)] :: go hr hs rest
  return Json.mkObj [("fires", Json.arr (go EvHost.new EvHost.new ops).toArray)]

/-! ## Slots -/

/-- The JSON of a rendered slot node (sec-annex-d-elements-full-executable). -/
def slotOutJson : SlotOut → Json
  | .slot n cs => Json.mkObj [("slot", match n with | some s => Json.str s | none => Json.null),
      ("children", Json.arr (cs.map Json.str).toArray)]
  | .text s => Json.mkObj [("text", Json.str s)]

/-- The `slots` mode (sec-annex-d-elements-full-executable): the nodes the `slot` elements
    render, the keys of the slots record (`$$slots`) and whether the `children` prop is provided. -/
def runSlots (j : Json) : Except String Json := do
  let shadow := optBool j "shadow"
  let tpl ← (arrField j "template").mapM fun s => do
    let name ← s.getObjValAs? String "name"
    let fb ← (arrField s "fallback").mapM fun x => x.getStr?
    return ({ name, fallback := fb } : SlotEl)
  let cs ← (arrField j "children").mapM fun c => match c with
    | .str "text" => pure HChild.text
    | .str "comment" => pure HChild.comment
    | _ => do return HChild.el (← optStr c "slot")
  let (rec_, ch) := slotsRecord (slotNames tpl) (existing cs) none
  return Json.mkObj
    [("nodes", Json.arr ((renderSlots shadow tpl cs none).map slotOutJson).toArray),
     ("slots", Json.arr (rec_.map fun (k, _) => Json.str k).toArray),
     ("children", Json.bool ch.isSome)]

/-! ## Custom elements in templates -/

/-- The values of the `data` mode (sec-annex-d-elements-full-executable): undefined, null,
    Booleans, integers, Strings, a plain object, an array of integers, a function. -/
inductive DV where
  | undef
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | obj
  | arr (xs : List Int)
  | fn

/-- The oracle of the `data` mode: `typeof` and ToString (ECMA-262; an object is
    `"[object Object]"`, an array is joined with commas, the function is `() => 1`;
    sec-setcustomelementdata steps 4 and 7). -/
def dOracle : DOracle DV where
  kind v := match v with
    | .undef => .undef | .null => .null | .obj | .arr _ => .object | .fn => .function | _ => .prim
  toStr v := match v with
    | .undef => "undefined" | .null => "null" | .bool b => if b then "true" else "false"
    | .int n => toString n | .str s => s | .obj => "[object Object]"
    | .arr xs => ",".intercalate (xs.map toString) | .fn => "() => 1"

/-- Parse a value of the `data` mode (sec-annex-d-elements-full-executable): the codes of
    `Val.ofCode` for primitives and arrays, `o` and `f`. -/
def DV.ofCode (s : String) : Except String DV :=
  if s == "o" then .ok .obj
  else if s == "f" then .ok .fn
  else do
    match ← Val.ofCode s with
    | .undef => pure .undef | .null => pure .null | .bool b => pure (.bool b)
    | .int n => pure (.int n) | .str s => pure (.str s)
    | .arr xs => pure (.arr (xs.filterMap fun x => match x with | .int n => some n | _ => none))
    | .nan => throw "NaN is not a data value"

/-- The JSON of an action of SetCustomElementData (sec-setcustomelementdata). -/
def actJson (code : String) : DataAct DV → Json
  | .prop _ => Json.mkObj [("prop", Json.str code)]
  | .removeAttr => Json.mkObj [("remove", Json.bool true)]
  | .setAttr s => Json.mkObj [("attr", Json.str s)]
  | .nothing => Json.mkObj [("nothing", Json.bool true)]

/-- The `data` mode (sec-annex-d-elements-full-executable): for each step (the values of the
    attributes), the action on each attribute
    whose value changed (SetCustomElementData, or the spread rule). -/
def runData (j : Json) : Except String Json := do
  let defined := optBool j "defined"
  let spread := optBool j "spread"
  let setters ← (arrField j "setters").mapM fun x => x.getStr?
  let steps ← (arrField j "steps").mapM fun st => match st with
    | .arr xs => xs.toList.mapM fun p => match p with
      | .arr #[.str n, .str c] => do return (n, c, ← DV.ofCode c)
      | _ => throw "bad attribute"
    | _ => throw "bad step"
  let rec go (m : DataMemo) (prev : List (String × String)) : List (List (String × String × DV)) → List Json
    | [] => []
    | st :: rest =>
      let r := st.foldl (fun (acc : DataMemo × List Json) (n, c, v) =>
        if getAttr n prev = some c then acc
        else if spread then (acc.1, acc.2 ++ [Json.mkObj [("name", Json.str n), ("act", actJson c (spreadCE dOracle setters n v))]])
        else
          let (a, m') := setCEData dOracle "x" defined setters acc.1 n v
          (m', acc.2 ++ [Json.mkObj [("name", Json.str n), ("act", actJson c a)]])) (m, [])
      Json.arr r.2.toArray :: go r.1 (st.map fun (n, c, _) => (n, c)) rest
  -- a spread property whose value is SameValue to the previous one (undefined before the first
  -- application) is skipped (sec-applyspreadattributes step 6.c); SetCustomElementData is
  -- performed for every attribute when the element is created (sec-custom-element-data-client)
  let prev0 : List (String × String) :=
    if spread then (steps.head?.getD []).map fun (n, _, _) => (n, "u") else []
  return Json.mkObj [("steps", Json.arr (go { seen := [], last := [] } prev0 steps).toArray)]

/-! ## Renderer events -/

/-- The JSON of a renderer call (sec-renderer-objects). -/
def rcallJson : RCall → Json
  | .add t c l => Json.mkObj [("add", Json.str t), ("capture", Json.bool c), ("l", Json.num l)]
  | .remove t c l => Json.mkObj [("remove", Json.str t), ("capture", Json.bool c), ("l", Json.num l)]

/-- The `revents` mode (sec-annex-d-elements-full-executable, sec-custom-renderer-events): an
    element with event attributes `attrs` and a spread whose event
    properties are `spread` (with a spread, the event attributes are applied as spread
    properties); each step gives the handler of every name (null: nullish). Output,
    for the mount and each update: the calls made, and the handler each attribute's listener
    calls. -/
def runREvents (j : Json) : Except String Json := do
  let attrs ← (arrField j "attrs").mapM fun x => x.getStr?
  let spread ← (arrField j "spread").mapM fun x => x.getStr?
  let steps := arrField j "steps"
  let hd (st : Json) (n : String) : Option Nat :=
    match st.getObjVal? n with
    | .ok (.num k) => some k.mantissa.toNat
    | _ => none
  let rec go (e : EvEl) (first : Bool) : List Json → List Json
    | [] => []
    | st :: rest =>
      -- on an element with a spread attribute, its other attributes are merged with the spread
      -- properties and applied the same way (sec-applyspreadattributes step 2,
      -- renderer.attr.spread), so its event attributes follow renderer.event.spread
      let e1 := attrs.foldl (fun e n =>
        if !spread.isEmpty then spreadSet e n (hd st n)
        else if first then attrCreate e n (hd st n) else attrUpdate e n (hd st n)) e
      let e2 := spread.foldl (fun e n => spreadSet e n (hd st n)) e1
      let newCalls := e2.calls.drop e.calls.length
      Json.mkObj [("calls", Json.arr (newCalls.map rcallJson).toArray),
        ("invoke", Json.arr ((attrs ++ spread).map fun n =>
          match invoke e2 n with | some k => Json.num k | none => Json.null).toArray)] :: go e2 false rest
  return Json.mkObj [("steps", Json.arr (go EvEl.new true steps).toArray)]

/-! ## Static semantics and selection -/

/-- Parse a construct name (sec-custom-renderer-static-semantics). -/
def parseConstruct : String → Except String Construct
  | "bindElement" => .ok .bindElement | "bindSvelteElement" => .ok .bindSvelteElement
  | "bindThisElement" => .ok .bindThisElement | "transition" => .ok .transition
  | "inDir" => .ok .inDir | "outDir" => .ok .outDir | "animate" => .ok .animate
  | "onDirective" => .ok .onDirective | "svelteHead" => .ok .svelteHead
  | "svelteWindow" => .ok .svelteWindow | "svelteDocument" => .ok .svelteDocument
  | "svelteBody" => .ok .svelteBody | "htmlTag" => .ok .htmlTag
  | "bindComponent" => .ok .bindComponent | "useDirective" => .ok .useDirective
  | "attachment" => .ok .attachment | "classDirective" => .ok .classDirective
  | "styleDirective" => .ok .styleDirective | "svelteElement" => .ok .svelteElement
  | "svelteBoundary" => .ok .svelteBoundary | "block" => .ok .block | "snippet" => .ok .snippet
  | "component" => .ok .component | "constTag" => .ok .constTag | "plainElement" => .ok .plainElement
  | c => .error s!"unknown construct {c}"

/-- The `static` mode (sec-annex-d-elements-full-executable,
    sec-custom-renderer-static-semantics): whether the component is rejected with
    `incompatible_with_custom_renderer`, and which HTML validations apply. -/
def runStatic (j : Json) : Except String Json := do
  let custom := optBool j "custom"
  let cs ← (arrField j "constructs").mapM fun c => do parseConstruct (← c.getStr?)
  return Json.mkObj [("rejected", Json.bool (rendererEarlyError custom (optBool j "css") cs)),
    ("htmlRules", Json.bool !(htmlRules custom).isEmpty)]

/-- The `select` mode (sec-annex-d-elements-full-executable): ComponentRendererModule
    (sec-componentrenderermodule) with the validations. -/
def runSelect (j : Json) : Except String Json := do
  let o ← j.getObjVal? "option"
  let fnRes : FnResult ← match o.getObjVal? "result" with
    | .ok r => match ← r.getObjValAs? String "kind" with
      | "string" => (r.getObjValAs? String "value").map FnResult.str
      | "null" => pure .null
      | _ => pure .other
    | .error _ => pure .other
  let opt : RendererOption ← match ← o.getObjValAs? String "kind" with
    | "absent" => pure .absent | "true" => pure .tru | "false" => pure .fls
    | "string" => (o.getObjValAs? String "value").map RendererOption.str
    | "fn" => pure (.fn fun _ => fnRes)
    | _ => pure .other
  let a ← j.getObjVal? "attr"
  let attr : RendererAttr ← match ← a.getObjValAs? String "kind" with
    | "string" => (a.getObjValAs? String "value").map RendererAttr.str
    | "null" => pure .null
    | _ => pure .absent
  return match componentRendererModule opt attr "Main.svelte" with
    | .ok .unset => Json.mkObj [("module", Json.str "unset")]
    | .ok .dom => Json.mkObj [("module", Json.null)]
    | .ok (.module s) => Json.mkObj [("module", Json.str s)]
    | .error .optionsInvalidValue => Json.mkObj [("compileError", Json.str "options_invalid_value")]
    | .error .attributeDisabled => Json.mkObj [("compileError", Json.str "svelte_options_customrenderer_disabled")]

/-- The subcommand `elements-full` (sec-annex-d-elements-full-executable). -/
def elementsFull : SvelteCore.Command where
  name := "elements-full"
  summary := "custom elements beyond props and custom renderers beyond the interface (modes host, events, slots, data, revents, static, select), sec-annex-d-elements-full"
  run j := match j.getObjVal? "mode" with
    | .ok (.str "host") => runHost j
    | .ok (.str "events") => runEvents j
    | .ok (.str "slots") => runSlots j
    | .ok (.str "data") => runData j
    | .ok (.str "revents") => runREvents j
    | .ok (.str "static") => runStatic j
    | .ok (.str "select") => runSelect j
    | _ => .error "expected mode host, events, slots, data, revents, static or select"

end SvelteElements.Full.Cmd
