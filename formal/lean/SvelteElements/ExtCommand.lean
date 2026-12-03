/-
  Annex D.12 (SvelteElements), area "ext": the subcommand `elements-ext` of `svelte-model`
  (sec-annex-d-core-executable), which runs the models of `ExtCompose.lean`, `ExtOwn.lean`,
  `ExtDom.lean`, `ExtData.lean` and `ExtExtend.lean` for the generated tests
  (sec-annex-d-elements-ext). Input: one object with a field `mode`:

    { "mode": "compose", "shadow": "open" | "closed" | "none", "css": true,
      "slots": [{ "name": "a", "fallback": ["x"] }], "ancestor": [["t", 100, true], ...],
      "ops": [{ "op": "connect" | "disconnect" | "settle" | "flushSync" | "observe" }
             | { "op": "add" | "remove", "t": "a", "l": 1, "c": false }
             | { "op": "append", "child": { "slot": "a" | null } | "text" | "comment" }
             | { "op": "removeChild", "k": 0 } | { "op": "fire", "t": "a" }
             | { "op": "dom", "t": "a", "bubbles": true, "composed": true, "inside": true }] }
      -- writes one result per fire, dom and observe operation
    { "mode": "own", <the fields `config` and `declared` of `elements` mode host>,
      "ops": [{ "op": "selfAssign" | "setProp", "name": "a", "value": <value code> }
             | { "op": "setAttribute", "name": "a", "value": "s" } | { "op": "removeAttribute", "name": "a" }
             | { "op": "connect" | "disconnect" | "settle" | "flushSync" | "observe" }],
      "observe": ["a"] }
    { "mode": "data", "type": null | "Number" | ..., "value": <value code>, "kind": "prim" | "object",
      "update": <value code> }
    { "mode": "extend", "fields": ["x"], "proto": ["m"], "statics": ["s"], "shadow": "open",
      "props": ["p"], "names": ["p", "m"] }

  See spec/93-annex-d-formal/12-elements.md (sec-annex-d-elements-ext).
-/
import Lean.Data.Json
import SvelteCore.Command
import SvelteElements.Command
import SvelteElements.ExtOwn
import SvelteElements.ExtDom
import SvelteElements.ExtData
import SvelteElements.ExtExtend

namespace SvelteElements.Ext.Cmd

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.CE.Ext
open SvelteElements.Concrete
open SvelteElements.Cmd (optStr optBool arrField parseType pair)

/-- The shadow root configuration of the input (sec-annex-d-elements-ext). -/
def parseShadow : String → Except String ShadowCfg
  | "open" => .ok .absent
  | "closed" => .ok (.init .closed)
  | "none" => .ok .none
  | s => .error s!"unknown shadow {s}"

/-- A child node of the input (sec-annex-d-elements-ext). -/
def parseChild (c : Json) : Except String HChild :=
  match c with
  | .str "text" => pure HChild.text
  | .str "comment" => pure HChild.comment
  | _ => do return HChild.el (← optStr c "slot")

/-- Run the pending microtasks of the composed host (`settle`, sec-custom-element-lifecycle): at
    most `k` of them. -/
def xsettle (C : Comp Val) (tpl : List SlotEl) (css : Bool) : Nat → XHost Val →
    Except Val (XHost Val)
  | 0, xs => pure xs
  | k + 1, xs =>
    if xs.h.queue.isEmpty then pure xs
    else do
      let xs' ← xstep C oracle tpl css xs .microtask
      xsettle C tpl css k xs'

/-- The JSON of a log entry (sec-annex-d-elements-ext). -/
def logJson : XLog → Json
  | .style => Json.str "style"
  | .effects g => Json.str s!"effects {g}"
  | .destroyed g => Json.str s!"destroyed {g}"

/-- The DOM listeners of the path nodes: the host's from the composed host, the ancestor's from
    the input (sec-annex-d-elements-ext). -/
def listenersOf (xs : XHost Val) (anc : List (String × Nat × Bool)) : DNode → List (String × Nat × Bool)
  | .host => xs.dom
  | .anc _ => anc
  | _ => []

/-- The `compose` mode (sec-annex-d-elements-ext). -/
def runCompose (j : Json) : Except String Json := do
  let cfg ← parseShadow (← j.getObjValAs? String "shadow")
  let css := optBool j "css"
  let tpl ← (arrField j "slots").mapM fun s => do
    let name ← s.getObjValAs? String "name"
    let fb ← (arrField s "fallback").mapM fun f => f.getStr?
    return ({ name, fallback := fb } : SlotEl)
  let anc ← (arrField j "ancestor").mapM fun a => do
    match a with
    | .arr #[t, l, c] => return ((← t.getStr?), (← l.getNat?), (← c.getBool?))
    | _ => throw "bad ancestor listener"
  let C : Comp Val := { defs := [], declared := [], fallback := fun _ => none }
  let ops := arrField j "ops"
  let rec go (xs : XHost Val) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      let op ← o.getObjValAs? String "op"
      let step (x : XOp Val) : Except String (XHost Val) :=
        match xstep C oracle tpl css xs x with
        | .ok xs' => .ok xs'
        | .error e => .error ("exception " ++ e.show)
      match op with
      | "connect" => go (← step .connect) os
      | "disconnect" => go (← step .disconnect) os
      | "flushSync" => go (← step .flushSync) os
      | "settle" =>
        match xsettle C tpl css (2 * xs.h.queue.length + 4) xs with
        | .ok xs' => go xs' os
        | .error e => throw ("exception " ++ e.show)
      | "add" => go (← step (.add (← o.getObjValAs? String "t") (← o.getObjValAs? Nat "l") (optBool o "c"))) os
      | "remove" => go (← step (.remove (← o.getObjValAs? String "t") (← o.getObjValAs? Nat "l") (optBool o "c"))) os
      | "append" => go (← step (.append (← parseChild (← o.getObjVal? "child")))) os
      | "removeChild" => go (← step (.removeChild (← o.getObjValAs? Nat "k"))) os
      | "fire" =>
        let t ← o.getObjValAs? String "t"
        let r := Json.arr ((if xs.h.inst.isSome then dispatchC xs.ev t else []).map (fun (l : Nat) => (Json.num (l : JsonNumber)))).toArray
        return r :: (← go xs os)
      | "dom" =>
        let t ← o.getObjValAs? String "t"
        let origin := if optBool o "inside" then Origin.inside [] 0 else Origin.atHost
        let path := evPath [0] origin (optBool o "composed")
        let calls := dispatchDOM (listenersOf xs anc) t (optBool o "bubbles") path
        let r := Json.arr (calls.filter (fun c => c.1 == .host || c.1 == .anc 0) |>.map fun c =>
          Json.arr #[Json.str (if c.1 == .host then "host" else "ancestor"), Json.num c.2]).toArray
        return r :: (← go xs os)
      | "observe" =>
        let slots := match xs.slots with
          | some r => Json.arr ((r.map (·.1)).mergeSort (fun a b => decide (a ≤ b)) |>.map Json.str).toArray
          | none => Json.null
        let assignedJ := if xs.shadow.isSome && xs.h.inst.isSome then
            Json.arr (tpl.map fun s => Json.num (assigned xs.kids s.name).length).toArray
          else Json.null
        let slotEls : Nat := if xs.h.inst.isSome then
            ((xrender tpl xs).filter fun o => match o with | .slot _ _ => true | _ => false).length
          else 0
        let r := Json.mkObj
          [("instance", Json.bool xs.h.inst.isSome), ("slots", slots), ("assigned", assignedJ),
           ("styled", Json.bool xs.styled), ("slotElements", Json.num slotEls), ("log", Json.arr (xs.log.map logJson).toArray),
           ("public", Json.bool (publicShadowRoot xs.shadow).isSome),
           ("children", Json.bool (xs.children == some .slotSnippet))]
        return r :: (← go xs os)
      | other => throw s!"unknown op {other}"
  let out ← go (XHost.new cfg false) ops
  return Json.mkObj [("results", Json.arr out.toArray)]

/-- The `own` mode (sec-annex-d-elements-ext): a host with props, own assignments and lifecycle
    operations; each `observe` writes the attributes and the prop reads. -/
def runOwn (j : Json) : Except String Json := do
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
  let defs := propsDefinition config (declared.map (·.1)) (fun _ => false)
  let C : Comp Val := { defs, declared := declared.map (·.1), fallback := fun n => (declared.lookup n).join }
  let names ← (arrField j "observe").mapM fun b => b.getStr?
  let rec go (h : Host Val) : List Json → Except String (List Json)
    | [] => pure []
    | o :: os => do
      let op ← o.getObjValAs? String "op"
      let run (x : XOp Val) : Except String (Host Val) :=
        match hstep C oracle h x with
        | .ok h' => .ok h'
        | .error e => .error ("exception " ++ e.show)
      match op with
      | "connect" => go (← run .connect) os
      | "disconnect" => go (← run .disconnect) os
      | "flushSync" => go (← run .flushSync) os
      | "settle" =>
        match settleU C oracle h with
        | .ok h' => go h' os
        | .error e => throw ("exception " ++ e.show)
      | "selfAssign" => go (← run (.selfAssign (← o.getObjValAs? String "name") (← Val.ofCode (← o.getObjValAs? String "value")))) os
      | "setProp" => go (← run (.setProp (← o.getObjValAs? String "name") (← Val.ofCode (← o.getObjValAs? String "value")))) os
      | "setAttribute" => go (← run (.setAttribute (← o.getObjValAs? String "name") (← o.getObjValAs? String "value"))) os
      | "removeAttribute" => go (← run (.removeAttribute (← o.getObjValAs? String "name"))) os
      | "observe" =>
        let r := Json.mkObj
          [("attrs", Json.arr ((sortPairs h.attrs).map fun (k, v) => pair k v).toArray),
           ("instance", Json.bool h.inst.isSome),
           ("props", Json.arr (names.map fun n => pair n (getPropU C oracle h n).show).toArray)]
        return r :: (← go h os)
      | other => throw s!"unknown op {other}"
  let out ← go Host.new (arrField j "ops")
  return Json.mkObj [("results", Json.arr out.toArray)]

/-- The kind and String conversion of the values of the executable (`DOracle`,
    sec-setcustomelementdata step 4). -/
def doracle : DOracle Val where
  kind v := match v with
    | .undef => .undef
    | .null => .null
    | .arr _ => .object
    | _ => .prim
  toStr v := v.toStr

/-- The `data` mode (sec-annex-d-elements-ext): a template attribute `p` (a declared prop of a
    Svelte custom element, without fallback) set before the class is defined, the upgrade, and an
    update of the attribute after it. Writes the action before the definition, the prop after the
    upgrade and after the update. -/
def runData (j : Json) : Except String Json := do
  let ty ← match ← optStr j "type" with
    | some t => (parseType t).map some
    | none => pure none
  let v ← Val.ofCode (← j.getObjValAs? String "value")
  let u ← Val.ofCode (← j.getObjValAs? String "update")
  let defs := propsDefinition [{ name := "p", attr := none, reflect := false, type := ty }] ["p"]
    (fun _ => false)
  let C : Comp Val := { defs, declared := ["p"], fallback := fun _ => none }
  let m0 : DataMemo := { seen := [], last := [] }
  let (act, _) := setCEData doracle "x-el" false (svelteSetters C) m0 "p" v
  let actJ := match act with
    | .prop _ => Json.str "property"
    | .setAttr _ => Json.str "attribute"
    | .removeAttr => Json.str "remove"
    | .nothing => Json.str "nothing"
  let res : Except Val (Host Val) := do
    let h ← dataUpgrade C oracle doracle "x-el" (svelteSetters C) m0 "p" v
    settleU C oracle h
  match res with
  | .error e => throw ("exception " ++ e.show)
  | .ok h =>
    let before := (getPropU C oracle h "p").show
    let (act2, _) := setCEData doracle "x-el" true (svelteSetters C) m0 "p" u
    let h2 ← match act2 with
      | .prop _ => match applyAct C oracle h "p" act2 with
        | .ok h2 => pure h2
        | .error e => throw ("exception " ++ e.show)
      | _ => throw "unexpected action after the definition"
    return Json.mkObj [("action", actJ), ("afterUpgrade", Json.str before),
      ("afterUpdate", Json.str (getPropU C oracle h2 "p").show)]

/-- The `extend` mode (sec-annex-d-elements-ext): the construction events and the lookup of names
    on an element of the class returned by `extend`. -/
def runExtend (j : Json) : Except String Json := do
  let names (k : String) : Except String (List String) := (arrField j k).mapM fun b => b.getStr?
  let fields ← names "fields"
  let proto ← names "proto"
  let statics ← names "statics"
  let props ← names "props"
  let cfg ← parseShadow (← j.getObjValAs? String "shadow")
  let D : Ext := { fields := fields.zipIdx.map (fun (n, i) => (n, i)),
                   proto := proto.zipIdx.map (fun (n, i) => (n, 100 + i)),
                   statics := statics.zipIdx.map (fun (n, i) => (n, 200 + i)) }
  let defs := props.map fun p => ({ name := p, attr := none, reflect := false, type := none } : PropDef)
  let ctor := (construct D cfg).map fun e => match e with
    | .htmlCtor => Json.str "html"
    | .attachShadow u _ => Json.str (match u with | some i => s!"attachShadow user {i}" | none => "attachShadow html")
    | .field n => Json.str s!"field {n}"
  let ns ← names "names"
  let look ← ns.mapM fun n => do
    let r : Json := match lookup (V := Val) defs [] ["attachShadow", "title", "hidden"] D Host.new n with
      | some (.prop p) => Json.str s!"prop {p}"
      | some (.user i) => Json.str s!"user {i}"
      | some (.method m) => Json.str s!"method {m}"
      | some (.export e) => Json.str s!"export {e}"
      | some (.html h) => Json.str s!"html {h}"
      | some (.own _) => Json.str "own"
      | none => Json.null
    return Json.arr #[Json.str n, r]
  let st := statics.map fun s => Json.arr #[Json.str s, match staticLookup D s with
    | some (some i) => Json.str s!"user {i}"
    | some none => Json.str "class"
    | none => Json.null]
  return Json.mkObj [("construct", Json.arr ctor.toArray), ("lookup", Json.arr look.toArray),
    ("statics", Json.arr st.toArray)]

/-- `svelte-model elements-ext` (sec-annex-d-elements-ext). -/
def elementsExt : SvelteCore.Command where
  name := "elements-ext"
  summary := "custom element hosts composed with events, slots, styles and shadow roots; own assignments of undefined; DOM event propagation; custom element data before the definition; extend (modes compose, own, data, extend), sec-annex-d-elements-ext"
  run j := match j.getObjVal? "mode" with
    | .ok (.str "compose") => runCompose j
    | .ok (.str "own") => runOwn j
    | .ok (.str "data") => runData j
    | .ok (.str "extend") => runExtend j
    | _ => .error "unknown mode"

end SvelteElements.Ext.Cmd
