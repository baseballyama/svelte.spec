/-
  Annex D.12 (SvelteElements), package "19-custom-elements-07": the subcommand
  `elements-pkg-19-custom-elements-07`, which runs `step` of `Pkg19CustomElements07.lean` (mode `page`),
  `dstep` of `Pkg19CustomElements07Is.lean` (mode `is`) and `run` of `Pkg19CustomElements07Spread.lean` (mode `spread`) on concrete values. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-07` compare the results with the reference.
-/
import SvelteElements.Pkg19CustomElements07
import SvelteElements.Pkg19CustomElements07Spread
import SvelteElements.Pkg19CustomElements07Is
import SvelteElements.Command

namespace SvelteElements.Pkg19CustomElements07

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full
open SvelteElements.Cmd (optStr optBool arrField pair)
open SvelteElements.Concrete (sortPairs)
open SvelteReactivity (Sig)
open SvelteRender.Pkg12Events03 (AV)

/-- The JavaScript values of the executable. Objects, arrays and functions have an identity and the String
    that ToString gives. -/
inductive JV where
  | undef
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | obj (id : Nat)
  | arr (id : Nat) (joined : String)
  | fn (id : Nat)
deriving DecidableEq, Repr

/-- The kind of a value. -/
def JV.kind : JV → JKind
  | .undef => .undef
  | .null => .null
  | .obj _ | .arr .. => .object
  | .fn _ => .function
  | _ => .prim

/-- ToString (ECMA-262). The generated functions have the source text `() => id`. -/
def JV.toStr : JV → String
  | .undef => "undefined"
  | .null => "null"
  | .bool b => if b then "true" else "false"
  | .int n => toString n
  | .str s => s
  | .obj _ => "[object Object]"
  | .arr _ s => s
  | .fn n => "() => " ++ toString n

/-- The code of a value in the input and the output: `u`, `n`, `b:true`, `i:1`, `s:x`, `o:1`, `a:1:1,2`,
    `f:1`. -/
def JV.code : JV → String
  | .undef => "u"
  | .null => "n"
  | .bool b => if b then "b:true" else "b:false"
  | .int n => "i:" ++ toString n
  | .str s => "s:" ++ s
  | .obj i => "o:" ++ toString i
  | .arr i s => "a:" ++ toString i ++ ":" ++ s
  | .fn i => "f:" ++ toString i

/-- Parses a code. -/
def JV.ofCode (c : String) : Except String JV :=
  let rest := (c.drop 2).toString
  match (c.take 2).toString with
  | "u" => .ok .undef
  | "n" => .ok .null
  | "b:" => .ok (.bool (rest == "true"))
  | "i:" => match rest.toInt? with | some n => .ok (.int n) | none => .error s!"bad value {c}"
  | "s:" => .ok (.str rest)
  | "o:" => .ok (.obj rest.toNat!)
  | "a:" => match rest.splitOn ":" with
    | i :: s => .ok (.arr i.toNat! (":".intercalate s))
    | [] => .error s!"bad value {c}"
  | "f:" => .ok (.fn rest.toNat!)
  | _ => .error s!"bad value {c}"

def oracle : DOracle JV := ⟨JV.kind, JV.toStr⟩

/-- A setter of the platform. What it does is outside the model. -/
def platform (ns : List String) : Layer JV := ns.map fun n => (n, .acc (some fun v => .ret v))

/-- The platform of the tests: some of the properties of `HTMLElement.prototype`, of
    `HTMLButtonElement.prototype`, and of the objects from `Element.prototype` on. -/
def world : World JV where
  D := oracle
  yes := .bool true
  str := .str
  proto n :=
    let html := platform ["title", "lang", "dir", "hidden", "tabIndex", "onclick", "onfocus", "onload"]
    if n == "button" then [platform ["disabled", "name", "type", "value"], html] else [html]
  above := platform ["id", "className", "slot", "innerHTML", "textContent"]
  yes_kind := rfl
  yes_str := rfl
  str_kind _ := rfl
  str_str _ := rfl

/-! ## Input -/

/-- An expression: `{"sig": 0}` reads a state variable, `{"der": 0}` a derived, `{"lit": code}`,
    `{"tracking": true}`, or `{"cat": ["a", 0, ...]}`, a value with several chunks, texts and state
    variables (sec-evaluateattributevalue). -/
def parseExpr (j : Json) : Except String (Prog JV) :=
  match j.getObjValAs? Nat "sig", j.getObjValAs? Nat "der", j.getObjValAs? String "lit",
      j.getObjVal? "cat" with
  | .ok i, _, _, _ => .ok (.get (.src i) .ret)
  | _, .ok i, _, _ => .ok (.get (.der i) .ret)
  | _, _, .ok c, _ => return .ret (← JV.ofCode c)
  | _, _, _, .ok (.arr ps) =>
    let rec go : List Json → String → Except String (Prog JV)
      | [], acc => .ok (.ret (.str acc))
      | .str s :: ps, acc => go ps (acc ++ s)
      | p :: ps, acc => do
        let i ← p.getNat?
        -- the continuation is built for each value that the chunk can have
        let k := fun (v : JV) => go ps (acc ++ if v.kind = .undef || v.kind = .null then "" else v.toStr)
        let _ ← k .undef
        return .get (.src i) fun v => (k v).toOption.getD (.ret .undef)
    go ps.toList ""
  | _, _, _, _ => .ok (.tracking fun b => .ret (.bool b))

/-- A setter of the program: it logs the value, and then `$effect.tracking()` (`"tracking"`) and the values
    of state variables, in the order of the list. -/
def parseSetter (j : Json) : Except String (JV → Prog JV) := do
  let ps ← j.getArr?
  let rec go : List Json → Prog JV
    | [] => .ret .undef
    | .str _ :: ps => .tracking fun b => .out (.bool b) (go ps)
    | p :: ps => match p.getNat? with
      | .ok i => .get (.src i) fun v => .out v (go ps)
      | .error _ => go ps
  return fun v => .out v (go ps.toList)

/-- The properties of an object of a class: `[name, setter]` with a setter, `[name, null]` for an accessor
    without one, `[name]` for a method. -/
def parseLayer (j : Json) : Except String (Layer JV) := do
  (← j.getArr?).toList.mapM fun p => do
    match (← p.getArr?).toList with
    | [n] => return (← n.getStr?, .data (.fn 0))
    | [n, .null] => return (← n.getStr?, .acc none)
    | [n, s] => return (← n.getStr?, .acc (some (← parseSetter s)))
    | _ => throw "bad property"

/-- A definition of a class, with the attributes that it observes. -/
def parseDef (j : Json) : Except String (Def JV × List String) := do
  let name ← j.getObjValAs? String "name"
  let ext := (← optStr j "extends").getD name
  let own ← match j.getObjVal? "own" with | .ok l => parseLayer l | .error _ => pure []
  let layers ← (arrField j "layers").mapM parseLayer
  let obs ← (arrField j "observed").mapM (·.getStr?)
  return ({ name, ext, own, layers }, obs)

/-- A start tag. An item is `{"name", "text": s | null}`, `{"name", "expr": e}` or
    `{"name", "handler": u}`, a function expression that logs `u`. -/
def parseTag (j : Json) : Except String (TEl JV String) := do
  let items ← (arrField j "items").mapM fun i => do
    let n ← i.getObjValAs? String "name"
    match i.getObjVal? "expr", i.getObjValAs? String "handler" with
    | .ok e, _ => return Item.expr n (← parseExpr e) (.expr 0)
    | _, .ok u => return Item.expr n (.ret (.fn 0)) (.func u)
    | _, _ => return Item.text n (← optStr i "text")
  return { name := ← j.getObjValAs? String "name", is := ← optStr j "is", items }

/-! ## Mode `page` -/

/-- The values of the signals: the state variables, and the deriveds, each a state variable modulo 2. -/
def valuation (vals : List JV) (ders : List Nat) : Sig → JV
  | .src i => vals.getD i .undef
  | .der i => match ders[i]? with
    | some k => match vals.getD k .undef with
      | .int n => .int (n % 2)
      | _ => .undef
    | none => .undef

/-- The page before the elements: a document with `html` (2), `body` (3) and the mount target (4). -/
def base (σ : Sig → JV) : St JV String :=
  [.node .create, .node (.insert 2 0), .node .create, .node (.insert 3 2), .node .create,
    .node (.insert 4 3), .node (.mount 4)].foldl (step world) { σ }

/-- What a test sees of an event of the trace: the outputs of the setters, and the calls of
    `attributeChangedCallback` for the attributes that the class of the element observes. -/
def shown (obs : List (String × List String)) (S : St JV String) : Event JV → Option Json
  | .out (some p) v => some (Json.str (p.2 ++ "=" ++ v.code))
  | .attr x n s =>
    match S.els x with
    | some el =>
      let o := ((S.reg.find? (·.applies el.src)).bind fun d => obs.lookup d.name).getD []
      if el.up && o.contains (lower n) then
        some (Json.str ("attr " ++ lower n ++ "=" ++ s.getD "null")) else none
    | none => none
  | _ => none

/-- The state of an element that a test compares: its attributes, and its own data properties. -/
def elJson (el : El JV String) : Json := Json.mkObj
  [("attrs", Json.arr ((sortPairs el.attrs).map fun (k, v) => pair k v).toArray),
   ("own", Json.arr ((sortPairs (el.own.filterMap fun (n, s) => match s with
      | .data v => some (n, v.code) | .acc _ => none)).map fun (k, v) => pair k v).toArray)]

/-- An operation of a scenario. -/
inductive PStep where
  | ops (l : St JV String → List (Op JV String))
  | fire (el : Nat) (ty : String)

/-- Parses a step: `mount` and `define` (by number), `set` (the state variables) with a flush, or `fire`. -/
def parsePageStep (tags : List (TEl JV String)) (defs : List (Def JV)) (ders : List Nat) (j : Json) :
    Except String PStep := do
  match ← j.getObjValAs? String "op" with
  | "mount" =>
    match tags[← j.getObjValAs? Nat "el"]? with
    | some t => return .ops fun S => [.mount t, .node (.insert S.ev.page.doc.size 4)]
    | none => throw "bad element"
  | "define" =>
    match defs[← j.getObjValAs? Nat "def"]? with
    | some d => return .ops fun _ => [.define d]
    | none => throw "bad definition"
  | "set" =>
    let vals ← (arrField j "vals").mapM fun v => do JV.ofCode (← v.getStr?)
    return .ops fun _ => [.set (valuation vals ders), .flush]
  | "fire" => return .fire (← j.getObjValAs? Nat "el") (← j.getObjValAs? String "type")
  | o => throw s!"unknown step {o}"

/-- The elements in the order of their creation. -/
def elems (S : St JV String) : List Nat :=
  (List.range S.ev.page.doc.size).filter fun x => (S.els x).isSome

/-- The mode `page`: after each step, what the setters logged or the handlers that an event called, and the
    elements. The event bubbles and is composed. -/
def runPage (j : Json) : Except String Json := do
  let tags ← (arrField j "els").mapM parseTag
  let defs ← (arrField j "defs").mapM parseDef
  let ders ← (arrField j "ders").mapM (·.getNat?)
  let vals ← (arrField j "vals").mapM fun v => do JV.ofCode (← v.getStr?)
  let steps ← (arrField j "steps").mapM (parsePageStep tags (defs.map (·.1)) ders)
  let obs := defs.map fun d => (d.1.name, d.2)
  for t in tags do
    if !t.ok then throw "an element is outside the model"
  let (_, out) := steps.foldl (fun (acc : St JV String × List Json) s =>
    let S := acc.1
    let (S', log) := match s with
      | .ops l =>
        let S' := (l S).foldl (step world) S
        (S', (S'.trace.drop S.trace.length).filterMap (shown obs S'))
      | .fire e ty =>
        let ev : SvelteRender.Pkg12Events03.Ev String :=
          ⟨⟨fun _ => {}, fun _ => false⟩, [2, 3], ty, true, true, true, (elems S).getD e 0⟩
        (S, (S.ev.fire ev).calls.map fun (c : SvelteRender.Pkg12Events02.UCall String) => Json.str ("call " ++ c.fn))
    (S', acc.2 ++ [Json.mkObj [("log", Json.arr log.toArray),
      ("els", Json.arr ((elems S').filterMap fun x => (S'.els x).map elJson).toArray)]]))
    (base (valuation vals ders), [])
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-! ## Mode `is` -/

/-- The mode `is`: one element whose `is` attribute is one of its expressions, with the input and the output of the
    mode `page`. Its attributes are applied in source order at the creation, and later those whose value changed. -/
def runDyn (j : Json) : Except String Json := do
  let t ← match ← (arrField j "els").mapM parseTag with
    | [t] => pure t
    | _ => throw "one element"
  let defs ← (arrField j "defs").mapM parseDef
  let vals ← (arrField j "vals").mapM fun v => do JV.ofCode (← v.getStr?)
  let obs := defs.map fun d => (d.1.name, d.2)
  let now (σ : Sig → JV) : List (String × JV) := (t.data world).map fun p => (p.1, p.2.val σ true)
  let σ₀ := valuation vals []
  let mut S : St JV String := { σ := σ₀ }
  let mut prev : List (String × JV) := []
  let mut out : List Json := []
  for s in arrField j "steps" do
    let ops ← match ← s.getObjValAs? String "op" with
      | "mount" =>
        S := S.put 0 (El.new world S.reg t)
        prev := now σ₀
        pure (prev.map fun p => DOp.call p.1 p.2)
      | "define" => match defs[← s.getObjValAs? Nat "def"]? with
        | some d => pure [DOp.define d.1]
        | none => throw "bad definition"
      | "set" =>
        let next := now (valuation (← (arrField s "vals").mapM fun v => do JV.ofCode (← v.getStr?)) [])
        let ops := (prev.zip next).filterMap fun (a, b) => if a.2 = b.2 then none else some (DOp.call b.1 b.2)
        prev := next
        pure ops
      | o => throw s!"unknown step {o}"
    let S' := ops.foldl (dstep world 0) S
    out := out ++ [Json.mkObj
      [("log", Json.arr ((S'.trace.drop S.trace.length).filterMap (shown obs S')).toArray),
        ("els", Json.arr ((S'.els 0).map elJson).toList.toArray)]]
    S := S'
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-! ## Mode `spread` -/

/-- The values of the executable for a spread. -/
def vals : Spread.Vals JV where
  D := oracle
  undef := .undef
  null := .null
  empty := .str ""
  false_ := .bool false
  isStr v := match v with | .str _ => true | _ => false
  truthy v := match v with
    | .undef | .null => false | .bool b => b | .int n => n != 0 | .str s => s != "" | _ => true
  classValue v := v
  kind_undef := rfl
  kind_null := rfl

/-- The mode `spread`: an element with spread attributes, whose class is defined before the application
    number `at` (none: never). After each application: the values assigned to properties, in order, and the
    content attributes. -/
def runSpread (j : Json) : Except String Json := do
  let t ← parseTag j
  let d ← match j.getObjVal? "def" with
    | .ok d => (parseDef d).map (some ·.1)
    | .error _ => pure none
  let at_ := (j.getObjValAs? Nat "at").toOption.getD 0
  let apps ← (arrField j "steps").mapM fun s => do
    (← s.getArr?).toList.mapM fun p => do
      match (← p.getArr?).toList with
      | [n, v] => return (← n.getStr?, ← JV.ofCode (← v.getStr?))
      | _ => throw "bad property"
  let plain := El.new world [] t
  let settersAt (i : Nat) : List String := match d with
    | some d => if at_ ≤ i then (plain.upgrade world d).setterNames else plain.setterNames
    | none => plain.setterNames
  let seq := (List.range apps.length).zip apps |>.map fun (i, a) => (settersAt i, a)
  let names := (apps.flatMap (·.map (·.1))).eraseDups
  let states := (List.range (seq.length + 1)).map fun i => (Spread.run vals (seq.take i)).1
  let out := (states.zip (states.drop 1)).map fun (s, s') =>
    let new := (s'.trace.drop s.trace.length).filterMap fun o => match o.act with
      | .setProp n v => some (Json.str (n ++ "=" ++ v.code))
      | _ => none
    let attrs := names.filterMap fun n => (s'.attrs n).map fun v => (lower n, v.toStr)
    Json.mkObj [("log", Json.arr new.toArray),
      ("attrs", Json.arr ((sortPairs attrs).map fun (k, v) => pair k v).toArray)]
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-- The JSON front end (sec-annex-d-elements-executable). -/
def runPkg (j : Json) : Except String Json := do
  match ← j.getObjValAs? String "mode" with
  | "page" => runPage j
  | "is" => runDyn j
  | "spread" => runSpread j
  | m => throw s!"unknown mode {m}"

/-- The subcommand `elements-pkg-19-custom-elements-07` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-07"
  summary := "the attributes, spread attributes and event attributes of custom elements in a template over programs (SvelteElements/Pkg19CustomElements07.lean, Pkg19CustomElements07Spread.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements07
