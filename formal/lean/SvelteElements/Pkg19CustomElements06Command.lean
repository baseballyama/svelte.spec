/-
  Annex D.12 (SvelteElements), package "19-custom-elements-06": the subcommand
  `elements-pkg-19-custom-elements-06`, which runs `stepE` of `Pkg19CustomElements06.lean` step by step
  on concrete values, and the pages of `Pkg19CustomElements06Css.lean`. The generated tests of
  `tests/suite/90-formal-pkg-19-custom-elements-06` compare its results with the reference.

  Input of a host: the configuration and the declared props as in `Pkg19CustomElements03Command.lean`,
  with "shadow", "body" (the items of the template), "life" (a tree of component instances, as in
  `SvelteRender/ComponentsCommand.lean`), "keys0", "outer" (the context maps around the element),
  "prog" and "env" (elements with transitions, as in `SvelteRender/MotionUnitsCommand.lean`), "fails"
  (what each creation throws), "named" (the declared props next to the rest element) and "steps".
  Output: what is observable after each step.

  Input of a page: { "mode": "css", "sheets": [...], "ops": [...], "roots": [k, ...] }.
-/
import SvelteElements.Pkg19CustomElements06
import SvelteElements.Pkg19CustomElements06Css
import SvelteElements.Pkg19CustomElements04Command
import SvelteRender.ComponentsCommand
import SvelteRender.MotionUnitsCommand

namespace SvelteElements.Pkg19CustomElements06

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03
open SvelteElements.Pkg19CustomElements04 (truthyT)
open SvelteRender.Comp.Cmd (parseTmpl parseKeys keysFn evsJson)
open SvelteRender.MotionU.Cmd (getVal getNode label)

/-- The component and the host of the executable. -/
abbrev XC := Hosted String Int Rat TVal
abbrev XH := EHost String Int Rat TVal

/-- The text of a value (sec-annex-d-elements-tests). -/
def showH : Option (HV TVal) → String
  | none => Val.undef.show
  | some (.js v) => v.val.show
  | some (.slot _) => "function"

/-- An item of a template. -/
def parseItem (j : Json) : Except String Item := do
  if let .ok s := j.getObjValAs? String "text" then return .text s
  if let .ok n := j.getObjValAs? String "prop" then return .prop n
  if let .ok n := j.getObjValAs? String "slot" then
    return .slot ⟨n, (← optStr j "fallback").toList⟩
  if let .ok _ := j.getObjVal? "children" then return .children
  throw "unknown item"

/-- A child node of the host. -/
def parseChild (j : Json) : Except String HChild := do
  match ← j.getObjValAs? String "node" with
  | "text" => return .text
  | "comment" => return .comment
  | "el" => return .el (← optStr j "slot")
  | s => throw s!"unknown node {s}"

/-- A step of a scenario: operations, or the microtasks that are pending (`tick`: those queued now, in
    order; `settle`: until none is left). -/
inductive XOp where
  | op (o : EOp TVal)
  | tick
  | settle

/-- Parse a step. -/
def parseXOp (j : Json) : Except String XOp := do
  let name := j.getObjValAs? String "name"
  let val := do return (HV.js (⟨← Val.ofCode (← j.getObjValAs? String "value"), false⟩ : TVal))
  match ← j.getObjValAs? String "op" with
  | "setAttr" => return .op (.attr (← name) (some (← j.getObjValAs? String "value")))
  | "removeAttr" => return .op (.attr (← name) none)
  | "setProp" => return .op (.setProp (← name) (← val))
  | "assign" => return .op (.assign (← name) (← val))
  | "connect" => return .op .connect
  | "disconnect" => return .op .disconnect
  | "flush" => return .op .flushSync
  | "append" => return .op (.append (← parseChild j))
  | "removeChild" => return .op (.removeChild (← j.getObjValAs? Nat "k"))
  | "key" => return .op (.key (← j.getObjValAs? Nat "k") (j.getObjValAs? Nat "value").toOption)
  | "write" => return .op (.write (← j.getObjValAs? Nat "k") (← getVal (← j.getObjVal? "value")))
  | "tick" => return .tick
  | "settle" => return .settle
  | s => throw s!"unknown step {s}"

/-- Run microtasks: `n` of them at most, every one an operation of the program. -/
def micros (C : XC) (O : Oracle TVal) : Nat → XH → Except (HV TVal) XH
  | 0, x => pure x
  | n + 1, x => if x.p.h.queue.isEmpty then pure x else do micros C O n (← stepE C O x .micro)

/-- Run a step. Every step is a program of `stepE`. -/
def runX (C : XC) (O : Oracle TVal) (x : XH) : XOp → Except (HV TVal) XH
  | .op o => stepE C O x o
  | .tick => micros C O x.p.h.queue.length x
  | .settle => micros C O (3 * x.p.h.queue.length + 3) x

/-- A child node as JSON: a node of the program, or a node of the instance. -/
def shownJson : Shown → Json
  | .light (.el s) => Json.mkObj [("light", "el"), ("slot", (s.map Json.str).getD Json.null)]
  | .light .text => Json.mkObj [("light", "text")]
  | .light .comment => Json.mkObj [("light", "comment")]
  | .own (.text s) => Json.mkObj [("own", "text"), ("text", s)]
  | .own (.slot n cs) => Json.mkObj [("own", "slot"), ("name", (n.map Json.str).getD Json.null),
      ("text", String.join cs)]

/-- The keys of an object as JSON, sorted (sec-annex-d-elements-tests). -/
def keysJson (l : List String) : Json := Json.arr ((l.mergeSort (· ≤ ·)).map Json.str).toArray

/-- What a test observes after a step. -/
def observe (C : XC) (named : List String) (x : XH) : Json :=
  let r := x.record
  Json.mkObj
    [("kids", Json.arr ((x.childNodes C).map shownJson).toArray),
     ("root", match x.rootNodes C with
        | none => Json.null
        | some ns => Json.arr (ns.map shownJson).toArray),
     ("inst", Json.bool x.p.h.inst.isSome),
     ("host", match x.hostValue with | some e => toJson e | none => Json.null),
     ("events", evsJson x.events),
     ("errors", Json.arr (x.errs.map fun e => Json.str (match e with | .js v => v.val.toStr | .slot _ => "function")).toArray),
     ("rest", keysJson (seeKeys (restHides named) r)),
     ("props", keysJson (seeKeys (restHides []) r)),
     ("dollarProps", keysJson (seeKeys dollarHides r)),
     ("dollarRest", keysJson (seeKeys (dollarRestHides named) r)),
     ("intros", Json.arr ((x.live.map fun l => (l.mo.runs.filter (·.intro)).map fun u =>
        Json.str (label l.mo u.el)).getD []).toArray)]

/-- The run of a scenario, observed after each step. -/
def runScenario (C : XC) (O : Oracle TVal) (named : List String) : XH → List XOp → List Json
  | _, [] => []
  | x, s :: rest =>
    match runX C O x s with
    | .ok y => observe C named y :: runScenario C O named y rest
    | .error e => [Json.mkObj [("error", Json.str ("exception " ++ showH (some e)))]]

/-- An entry of "fails": where the creation throws, and the code of the error. -/
def parseFail (j : Json) : Except String (Option (Where × HV TVal)) := do
  match j with
  | .null => return none
  | _ =>
    let a ← j.getArr?
    let w ← match a[0]? with
      | some (.str "script") => pure Where.script
      | some (.str "template") => pure Where.template
      | _ => throw "bad place"
    let code ← (a[1]?.getD Json.null).getStr?
    return some (w, .js ⟨.str code, false⟩)

/-- The run of a host. -/
def runHost (j : Json) : Except String Json := do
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
  let defs := propsDefinition config (declared.map (·.1)) (fun _ => false)
  let P : PComp TVal :=
    { defs, declared := declared.map (·.1),
      fallback := fun n => ((declared.find? (·.1 == n)).bind (·.2.1)).map (⟨·, false⟩),
      low := lower, runes := !optBool j "legacy",
      bindable := (declared.filter (·.2.2)).map (·.1),
      proxy := proxyT }
  let PH : PComp (HV TVal) :=
    { defs, declared := P.declared, fallback := fun n => (P.fallback n).map .js,
      low := P.low, runes := P.runes, bindable := P.bindable,
      proxy := fun | .js v => .js (proxyT v) | .slot n => .slot n }
  let body ← (arrField j "body").mapM parseItem
  let life ← match j.getObjVal? "life" with
    | .ok l => parseTmpl 50 l
    | .error _ => pure (.comp [] [])
  let keys0 ← match j.getObjVal? "keys0" with
    | .ok k => (parseKeys k).map keysFn
    | .error _ => pure fun _ => none
  let outer ← (arrField j "outer").mapM fun m => do
    let ps ← (← m.getArr?).toList.mapM fun p => do
      let a ← p.getArr?
      return (← (a[0]?.getD Json.null).getStr?, ← (a[1]?.getD Json.null).getInt?)
    return some ps
  let prog ← (arrField j "prog").mapM (getNode 50)
  let env0 ← (arrField j "env").mapM fun p => do
    let a ← p.getArr?
    return (← SvelteRender.Motion.Cmd.getNat (a[0]?.getD Json.null), ← getVal (a[1]?.getD Json.null))
  let cfgs ← (arrField j "cfgs").mapM SvelteRender.Motion.Cmd.getCfg
  let fails ← (arrField j "fails").mapM parseFail
  let C : XC :=
    { P := PH, shadow := optBool j "shadow", body, showV := showH, truthy := truthyT, snip := fun _ => [],
      life, keys0, motion := { prog, cfgs, fns := [⟨false, false, [0]⟩], restoreAfterNested := false },
      env0, fails := fun n _ => (fails[n]?).join }
  let named ← (arrField j "named").mapM fun b => b.getStr?
  let steps ← (arrField j "steps").mapM parseXOp
  return Json.mkObj [("steps", Json.arr
    (runScenario C (oracleOf P) named (EHost.new 0 C.shadow outer) steps).toArray)]

/-! ## Pages with style sheets -/

/-- An anchor by its ancestors, from the innermost: a number for a shadow root, "node" for another
    node. -/
def parseAnc (j : Json) : Except String (List Css.Anc) := do
  (← j.getArr?).toList.mapM fun a => match a with
    | .str _ => return .node
    | _ => return .shadow (← SvelteRender.Motion.Cmd.getNat a)

/-- An operation of a page. -/
def parseCOp (j : Json) : Except String Css.COp := do
  match ← j.getObjValAs? String "op" with
  | "flush" => return .flush
  | "host" => return .create (.hosted (← j.getObjValAs? Nat "comp") (← j.getObjValAs? Nat "k")
      (optBool j "shadow") (← parseAnc (← j.getObjVal? "at")))
  | "mount" => return .create (.mounted (← j.getObjValAs? Nat "comp") (← parseAnc (← j.getObjVal? "at")))
  | s => throw s!"unknown operation {s}"

/-- The run of a page: the style sheets of the `head` and of the shadow roots `roots` after each
    prefix of the program. -/
def runCss (j : Json) : Except String Json := do
  let sheets ← (arrField j "sheets").mapM fun s => do
    return ({ hash := ← optStr s "hash", injected := optBool s "injected" } : Css.Sheet)
  let ops ← (arrField j "ops").mapM parseCOp
  let roots ← (arrField j "roots").mapM SvelteRender.Motion.Cmd.getNat
  let styles (p : Css.Page) (r : Css.Root) : Json := Json.arr ((p.styles r).map Json.str).toArray
  let out := (List.range ops.length).map fun n =>
    let p := Css.run sheets (ops.take (n + 1))
    Json.mkObj [("head", styles p .head),
      ("roots", Json.arr (roots.map fun k => styles p (.shadow k)).toArray)]
  return Json.mkObj [("steps", Json.arr out.toArray)]

/-- The JSON front end (sec-annex-d-elements-executable). -/
def runPkg (j : Json) : Except String Json :=
  match j.getObjValAs? String "mode" with
  | .ok "css" => runCss j
  | _ => runHost j

/-- The subcommand `elements-pkg-19-custom-elements-06` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-19-custom-elements-06"
  summary := "the environment of a hosted instance: target, slots and reserved props, contexts, effects, transitions, errors, destruction, style sheets (SvelteElements/Pkg19CustomElements06.lean), sec-annex-d-elements"
  run := runPkg

end SvelteElements.Pkg19CustomElements06
