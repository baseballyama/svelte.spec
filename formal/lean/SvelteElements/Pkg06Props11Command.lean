/-
  Annex D.12 (SvelteElements), package "06-props-11": the subcommand `elements-pkg-06-props-11`, which
  runs `World.step` of `Pkg06Props11.lean` on concrete values. The generated tests of
  `tests/suite/90-formal-pkg-06-props-11` compare its results with the reference.

  Input: { "classes": [...], "steps": [...] }. A class has "shadow", "declared" (prop names), "script"
  (statements as in `SvelteRender/ComponentsCommand.lean`), "body" (nodes: { "comp": { "args",
  "script", "body" } } or { "slot": { "s", "alts" } }), "keys0" and "fails" (as in
  `Pkg19CustomElements06Command.lean`). A step creates a unit ("element", "mount", "hydrate",
  "server", with "class", and "props" but for an element), or is an operation of the unit "unit", or
  is one of the whole page: "flush", "tick" and "settle".
  A "hydrate" step also has "dom" ("fits", "none", or the number of statements that run before the
  mismatch is detected), "recover" and "svelteError" (`How`).
  Output: after each step `$host()` in every live instance of every unit, whether the
  creation of each unit succeeded ("made"), and the new log entries.
-/
import SvelteElements.Pkg06Props11
import SvelteElements.Pkg19CustomElements06Command

namespace SvelteElements.Pkg06Props11

open Lean SvelteElements SvelteElements.CE SvelteElements.CE.Full SvelteElements.Concrete SvelteElements.Cmd
open SvelteElements.Pkg19CustomElements03 SvelteElements.Pkg19CustomElements06
open SvelteRender.Comp.Cmd (parseStmt parseKeys keysFn pathJson)

/-- The types of the executable. -/
abbrev XCls := Cls String Int Rat TVal
abbrev XW := World String Int Rat TVal
abbrev XT := HT String Int TVal

/-- A value code of a program. -/
def parseVal (s : String) : Except String TVal := do return ⟨← Val.ofCode s, false⟩

/-- The strings of an array. -/
def strings (j : Json) : Except String (List String) := do (← j.getArr?).toList.mapM (·.getStr?)

/-- An attribute of a component element. -/
def parseArg (j : Json) : Except String (Arg TVal) := do
  if let .ok l := j.getObjVal? "lit" then
    match ← strings l with
    | [n, v] => return .lit n (← parseVal v)
    | _ => throw "bad attribute"
  if let .ok l := j.getObjVal? "pass" then
    match ← strings l with
    | [n, m] => return .pass n m
    | _ => throw "bad attribute"
  if let .ok l := j.getObjVal? "rest" then return .spread (.rest (← strings l))
  if let .ok l := j.getObjVal? "dollarRest" then return .spread (.dollarRest (← strings l))
  if let .ok _ := j.getObjVal? "dollar" then return .spread .dollar
  throw "unknown attribute"

/-- A template, with a depth bound. -/
def parseHT : Nat → Json → Except String XT
  | 0, _ => throw "template too deep"
  | n + 1, j =>
    match j.getObjVal? "comp" with
    | .ok c => do
      return .comp (← (arrField c "args").mapM parseArg) (← (arrField c "script").mapM parseStmt)
        (← (arrField c "body").mapM (parseHT n))
    | .error _ => do
      let sl ← j.getObjVal? "slot"
      return .slot (← sl.getObjValAs? Nat "s") (← (arrField sl "alts").mapM (parseHT n))

/-- A class, and the parameters of its props for the operations on values. -/
def parseCls (j : Json) : Except String (XCls × PComp TVal) := do
  let declared ← (arrField j "declared").mapM (·.getStr?)
  let P : PComp TVal :=
    { defs := propsDefinition [] declared (fun _ => false), declared, fallback := fun _ => none,
      low := lower, runes := true, bindable := [], proxy := proxyT }
  let PH : PComp (HV TVal) :=
    { defs := P.defs, declared, fallback := fun _ => none, low := lower, runes := true, bindable := [],
      proxy := fun | .js v => .js (proxyT v) | .slot n => .slot n }
  let keys0 ← match j.getObjVal? "keys0" with
    | .ok k => (parseKeys k).map keysFn
    | .error _ => pure fun _ => none
  let fails ← (arrField j "fails").mapM parseFail
  let C : XC :=
    { P := PH, shadow := optBool j "shadow", body := [], showV := showH,
      truthy := SvelteElements.Pkg19CustomElements04.truthyT, snip := fun _ => [],
      life := .comp [] [], keys0,
      motion := { prog := [], cfgs := [], fns := [⟨false, false, [0]⟩], restoreAfterNested := false },
      env0 := [], fails := fun n _ => (fails[n]?).join }
  return ({ C, script := ← (arrField j "script").mapM parseStmt, body := ← (arrField j "body").mapM (parseHT 20) }, P)

/-- A step: an operation of the program, or one of the whole page. -/
inductive Step where
  | op (o : WOp String Int Rat TVal)
  | flush
  | tick
  | settle

/-- Parse a step. An operation of a unit is one of an element or, with "app", of an application. -/
def parseStep (classes : List XCls) (j : Json) : Except String Step := do
  let cls : Except String XCls := do
    match classes[← j.getObjValAs? Nat "class"]? with
    | some c => return c
    | none => throw "unknown class"
  let props : Except String (List (String × TVal)) := (arrField j "props").mapM fun p => do
    match ← strings p with
    | [n, v] => return (n, ← parseVal v)
    | _ => throw "bad prop"
  let how : Except String How := do
    let dom ← match j.getObjVal? "dom" with
      | .error _ | .ok (.str "fits") => pure Dom.fits
      | .ok (.str "none") => pure Dom.none
      | .ok n => do pure (Dom.mismatch (← n.getNat?))
    return .hydrate dom ((j.getObjValAs? Bool "recover").toOption.getD true) (optBool j "svelteError")
  match ← j.getObjValAs? String "op" with
  | "flush" => return .flush
  | "tick" => return .tick
  | "settle" => return .settle
  | "element" => return .op (.element (← cls) (← j.getObjValAs? Nat "el") [])
  | "mount" => return .op (.app .mount (← cls) (← props))
  | "hydrate" => return .op (.app (← how) (← cls) (← props))
  | "server" => return .op (.server (← cls) (← props))
  | o =>
    let k ← j.getObjValAs? Nat "unit"
    if optBool j "app" then
      match o with
      | "key" => return .op (.appOp k (.set (← j.getObjValAs? Nat "k") (j.getObjValAs? Nat "value").toOption))
      | "unmount" => return .op (.appOp k .unmount)
      | _ => throw s!"unknown step {o}"
    else
      match ← parseXOp j with
      | .op o => return .op (.host k o)
      | _ => throw s!"unknown step {o}"

/-- Run `n` microtasks of the element `k`, at most; every one is an operation of the program. -/
def microsOf (O : Oracle TVal) (k : Nat) : Nat → XW → Except (HV TVal) XW
  | 0, w => pure w
  | n + 1, w =>
    match w.units[k]? with
    | some (.hosted _ _ _ x) =>
      if x.p.h.queue.isEmpty then pure w else do microsOf O k n (← w.step O (.host k .micro))
    | _ => pure w

/-- Run a step on every unit from `k` on. -/
def pageStep (O : Oracle TVal) (s : Step) : List Nat → XW → Except (HV TVal) XW
  | [], w => pure w
  | k :: ks, w => do
    let w' ← match w.units[k]?, s with
      | some (.hosted ..), .flush => w.step O (.host k .flushSync)
      | some (.hosted _ _ _ x), .tick => microsOf O k x.p.h.queue.length w
      | some (.hosted _ _ _ x), .settle => microsOf O k (3 * x.p.h.queue.length + 3) w
      | some (.app ..), _ => w.step O (.appOp k .flush)
      | _, _ => pure w
    pageStep O s ks w'

/-- Run a step. Every step is a program of `World.step`. -/
def runStep (O : Oracle TVal) (w : XW) : Step → Except (HV TVal) XW
  | .op o => w.step O o
  | s => pageStep O s (List.range w.units.length) w

/-- A result of `$host()` as JSON: the number of the element, or null for undefined. -/
def hostJson : Option Nat → Json
  | some e => toJson e
  | none => Json.null

/-- What a test observes after a step. -/
def observeW (u : HV TVal) (before : Nat) (w : XW) : Json :=
  Json.mkObj
    [("units", Json.arr (w.units.map fun x => Json.arr ((x.now u).map fun q =>
        Json.arr #[pathJson q.1, hostJson q.2]).toArray).toArray),
     ("made", Json.arr (w.units.map fun
        | .app _ _ _ _ ms => toJson ms.isSome
        | _ => toJson true).toArray),
     ("log", Json.arr ((w.log.drop before).map fun e => Json.mkObj
        [("unit", toJson e.unit), ("path", pathJson e.path), ("stmt", toJson e.stmt),
         ("phase", match e.phase with | .script => "script" | .effect => "effect" | .teardown => "teardown"),
         ("host", match e.host with | some h => hostJson h | none => "no instance")]).toArray)]

/-- The run of a program, observed after each step. -/
def runSteps (O : Oracle TVal) : XW → List Step → List Json
  | _, [] => []
  | w, s :: rest =>
    match runStep O w s with
    | .ok w' => observeW (liftO O).undefined w.log.length w' :: runSteps O w' rest
    | .error e => [Json.mkObj [("error", Json.str ("exception " ++ showH (some e)))]]

/-- The JSON front end (sec-annex-d-elements-executable). -/
def runPkg (j : Json) : Except String Json := do
  let classes ← (arrField j "classes").mapM parseCls
  let P : PComp TVal := match classes with
    | (_, P) :: _ => P
    | [] => { defs := [], declared := [], fallback := fun _ => none, low := lower, runes := true, bindable := [],
              proxy := proxyT }
  let steps ← (arrField j "steps").mapM (parseStep (classes.map (·.1)))
  return Json.mkObj [("steps", Json.arr (runSteps (oracleOf P) .empty steps).toArray)]

/-- The subcommand `elements-pkg-06-props-11` (sec-annex-d-elements-executable). -/
def command : SvelteCore.Command where
  name := "elements-pkg-06-props-11"
  summary := "$host() in hosted, mounted, hydrated, server-rendered and child instances (SvelteElements/Pkg06Props11.lean), sec-host-rune-runtime"
  run := runPkg

end SvelteElements.Pkg06Props11
