/-
  Annex D.6 (SvelteRender), work package 21-stdlib-motion-05: the subcommand `crossfade-flip` of
  `svelte-model` (sec-annex-d-core-executable). It runs `crossfade`, `callT`, `callDeferred`, `flip` and
  `cssText`, the functions that the theorems are about.

  Input: { "crossfade": { "arg": O, "objects": [O, ...], "nodes": [{ "style": { property: value }, "rect": { field: N } }, ...],
      "steps": [step, ...], "calls": [[N, N], ...], "samples": [N, ...] } }
    O     an object: a list of levels (its own properties, those of its prototype, ...), each a list
          of [name, V, enumerable]
    step  { "call": "send" | "receive", "node": n, "params": index in objects }, or { "run": index of an
          earlier step }, a call of the deferred configuration that this step returned
    N, V  as in `transition-config`; { "node": n } is an element; the functions of the user are 0 to 2 as there, and
          3: () => 7
  Output: for each step { "events": [...], "result": ... }. An event is { "rect": n }, { "style": n } or
    { "call": V, "args": [V, ...] }; a result is "deferred", "throws", { "value": V } or { "config": C }, with C the
    object of `transition-config` with the declarations of the clause.
  Input: { "flip": { "style": {...}, "zooms": [text, ...], "current": V, "client": [N, N], "from": {...}, "to": {...},
      "params": V | { "props": [[name, V], ...] }, "calls": [...], "samples": [...] } }
    `zooms` are the computed zooms of the element and its ancestors; `current` is the property
    `currentCSSZoom`, left out if the element has none.
  Output: { "throws": true } or { "config": C, "events": [...] }.
  Input: { "batch": [input, ...] }. Output: the list of the outputs.
  Input: { "terms": true }. Output: the terms of `flip` and `crossfade`, for the comparison with the source.
-/
import SvelteRender.Pkg21StdlibMotion03Command
import SvelteRender.Pkg21StdlibMotion05Flip

namespace SvelteRender
namespace Pkg21StdlibMotion05
namespace Cmd

open Lean
open SvelteStdlib.Pkg21StdlibMotion01 (Dbl parseD)
open Pkg21StdlibMotion03
open Pkg21StdlibMotion03.Cmd (execJs parseV valJson parseProps styleOf rectOf fnStr quote)

/-- The identity of a parameters object: the functions of the user have smaller ones.
    (sec-makecrossfadetransition) -/
def objBase : Nat := 100

/-- The computable instance of `Js` with the function 3. (sec-stdlib-motion-conventions) -/
def js : Js := { execJs with call := fun i args => if i = 3 then .num (.num 7) else execJs.call i args }

/-- A value of the output. (sec-makecrossfadetransition) -/
def vJson : Val → Json
  | .node n => Json.mkObj [("node", n)]
  | .obj i => if objBase ≤ i then Json.mkObj [("object", i - objBase)] else valJson (.obj i)
  | v => valJson v

/-- An event of the output. (lib.transition.crossfade.pair) -/
def evJson : Ev → Json
  | .rect n => Json.mkObj [("rect", n)]
  | .style n => Json.mkObj [("style", n)]
  | .length n => Json.mkObj [("length", n)]
  | .call f args => Json.mkObj [("call", vJson f), ("args", .arr (args.map vJson).toArray)]

/-- An object of the input. (lib.transition.crossfade.params) -/
def parseObj (j : Json) : Except String Obj := do
  (← j.getArr?).toList.mapM fun l => do
    (← l.getArr?).toList.mapM fun p => do
      return { name := ← (← p.getArrVal? 0).getStr?, val := ← parseV (← p.getArrVal? 1), enum := ← (← p.getArrVal? 2).getBool? }

/-- The pairs (*t*, *u*) of the input. (sec-transition-configuration) -/
def parseCalls (j : Json) : Except String (List (Dbl × Dbl)) := do
  (← j.getObjValAs? (List Json) "calls").mapM fun p => do return (← parseD (← p.getArrVal? 0), ← parseD (← p.getArrVal? 1))

/-- A configuration: its properties, the easing function at `samples`, the texts of `css` for `calls`,
    called when every style and rectangle is another one, and the declarations of the clause.
    (sec-transition-configuration) -/
def configJson (c : Config) (calls : List (Dbl × Dbl)) (samples : List Dbl) (decls : Dbl → Dbl → List Decl) : Json :=
  let val := fun k => match c.get k with | some (.val v) => v | _ => .undef
  let later : World := { style := fun _ _ => "later", rect := fun _ _ => .nan, length := fun _ => .nan }
  Json.mkObj [("keys", toJson (c.map (·.1))), ("delay", vJson (val "delay")), ("duration", vJson (val "duration")),
    ("easing", vJson (val "easing")),
    ("samples", .arr (samples.map fun t => vJson (callVal js (val "easing") [.num t])).toArray),
    ("css", toJson (calls.map fun p => cssText js later c [.num p.1, .num p.2])),
    ("decls", toJson (calls.map fun p => (decls p.1 p.2).map fun d => [d.1, valueText js d.2]))]

/-- The steps of a program that uses `send` and `receive`. (sec-transition-crossfade) -/
def runSteps (W : World) (H : Nat → Obj) (C : Factory) (calls : List (Dbl × Dbl)) (samples : List Dbl) :
    List Json → St → List (Option Closure) → List Json → Except String (List Json)
  | [], _, _, out => .ok out.reverse
  | j :: r, st, cs, out => do
    let (st', e, res) ← match j.getObjValAs? String "call" with
      | .ok f => do
        pure (callT js W H C (f == "receive") (← j.getObjValAs? Nat "node") (objBase + (← j.getObjValAs? Nat "params")) st)
      | .error _ => do
        match cs.reverse[← j.getObjValAs? Nat "run"]? with
        | some (some c) => pure (callDeferred js W H C c st)
        | _ => throw "not a deferred configuration"
    let (c, rj) := match res with
      | some (.deferred c) => (some c, Json.str "deferred")
      | some (.config k) =>
        let (o, n) := match e with | .rect o :: .rect n :: _ => (o, n) | _ => (0, 0)
        (none, Json.mkObj [("config", configJson k calls samples (xDecls js W o n))])
      | some (.value v) => (none, Json.mkObj [("value", vJson v)])
      | some .throws => (none, "throws")
      | none => (none, "none")
    runSteps W H C calls samples r st' (c :: cs) (Json.mkObj [("events", .arr (e.map evJson).toArray), ("result", rj)] :: out)

/-- A program with `crossfade`. (sec-transition-crossfade) -/
def crossfadeCase (j : Json) : Except String Json := do
  let arg ← parseObj (← j.getObjVal? "arg")
  let objects ← (← j.getObjValAs? (List Json) "objects").mapM parseObj
  let nodes ← j.getObjValAs? (List Json) "nodes"
  let styles ← nodes.mapM fun n => styleOf n "style"
  let W : World := {
    style := fun n p => match styles[n]? with | some f => f p | none => ""
    rect := fun n p => match nodes[n]? with | some o => rectOf o "rect" p | none => .nan
    length := fun _ => .nan }
  let H := fun i => (objects[i - objBase]?).getD []
  let samples ← (← j.getObjValAs? (List Json) "samples").mapM parseD
  return .arr (← runSteps W H (crossfade arg) (← parseCalls j) samples (← j.getObjValAs? (List Json) "steps") .empty [] []).toArray

/-- The page of a call of `flip`: element 0 and its ancestors 1, 2, ... (sec-animate-flip) -/
def pageOf (style : String → String) (zooms : List String) (current : Option Val) (cw ch : Dbl) (fr to : String → Dbl) : Page where
  world := {
    style := fun n p => if p = "zoom" then zooms.getD n "" else if n = 0 then style p else ""
    rect := fun i => if i = 1 then fr else to
    length := fun _ => .nan }
  client := fun _ p => if p = "clientWidth" then cw else ch
  currentZoom := fun n => if n = 0 then current else none
  parent := fun n => if n + 1 < zooms.length then some (n + 1) else none
  depth := fun n => zooms.length - n
  up := by
    intro n p h
    split at h
    · cases h; omega
    · cases h

/-- A call of `flip`. (sec-animate-flip) -/
def flipCase (j : Json) : Except String Json := do
  let client ← (← j.getObjValAs? (List Json) "client").mapM parseD
  let current ← match j.getObjVal? "current" with | .ok v => some <$> parseV v | .error _ => pure none
  let P := pageOf (← styleOf j "style") (← j.getObjValAs? (List String) "zooms") current (client.getD 0 .nan) (client.getD 1 .nan)
    (rectOf j "from") (rectOf j "to")
  let pj ← j.getObjVal? "params"
  let a : Arg ← match pj.getObjVal? "props" with
    | .ok l => pure (.obj (getP (← parseProps l)))
    | .error _ => match ← parseV pj with
      | .undef => pure .undef
      | .null => pure .null
      | _ => throw "bad params"
  let samples ← (← j.getObjValAs? (List Json) "samples").mapM parseD
  match flip js P 0 1 2 a with
  | none => return Json.mkObj [("throws", true)]
  | some c =>
    return Json.mkObj [("config", configJson c (← parseCalls j) samples (flipDecls P 0 (numsOf js P 0 1 2 (getZoom js P 0)))),
      ("events", .arr ((flipEvs js P 0 1 2 a).map evJson).toArray)]

/-- The name of a map parameter. (sec-makecrossfadetransition) -/
def pmStr : Pm → String
  | .items => ".items"
  | .counterparts => ".counterparts"

/-- Statements as a term. (sec-makecrossfadetransition) -/
def progStr : Prog → String
  | .done => ".done"
  | .set m k => s!"(.set {pmStr m} {progStr k})"
  | .del m k => s!"(.del {pmStr m} {progStr k})"
  | .get x m k => s!"(.get {quote x} {pmStr m} {progStr k})"
  | .ifHas m a k => s!"(.ifHas {pmStr m} {progStr a} {progStr k})"
  | .thunk a => s!"(.thunk {progStr a})"
  | .config x => s!"(.config {quote x})"
  | .fallback => ".fallback"

/-- The terms of the model. (sec-transition-crossfade, sec-animate-flip) -/
def termsJson : Json :=
  let side := fun (b : Bool) => if b then "to_receive" else "to_send"
  Json.mkObj [("flip", fnStr flipFn), ("config", fnStr crossfadeFn), ("make", progStr makeTerm),
    ("pair", .arr (pairTerm.map fun t => toJson [side t.items, side t.counterparts, toString t.intro]).toArray)]

/-- One input. (sec-annex-d-core-executable) -/
def one (j : Json) : Except String Json :=
  match j.getObjVal? "crossfade", j.getObjVal? "flip" with
  | .ok c, _ => crossfadeCase c
  | _, .ok f => flipCase f
  | _, _ => .error "crossfade or flip expected"

/-- The subcommand `crossfade-flip`. (sec-annex-d-core-executable) -/
def crossfadeFlip (j : Json) : Except String Json := do
  if let .ok true := j.getObjValAs? Bool "terms" then return termsJson
  match j.getObjValAs? (List Json) "batch" with
  | .ok l => return .arr (← l.mapM one).toArray
  | .error _ => one j

/-- The subcommand `crossfade-flip`. (sec-annex-d-core-executable) -/
def crossfadeFlipCommand : SvelteCore.Command :=
  { name := "crossfade-flip",
    summary := "programs with send and receive of crossfade, and calls of flip: results, css, declarations of the clause, layout reads and calls of the user's functions",
    run := crossfadeFlip }

end Cmd
end Pkg21StdlibMotion05
end SvelteRender
