/-
  Annex D.12 (SvelteElements), work package 01-source-text-11: the subcommand `pkg-01-source-text-11` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: one object, or an array of objects, in the form of `check-unified` (a component) or of
  `check-module-unified` (a module, with the field `roots`), with one or two more fields: `object`, the options
  object, with the option `filename`, and `unusedSelectors`, the spans of the selectors that the analysis of the
  style sheet reports (the fields `options`, `compileOptions`, `filtered` and `renderer` are not read). A value of the options object is
  `{"value": OptValue}`, `{"object": [{"key", "value"}]}`, or a function: `{"filename": {"is", "result",
  "otherwise"}}` returns the OptValue `result` for the argument `{ filename: is }` and `otherwise` for every other
  argument, and `{"codes": {"list": [{"code", "result"}], "otherwise"}}` decides by the `code` property of its argument.

  Output: `{"diagnostics", "calls", "effective", "warnings"}`; `warnings` are the codes of all reported warnings
  (`compileSource`). The command fails if the codes of the diagnostics are not those
  that the existing checks give for the same options (`Pkg01SourceText09.diagnostics`, `checkAsyncModule`): their
  comparisons of option values use the derived equality of `OptValue`, about which no theorem can say anything.
-/
import SvelteElements.Pkg01SourceText11Source
import SvelteStatic.Pkg08Async01Command

namespace SvelteElements.Pkg01SourceText11

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText11
open SvelteElements.Pkg22CustomRenderers01 (callArg a11yOption)

/-- A function that decides by the filename. -/
def byFilename (is : String) (result otherwise : OptValue) : OptValue → OptValue
  | .object [⟨"filename", .string f⟩] => if f = is then result else otherwise
  | _ => otherwise

/-- A function that decides by the code of a warning. -/
def byCode (list : List (String × OptValue)) (otherwise : OptValue) (arg : OptValue) : OptValue :=
  match arg.get "code" with
  | .string k => (list.lookup k).getD otherwise
  | _ => otherwise

/-- Reads a value of the options object. -/
partial def readValue (j : Lean.Json) : Except String PVal := do
  if let .ok v := j.getObjVal? "value" then return .value (← Lean.fromJson? v)
  if let .ok v := j.getObjVal? "object" then
    let ps ← (← v.getArr?).toList.mapM fun p => do
      return (⟨← (← p.getObjVal? "key").getStr?, ← readValue (← p.getObjVal? "value")⟩ : PProp)
    return .object ps
  if let .ok v := j.getObjVal? "filename" then
    return .fn (byFilename (← (← v.getObjVal? "is").getStr?) (← Lean.fromJson? (← v.getObjVal? "result"))
      (← Lean.fromJson? (← v.getObjVal? "otherwise")))
  let v ← j.getObjVal? "codes"
  let list ← (← (← v.getObjVal? "list").getArr?).toList.mapM fun p => do
    return ((← (← p.getObjVal? "code").getStr?), (← Lean.fromJson? (← p.getObjVal? "result")))
  return .fn (byCode list (← Lean.fromJson? (← v.getObjVal? "otherwise")))

/-- The JSON form of the resolved options. -/
def Effective.toJson (e : Effective) : Lean.Json :=
  Lean.Json.mkObj [("css", Lean.toJson e.css), ("runes", Lean.toJson e.runes),
    ("namespace", Lean.toJson e.namespace), ("immutable", Lean.toJson e.immutable),
    ("accessors", Lean.toJson e.accessors), ("preserveWhitespace", Lean.toJson e.preserveWhitespace),
    ("customElement", Lean.toJson e.customElement)]

/-- The sorted codes of a list of diagnostics. -/
def sortedCodes (ds : List UDiag) : List String := (ds.map (·.code.name)).mergeSort (fun a b => decide (a ≤ b))

/-- Whether two checks agree: the same codes, or, for an options object that is rejected, the code of the error is
    among those of the other check (which reports several). -/
def agree (mine other : List UDiag) : Bool :=
  if mine.any (fun d => optionCode d.code && d.severity == .error) then
    mine.all fun d => other.any (fun d' => d'.code.name == d.code.name)
  else sortedCodes mine == sortedCodes other

/-- The output for one component. -/
def runComponent (j : Lean.Json) (options : PVal) : Except String Lean.Json := do
  let (u, c) ← Pkg08Async01.readComponent j
  let i : Input := inputOf u options fun _ => []
  let x : Selectors := { spans := ← match j.getObjVal? "unusedSelectors" with
    | .ok v => Lean.fromJson? v
    | .error _ => pure [] }
  let s := compileSource i x c
  let o := s.outcome
  let all := (outcomeWithoutFilter i c)
  let v := ((options.get "experimental").get "customRenderer").at (callArg i.filename)
  let other := Pkg01SourceText09.diagnostics
    { u with compileOptions := i.object, filtered := [], renderer := a11yOption v } c
  if !agree all other then
    throw s!"the checks differ: {sortedCodes all} and {sortedCodes other}"
  return Lean.Json.mkObj
    [("diagnostics", Lean.Json.arr (o.diagnostics.map UDiag.toJson).toArray),
     ("calls", Lean.Json.arr (o.calls.map fun k => Lean.Json.mkObj [("option", Lean.toJson k.option),
       ("arg", Lean.toJson k.arg)]).toArray),
     ("effective", (o.effective.map Effective.toJson).getD Lean.Json.null),
     ("warnings", Lean.toJson ((s.warnings i.extra x).map (·.1)))]
where
  /-- The diagnostics before the filter. -/
  outcomeWithoutFilter (i : Input) (c : Component) : List UDiag :=
    (compile { i with options := match i.options with
      | .object ps => .object (ps.map fun p => if p.key == "warningFilter" && p.value.asFn.isSome then
          ⟨p.key, .value .undefined⟩ else p)
      | o => o } c).diagnostics

/-- The output for one module. -/
def runModule (j : Lean.Json) (options : PVal) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let i : ModInput := { m, side, options, filename := filenameOption options }
  let ds := compileModule i
  let kept := (Pkg08Async01.checkAsyncModule m side i.object []).filter (passes options i.extra)
  if !agree ds kept then throw s!"the checks differ: {sortedCodes ds} and {sortedCodes kept}"
  return Lean.Json.mkObj [("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray)]

/-- The subcommand `pkg-01-source-text-11` (sec-annex-d-core-executable). -/
def command : Command where
  name := "pkg-01-source-text-11"
  summary := "a compilation with its whole options object (sec-compile-options): diagnostics, calls of function " ++
    "options, resolved options (input: that of check-unified or check-module-unified with object, or an array of " ++
    "them)"
  run := runEach fun j => do
    let options ← readValue (← j.getObjVal? "object")
    match j.getObjVal? "roots" with
    | .ok _ => runModule j options
    | .error _ => runComponent j options

end SvelteElements.Pkg01SourceText11
