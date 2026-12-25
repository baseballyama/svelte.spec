/-
  Annex D.5 (SvelteStatic), package 01-source-text-01: the subcommand `check-mode` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-static-mode).

  Input: one object, or an array of objects, with the fields of the input of `check-unified`
  (`compileOptions` without the property `runes`), `filename` (the option), and `runes`: null or
  absent, a Boolean, or `{"answers": [{"filename", "returns" or "throws"}]}`, the answers of a
  function (`returns` is a Boolean or null, for `undefined`). Output: `{"calls", "mode" or
  "throws", "ready", "moduleApart", "initsOk", "diagnostics"}`: `componentCompile`, that is
  `compileMode` of the component with the declarations of its scripts (`scopeComponent`), the
  hypotheses `Ready` and `ModuleApart` of the theorems and the condition `initsOk` for that
  component, evaluated on the input, and `checkUnifiedFull` with the result as the `runes`
  option.
-/
import SvelteStatic.Pkg01SourceText01Scripts
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y

/-- An answer of a function option for one file name (mode.option-function). -/
structure RunesAnswer where
  filename : String
  returns : Option Bool := none
  throws : Option String := none
deriving Lean.FromJson

/-- The function that a table of answers describes: it throws for a file name without an answer
    (options.runes). -/
def answerOf (as : List RunesAnswer) (a : CallArg) : Except String (Option Bool) :=
  match as.find? (·.filename == a.filename) with
  | some x => match x.throws with
    | some e => .error e
    | none => .ok x.returns
  | none => .error "no answer"

/-- The `runes` compile option of an input of `check-mode` (options.runes). -/
def runesOfJson (j : Lean.Json) : Except String RunesOption :=
  match j.getObjVal? "runes" with
  | .ok .null | .error _ => pure .absent
  | .ok (.bool b) => pure (.value b)
  | .ok v => do
    let as : List RunesAnswer ← Lean.fromJson? (← v.getObjVal? "answers")
    pure (.function (answerOf as))

/-- The compile options with the property `runes` (options.runes). -/
def withRunes (co : OptValue) (b : Option Bool) : OptValue :=
  match co, b with
  | .object ps, some b => .object (⟨"runes", .bool b⟩ :: ps)
  | _, _ => co

/-- The output of `check-mode` for one input (sec-annex-d-static-mode). -/
def runModeOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let filename : String ← fieldD j "filename" ""
  let opt ← runesOfJson j
  let c := scopeComponent gs i.component
  let syn := uSyn gs i.«syntax»
  let st := uSt gs i.«syntax» i.«static»
  let (calls, mode) :=
    componentCompile gs i.«syntax» i.«static» (CheckOptions.ofCompile co) i.component opt filename
  let common := [("calls", Lean.toJson calls), ("ready", Lean.toJson (modeInputOk gs i.«syntax» i.«static» c)),
    ("moduleApart", Lean.toJson (moduleApart gs st c)),
    ("initsOk", Lean.toJson (initsOk gs i.«syntax» i.component))]
  match mode, (resolveRunes syn c opt filename).2 with
  | .ok m, .ok b =>
    let u : UInput := ⟨gs, i.«syntax», i.«static», codes.toJsCodes, withRunes co b, filtered, .unset, {}, side⟩
    return Lean.Json.mkObj (common ++ [("mode", Lean.toJson m),
      ("diagnostics", Lean.Json.arr ((checkUnifiedFull u c).map UDiag.toJson).toArray)])
  | .error e, _ | _, .error e => return Lean.Json.mkObj (common ++ [("throws", Lean.toJson e)])

/-- The subcommand `check-mode` (sec-annex-d-static-mode). -/
def checkModeCommand : Command where
  name := "check-mode"
  summary := "the mode of a component with the runes option (a value or the answers of a " ++
    "function), the calls of the function, and the diagnostics in that mode (input: the fields " ++
    "of check-unified, filename and runes; or an array of them)"
  run := runEach runModeOne

end SvelteStatic.Pkg01SourceText01
