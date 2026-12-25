/-
  Annex D.5 (SvelteStatic), package 01-source-text-02: the subcommand `check-mode-errors` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-static-mode-errors).

  Input: one object, or an array of objects, with the fields of the input of `check-unified`
  (`compileOptions` with the property `runes`). Output: `{"mode", "ready", "forReady",
  "labelsAgree", "moduleApart", "instanceApart", "facts", "plainKept", "nestedKept", "moduleKept",
  "instanceKept", "diagnostics"}`: the mode; the hypotheses `Ready`, `ForReady`, `LabelsAgree`, `Apart`
  and `OperandsApart` of the theorems, evaluated on the input; the right-hand sides
  of the theorems (which names are free, whether there is a statement labelled `$`, whether the
  component is marked and has a declaration tag, and the places of an `await`); whether the
  diagnostics are the same for `plainLabels`, for `relabelGroups` and without the `await`s of the
  module script; whether those of a component in runes mode with `experimental.async` are the same
  without the `await`s of the instance script; and `checkUnifiedFull`.
-/
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg01SourceText02Nested
import SvelteStatic.Pkg01SourceText02Kept
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y
open SvelteStatic.Pkg01SourceText01

instance (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) :
    Decidable (ForReady gs t s c) := by unfold ForReady; infer_instance

/-- `LabelsAgree`, decided (mode.runes.reactive-statement). -/
def labelsAgree (gs : List PlacedGroup) (c : Component) : Bool :=
  match instanceScript c with
  | some sc => (treesAt gs sc.content).map isDollarTree == sc.body.map isDollarItem
  | none => true

theorem labelsAgree_iff (gs : List PlacedGroup) (c : Component) :
    labelsAgree gs c = true ↔ LabelsAgree gs c := by
  unfold labelsAgree LabelsAgree
  cases instanceScript c with
  | none => simp
  | some sc => simp [beq_iff_eq]

/-- The output of `check-mode-errors` for one input (sec-annex-d-static-mode-errors). -/
def runModeErrorsOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let c := i.component
  let u : UInput := ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, .unset, {}, side⟩
  let x := u.ctx c
  let free (n : String) := (modeRefs x.syn x.st c).any (fun r => r.name == n && r.binding.isNone)
  let show' (v : UInput) (c : Component) := (checkUnifiedFull v c).map (fun d => d.toJson.compress)
  let ds := show' u c
  let tmpl := (x.frags.filter (·.place == .template)).map (·.js)
  let kinds := [Strip.all, Strip.forAwait]
  -- the hypotheses of `module_script_accepted` and `instance_script_accepted`
  let moduleApart := decide (Apart gs .moduleScript (awaitFragments x.st c)) &&
    decide (Apart gs .moduleScript ((itemsOf (instanceScript c)).map fragOccs.itemCode)) &&
    decide (OperandsApart gs .moduleScript x)
  let instanceApart := decide (Apart gs .instanceScript tmpl) &&
    decide (OperandsApart gs .instanceScript x)
  let inRunes (gs : List PlacedGroup) :=
    (allCtx (ctxIn .runes gs i.«syntax» i.«static» codes.toJsCodes co c) filtered).map
      (fun d => (UDiag.ofX d).toJson.compress)
  let facts := Lean.Json.mkObj [
    ("props", Lean.toJson (free "$$props")),
    ("restProps", Lean.toJson (free "$$restProps")),
    ("reactive", Lean.toJson ((itemsOf (instanceScript c)).any isDollarItem)),
    ("marked", Lean.toJson (!isUnmarked x.syn x.st x.opts c)),
    ("declarationTag", Lean.toJson (x.frags.any (fun f => f.role == .declaration))),
    ("async", Lean.toJson (asyncOn u)),
    ("await", Lean.toJson (!(awaitSpans x).isEmpty))]
  return Lean.Json.mkObj [
    ("mode", Lean.toJson (componentMode x.syn x.st x.opts c)),
    ("ready", Lean.toJson (modeInputOk gs i.«syntax» i.«static» c)),
    ("forReady", Lean.toJson (decide (ForReady gs i.«syntax» i.«static» c))),
    ("labelsAgree", Lean.toJson (labelsAgree gs c)),
    ("moduleApart", Lean.toJson moduleApart),
    ("instanceApart", Lean.toJson instanceApart),
    ("facts", facts),
    ("moduleKept", Lean.toJson (kinds.all (fun k =>
      show' { u with groups := without k .moduleScript gs } c == ds))),
    ("instanceKept", Lean.toJson (x.mode != .runes || !asyncOn u || kinds.all (fun k =>
      inRunes (without k .instanceScript gs) == inRunes gs))),
    ("plainKept", Lean.toJson (show' u (plainLabels c) == ds)),
    ("nestedKept", Lean.toJson (show' { u with groups := relabelGroups gs } c == ds)),
    ("diagnostics", Lean.Json.arr ((checkUnifiedFull u c).map UDiag.toJson).toArray)]

/-- The subcommand `check-mode-errors` (sec-annex-d-static-mode-errors). -/
def checkModeErrorsCommand : Command where
  name := "check-mode-errors"
  summary := "the early errors of the mode, of declaration tags in legacy mode and of top-level " ++
    "await, with the conditions of the theorems (input: the fields of check-unified; or an array " ++
    "of them)"
  run := runEach runModeErrorsOne

end SvelteStatic.Pkg01SourceText02
