/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: the subcommands `check-legacy-script` and
  `legacy-options` of `svelte-model` (sec-annex-d-core-executable).

  Input of both: one object, or an array of objects, with the fields of the input of
  `check-unified`.

  `check-legacy-script` writes `{"mode", "fit", "treesOk", "noDollarProps", "ordinaryKept",
  "nestedKept", "propsRefs", "snippets", "snippetsAgree", "diagnostics"}`: the mode; the hypotheses
  `Fit`, `TreesOk` and `NoDollarProps` of the theorems; whether the errors are the same for
  `ordinary` (`label_no_error`, `specifier_no_error`) and the diagnostics, all warnings included, for
  `relabelGroups` (`nested_label_no_error`); the references to `$$props` and `$$restProps`, each with the scope of
  the binding that it resolves to (`legacyRefs`); IsExportableSnippet of the snippets at the top
  level of the template over these references (`exportableIn`), and whether the check uses the same
  answers (`exportable_agrees`); and `checkReported`.

  `legacy-options` also reads `heap` (a list of numbers, the field of each object), `init` and
  `parent` (lists of `{"name", "num"}` or `{"name", "ref"}`) and `ops` (a list of `{"assign": [l, k]}`,
  `{"same": [l, k]}` and `{"write": [key, k]}`). It writes `{"view", "distinct", "asOption", "keys",
  "states"}`: `view`; whether the prop names and the export names are distinct; whether the
  view is the same with each attribute replaced by the compile option (`view_attribute`); the
  property names of the instance exports object; and for the creation and for every operation the
  texts of the variables (`shown`) and the values of the properties (`read`).
-/
import SvelteStatic.Pkg91AnnexBLegacy03Runes
import SvelteStatic.Pkg91AnnexBLegacy03Scope
import SvelteStatic.Pkg91AnnexBLegacy03Options
import SvelteStatic.UnifiedCommand
import SvelteStatic.Pkg01SourceText03Command

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y
open SvelteLegacy.Pkg91AnnexBLegacy05 (Val)

instance (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (c : Component) :
    Decidable (Fit gs t s c) := by
  unfold Fit Pkg01SourceText01.Ready; infer_instance

instance (c : Component) : Decidable (NoDollarProps c) := by unfold NoDollarProps; infer_instance

instance (l : List (String × String)) : Decidable (Distinct l) := by unfold Distinct; infer_instance

/-- The input of the full check, as `check-unified` reads it (sec-annex-d-static-unified). -/
def readInput (j : Lean.Json) : Except String (UInput × Component) := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  return (⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, .unset, {}, side⟩, i.component)

/-- The output of `check-legacy-script` for one input (legacy.reactive.invalid-placement,
    legacy.props.dollar-props-scope). -/
def runScriptOne (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readInput j
  let x := u.ctx c
  let ds := checkReported u c
  let errs (c : Component) := ((checkReported u c).filter (fun d => d.code.severity == .error)).map
    (fun d => d.toJson.compress)
  let nested (v : UInput) := (checkReported v c).map (fun d => d.toJson.compress)
  let roots := rootSnippets c
  let refs := templateRefOccs x.syn x.st c
  let refs' := if x.runes then refs else refs.map (propsRef c)
  let scope (b : Option Binding) : Lean.Json := match b with
    | some b => if b.scope = .instance then "instance" else if b.scope = .module then "module"
      else "inner"
    | none => .null
  return Lean.Json.mkObj [
    ("mode", Lean.toJson x.mode),
    ("fit", Lean.toJson (decide (Fit u.groups u.syntax u.static c))),
    ("treesOk", Lean.toJson (Pkg01SourceText03.treesOk u c)),
    ("noDollarProps", Lean.toJson (decide (NoDollarProps c))),
    ("ordinaryKept", Lean.toJson (!x.runes || errs (ordinary c) == errs c)),
    ("nestedKept", Lean.toJson (!x.runes ||
      nested { u with groups := Pkg01SourceText02.relabelGroups u.groups } == nested u)),
    ("propsRefs", Lean.Json.arr (((legacyRefs x).filter (propsNames.contains ·.name)).map (fun r =>
      Lean.Json.mkObj [("name", Lean.toJson r.name), ("start", Lean.toJson r.ref.span.start),
        ("scope", scope r.binding)])).toArray),
    ("snippets", Lean.Json.arr (roots.map (fun s => Lean.Json.mkObj [
      ("name", Lean.toJson s.name.name),
      ("exportable", Lean.toJson (exportableIn refs' roots (roots.length + 1) [] s))])).toArray),
    ("snippetsAgree", Lean.toJson (x.runes || roots.all (fun s =>
      exportableIn refs' roots (roots.length + 1) [] s == snippetExportable x.syn x.st c s))),
    ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray)]

/-- The subcommand `check-legacy-script` (sec-legacy-reactive-warnings, sec-legacy-props-warnings). -/
def checkLegacyScriptCommand : Command where
  name := "check-legacy-script"
  summary := "the diagnostics of a component, with the warnings of the legacy script rules and the " ++
    "bindings of $$props and $$restProps (input: the fields of check-unified; or an array of them)"
  run := runEach runScriptOne

/-- A value of `init` and `parent`: a number or an object of the heap. -/
def readValue (j : Lean.Json) : Except String (String × Val) := do
  let n ← j.getObjValAs? String "name"
  match j.getObjValAs? Int "num", j.getObjValAs? Nat "ref" with
  | .ok k, _ => return (n, .num k)
  | _, .ok r => return (n, .ref r)
  | _, _ => throw "a value needs num or ref"

/-- An operation of the input (`Op`). -/
def readOp (j : Lean.Json) : Except String Op :=
  match j.getObjValAs? (String × Int) "assign", j.getObjValAs? (String × Int) "same",
      j.getObjValAs? (String × Int) "write" with
  | .ok (l, k), _, _ => .ok (.assign l k)
  | _, .ok (l, k), _ => .ok (.sameObject l k)
  | _, _, .ok (l, k) => .ok (.write l k)
  | _, _, _ => .error "an operation needs assign, same or write"

/-- Whether the view does not change when the attribute `n`, if it has a Boolean value, is replaced
    by the compile option (`view_attribute`). -/
def asOption (u : UInput) (c : Component) (n : String) : Bool :=
  match (optionAttribute c n).bind (Pkg01SourceText01.staticBool (u.ctx c).syn) with
  | some b => decide (view u c = view (setOption u n b) (withoutAttribute c n))
  | none => true

/-- The output of `legacy-options` for one input (legacy.immutable.svelte-options,
    legacy.accessors.svelte-options). -/
def runOptionsOne (j : Lean.Json) : Except String Lean.Json := do
  let (u, c) ← readInput j
  let heap : List Int ← fieldD j "heap" []
  let init ← (← fieldD j "init" ([] : List Lean.Json)).mapM readValue
  let parent ← (← fieldD j "parent" ([] : List Lean.Json)).mapM readValue
  let ops ← (← fieldD j "ops" ([] : List Lean.Json)).mapM readOp
  let v := view u c
  let keys := instanceKeys v
  let live (ops : List Op) := run v (fun r => heap.getD r 0) (fun l => (init.lookup l).getD .undef)
    parent ops
  let state (s : Live) := Lean.Json.mkObj [
    ("shown", Lean.Json.mkObj (init.map (fun p => (p.1, Lean.toJson (s.shown p.1))))),
    ("read", Lean.Json.mkObj (keys.map (fun k => (k, match readKey v s k with
      | some (.num n) => Lean.toJson n
      | some (.ref r) => Lean.Json.mkObj [("ref", Lean.toJson r)]
      | _ => .null))))]
  return Lean.Json.mkObj [
    ("mode", Lean.toJson (u.ctx c).mode),
    ("view", Lean.Json.mkObj [("immutable", Lean.toJson v.immutable),
      ("accessors", Lean.toJson v.accessors), ("props", Lean.toJson (v.props.map (·.1))),
      ("exports", Lean.toJson (v.exports.map (·.1))), ("reactive", Lean.toJson v.reactive)]),
    ("distinct", Lean.toJson (decide (Distinct v.props) && decide (Distinct v.exports))),
    ("asOption", Lean.toJson (asOption u c "immutable" && asOption u c "accessors")),
    ("keys", Lean.toJson keys),
    ("states", Lean.Json.arr
      ((List.range (ops.length + 1)).map (fun n => state (live (ops.take n)))).toArray)]

/-- The subcommand `legacy-options` (sec-legacy-immutable, sec-legacy-accessors). -/
def legacyOptionsCommand : Command where
  name := "legacy-options"
  summary := "the options immutable and accessors of a component, its instance exports object, and " ++
    "its DOM after a sequence of operations (input: the fields of check-unified with heap, init, " ++
    "parent and ops; or an array of them)"
  run := runEach runOptionsOne

/-- The subcommands of the package. -/
def commands : List Command := [checkLegacyScriptCommand, legacyOptionsCommand]

end SvelteStatic.Pkg91AnnexBLegacy03
