/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: the subcommand `typescript` of `svelte-model`
  (sec-annex-d-core-executable). An input, or an array of inputs, is

  * the fields of `check-unified` with `ts`, the groups of trees as they are written (`TGroup`),
    instead of `es`. Output: `mode`, `diagnostics` (`checkTs`), `stores`, the names of the store
    subscriptions (`store_value`), `erased` (the groups after the removals), and `hypotheses`, which evaluates
    on the input the hypotheses of the theorems about names (Pkg03Scoping09Static.lean) and `Placed`
    (Pkg03Scoping09Component.lean);
  * `{prog, xs}`: a program and the expressions of a template. Output of the run of the erased
    program (`runEs`): `out`, the lines of `log`, and `values`, the rendered values;
  * `{modules}`: a program. Output: `requests`, the module specifiers that the erased program requests
    (`requests`), and `statements`, the hypothesis of `requests_erase`.
-/
import SvelteStatic.Pkg03Scoping09Component
import SvelteStatic.Pkg03Scoping09Imports
import SvelteStatic.Pkg03Scoping02Command

namespace SvelteStatic.Pkg03Scoping09

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y

/-- `Covered` as evaluated by `typescript` (sec-annex-d-static-es). -/
def coveredB (u : TInput) (c : Component) : Bool :=
  Pkg03Scoping02.covering (toGroups u.erased.groups) u.base.syntax u.st c &&
    decide (Pkg03Scoping02.ClassNamesCovered (toGroups u.erased.groups) u.base.static)

theorem coveredB_iff (u : TInput) (c : Component) : coveredB u c = true ↔ Covered u c := by
  unfold coveredB
  rw [Bool.and_eq_true, Pkg03Scoping02.covering_iff, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

/-- The output for a component (sec-typescript). -/
def runStatic (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let trees : List TGroup ← fieldD j "ts" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let u : TInput :=
    ⟨⟨[], i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩, trees⟩
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.erased.ctx i.component).mode),
     ("diagnostics", Lean.Json.arr ((checkTs u i.component).map UDiag.toJson).toArray),
     ("stores", Lean.toJson (slotCtx u.syn u.st (CheckOptions.ofCompile co) i.component).storeNames),
     ("erased", Lean.toJson u.erased.groups),
     ("hypotheses", Lean.Json.mkObj
       [("covered", Lean.toJson (coveredB u i.component)),
        ("apart", Lean.toJson (decide (Apart u i.component))),
        ("placed", Lean.toJson (decide (Placed u i.component)))])]

/-- The steps that a run may take (ts.erase.expressions). -/
def fuel : Nat := 400

/-- The output for one input. -/
def runOne (j : Lean.Json) : Except String Lean.Json := do
  match j.getObjVal? "modules" with
  | .ok m =>
    let prog : List Ts ← Lean.fromJson? m
    return Lean.Json.mkObj [("requests", Lean.toJson (requests (eraseL prog))),
      ("statements", Lean.toJson (prog.all isStatement))]
  | .error _ => match j.getObjVal? "prog" with
    | .ok p =>
      let prog : List Ts ← Lean.fromJson? p
      let xs : List Ts ← fieldD j "xs" []
      match runEs fuel (eraseL prog) (eraseL xs) with
      | some (out, values) =>
        return Lean.Json.mkObj [("out", Lean.toJson out), ("values", Lean.toJson values)]
      | none => return Lean.Json.mkObj [("error", "the program is not in the language of the evaluator")]
    | .error _ => runStatic j

/-- The subcommand `typescript` (sec-annex-d-core-executable). -/
def typescriptCommand : Command where
  name := "typescript"
  summary := "a component with TypeScript syntax: its diagnostics (input: the fields of check-unified " ++
    "with ts instead of es), the run of its erased program ({prog, xs}), or the modules that it " ++
    "requests ({modules}); or an array of them"
  run := runEach runOne

/-- The subcommands of `svelte-model` that this package provides. -/
def commands : List Command := [typescriptCommand]

end SvelteStatic.Pkg03Scoping09
