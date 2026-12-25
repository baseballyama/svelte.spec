/-
  Annex D.5 (SvelteStatic), package 01-source-text-03: the subcommand `check-exports` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-static-imports-exports).

  Input: one object, or an array of objects, with the fields of the input of `check-unified` for a
  component (`compileOptions` with the property `runes`), and, for a Svelte module, also `module`
  with the input of `check-module-unified` (`{roots, span, exports}`), where the component has the
  text of the module as its module script.

  Output for a component: `{"mode", "exports", "snippets", "reexportKept", "refs", "treesOk", "varOk", "varKept",
  "diagnostics"}`: the mode; the named exports of its module (`componentExports`), each with the kind
  of what it is; the snippets at the top level of the template, each with IsExportableSnippet; whether
  the diagnostics are the same without the re-exports (`reexport_accepted`); the references with the
  position of the declaration that each resolves to (`module_script_scope`); whether the
  hypothesis `TreesOk` of `state_trees_iff` and `mutated_accepted` holds; whether the hypothesis
  of `export_var_accepted` holds, and whether the diagnostics are the same without the `export` of the
  `var` declarations; and `checkUnifiedFull`. Output for a module: `{"exportsAgree", "reexportKept",
  "diagnostics"}`: whether `moduleExports` finds the `exports` of the input; whether the diagnostics
  are the same without the re-exports (`module_reexport`); and `checkModuleFull` with
  `moduleExports`.
-/
import SvelteStatic.Pkg01SourceText03Scope
import SvelteStatic.Pkg01SourceText03Targets
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.A11y
open SvelteStatic.Pkg01SourceText01

/-- The kind of a named export (sec-component-module-exports), with the form of its binding. -/
def ExportTarget.kind : ExportTarget → String
  | .binding b => if b.form == .snippet then "snippet" else "binding"
  | .unresolved _ => "unresolved"
  | .reexport .. => "reexport"
  | .namespace _ => "namespace"

/-- Whether a top-level node of a module is a re-export (source.export.reexport-not-local): the
    leaf of an export declaration with a `from` clause. -/
def isReexportLeaf : Es → Bool
  | .leaf t _ => t == "ExportNamedDeclaration" || t == "ExportAllDeclaration"
  | _ => false

/-- The output of `check-exports` for a Svelte module (source.export.reexport-not-local,
    source.import.internal-forbidden, source.import.before-after-update). -/
def runModuleOne (m : ModuleInput) (syn : JsSyntax) (items : List TopLevelItem) (side : SideTable)
    (co : OptValue) (filtered : List String) : Lean.Json :=
  let ids (l : List Ident) := l.map (fun i => (i.name, i.span.start))
  let ex := moduleExports syn items
  let show' (roots : List Es) :=
    (checkModuleFull ⟨roots, m.span, ex⟩ side co filtered).map (fun d => d.toJson.compress)
  Lean.Json.mkObj [
    ("exportsAgree", Lean.toJson (ids ex == ids m.exports)),
    ("reexportKept", Lean.toJson (show' (m.roots.filter (!isReexportLeaf ·)) == show' m.roots)),
    ("diagnostics", Lean.Json.arr
      ((checkModuleFull ⟨m.roots, m.span, ex⟩ side co filtered).map UDiag.toJson).toArray)]

/-- The output of `check-exports` for one input (sec-annex-d-static-imports-exports). -/
def runExportsOne (j : Lean.Json) : Except String Lean.Json := do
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
  match j.getObjVal? "module" with
  | .ok v => do
    let m : ModuleInput ← Lean.fromJson? v
    return runModuleOne m x.syn (itemsOf (moduleScript c)) side co filtered
  | .error _ =>
    let show' (c : Component) := (checkUnifiedFull u c).map (fun d => d.toJson.compress)
    let ds := show' c
    let varOk := x.mode == .runes &&
      (exportedDecls x).all (fun b => !(b.form == .var_) || !Barred x b)
    return Lean.Json.mkObj [
      ("mode", Lean.toJson (componentMode x.syn x.st x.opts c)),
      ("exports", Lean.toJson ((componentExports x.syn x.st c).map (fun e => [e.1, e.2.kind]))),
      ("snippets", Lean.Json.arr ((rootSnippets c).map (fun s => Lean.toJson
        (s.name.name, snippetExportable x.syn x.st c s))).toArray),
      ("reexportKept", Lean.toJson (show' (strip false c) == ds)),
      ("refs", Lean.Json.arr (x.refs.map (fun r => Lean.Json.mkObj [
        ("name", Lean.toJson r.name), ("start", Lean.toJson r.ref.span.start),
        ("binding", Lean.toJson (r.binding.map (·.span.start)))])).toArray),
      ("treesOk", Lean.toJson (treesOk u c)),
      ("varOk", Lean.toJson varOk),
      ("varKept", Lean.toJson (show' (strip true c) == ds)),
      ("diagnostics", Lean.Json.arr ((checkUnifiedFull u c).map UDiag.toJson).toArray)]

/-- The subcommand `check-exports` (sec-annex-d-static-imports-exports). -/
def checkExportsCommand : Command where
  name := "check-exports"
  summary := "the early errors of the imports and the exports of the scripts and of Svelte " ++
    "modules, with the named exports of the module of the component (input: the fields of " ++
    "check-unified, and module for a Svelte module; or an array of them)"
  run := runEach runExportsOne

end SvelteStatic.Pkg01SourceText03
