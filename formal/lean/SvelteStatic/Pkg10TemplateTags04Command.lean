/-
  Annex D.3 (SvelteStatic), package 10-template-tags-04: the subcommand `template-names` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: an object, or an array of objects, with the fields of the inputs of `scopes`,
  `check-exports` and `check-assignments`: `component`, `syntax`, `static`, `options`, `es` and
  `trees`. Output: `scopes`, what every reference denotes and the errors of `check`;
  `exports`, the named exports of the module and the diagnostics of `checkUnifiedFull`;
  `assignments`, the diagnostics of `checkComponent`; and `hypotheses`, the hypotheses of
  `export_valid` about the export specifiers: that no two stand at the same place and that the
  exported names are distinct. The other hypotheses are in `scopes`.
-/
import SvelteStatic.Pkg03Scoping01Command
import SvelteStatic.Pkg03Scoping03Command
import SvelteStatic.Pkg01SourceText03Command

namespace SvelteStatic.Pkg10TemplateTags04

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText03

/-- The export specifiers of the module script without a `from` clause
    (sec-script-exports-early-errors), the list of `ModuleSpecifier`. -/
def moduleSpecifiers (c : Component) : List ExportSpecifier :=
  (itemsOf (moduleScript c)).flatMap fun
    | .exportNamed specs none _ => specs.filter (!·.typeOnly)
    | _ => []

theorem mem_moduleSpecifiers {c : Component} {s : ExportSpecifier} :
    s ∈ moduleSpecifiers c ↔ ModuleSpecifier c s := by
  unfold moduleSpecifiers ModuleSpecifier
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨it, h, hs⟩
    split at hs
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hs
      exact ⟨_, _, h, h1, by simpa using h2⟩
    · cases hs
  · rintro ⟨specs, code, h, h1, h2⟩
    exact ⟨_, h, List.mem_filter.mpr ⟨h1, by simp [h2]⟩⟩

/-- Export specifiers with distinct places are determined by their place (the hypothesis `h2` of
    `export_valid`, source.export.snippet). -/
theorem specifier_unique {c : Component} (h : ((moduleSpecifiers c).map (·.span)).Nodup)
    {s : ExportSpecifier} (hs : ModuleSpecifier c s) :
    ∀ s', ModuleSpecifier c s' → s'.span = s.span → s' = s := by
  have key : ∀ l : List ExportSpecifier, (l.map (·.span)).Nodup → ∀ a ∈ l, ∀ b ∈ l,
      b.span = a.span → b = a := by
    intro l
    induction l with
    | nil => intro _ _ h; cases h
    | cons x l ih =>
      intro hn a ha b hb hab
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
      rcases List.mem_cons.mp ha with rfl | ha'
      · rcases List.mem_cons.mp hb with h | hb'
        · exact h
        · exact (hn.1 b hb' hab).elim
      · rcases List.mem_cons.mp hb with rfl | hb'
        · exact (hn.1 a ha' hab.symm).elim
        · exact ih hn.2 a ha' b hb' hab
  exact fun s' hs' he => key _ h s (mem_moduleSpecifiers.mpr hs) s' (mem_moduleSpecifiers.mpr hs') he

/-- The output of `template-names` for one input: the results of the functions that the theorems of
    the package are about. (sec-annex-d-core-executable) -/
def runNamesOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let gs : List PlacedGroup ← fieldD j "es" []
  let es := componentExports (uSyn gs i.«syntax») (uSt gs i.«syntax» i.«static») i.component
  return Lean.Json.mkObj [
    ("scopes", ← Pkg03Scoping01.runScopesOne j),
    ("exports", ← runExportsOne j),
    ("assignments", ← Pkg03Scoping03.runOne j),
    ("hypotheses", Lean.Json.mkObj [
      ("specifiers", Lean.toJson (decide ((moduleSpecifiers i.component).map (·.span)).Nodup)),
      ("exportedNames", Lean.toJson (decide (es.map (·.1)).Nodup))])]

/-- The subcommand `template-names`. (sec-annex-d-core-executable) -/
def command : Command where
  name := "template-names"
  summary := "the names that snippet blocks, const tags and declaration tags declare: what every " ++
    "reference denotes, the exports of the module, and the errors of duplicates, exports and " ++
    "assignments (input: the fields of scopes, check-exports and check-assignments, or an array)"
  run := runEach runNamesOne

/-- The commands of the package. -/
def commands : List Command := [command]

end SvelteStatic.Pkg10TemplateTags04
