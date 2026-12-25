/-
  Annex D.6 (SvelteRender), package 10-template-tags-04: the subcommand `exported-snippet` of
  `svelte-model` (sec-annex-d-core-executable): a component that renders the snippets that another
  component exports (snippet.export.valid).

  Input: an object, or an array of objects, `{"exporter": E, "values": S, "importer": [Node],
  "links": [[exported, local], ...], "steps": [S, ...]}`, where `E` has the fields of the input of
  `check-ext` (`component`, `syntax`, `static`, `options`, `es`) and a scope `S` is a list of names
  and expression texts of the tiny language: the values of the module script of the exporter, and
  the values of the instance script of the importer at the mount and at each update.

  Output: `exports`, the names of `moduleExports`; `distinctIds`, the hypothesis of
  `export_rendered` about the snippet table; and `steps`, the DOM of the importer after each step,
  `{"html": string}` or `{"error": ...}`.
-/
import SvelteRender.Command
import SvelteRender.Pkg10TemplateTags04
import SvelteStatic.UnifiedCommand

namespace SvelteRender.Pkg10TemplateTags04

open Lean SvelteCore SvelteRender.Cmd SvelteRender.Tiny SvelteStatic SvelteStatic.Es SvelteStatic.Unified

/-- The input of `exported-snippet`. (sec-annex-d-core-executable) -/
structure ExportedIn where
  values : List (String × String) := []
  importer : Fragment
  links : List (String × String)
  steps : List (List (String × String))
deriving FromJson

/-- Lowers the exporter and the importer into one program (`Unify.lowerComponent`), gives the
    imports of the importer the values of `moduleExports`, then mounts the importer and updates it
    for each step. (sec-annex-d-core-executable) -/
def runExportedOne (j : Json) : Except String Json := do
  let inp : ExportedIn ← fromJson? j
  let ej ← j.getObjVal? "exporter"
  let i : CheckInput ← fromJson? ej
  let gs : List PlacedGroup ← fieldD ej "es" []
  let es := SvelteStatic.Pkg01SourceText03.componentExports (uSyn gs i.«syntax»)
    (uSt gs i.«syntax» i.«static») i.component
  let (ns, s1) ← Unify.lowerComponent [] Tiny.renderCall i.component.fragment {}
  let (main, s2) ← Unify.lowerComponent [] Tiny.renderCall inp.importer s1
  let P : Prog := { snippets := s2.snippets, comps := [] }
  let m ← stepScope inp.values
  let ex := moduleExports m ns es
  let mut out : Array Json := #[]
  let mut cur : Option (List (Inst TV)) := none
  let mut g := 0
  for st in inp.steps do
    let sc := importScope ex inp.links ++ (← stepScope st)
    let res := match cur with
      | none => mount P ctx g 64 [] sc main
      | some is => update P ctx g 64 [] sc main is
    match res with
    | .ok is =>
      out := out.push (Json.mkObj [("html", Json.str (canon (Tree.stripL (Inst.viewL is))))])
      cur := some is
    | .error e =>
      out := out.push (errJson e)
      cur := none
    g := g + 1
  return Json.mkObj [("exports", toJson (ex.map (·.1))),
    ("distinctIds", toJson (decide (P.snippets.map (·.1)).Nodup)), ("steps", Json.arr out)]

/-- The subcommand `exported-snippet`. (sec-annex-d-core-executable) -/
def command : SvelteCore.Command where
  name := "exported-snippet"
  summary := "the DOM of a component that renders the snippets that another component exports " ++
    "(input: {exporter, values, importer, links, steps}, or an array of them)"
  run := SvelteStatic.Es.runEach runExportedOne

/-- The commands of the package. -/
def commands : List SvelteCore.Command := [command]

end SvelteRender.Pkg10TemplateTags04
