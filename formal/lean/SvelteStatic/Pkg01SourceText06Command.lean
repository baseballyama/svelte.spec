/-
  Annex D.3 (SvelteStatic), work package 01-source-text-06: the subcommand `check-scripts` of
  `svelte-model` (sec-annex-d-core-executable).

  Input: that of `check-ignores` (Pkg02Markup05Command.lean). Output: `mode`; `diagnostics`, the list
  `checkIgnores`; `tagError`, the error of the attributes of the scripts that is reported
  (`attribute_check_order`); `styles`, the number of the styles; `comments`, what ScriptIgnoreComment
  finds for each script; and the values of the hypotheses of the theorems: `spansNested`, `outside`
  (`Outside`, for each attribute of a script) and `inCode` (`InCode`, for each warning in the content of a
  script); and `unread`: whether the check gives the same list for other values of the `generics`
  attributes and other attributes of the styles (`checkIgnores_retag`).
-/
import SvelteStatic.Pkg01SourceText06Frame
import SvelteStatic.Pkg01SourceText06Nested
import SvelteStatic.UnifiedCommand

namespace SvelteStatic.Pkg01SourceText06

open SvelteCore SvelteStatic.Unified SvelteStatic.Es SvelteStatic.A11y SvelteStatic.Pkg02Markup05

/-- The output of `check-scripts` for one input (sec-annex-d-core-executable). -/
def runScriptsOne (j : Lean.Json) : Except String Lean.Json := do
  let i : CheckInput ← Lean.fromJson? j
  let codes : CodesTable ← fieldD j "codes" {}
  let co : OptValue ← fieldD j "compileOptions" i.options.toCompile
  let filtered : List String ← fieldD j "filtered" []
  let gs : List PlacedGroup ← fieldD j "es" []
  let renderer : RendererOption ← fieldD j "renderer" .unset
  let text : TextTable ← match j.getObjVal? "text" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => Lean.fromJson? v
  let side ← match j.getObjVal? "side" with
    | .ok Lean.Json.null | .error _ => pure {}
    | .ok v => SideTable.ofJson v
  let js : JsFacts ← Lean.fromJson? (← j.getObjVal? "js")
  let u : UInput :=
    ⟨gs, i.«syntax», i.«static», codes.toJsCodes, co, filtered, renderer, text, side⟩
  let c := i.component
  let ds := checkIgnores u js c
  let nested := c.styles.map (fun s => ({ s with attributes := [⟨"{", some "<", noSpan⟩, ⟨"<", none, noSpan⟩] } : Style))
  let other := { retag (fun _ => some "< T,") (·.attributes) c with styles := if c.styles.all (fun s => decide (Distinct s.attributes)) then nested else c.styles }
  return Lean.Json.mkObj
    [("mode", Lean.toJson (u.ctx c).mode),
     ("diagnostics", Lean.Json.arr (ds.map UDiag.toJson).toArray),
     ("tagError", ((tagError ds).map UDiag.toJson).getD .null),
     ("styles", Lean.toJson c.styles.length),
     ("comments", Lean.toJson (c.scripts.map (scriptIgnoreComment c))),
     ("spansNested", Lean.toJson (spansNestedB (stOf u) c)),
     ("outside", Lean.toJson (c.scripts.all (fun s => s.attributes.all (fun a => outsideB js c a.span)))),
     ("inCode", Lean.toJson (c.scripts.all (fun s => ds.all (fun d => d.severity == .error ||
       !s.content.span.contains d.span || inCodeB c s d.span)))),
     ("unread", Lean.toJson (decide (checkIgnores u js other = ds)))]

/-- The subcommand `check-scripts` (sec-annex-d-core-executable). -/
def checkScriptsCommand : Command where
  name := "check-scripts"
  summary := "check-ignores with the error of the script attributes, the comments before the scripts " ++
    "and the hypotheses of the theorems (input: that of check-ignores)"
  run := runEach runScriptsOne

end SvelteStatic.Pkg01SourceText06
