/-
  Annex D.8 (SvelteStyle), work package 17-styling-01: the subcommand `css-source` of
  `svelte-model`, which reads the style sheet of a component from its source text (sec-style-sheet-syntax)
  and analyzes the sheet that it constructs (sec-css-selector-analysis). It runs the definitions that the
  theorems of `SvelteSyntax/Pkg17Styling01*.lean` and `SvelteStyle/Pkg17Styling01.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling01
import SvelteStyle.FullCommand
import SvelteSyntax.SyntaxIntErrors

namespace SvelteStyle.Pkg17Styling01

open SvelteStyle SvelteCore SvelteSyntax
open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css-source` (sec-annex-d-style-executable): the content of a `style` element, the
    markup that follows the element, without external nonterminals, and the same markup as the
    template of the analysis. -/
structure SourceInput where
  content : String
  markup : String := ""
  template : List Node := []
  scope : Option String := none
deriving FromJson

/-- An item of a block, its kind and text (sec-style-sheet-abstract-syntax). -/
def itemJson (C : Build.Ctx) (n : CssNode) : Json :=
  let sp := SvelteSyntax.Pkg17Styling01.nodeSpan n
  let text := C.str sp.start sp.stop
  match n with
  | .rule r => Json.mkObj [("rule", toJson text), ("items", toJson r.block.length)]
  | .atRule a => Json.mkObj [("atRule", toJson a.name), ("prelude", toJson a.prelude), ("text", toJson text)]
  | .declaration d => Json.mkObj [("property", toJson d.property), ("value", toJson d.value)]

/-- The output of `css-source` for one input (sec-annex-d-style-executable): whether the content is a
    well-formed style sheet by itself (`wellFormed`, `wellFormedB`); for the component
    `<style>content</style>markup`, the code of its syntax error (`syntaxError`), or the top-level items
    of its style sheet (`items`), the items of their blocks (`blocks`), and the output of `css-full`
    (`analysis`) for the sheet `ofSheet` of its abstract syntax. -/
def sourceRun (inp : SourceInput) : Json :=
  let content := stringToCps inp.content
  let source := SvelteSyntax.Pkg17Styling01.styleSource content ++ stringToCps inp.markup
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  let X := SvelteSyntax.Pkg17Styling01.noExt
  let wf := ("wellFormed", toJson (SvelteSyntax.Pkg17Styling01.wellFormedB content))
  match Full.constructFull C X with
  | some c =>
    let sheet : StyleSheet := (c.styles.head?.map (·.sheet)).getD { children := [], span := ⟨0, 0⟩ }
    let blocks := sheet.children.filterMap fun
      | .rule r => some (r.block.map (itemJson C))
      | _ => none
    Json.mkObj [wf, ("syntaxError", Json.null),
      ("items", toJson (sheet.children.map (itemJson C))), ("blocks", toJson blocks),
      ("analysis", cssFullRun { template := inp.template, sheet := ofSheet sheet, scope := inp.scope })]
  | none =>
    let code := (Int.syntaxErrorInt C.S X none (fun _ => none)).map (·.code)
    Json.mkObj [wf, ("syntaxError", toJson code)]

/-- The subcommand `css-source`: an array of `SourceInput`, the outputs of `sourceRun`
    (sec-annex-d-style-executable). -/
def sourceCommand : SvelteCore.Command where
  name := "css-source"
  summary := "the style sheet of a component read from its source text, and its analysis (sec-style-sheet-syntax, sec-prunestylesheet); input [{content, markup, template, scope}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String SourceInput)
      pure (sourceRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling01
