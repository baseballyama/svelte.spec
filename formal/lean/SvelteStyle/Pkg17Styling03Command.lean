/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: the subcommand `css-errors` of `svelte-model`,
  the early errors of the style sheet of a component read from its source text
  (sec-style-early-errors-list). It runs the two definitions that the theorems of
  `Pkg17Styling03Iff.lean` and `Pkg17Styling03Static.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling03Static
import SvelteStyle.Pkg17Styling01Command

namespace SvelteStyle.Pkg17Styling03

open SvelteStyle SvelteCore SvelteSyntax
open Lean (Json toJson)

/-- The output of `css-errors` for the content of a `style` element (sec-annex-d-style-executable):
    the code of its syntax error (`syntaxError`), or the codes that `sheetErrors` gives (`errors`), the
    codes that `SvelteStatic.Css.sheetDiags` gives (`static`), and whether the nesting selectors of
    each rule have different spans (`distinct`, the hypothesis of `reports_nesting`). -/
def errorsRun (content : String) : Json :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (stringToCps content)
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  let X := SvelteSyntax.Pkg17Styling01.noExt
  match Full.constructFull C X with
  | some c =>
    let sheet : StyleSheet := (c.styles.head?.map (·.sheet)).getD { children := [], span := ⟨0, 0⟩ }
    Json.mkObj [("syntaxError", Json.null),
      ("errors", toJson (sheetErrors (Pkg17Styling01.ofSheet sheet)).eraseDups),
      ("static", toJson (texts (SvelteStatic.Css.sheetDiags sheet)).eraseDups),
      ("distinct", toJson (distinctNesting sheet))]
  | none =>
    let code := (Int.syntaxErrorInt C.S X none (fun _ => none)).map (·.code)
    Json.mkObj [("syntaxError", toJson code)]

/-- The subcommand `css-errors`: an array of contents of `style` elements, the outputs of `errorsRun`
    (sec-annex-d-style-executable). -/
def errorsCommand : SvelteCore.Command where
  name := "css-errors"
  summary := "the early errors of the style sheet of a component read from its source text (sec-style-early-errors-list); input [content]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do pure (errorsRun (← x.getStr?))
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling03
