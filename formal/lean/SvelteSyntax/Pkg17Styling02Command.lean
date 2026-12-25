/-
  Annex D.4 (SvelteSyntax), work package 17-styling-02: the subcommand `css-code` of `svelte-model`,
  the code of the syntax error of a style sheet (sec-style-sheet-syntax-errors). It runs `cssStop`, which
  the theorems of `Pkg17Styling02Codes.lean` are about.
-/
import SvelteSyntax.Pkg17Styling02
import SvelteSyntax.Preprocess

namespace SvelteSyntax.Pkg17Styling02

open SvelteSyntax SvelteCore
open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css-code` (sec-annex-d-core-executable): the text before the content of a top-level
    `style` element, which ends with its start tag (default: `<style>`), and the text from the content on, with the end tag and
    what follows it, if the element has one. -/
structure CodeInput where
  before : Option String := none
  content : String
deriving FromJson

/-- The output of `css-code` for one input (sec-style-sheet-syntax-errors): the code (`null` if the
    content can be read), the reason, and its position in the content. The text is preprocessed first
    (sec-preprocesscomponentsource). -/
def codeRun (inp : CodeInput) : Json :=
  let before := stringToCps (inp.before.getD "<style>")
  let S := (preprocess (before ++ stringToCps inp.content)).source.toArray
  match cssStop S before.length with
  | none => Json.mkObj [("code", Json.null)]
  | some (r, p) => Json.mkObj [("code", toJson r.code), ("reason", toJson (toString (repr r))),
      ("at", toJson (p - before.length))]

/-- The subcommand `css-code` (sec-annex-d-core-executable). -/
def codeCommand : SvelteCore.Command where
  name := "css-code"
  summary := "the code of the syntax error of a style sheet (sec-style-sheet-syntax-errors); input [{before, content}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String CodeInput)
      pure (codeRun inp)
    pure (Json.arr outs)

end SvelteSyntax.Pkg17Styling02
