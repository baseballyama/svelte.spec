/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: the subcommand `css-sheet` of `svelte-model`
  (sec-annex-d-style-executable). It reads the content of a style element from its source text, analyzes it against a
  template (`pruneU`), and gives the effective style sheet with its at-rules, declarations and keyframes (`effSheet`), read as
  plain CSS (`readCss`), with the elements of a document that each declaration applies to. It runs the definitions that the
  theorems of `SvelteStyle/Pkg17Styling09*.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling09Unused
import SvelteStyle.Pkg17Styling07Command

namespace SvelteStyle.Pkg17Styling09

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01 SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07
open Lean (Json FromJson toJson fromJson?)

/-- The tree in which every element has the attributes `l` too (css.scope.unused). -/
def gain (l : List (String × String)) : Tree Nat → Tree Nat
  | .mk i kids => .mk { i with attrs := i.attrs ++ l } (kids.map (gain l))

/-- The input of `css-sheet` (sec-annex-d-style-executable): the content of the style element, the template of the
    analysis, the documents, for each document the attributes that every element has got in it (none if there is no entry), and the
    hash of the scope. -/
structure SheetInput where
  content : String
  template : List SvelteStyle.Node := []
  doms : List DomNode := []
  gains : List (List (String × String)) := []
  hash : String := "S"
deriving FromJson

/-- The rules in the block of a keyframes at-rule (css.keyframes.unused-exempt): their selectors and declarations. -/
def frames : List Item → List Json
  | [] => []
  | .rule sel block :: is => Json.mkObj [("sel", toJson (listText "" sel)),
      ("decls", toJson (block.filterMap fun | .decl p v => some [p, v] | _ => none))] :: frames is
  | _ :: is => frames is

/-- The numbers of the positions that some selector of the list matches (`eff_applies`, css.scope.unused); none without a
    selector list. -/
def appliesTo (sel : Option (List Cx)) (ps : List (Pos Nat)) : List Nat :=
  match sel with
  | none => []
  | some S => (ps.zipIdx.filter fun x => S.any fun c => matchCx Opq.none c x.1).map (·.2)

/-- The output of `css-sheet` for one input (sec-annex-d-style-executable): whether the source has a syntax error; the
    hypotheses of the theorems (`Numbered`, `noEmpty`, `clean`); the codes of the early errors; the positions of the complex
    selectors that are reported; the declarations of the effective style sheet in order, each with the at-rules around it, the
    selector list and, for each document, the numbers of the elements that it applies to, in document order; and the at-rules
    of the effective style sheet, with the content of keyframes. -/
def sheetRun (inp : SheetInput) : Json :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (stringToCps inp.content)
  let start := "<style>".length
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  match (Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt).bind (·.styles.head?) with
  | none => Json.mkObj [("syntaxError", toJson true)]
  | some s =>
    let sheet := ofSheet s.sheet
    let P := AParams.fixZWith []
    let m := pruneU P sheet inp.template
    let eff := effSheet (kfScopedName inp.hash) sheet m
    let docs := inp.doms.zipIdx.map fun (d, i) => treePos [] (gain (inp.gains.getD i []) (d.tree m))
    Json.mkObj [("syntaxError", toJson false),
      ("parsed", toJson (decide (Numbered sheet) && noEmpty sheet && clean sheet)),
      ("errors", toJson (sheetErrors sheet)),
      ("warnings", toJson ((warnings P sheet inp.template).map (· - start))),
      ("decls", toJson ((readCss [] none eff).map fun d => Json.mkObj [
        ("around", toJson (d.around.map fun (n, p) => [n, p])),
        ("sel", toJson (d.sel.map (listText "S"))),
        ("applies", toJson (docs.map (appliesTo d.sel))),
        ("prop", toJson d.prop), ("value", toJson d.value)])),
      ("ats", toJson ((atsCss eff).map fun (n, p, b) => Json.mkObj [("name", toJson n), ("prelude", toJson p),
        ("block", toJson b.isSome),
        ("frames", if isKeyframes n then toJson (frames (b.getD [])) else Json.null)]))]

/-- The subcommand `css-sheet`: an array of `SheetInput`, the outputs of `sheetRun`
    (sec-annex-d-style-executable). -/
def sheetCommand : SvelteCore.Command where
  name := "css-sheet"
  summary := "the effective style sheet with its at-rules, declarations and keyframes, and the elements that each declaration applies to (sec-effective-style-sheet, sec-css-keyframes-effective); input [{content, template, doms, gains, hash}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String SheetInput)
      pure (sheetRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling09
