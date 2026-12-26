/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: the subcommand `css-match` of `svelte-model`
  (sec-annex-d-style-executable). It reads the content of a style element from its source text, analyzes it against
  a template (`pruneU`), and says which rules of the effective style sheet (`effectiveG`) apply to each element of a
  document that also has elements of other components. It runs the definitions that the theorems of
  `SvelteStyle/Pkg17Styling07*.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Sheet
import SvelteStyle.Pkg17Styling05Command

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01 SvelteStyle.Pkg17Styling05
open Lean (Json ToJson FromJson toJson fromJson?)

/-- An element of the document (sec-normative-references-dom): its name, its `class` attribute, the number of the element
    of the template of which it is an instance (none for an element of another component or of `{@html ...}`), and
    its child elements. -/
inductive DomNode where
  | mk (tag : String) (cls : Option String) (own : Option Nat) (kids : List DomNode)
deriving FromJson, Inhabited

/-- The document element for `css-match`: an element instance of the component bears the scope when its element is
    marked as scoped (css.scope.mark), and no other element does. -/
def DomNode.tree (m : Marks) : DomNode → Tree Nat
  | .mk tag cls own kids =>
    .mk { tag := tag, attrs := (cls.map fun c => ("class", c)).toList, src := own, bears := (own.map fun i => m.els.contains i).getD false }
      (kids.map (DomNode.tree m))

/-- The input of `css-match` (sec-annex-d-style-executable): the content of the style element, the template of the
    analysis, the values of its literals that are not strings (as for `css-full`), the document, and the property whose
    winning rule is asked for. -/
structure MatchInput where
  content : String
  template : List SvelteStyle.Node := []
  literals : List (String × JsPrim) := []
  dom : DomNode
  prop : String := "z-index"
deriving FromJson

/-- The output of `css-match` for one input (sec-annex-d-style-executable): whether the source has a syntax error;
    whether the numbers of the selectors are different (`distinct` and `unique`, the hypotheses `Distinct` and
    `Unique` of the theorems); the codes of the early errors; the positions in the content of the complex selectors that
    are reported; the effective selectors; and for each element of the document, in document order, whether it bears the scope, the
    properties that the effective rules give it, and those of the rule that wins for `prop`. -/
def matchRun (inp : MatchInput) : Json :=
  let source := SvelteSyntax.Pkg17Styling01.styleSource (stringToCps inp.content)
  let start := "<style>".length
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  match (Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt).bind (·.styles.head?) with
  | none => Json.mkObj [("syntaxError", toJson true)]
  | some s =>
    let sheet := ofSheet s.sheet
    let m := pruneU (AParams.fixZWith inp.literals) sheet inp.template
    let rules := effectiveG sheet m
    Json.mkObj [("syntaxError", toJson false), ("distinct", toJson (decide (Distinct sheet))), ("unique", toJson (decide (Unique sheet))),
      ("errors", toJson (sheetErrors sheet)),
      ("warnings", toJson ((warnings (AParams.fixZWith inp.literals) sheet inp.template).map (· - start))),
      ("effective", toJson (rules.map fun r => listText "S" r.sel)),
      ("elements", toJson ((treePos [] (inp.dom.tree m)).map fun p =>
        Json.mkObj [("scoped", toJson p.info.bears),
          ("props", toJson ((rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap (·.props)).eraseDups),
          ("wins", match Pkg17Styling08.winner Opq.none inp.prop p rules with
            | none => Json.null
            | some (_, r) => toJson r.props)]))]

/-- The subcommand `css-match`: an array of `MatchInput`, the outputs of `matchRun`
    (sec-annex-d-style-executable). -/
def matchCommand : SvelteCore.Command where
  name := "css-match"
  summary := "the rules of the effective style sheet that apply to each element of a document with elements of several components (sec-scoped-styles); input [{content, template, literals, dom, prop}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String MatchInput)
      pure (matchRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling07
