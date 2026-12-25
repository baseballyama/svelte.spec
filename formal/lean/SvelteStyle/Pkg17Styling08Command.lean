/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: the subcommand `css-specificity` of
  `svelte-model`, which runs the definitions that the theorems on specificity are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Marks
import SvelteStyle.IntegCommand

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle
open Lean (Json ToJson FromJson toJson fromJson?)

/-! ## The subcommand `css-specificity` -/

/-- The input of `css-specificity`: a template, a style sheet, the class name that stands for the
    scope in the output, the properties whose winning rules are asked for, and what `{@html ...}`
    renders
    (sec-annex-d-style-executable). -/
structure SpcInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  props : List String
  /-- The names of elements that `{@html ...}` renders (without children); they are not elements of
      the component. -/
  html : List String := []
deriving FromJson

/-- The output of `css-specificity` (sec-annex-d-style-executable): the early errors; whether the
    selectors satisfy the hypotheses of the theorems of this package (`synItems` and `wfItems`);
    the effective rules with the specificity of each complex selector; the number of warnings; and
    for each element of the document below the mount target, in document order, whether or not it is
    an element instance of the component, for each property of `props`, the declarations of the
    winning rule and its specificity (css.scope.specificity). -/
def spcRun (inp : SpcInput) : Json :=
  let m := Integ.pruneSlot inp.sheet inp.template
  let rules := effectiveU inp.sheet m
  let doc := Integ.documentI {} inp.html inp.template m
  let ps := (treePos [] doc).drop 3
  Json.mkObj [
    ("errors", toJson (sheetErrors inp.sheet)),
    ("syn", toJson (synItems inp.sheet)),
    ("wf", toJson (wfItems m.used inp.sheet)),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("rules", toJson (rules.map fun r => Json.mkObj [
      ("sel", toJson (r.sel.map (Cx.text (inp.scope.getD "S")))),
      ("spc", toJson (r.sel.map fun c => let s := effSpc c; [s.a, s.b, s.c])),
      ("props", toJson r.props)])),
    ("winners", toJson (ps.map fun p => inp.props.map fun q =>
      match winner Opq.none q p rules with
      | none => Json.null
      | some (s, r) => Json.mkObj [("spc", toJson [s.a, s.b, s.c]), ("props", toJson r.props)]))]

/-- The subcommand `css-specificity`: `SpcInput` (an object or an array of objects), the output of
    `spcRun` (sec-annex-d-style-executable). -/
def spcCommand : SvelteCore.Command where
  name := "css-specificity"
  summary := "specificities of the effective selectors and the winning rules (sec-scoped-styles-runtime)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String SpcInput)
        pure (spcRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String SpcInput)
      pure (spcRun inp)

end SvelteStyle.Pkg17Styling08
