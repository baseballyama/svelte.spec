/-
  Annex D.8 (SvelteStyle): the subcommand `css` of `svelte-model` (sec-annex-d-core-executable,
  sec-annex-d-style-executable).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Sheet

namespace SvelteStyle

open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css`: the template, the style sheet, the class name that stands for the scope in
    the CSS text of the output (default `S`), and whether PruneStyleSheet adds the marking of
    `staticUsed` (default true, PruneStyleSheet as sec-prunestylesheet specifies it; false leaves
    out its step 1)
    (sec-annex-d-style-executable). -/
structure CssInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  staticMarks : Option Bool := none
deriving FromJson

/-- The output of `css` for one style sheet and template (sec-annex-d-style-executable). -/
def cssRun (inp : CssInput) : Json :=
  let m := prune inp.sheet inp.template defaultFuel (inp.staticMarks.getD true)
  let rules := effective inp.sheet m
  let doc := documentOf inp.template m
  let ap := applied Opq.none rules doc
  Json.mkObj [
    ("used", toJson m.used.eraseDups),
    ("scopedElements", toJson m.els.eraseDups),
    ("scopedRelatives", toJson m.rels.eraseDups),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("effective", toJson (rules.map fun r => listText (inp.scope.getD "S") r.sel)),
    ("applied", toJson (ap.map fun (s, ps) =>
      Json.mkObj [("id", toJson s.id), ("scoped", toJson (m.els.contains s.id)),
        ("props", toJson ps)]))]

/-- The subcommand `css`: reads an object (or an array of objects) with the fields `template`,
    `sheet` and optionally `scope`, and writes for each the used complex selectors, the scoped
    elements and relative selectors, the number of `css_unused_selector` warnings, the effective
    rules (with nesting resolved) and, for each element instance of the concrete render in
    document order, whether it bears the scope and the properties that the effective rules give it
    (sec-annex-d-style-executable). -/
def cssCommand : SvelteCore.Command where
  name := "css"
  summary := "prune and scope a style sheet against a template (sec-css-selector-analysis, sec-scoped-styles)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String CssInput)
        pure (cssRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String CssInput)
      pure (cssRun inp)

end SvelteStyle
