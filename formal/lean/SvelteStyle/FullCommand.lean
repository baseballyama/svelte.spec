/-
  Annex D.8 (SvelteStyle): the subcommand `css-full` of `svelte-model`, the style sheet as the
  specification now states it (sec-annex-d-core-executable, sec-annex-d-style-executable): the
  early errors of the style sheet (sec-style-early-errors-list), PruneStyleSheet with the
  corrections of NestedSiblings and Gather (`pruneFix`), and the effective selectors with the
  corrected step 2.c.iii of ScopeComplexSelector (`effectiveFix`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullLiterals
import SvelteStyle.Command

namespace SvelteStyle

open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css-full` (sec-annex-d-style-executable): the input of `css`, the JavaScript
    values of the literals of the template that are not strings (`literals`, keyed by the String of
    the model's literal, sec-possibleattributevalues step 1), and classes of the document element
    (`rootClasses`). -/
structure CssFullInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  staticMarks : Option Bool := none
  literals : Option (List (String × JsPrim)) := none
  rootClasses : Option (List String) := none
deriving FromJson

/-- The output of `css-full` for one style sheet and template (sec-annex-d-style-executable):
    the codes of the early errors of the style sheet (`errors`, sec-style-early-errors-list) and,
    as for `css`, the used complex selectors, the scoped elements, the number of
    `css_unused_selector` warnings, the effective selectors and the properties that the effective
    rules give each element instance of the concrete render, with `pruneFixWith` and
    `effectiveFix` (sec-prunestylesheet, sec-effective-selector); with `rootClasses`, also the
    properties that the effective rules give the document element when it has those classes
    (`rootProps`). -/
def cssFullRun (inp : CssFullInput) : Json :=
  let m := pruneFixWith (inp.literals.getD []) inp.sheet inp.template defaultFuel
    (inp.staticMarks.getD true)
  let rules := effectiveFix inp.sheet m
  let doc := documentOf inp.template m
  let ap := applied Opq.none rules doc
  let rootProps : List (String × Json) := match inp.rootClasses with
    | none => []
    | some cls =>
      let doc' : Tree TRef := .mk { tag := "html", attrs := [("class", " ".intercalate cls)] } doc.kids
      let p : Pos TRef := ⟨doc', []⟩
      [("rootProps", toJson ((rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap
        (·.props) |>.eraseDups))]
  Json.mkObj ([
    ("errors", toJson (sheetErrors inp.sheet)),
    ("used", toJson m.used.eraseDups),
    ("scopedElements", toJson m.els.eraseDups),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("effective", toJson (rules.map fun r => listText (inp.scope.getD "S") r.sel)),
    ("applied", toJson (ap.map fun (s, ps) =>
      Json.mkObj [("id", toJson s.id), ("scoped", toJson (m.els.contains s.id)),
        ("props", toJson ps)]))] ++ rootProps)

/-- The subcommand `css-full`: `CssFullInput` (an object or an array of objects), the output of
    `cssFullRun` (sec-annex-d-style-executable). -/
def cssFullCommand : SvelteCore.Command where
  name := "css-full"
  summary := "early errors, corrected pruning and scoping of a style sheet (sec-style-early-errors-list, sec-prunestylesheet)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String CssFullInput)
        pure (cssFullRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String CssFullInput)
      pure (cssFullRun inp)

end SvelteStyle
