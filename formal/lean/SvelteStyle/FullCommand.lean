/-
  Annex D.8 (SvelteStyle): the subcommand `css-full` of `svelte-model`, the style sheet as the
  specification now states it (sec-annex-d-core-executable, sec-annex-d-style-executable): the
  early errors of the style sheet (sec-style-early-errors-list), PruneStyleSheet with the
  corrections of NestedSiblings and Gather and the correction of step 4.b of NestedSiblings for
  components that may render nothing (`AParams.fixZWith`, the analysis of
  `SvelteStyle/ExtZeroAnalysis.lean` with typed literals), and the effective selectors with the
  corrected step 2.c.iii of ScopeComplexSelector (`effectiveFix`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullLiterals
import SvelteStyle.ExtZeroAnalysis
import SvelteStyle.FullEscapes
import SvelteStyle.Command

namespace SvelteStyle

open Lean (Json ToJson FromJson toJson fromJson?)

/-- The analysis of the specification with typed literals (sec-css-selector-analysis,
    sec-possibleattributevalues): PossibleElementSiblings with step 4.b of NestedSiblings as
    corrected for components that may render nothing (sec-possibleelementsiblings), and the
    possible values of `AParams.fixWith`. -/
def AParams.fixZWith (lits : List (String × JsPrim)) : AParams :=
  ⟨ZeroFix.possibleSiblingsFix, possibleValuesFixWith lits⟩

/-- The input of `css-full` (sec-annex-d-style-executable): the input of `css`, the JavaScript
    values of the literals of the template that are not strings (`literals`, keyed by the String of
    the model's literal, sec-possibleattributevalues step 1), classes of the document element
    (`rootClasses`), and whether the values of attribute selectors are given as they are written,
    with escapes (`rawValues`, css.analysis.attribute-value-escapes; `decodeItems`). -/
structure CssFullInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  staticMarks : Option Bool := none
  literals : Option (List (String × JsPrim)) := none
  rootClasses : Option (List String) := none
  rawValues : Option Bool := none
deriving FromJson

/-- The nonempty tokens of a declaration value that contain no string (step 4 of
    sec-css-keyframes-effective), as text. -/
def kfPlainTokens (v : String) : List String :=
  (kfTokens v).filterMap fun t => if t.1 then some t.2 else none

/-- The keyframes part of the output of `css-full` (sec-css-keyframes-effective), with the scoped
    keyframes name `kfScopedName`: the local keyframes names (`local`), for each keyframes at-rule
    its effective name (`names`), and for each `animation` and `animation-name` declaration the
    tokens of its value in the effective style sheet (`animations`). -/
def keyframesJson (hash : String) (sheet : List Item) : Json :=
  let eff := kfSheet (kfScopedName hash) sheet
  Json.mkObj [
    ("local", toJson (localKeyframes sheet).eraseDups),
    ("names", toJson ((kfRules false eff).map (·.2))),
    ("animations", toJson ((animValues eff).map kfPlainTokens))]

/-- The output of `css-full` for one style sheet and template (sec-annex-d-style-executable):
    the codes of the early errors of the style sheet (`errors`, sec-style-early-errors-list) and,
    as for `css`, the used complex selectors, the scoped elements, the number of
    `css_unused_selector` warnings, the effective selectors and the properties that the effective
    rules give each element instance of the concrete render, with PruneStyleSheet over
    `AParams.fixZWith` and `effectiveFix` (sec-prunestylesheet, sec-effective-selector); the keyframes
    (`keyframes`, `keyframesJson`); with `rootClasses`, also the
    properties that the effective rules give the document element when it has those classes
    (`rootProps`). -/
def cssFullRun (inp0 : CssFullInput) : Json :=
  let inp := if inp0.rawValues == some true then { inp0 with sheet := decodeItems inp0.sheet } else inp0
  let m := pruneP (AParams.fixZWith (inp.literals.getD [])) inp.sheet inp.template defaultFuel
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
        ("props", toJson ps)])),
    ("keyframes", keyframesJson (inp.scope.getD "S") inp.sheet)] ++ rootProps)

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
