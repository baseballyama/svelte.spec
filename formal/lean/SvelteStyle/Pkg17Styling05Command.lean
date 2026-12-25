/-
  Annex D.8 (SvelteStyle), work package 17-styling-05: the subcommand `css-unused` of `svelte-model`
  (sec-annex-d-style-executable). It reads a component without expressions, with a `style` element at its
  end, from its source text, analyzes the style sheet against a template (`pruneU`), and gives the complex
  selectors that are reported (`warnings`, `reported`), the scoped elements and the rules that apply. It runs
  the definitions that the theorems of `SvelteStyle/Pkg17Styling05*.lean` are about.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling05Ignore
import SvelteStyle.Pkg17Styling01Command

namespace SvelteStyle.Pkg17Styling05

open SvelteStyle SvelteCore SvelteSyntax SvelteStyle.Pkg17Styling01
open Lean (Json ToJson FromJson toJson fromJson?)

/-- The input of `css-unused` (sec-annex-d-style-executable): the source text before the `style` element
    (without expressions), the content of the `style` element, the template of the analysis, the values of its
    literals that are not strings (as for `css-full`), whether the component is in runes mode, and elements
    outside the component (`outside`): for each the `class` attributes of its ancestors, the outermost first,
    and its own. -/
structure UnusedInput where
  before : String := ""
  content : String
  template : List SvelteStyle.Node := []
  literals : List (String × JsPrim) := []
  runes : Bool := false
  outside : List (List String) := []
deriving FromJson

/-- The position of an `i` element outside the component, in the body of a document, whose ancestors in the body
    are `i` elements, with the given `class` attributes, the outermost first (sec-normative-references-dom). -/
def outsidePos (classes : List String) : Pos TRef :=
  let info (c : String) : Info TRef := { tag := "i", attrs := [("class", c)] }
  let top : List (Frame TRef) := [⟨{ tag := "body", attrs := [] }, [], []⟩, ⟨{ tag := "html", attrs := [] }, [], []⟩]
  match classes.reverse with
  | [] => ⟨.mk (info "") [], top⟩
  | c :: up => ⟨.mk (info c) [], (up.map fun c => ⟨info c, [], []⟩) ++ top⟩

/-- The output of `css-unused` for one input (sec-annex-d-style-executable): whether the source has a syntax
    error; whether the complex selectors have different numbers (`distinct`, the hypothesis `Distinct` of the
    theorems); the codes of the early errors of the style sheet; the positions in the content of the complex
    selectors that are reported without (`warnings`) and with (`reported`) the comment before the style
    element, and of those that are used; the effective selectors; and for each element instance of the concrete
    render whether it bears the scope and the properties that the effective rules give it, and those that they
    give each element of `outside`. -/
def unusedRun (inp : UnusedInput) : Json :=
  let before := stringToCps inp.before
  let source := before ++ SvelteSyntax.Pkg17Styling01.styleSource (stringToCps inp.content)
  let start := before.length + "<style>".length
  let C : Build.Ctx := { S := source.toArray, ts := false, refs := {}, topLevel := fun _ => [] }
  match Full.constructFull C SvelteSyntax.Pkg17Styling01.noExt with
  | some c =>
    match c.styles.head? with
    | some s =>
      let sheet := ofSheet s.sheet
      let P := AParams.fixZWith inp.literals
      let m := pruneU P sheet inp.template
      let ws := warnings P sheet inp.template
      let rules := Pkg17Styling08.effectiveU sheet m
      let at_ (l : List Nat) : Json := toJson (l.map (· - start))
      Json.mkObj [("syntaxError", toJson false), ("distinct", toJson (decide (Distinct sheet))),
        ("errors", toJson (sheetErrors sheet)), ("warnings", at_ ws), ("reported", at_ (reported inp.runes c s ws)),
        ("used", at_ m.used.eraseDups), ("effective", toJson (rules.map fun r => listText "S" r.sel)),
        ("outside", toJson (inp.outside.map fun o =>
          ((rules.filter fun r => r.sel.any fun c => matchCx Opq.none c (outsidePos o)).flatMap (·.props)).eraseDups)),
        ("applied", toJson ((applied Opq.none rules (documentOf inp.template m)).map fun (e, ps) =>
          Json.mkObj [("id", toJson e.id), ("scoped", toJson (m.els.contains e.id)), ("props", toJson ps)]))]
    | none => Json.mkObj [("syntaxError", toJson true)]
  | none => Json.mkObj [("syntaxError", toJson true)]

/-- The subcommand `css-unused`: an array of `UnusedInput`, the outputs of `unusedRun`
    (sec-annex-d-style-executable). -/
def unusedCommand : SvelteCore.Command where
  name := "css-unused"
  summary := "the complex selectors of a style sheet that are reported with css_unused_selector, and the scoped elements (sec-css-unused-selector, sec-css-scoped-elements); input [{before, content, template, literals, runes, outside}]"
  run j := do
    let xs ← j.getArr?
    let outs ← xs.mapM fun x => do
      let inp ← (fromJson? x : Except String UnusedInput)
      pure (unusedRun inp)
    pure (Json.arr outs)

end SvelteStyle.Pkg17Styling05
