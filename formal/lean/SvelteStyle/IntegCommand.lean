/-
  Annex D.8 (SvelteStyle): the subcommand `css-int` of `svelte-model`
  (sec-annex-d-core-executable, sec-annex-d-style-executable): PruneStyleSheet with step 2.a.i of
  PossibleElementSiblings as corrected for `slot` attributes, as the specification states it
  (`slot0`) and with the correction of step 4.b (`slotP`), and a concrete render with the markup
  of components, `{@html ...}` content and named slots, which is a render of `RendI`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegAnalysis
import SvelteStyle.FullCommand

namespace SvelteStyle.Integ

open SvelteStyle
open Lean (Json ToJson FromJson toJson fromJson?)

/-- What the child component of the concrete render renders (sec-css-analysis-template): elements
    of its own markup before and after its children (`before`, `after`, by tag), optionally its
    children inside an element of its own (`wrap`), and the element with a `slot` attribute among
    its children inside an element of its own (`slotWrap`) or nowhere (`none`). -/
structure CompMarkup where
  before : Option (List String) := none
  after : Option (List String) := none
  wrap : Option String := none
  slotWrap : Option String := none
deriving FromJson, Inhabited

/-- An element that is not an element instance, without children (css.analysis.child-component,
    css.analysis.html-tag). -/
def leaf (tag : String) : Tree TRef := .mk { tag, attrs := [], src := none, bears := false } []

mutual

/-- The concrete render of `css-int` (sec-annex-d-style-executable): `renderNode`, except that a
    component renders `cfg.before`, its children (inside `cfg.wrap` if any) and `cfg.after`; an
    element with a `slot` attribute in the children of a component is rendered inside
    `cfg.slotWrap`, or not at all; and `{@html ...}` renders the elements `html`. -/
def renderI (cfg : CompMarkup) (html : List String) (c : List TFrame) : Node → List (Tree TRef)
  | n@(.el _ tag as k) =>
    let inst : Tree TRef := .mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFragI cfg html n 0 c 0 k)
    if slotSkip c as then
      match cfg.slotWrap with
      | some w => [.mk { tag := w, attrs := [], src := none, bears := false } [inst]]
      | none => []
    else [inst]
  | n@(.dyn _ (some tag) as k) => [.mk { tag, attrs := concreteAttrs as, src := some ⟨n, c⟩ } (renderFragI cfg html n 0 c 0 k)]
  | .dyn _ none _ _ => []
  | n@(.cond fs pick) => renderPickI cfg html n c 0 pick fs
  | n@(.each b a count) =>
    if count = 0 then renderOptI cfg html n c 1 a
    else (List.range count).flatMap fun _ => renderFragI cfg html n 0 c 0 b
  | n@(.comp k) =>
    let kids := renderFragI cfg html n 0 c 0 k
    let mid := match cfg.wrap with
      | some w => [.mk { tag := w, attrs := [], src := none, bears := false } kids]
      | none => kids
    (cfg.before.getD []).map leaf ++ mid ++ (cfg.after.getD []).map leaf
  | n@(.root k) => renderFragI cfg html n 0 c 0 k
  | .html => html.map leaf
  | _ => []

/-- `renderPick` for `renderI`. -/
def renderPickI (cfg : CompMarkup) (html : List String) (n : Node) (c : List TFrame) (i pick : Nat) :
    List (Option (List Node)) → List (Tree TRef)
  | [] => []
  | f :: fs => if i = pick then renderOptI cfg html n c i f else renderPickI cfg html n c (i + 1) pick fs

/-- `renderOpt` for `renderI`. -/
def renderOptI (cfg : CompMarkup) (html : List String) (n : Node) (c : List TFrame) (fi : Nat) :
    Option (List Node) → List (Tree TRef)
  | none => []
  | some f => renderFragI cfg html n fi c 0 f

/-- `renderFrag` for `renderI`. -/
def renderFragI (cfg : CompMarkup) (html : List String) (owner : Node) (fi : Nat) (c : List TFrame)
    (j : Nat) : List Node → List (Tree TRef)
  | [] => []
  | m :: ms => renderI cfg html (⟨owner, fi, j⟩ :: c) m ++ renderFragI cfg html owner fi c (j + 1) ms

end

/-- The document of the concrete render of `css-int`: the render under `main`, inside `body` and
    `html`, with the element instances of scoped elements bearing the scope (css.scope.mark). -/
def documentI (cfg : CompMarkup) (html : List String) (t : List Node) (m : Marks) : Tree TRef :=
  let rec mark : Tree TRef → Tree TRef
    | .mk i ks => .mk { i with bears := (i.src.map fun (s : TRef) => m.els.contains s.id).getD false } (ks.map mark)
  .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] }
    [.mk { tag := "main", attrs := [] } ((renderI cfg html [] (.root t)).map mark)]]

/-- The input of `css-int` (sec-annex-d-style-executable). -/
structure CssIntInput where
  template : List Node
  sheet : List Item
  scope : Option String := none
  staticMarks : Option Bool := none
  comp : Option CompMarkup := none
  html : Option (List String) := none
deriving FromJson

/-- The output of `css-int` (sec-annex-d-style-executable): the used complex selectors and the
    number of `css_unused_selector` warnings with `slotP` (`used`, `warnings`) and with `slot0`
    (`used0`, `warnings0`), the scoped elements with `slotP` and `slot0` (`scopedElements`,
    `scopedElements0`), the relative selectors marked for ScopeComplexSelector with `slotP` and
    `slot0` (`rels`, `rels0`), the effective selectors with `slotP`, and for
    every element below `main` in document order (element instances or not) its element id (or
    null), whether it bears the scope and the properties of the effective rules that match it. -/
def cssIntRun (inp : CssIntInput) : Json :=
  let sx := inp.staticMarks.getD true
  let m := pruneP slotP inp.sheet inp.template defaultFuel sx
  let m0 := pruneP slot0 inp.sheet inp.template defaultFuel sx
  let rules := effectiveFix inp.sheet m
  let doc := documentI (inp.comp.getD {}) (inp.html.getD []) inp.template m
  let ap := ((treePos [] doc).drop 3).map fun p =>
    (p.info.src.map (·.id), p.info.bears,
      (rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap (·.props) |>.eraseDups)
  Json.mkObj [
    ("errors", toJson (sheetErrors inp.sheet)),
    ("used", toJson m.used.eraseDups),
    ("used0", toJson m0.used.eraseDups),
    ("scopedElements", toJson m.els.eraseDups),
    ("scopedElements0", toJson m0.els.eraseDups),
    ("rels", toJson m.rels.eraseDups),
    ("rels0", toJson m0.rels.eraseDups),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("warnings0", toJson (warnItems m0.used inp.sheet)),
    ("effective", toJson (rules.map fun r => listText (inp.scope.getD "S") r.sel)),
    ("applied", toJson (ap.map fun (s, b, ps) =>
      Json.mkObj [("id", toJson s), ("scoped", toJson b), ("props", toJson ps)]))]

/-- The subcommand `css-int`: `CssIntInput` (an object or an array of objects), the output of
    `cssIntRun` (sec-annex-d-style-executable). -/
def cssIntCommand : SvelteCore.Command where
  name := "css-int"
  summary := "pruning with slot attributes, {@html} and component markup (sec-possibleelementsiblings, sec-prunestylesheet)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String CssIntInput)
        pure (cssIntRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String CssIntInput)
      pure (cssIntRun inp)

end SvelteStyle.Integ
