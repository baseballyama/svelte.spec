/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the subcommand `css-slots` of
  `svelte-model` (sec-annex-d-core-executable, sec-annex-d-style-executable). It reads the input of
  `css-named`, runs PruneStyleSheet with the analysis `slotV` (`R17SlotsOrder.lean`: the specified
  search plus, with the value probably, the elements with the same element ancestors that may
  precede the start in the order of the template, when the start or the candidate is passed to a
  slot) and, for comparison, with `slotU` (`R17Slots.lean`) and as specified (`slotP`), and renders
  the template as `css-named` does. `cssSlots_sound` says that every selector that matches an
  element of that render is kept by `slotV`, with no restriction on elements passed to slots.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Slots
import SvelteStyle.R17SlotsOrder
import SvelteStyle.R17NamedCommand
import SvelteStyle.R17NamedExec

namespace SvelteStyle.Integ

open SvelteStyle
open Lean (Json ToJson FromJson toJson fromJson?)

/-- The template has an element passed to a slot: an element with a `slot` attribute whose
    fragment is owned by a component (legacy.slot-attr.early.placement, step 2.a.i of
    sec-possibleelementsiblings). -/
def hasPassed (t : List Node) : Bool := (elements t).any fun x => slotSkip x.ctx x.node.attrs

/-- The output of `css-slots` (sec-annex-d-style-executable): the codes of the early errors; the
    used complex selectors, the scoped elements, the relative selectors marked for
    ScopeComplexSelector and the number of `css_unused_selector` warnings of PruneStyleSheet with
    `slotV` (`R17SlotsOrder.lean`), the same with `slotU` (`usedU`, `scopedElementsU`, `relsU`,
    `warningsU`) and with the analysis as specified (`usedP`, `scopedElementsP`, `relsP`,
    `warningsP`); `hasPassed`; `renderOK` (the hypotheses of `documentN_rendersN`); the effective
    selectors and, for every element below `main` in document order, its element id (or null),
    whether it bears the scope and the properties of the effective rules that match it, both
    computed from the marks of `slotV`. -/
def cssSlotsRun (inp : CssNamedInput) : Json :=
  let sx := inp.staticMarks.getD true
  let m := pruneSlotV inp.sheet inp.template defaultFuel sx
  let mu := pruneSlotU inp.sheet inp.template defaultFuel sx
  let mp := pruneP slotP inp.sheet inp.template defaultFuel sx
  let rules := effectiveFix inp.sheet m
  let doc := documentN (inp.layout.getD [.dflt]) (inp.html.getD []) inp.template m
  let ap := ((treePos [] doc).drop 3).map fun p =>
    (p.info.src.map (·.id), p.info.bears,
      (rules.filter fun r => r.sel.any fun c => matchCx Opq.none c p).flatMap (·.props) |>.eraseDups)
  Json.mkObj [
    ("errors", toJson (sheetErrors inp.sheet)),
    ("used", toJson m.used.eraseDups),
    ("usedU", toJson mu.used.eraseDups),
    ("usedP", toJson mp.used.eraseDups),
    ("scopedElements", toJson m.els.eraseDups),
    ("scopedElementsU", toJson mu.els.eraseDups),
    ("scopedElementsP", toJson mp.els.eraseDups),
    ("rels", toJson m.rels.eraseDups),
    ("relsU", toJson mu.rels.eraseDups),
    ("relsP", toJson mp.rels.eraseDups),
    ("warnings", toJson (warnItems m.used inp.sheet)),
    ("warningsU", toJson (warnItems mu.used inp.sheet)),
    ("warningsP", toJson (warnItems mp.used inp.sheet)),
    ("hasPassed", toJson (hasPassed inp.template)),
    ("renderOK", toJson (picksOKFrag inp.template && layOK (inp.layout.getD [.dflt]))),
    ("effective", toJson (rules.map fun r => listText (inp.scope.getD "S") r.sel)),
    ("applied", toJson (ap.map fun (s, b, ps) =>
      Json.mkObj [("id", toJson s), ("scoped", toJson b), ("props", toJson ps)]))]

/-- The subcommand `css-slots`: `CssNamedInput` (an object or an array of objects), the output of
    `cssSlotsRun` (sec-annex-d-style-executable). -/
def cssSlotsCommand : SvelteCore.Command where
  name := "css-slots"
  summary := "pruning with a search that is sound for elements passed to named slots (sec-possibleelementsiblings, legacy.slot.named)"
  run j := do
    match j with
    | .arr xs => do
      let outs ← xs.toList.mapM fun x => do
        let inp ← (fromJson? x : Except String CssNamedInput)
        pure (cssSlotsRun inp)
      pure (Json.arr outs.toArray)
    | _ =>
      let inp ← (fromJson? j : Except String CssNamedInput)
      pure (cssSlotsRun inp)

/-- `hasPassed` is false exactly when no analyzed element is passed to a slot
    (legacy.slot-attr.early.placement). -/
theorem hasPassed_false (t : List Node) (h : hasPassed t = false) :
    ∀ x ∈ elements t, slotSkip x.ctx x.node.attrs = false := by
  intro x hx
  simp only [hasPassed, List.any_eq_false] at h
  simpa using h x hx

/-- **Corollary (the selectors that match the document of `css-slots` are kept by `slotV`,
    sec-prunestylesheet, sec-possibleelementsiblings, legacy.slot.named).** Under the hypotheses
    of `documentN_rendersN` (`renderOK`), every complex selector of the extended fragment that
    matches an element below `main` of the document `css-slots` renders, with each relative
    selector matched by an element instance, is kept by `pruneSlotV`, whatever elements passed to
    slots it names (`prune_sound_namedV`). -/
theorem cssSlots_sound (O : AttrOracle) (o : Opq TRef) (lay : List LItem) (hlay : layOK lay = true)
    (html : List String) (t : List Node) (m : Marks) (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs))
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (fuel : Nat) (sx : Bool) :
    ∃ F, documentN lay html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] ∧
      ∀ p ∈ treePos [] (.mk mainI F), matchesWith o req c p = true →
        c.id ∈ (pruneSlotV sheet t fuel sx).used := by
  obtain ⟨F, hF, hdoc⟩ := documentN_rendersN O lay hlay html t m hw hA
  exact ⟨F, hdoc, fun p hp hm =>
    prune_sound_namedV O o t sheet sel block hrule c hc hne hok hab hT F hF mainI rfl rfl req hreq
      p hp hm fuel sx⟩

/-- **Corollary (`css-slots` and `css-named` agree without passed elements,
    sec-possibleelementsiblings).** When `hasPassed` is false, the marks of `css-slots` (`used`,
    `scopedElements`, `rels`, `warnings`, and those of `slotU`) are those of the analysis as
    specified (`usedP`, ...). -/
theorem cssSlots_eq (sheet : List Item) (t : List Node) (h : hasPassed t = false) (fuel : Nat)
    (sx : Bool) : pruneSlotV sheet t fuel sx = pruneP slotP sheet t fuel sx ∧
      pruneSlotU sheet t fuel sx = pruneP slotP sheet t fuel sx :=
  ⟨pruneSlotV_eq sheet t (hasPassed_false t h) fuel sx, pruneSlotU_eq sheet t (hasPassed_false t h) fuel sx⟩

end SvelteStyle.Integ
