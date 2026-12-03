/-
  Annex D.8 (SvelteStyle): the hypotheses of `prune_sound_integ` can be met together, on
  templates with a `slot` attribute inside a custom element (the former counterexample
  `ExtCounter.slot_counter`), and with an `{@html ...}` tag and a component that renders its own
  markup around its children; and three counterexamples about `slot` attributes in the children
  of a component (sec-possibleelementsiblings, sec-annex-d-style-not-proved):

  - `slotNested_counter`: step 4.b of NestedSiblings as the specification states it counts an
    element with a `slot` attribute in the children of a component as definitely there and ends
    the adjacent scan at it, although the component may not render it: `<C><p></p><i slot="x">
    </i></C><b></b>` with `p + b` is removed (`slot0`), and kept with the correction (`slotP`);
  - `slotAdjacent_counter`: a component that renders a named slot next to its default slot
    (`<slot name="x" /><slot />`) puts `<i slot="x">` before `<p>`, and `i + p` is removed by
    every version of the analysis (the specified behavior of step 2.a.i).
  - `slotTop_counter`: a component that renders only a named slot (`<slot name="x" />`) puts
    `<i slot="x">` right after the element before the component, and `div + i` is removed by
    both versions, because the search from `<i slot="x">` stops at an element of the children of
    the component that is not rendered.

  The renders of `slotAdjacent_counter` and `slotTop_counter` are renders of `RendN`
  (`IntegNamed.lean`, named slot content anywhere in the component's markup) and, because
  `SibHypDoc slotP` fails for them while `sibHypDoc_integ` proves it for every render of `RendI`,
  not renders of `RendI`. `slotAfter_renders` is a render of `RendN` in which the specification
  keeps a selector that svelte 5.59.2 removes; `slotWrapPos_renders` is a render of `RendN` with
  the named slot content inside an element of the component that precedes the default slot
  content.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegPrune
import SvelteStyle.IntegNamed
import SvelteStyle.IntegTwice

namespace SvelteStyle.IntegExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter

/-- `a ~ b`, `a` and `b` type selectors (sec-normative-references-css). -/
def subSel (a b : String) : Cx := ⟨10, [⟨11, none, [.type a none]⟩, ⟨12, some .sub, [.type b none]⟩]⟩
/-- A style sheet with one rule `a ~ b { color: red }` (sec-style-sheet-abstract-syntax). -/
def subSheet (a b : String) : List Item := [.rule [subSel a b] [.decl "color" "red"]]

theorem noAttrs_ok : AttrsOK noJs [] [] := fun _ _ h => by simp at h

/-! ## A `slot` attribute inside a custom element -/

theorem tSlot_rendersI : RendersI noJs tSlot [ceInst] := by
  have hAi : AttrsOK noJs [.attr "slot" (.text "x")] [("slot", "x")] := by
    intro n w hw
    cases hc : ciEq "slot" n
    · simp [hc] at hw
    · simp only [List.find?, hc, Option.map_some, Option.some.injEq] at hw
      subst hw
      exact ⟨.text "x", by simp [firstAttr, hc], rfl⟩
  have hi : RendI noJs (.node [⟨ceEl, 0, 0⟩, ⟨.root tSlot, 0, 0⟩] iSlot) [iInstS] :=
    RendI.el true (by simp [slotSkip, ownerIsComp, ceEl]) hAi RendI.nil
  have hp : RendI noJs (.node [⟨ceEl, 0, 1⟩, ⟨.root tSlot, 0, 0⟩] pEl) [pInstS] :=
    RendI.el true (by simp [slotSkip, ownerIsComp, ceEl]) noAttrs_ok RendI.nil
  have hk : RendI noJs (.frag ceEl 0 [⟨.root tSlot, 0, 0⟩] 0 [iSlot, pEl]) [iInstS, pInstS] := by
    simpa using RendI.cons hi (RendI.cons hp (RendI.nil (o := ceEl) (fi := 0) (c := [⟨.root tSlot, 0, 0⟩]) (j := 2)))
  have hce : RendI noJs (.node [⟨.root tSlot, 0, 0⟩] ceEl) [ceInst] :=
    RendI.el true (by simp [slotSkip, ownerIsComp]) noAttrs_ok hk
  simpa [RendersI, tSlot] using RendI.cons hce (RendI.nil (o := .root tSlot) (fi := 0) (c := []) (j := 1))

/-- **`ExtCounter.slot_counter` is no longer a counterexample** (sec-possibleelementsiblings step
    2.a.i, legacy.slot-attr.early.placement): with step 2.a.i as corrected, `i + p` is kept for
    `<my-el><i slot="x"></i><p></p></my-el>`, by `prune_sound_integ` with every hypothesis
    discharged, for every fuel and with or without `staticUsed`. -/
theorem tSlot_kept (fuel : Nat) (sx : Bool) :
    (nextSel "i" "p").id ∈ (pruneSlot (nextSheet "i" "p") tSlot fuel sx).used := by
  refine prune_sound_integ noJs Opq.none tSlot (nextSheet "i" "p") [nextSel "i" "p"] [.decl "color" "red"]
    (by simp [nextSheet]) (nextSel "i" "p") (by simp) (by simp [nextSel]) ?hok ?hab ?hT [ceInst]
    tSlot_rendersI topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tSlot, ceEl, iSlot, pEl] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS, topI]
  case hm =>
    simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstS, iInstS, ciEq]

#guard (pruneSlot (nextSheet "i" "p") tSlot).used.contains 10
#guard (pruneSlot0 (nextSheet "i" "p") tSlot).used.contains 10

/-! ## `{@html ...}` and the markup of a component -/

/-- `<C><i></i></C>` (sec-css-analysis-template) -/
def compIW : Node := .comp [iEl]
/-- The template `{@html s}<C><i></i></C><p></p>` (sec-css-analysis-template) -/
def tW : List Node := [.html, compIW, pEl]
/-- An element of the content of `{@html s}`, `<em>` (css.analysis.html-tag). -/
def emF : Tree TRef := .mk ⟨"em", [], none, false⟩ []
/-- An element of the markup of `C`, `<b>` (css.analysis.child-component). -/
def bF : Tree TRef := .mk ⟨"b", [], none, false⟩ []
/-- The element instance of `<i>` (sec-css-analysis-template). -/
def iInstW : Tree TRef := .mk ⟨"i", [], some ⟨iEl, [⟨compIW, 0, 0⟩, ⟨.root tW, 0, 1⟩]⟩, true⟩ []
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInstW : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨.root tW, 0, 2⟩]⟩, true⟩ []

theorem foreign_leaf (tag : String) : Foreign (.mk ⟨tag, [], none, false⟩ []) :=
  Foreign.mk rfl rfl (by simp)

/-- A possible render of `tW` in which `{@html s}` renders `<em></em>` and `C` renders
    `<b></b>{children}<b></b>` (sec-css-analysis-template). -/
theorem tW_renders : RendersI noJs tW [emF, bF, iInstW, bF, pInstW] := by
  have hh : RendI noJs (.node [⟨.root tW, 0, 0⟩] .html) [emF] :=
    RendI.html (by simpa [emF] using foreign_leaf "em")
  have hi : RendI noJs (.node [⟨compIW, 0, 0⟩, ⟨.root tW, 0, 1⟩] iEl) [iInstW] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
  have hk : RendI noJs (.frag compIW 0 [⟨.root tW, 0, 1⟩] 0 [iEl]) [iInstW] := by
    simpa using RendI.cons hi (RendI.nil (o := compIW) (fi := 0) (c := [⟨.root tW, 0, 1⟩]) (j := 1))
  have ha : Around [iInstW] [bF, iInstW, bF] := by
    simpa using Around.pad (P := [bF]) (Q := [bF]) (by simpa [bF] using foreign_leaf "b")
      (by simpa [bF] using foreign_leaf "b") (Around.here (ts := [iInstW]))
  have hc : RendI noJs (.node [⟨.root tW, 0, 1⟩] compIW) [bF, iInstW, bF] := RendI.comp hk ha
  have hp : RendI noJs (.node [⟨.root tW, 0, 2⟩] pEl) [pInstW] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
  have := RendI.cons hh (RendI.cons hc (RendI.cons hp (RendI.nil (o := .root tW) (fi := 0) (c := []) (j := 3))))
  simpa [RendersI, tW] using this

/-- **The hypotheses of `prune_sound_integ` can be met together with `{@html ...}` and the markup
    of a component** (sec-prunestylesheet): in `<main><em></em><b></b><i></i><b></b><p></p>
    </main>`, `i ~ p` matches `<p>` across the markup of `C` and is kept, for every fuel and with
    or without `staticUsed`. -/
theorem tW_kept (fuel : Nat) (sx : Bool) :
    (subSel "i" "p").id ∈ (pruneSlot (subSheet "i" "p") tW fuel sx).used := by
  refine prune_sound_integ noJs Opq.none tW (subSheet "i" "p") [subSel "i" "p"] [.decl "color" "red"]
    (by simp [subSheet]) (subSel "i" "p") (by simp) (by simp [subSel]) ?hok ?hab ?hT
    [emF, bF, iInstW, bF, pInstW] tW_renders topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [subSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, subSheet, subSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, emF, bF, iInstW, pInstW, topI]
  case hm =>
    simp [matchesWith, subSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstW, iInstW, bF, emF, ciEq]

#guard (pruneSlot (subSheet "i" "p") tW).used.contains 10
#guard (pruneSlot (nextSheet "i" "p") tW).used.contains 10

/-! ## A `slot` attribute that ends the scan of a component's children -/

/-- `<i slot="x"></i>` in the children of a component (sec-css-analysis-template). -/
def iSlotC : Node := .el 1 "i" [.attr "slot" (.text "x")] []
/-- `<b></b>` (sec-css-analysis-template) -/
def bEl' : Node := .el 3 "b" [] []
/-- `<C><p></p><i slot="x"></i></C>` (sec-component-instantiation) -/
def compPS : Node := .comp [pEl, iSlotC]
/-- The template `<C><p></p><i slot="x"></i></C><b></b>` (sec-css-analysis-template) -/
def tN : List Node := [compPS, bEl']
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInstN : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨compPS, 0, 0⟩, ⟨.root tN, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<b>` (sec-css-analysis-template). -/
def bInstN : Tree TRef := .mk ⟨"b", [], some ⟨bEl', [⟨.root tN, 0, 1⟩]⟩, true⟩ []

/-- **Counterexample (step 4.b of NestedSiblings and `slot` attributes,
    sec-possibleelementsiblings).** `<C><p></p><i slot="x"></i></C><b></b>` has the render
    `<p></p><b></b>` in which `C` has no slot named `x` (`RendersI`, the element with the `slot`
    attribute is not rendered), and `p + b` matches `<b>`. Step 4.b as the specification states it
    counts `<i slot="x">` as definitely there and ends the adjacent scan of `C`'s children at it,
    so `<p>` is not found: `SibHypDoc` fails for `slot0`, and `p + b` is removed (`#guard` below;
    svelte 5.59.2 reports `css_unused_selector` too). With the correction of step 4.b
    (`slotP`: such an element is probably there and does not end the scan) `p + b` is kept. -/
theorem slotNested_counter :
    RendersI noJs tN [pInstN, bInstN] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "p" "b")
      ⟨bInstN, [⟨topI, [pInstN], []⟩]⟩ = true ∧
    ¬ SibHypDoc slot0 (.mk topI [pInstN, bInstN]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp : RendI noJs (.node [⟨compPS, 0, 0⟩, ⟨.root tN, 0, 0⟩] pEl) [pInstN] :=
      RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
    have hi : RendI noJs (.node [⟨compPS, 0, 1⟩, ⟨.root tN, 0, 0⟩] iSlotC) [] :=
      RendI.slotNone (by simp [slotSkip, hasSlotAttr, ownerIsComp, compPS, ciEq, lower])
    have hk : RendI noJs (.frag compPS 0 [⟨.root tN, 0, 0⟩] 0 [pEl, iSlotC]) [pInstN] := by
      simpa using RendI.cons hp (RendI.cons hi (RendI.nil (o := compPS) (fi := 0) (c := [⟨.root tN, 0, 0⟩]) (j := 2)))
    have hc : RendI noJs (.node [⟨.root tN, 0, 0⟩] compPS) [pInstN] := RendI.comp hk Around.here
    have hb : RendI noJs (.node [⟨.root tN, 0, 1⟩] bEl') [bInstN] :=
      RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
    simpa [RendersI, tN] using
      RendI.cons hc (RendI.cons hb (RendI.nil (o := .root tN) (fi := 0) (c := []) (j := 2)))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstN, bInstN, ciEq]
  · intro h
    obtain ⟨b, hb⟩ := h ⟨bInstN, [⟨topI, [pInstN], []⟩]⟩ (by simp [treePos, kidsPos, pInstN, bInstN])
      ⟨bEl', [⟨.root tN, 0, 1⟩]⟩ (by simp [Pos.info, Tree.info, bInstN]) .next
      (Or.inl rfl) ⟨pInstN, [⟨topI, [], [bInstN]⟩]⟩
      (by simp [combCands, Pos.prevSibs, prevAux])
      ⟨pEl, [⟨compPS, 0, 0⟩, ⟨.root tN, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, pInstN])
    simp [slot0, possibleSiblingsS0, possibleSiblingsG, sibScanG, TFrame.before, TFrame.nodes,
      Node.frag, Node.frags, tN, compPS, ZeroFix.nestedFix, ZeroFix.scanBwdFix, ZeroFix.scanOneFix,
      iSlotC, pEl, hasDef, comb_next_beq] at hb

-- the specification as it stands removes `p + b`; the correction of step 4.b keeps it
#guard (pruneSlot0 (nextSheet "p" "b") tN).used == []
#guard (pruneSlot (nextSheet "p" "b") tN).used.contains 10
#guard (ZeroFix.pruneFixZ (nextSheet "p" "b") tN).used == []

/-! ## A named slot next to the default slot -/

/-- `<C><i slot="x"></i><p></p></C>` (sec-component-instantiation) -/
def compSP : Node := .comp [iSlotC, pEl]
/-- The template `<C><i slot="x"></i><p></p></C>` (sec-css-analysis-template) -/
def tA : List Node := [compSP]
/-- The element instance of `<i slot="x">`, rendered by the slot `x` of `C`
    (sec-css-analysis-template). -/
def iInstA : Tree TRef := .mk ⟨"i", [("slot", "x")], some ⟨iSlotC, [⟨compSP, 0, 0⟩, ⟨.root tA, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<p>`, rendered by the default slot of `C`
    (sec-css-analysis-template). -/
def pInstA : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨compSP, 0, 1⟩, ⟨.root tA, 0, 0⟩]⟩, true⟩ []

/-- **Counterexample (a named slot rendered next to the default slot, sec-possibleelementsiblings
    step 2.a.i).** When `C` is `<slot name="x" /><slot />`, `<C><i slot="x"></i><p></p></C>`
    renders `<i slot="x"></i><p></p>` (a render of `RendC`, not of `RendI`), and `i + p` matches
    `<p>`; step 2.a.i skips `<i slot="x">`, so `SibHypDoc` fails for every version of the
    analysis with step 2.a.i, and `i + p` is removed (`#guard` below; svelte 5.59.2 reports
    `css_unused_selector`, and the test `17-styling/analysis-sibling-adjacent-slot-attribute`
    requires the elements with a `slot` attribute in the children of a component not to be
    siblings of each other). This is a render that the analysis does not over-approximate,
    like a component that renders its children twice. -/
theorem slotAdjacent_counter :
    RendersC noJs tA [iInstA, pInstA] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "i" "p")
      ⟨pInstA, [⟨topI, [iInstA], []⟩]⟩ = true ∧
    ¬ SibHypDoc slotP (.mk topI [iInstA, pInstA]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hAi : AttrsOK noJs [.attr "slot" (.text "x")] [("slot", "x")] := by
      intro n w hw
      cases hc : ciEq "slot" n
      · simp [hc] at hw
      · simp only [List.find?, hc, Option.map_some, Option.some.injEq] at hw
        subst hw
        exact ⟨.text "x", by simp [firstAttr, hc], rfl⟩
    have hi : RendC noJs (.node [⟨compSP, 0, 0⟩, ⟨.root tA, 0, 0⟩] iSlotC) [iInstA] :=
      RendC.el true hAi RendC.nil
    have hp : RendC noJs (.node [⟨compSP, 0, 1⟩, ⟨.root tA, 0, 0⟩] pEl) [pInstA] :=
      RendC.el true (fun _ _ h => by simp at h) RendC.nil
    have hk : RendC noJs (.frag compSP 0 [⟨.root tA, 0, 0⟩] 0 [iSlotC, pEl]) [iInstA, pInstA] := by
      simpa using RendC.cons hi (RendC.cons hp (RendC.nil (o := compSP) (fi := 0) (c := [⟨.root tA, 0, 0⟩]) (j := 2)))
    have hc : RendC noJs (.node [⟨.root tA, 0, 0⟩] compSP) [iInstA, pInstA] :=
      RendC.comp (RendC.iterOne hk)
    simpa [RendersC, tA] using RendC.cons hc (RendC.nil (o := .root tA) (fi := 0) (c := []) (j := 1))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstA, iInstA, ciEq]
  · intro h
    obtain ⟨b, hb⟩ := h ⟨pInstA, [⟨topI, [iInstA], []⟩]⟩ (by simp [treePos, kidsPos, pInstA, iInstA])
      ⟨pEl, [⟨compSP, 0, 1⟩, ⟨.root tA, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, pInstA]) .next
      (Or.inl rfl) ⟨iInstA, [⟨topI, [], [pInstA]⟩]⟩
      (by simp [combCands, Pos.prevSibs, prevAux])
      ⟨iSlotC, [⟨compSP, 0, 0⟩, ⟨.root tA, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, iInstA])
    simp [slotP, possibleSiblingsS, possibleSiblingsG, sibScanG, TFrame.before, TFrame.nodes,
      Node.frag, Node.frags, tA, compSP, iSlotC, slotSkip, hasSlotAttr, ownerIsComp, ciEq, lower,
      comb_next_beq] at hb

#guard (pruneSlot (nextSheet "i" "p") tA).used == []
#guard (pruneSlot0 (nextSheet "i" "p") tA).used == []

/-- The attributes of `<i slot="x">` (sec-attribute-runtime-client). -/
theorem slotAttr_ok : AttrsOK noJs [.attr "slot" (.text "x")] [("slot", "x")] := by
  intro n w hw
  cases hc : ciEq "slot" n
  · simp [hc] at hw
  · simp only [List.find?, hc, Option.map_some, Option.some.injEq] at hw
    subst hw
    exact ⟨.text "x", by simp [firstAttr, hc], rfl⟩

/-- **The render of `slotAdjacent_counter` is a render of `RendN` and not of `RendI`**
    (legacy.slot.named, legacy.slot.default): `C` = `<slot name="x" /><slot />` renders the named
    slot content `<i slot="x">` and then its default slot content `<p>`. It is not a render of
    `RendI`, since `sibHypDoc_integ` would then give `SibHypDoc slotP`. -/
theorem slotAdjacent_rendersN :
    RendersN noJs tA [iInstA, pInstA] ∧ ¬ RendersI noJs tA [iInstA, pInstA] := by
  refine ⟨?_, fun h => slotAdjacent_counter.2.2 (sibHypDoc_integ noJs tA _ h topI rfl)⟩
  have hp : RendN noJs (.node [⟨compSP, 0, 1⟩, ⟨.root tA, 0, 0⟩] pEl) [pInstA] :=
    RendN.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendN.nil
  have hi : RendN noJs (.node [⟨compSP, 0, 0⟩, ⟨.root tA, 0, 0⟩] iSlotC) [] :=
    RendN.slotNone (by simp [slotSkip, hasSlotAttr, ownerIsComp, compSP, ciEq, lower])
  have hD : RendN noJs (.frag compSP 0 [⟨.root tA, 0, 0⟩] 0 [iSlotC, pEl]) [pInstA] := by
    simpa using RendN.cons hi (RendN.cons hp (RendN.nil (o := compSP) (fi := 0) (c := [⟨.root tA, 0, 0⟩]) (j := 2)))
  have hN : NamedN noJs compSP [⟨.root tA, 0, 0⟩] 0 [iSlotC, pEl] [[iInstA]] :=
    NamedN.inst true (by simp [hasSlotAttr, ciEq, lower]) slotAttr_ok RendN.nil (NamedN.skip NamedN.nil)
  have hL : Lay [[iInstA], [pInstA]] [iInstA, pInstA] := by
    simpa using Lay.piece (p := [iInstA]) (Lay.piece (p := [pInstA]) Lay.nil)
  have hc : RendN noJs (.node [⟨.root tA, 0, 0⟩] compSP) [iInstA, pInstA] :=
    RendN.compNamed (k := [iSlotC, pEl]) hD hN (List.Sublist.refl _) (List.Perm.swap _ _ []) hL
  simpa [RendersN, tA] using RendN.cons hc (RendN.nil (o := .root tA) (fi := 0) (c := []) (j := 1))

/-! ## A named slot rendered at the top of the component -/

/-- `<div></div>` (sec-css-analysis-template) -/
def divElD : Node := .el 4 "div" [] []
/-- `<section></section>` (sec-css-analysis-template) -/
def secElD : Node := .el 5 "section" [] []
/-- `<C><section></section><i slot="x"></i></C>` (sec-component-instantiation) -/
def compDS : Node := .comp [secElD, iSlotC]
/-- The template `<div></div><C><section></section><i slot="x"></i></C>`
    (sec-css-analysis-template) -/
def tD : List Node := [divElD, compDS]
/-- The element instance of `<div>` (sec-css-analysis-template). -/
def divInstD : Tree TRef := .mk ⟨"div", [], some ⟨divElD, [⟨.root tD, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<i slot="x">`, rendered by the slot `x` of `C` at the top of the
    markup of `C` (sec-css-analysis-template, legacy.slot.named). -/
def iInstD : Tree TRef :=
  .mk ⟨"i", [("slot", "x")], some ⟨iSlotC, [⟨compDS, 0, 1⟩, ⟨.root tD, 0, 1⟩]⟩, true⟩ []

/-- The element instance of `<section>` (sec-css-analysis-template). -/
def secInstD : Tree TRef := .mk ⟨"section", [], some ⟨secElD, [⟨compDS, 0, 0⟩, ⟨.root tD, 0, 1⟩]⟩, true⟩ []

/-- The default slot content of `C` in `tD`: `<section>`, with `<i slot="x">` rendered nothing in
    place (legacy.slot.attribute). -/
theorem tD_default : RendN noJs (.frag compDS 0 [⟨.root tD, 0, 1⟩] 0 [secElD, iSlotC]) [secInstD] := by
  have hs : RendN noJs (.node [⟨compDS, 0, 0⟩, ⟨.root tD, 0, 1⟩] secElD) [secInstD] :=
    RendN.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendN.nil
  have hi : RendN noJs (.node [⟨compDS, 0, 1⟩, ⟨.root tD, 0, 1⟩] iSlotC) [] :=
    RendN.slotNone (by simp [slotSkip, hasSlotAttr, ownerIsComp, compDS, ciEq, lower])
  simpa using RendN.cons hs (RendN.cons hi (RendN.nil (o := compDS) (fi := 0) (c := [⟨.root tD, 0, 1⟩]) (j := 2)))

/-- The named slot content of `C` in `tD`: `<i slot="x">` (legacy.slot.named). -/
theorem tD_named : NamedN noJs compDS [⟨.root tD, 0, 1⟩] 0 [secElD, iSlotC] [[iInstD]] :=
  NamedN.skip (NamedN.inst true (by simp [hasSlotAttr, ciEq, lower]) slotAttr_ok RendN.nil NamedN.nil)

theorem tD_div : RendN noJs (.node [⟨.root tD, 0, 0⟩] divElD) [divInstD] :=
  RendN.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendN.nil

/-- **Counterexample (a named slot rendered at the top of the component,
    sec-possibleelementsiblings step 2.a).** When `C` is `<slot name="x" />`,
    `<div></div><C><section></section><i slot="x"></i></C>` renders `<div></div><i slot="x"></i>`
    (`C` has no default slot, so `<section>` is not rendered: legacy.slot.attribute,
    legacy.slot.named); this is a render of `RendN` (`compNamed` with the named slot content
    only). `div + i` matches `<i>`. The search from `<i slot="x">` starts in the children of `C`,
    where step 2.a.i counts `<section>` as definitely the previous sibling and returns, so
    `SibHypDoc` fails for both versions of the analysis (`slot0`, `slotP`) and `div + i` is
    removed (`#guard` below), although it applies. So the render is not a render of `RendI`
    (`sibHypDoc_integ`). svelte 5.59.2 keeps the selector: its search from an element with a
    `slot` attribute does not look at the other children of the component (Annex D.8). -/
theorem slotTop_counter :
    RendersN noJs tD [divInstD, iInstD] ∧ ¬ RendersI noJs tD [divInstD, iInstD] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "div" "i")
      ⟨iInstD, [⟨topI, [divInstD], []⟩]⟩ = true ∧
    ¬ SibHypDoc slotP (.mk topI [divInstD, iInstD]) ∧
    ¬ SibHypDoc slot0 (.mk topI [divInstD, iInstD]) := by
  have hnot : ∀ P : AParams, (P = slotP ∨ P = slot0) → ¬ SibHypDoc P (.mk topI [divInstD, iInstD]) := by
    rintro P (rfl | rfl)
    all_goals
      intro h
      obtain ⟨b, hb⟩ := h ⟨iInstD, [⟨topI, [divInstD], []⟩]⟩
        (by simp [treePos, kidsPos, divInstD, iInstD])
        ⟨iSlotC, [⟨compDS, 0, 1⟩, ⟨.root tD, 0, 1⟩]⟩ (by simp [Pos.info, Tree.info, iInstD]) .next
        (Or.inl rfl) ⟨divInstD, [⟨topI, [], [iInstD]⟩]⟩
        (by simp [combCands, Pos.prevSibs, prevAux])
        ⟨divElD, [⟨.root tD, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, divInstD])
      simp [slotP, slot0, possibleSiblingsS, possibleSiblingsS0, possibleSiblingsG, sibScanG,
        TFrame.before, TFrame.nodes, Node.frag, Node.frags, tD, compDS, iSlotC, secElD, divElD,
        slotSkip, hasSlotAttr, ownerIsComp, ciEq, lower, comb_next_beq] at hb
  refine ⟨?_, fun h => hnot slotP (Or.inl rfl) (sibHypDoc_integ noJs tD _ h topI rfl), ?_,
    hnot slotP (Or.inl rfl), hnot slot0 (Or.inr rfl)⟩
  · have hL : Lay [[iInstD]] [iInstD] := by simpa using Lay.piece (p := [iInstD]) Lay.nil
    have hc : RendN noJs (.node [⟨.root tD, 0, 1⟩] compDS) [iInstD] :=
      RendN.compNamed (k := [secElD, iSlotC]) tD_default tD_named
        (List.Sublist.cons _ (List.Sublist.refl _)) (List.Perm.refl _) hL
    simpa [RendersN, tD] using
      RendN.cons tD_div (RendN.cons hc (RendN.nil (o := .root tD) (fi := 0) (c := []) (j := 2)))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, divInstD, iInstD, ciEq]

#guard (pruneSlot (nextSheet "div" "i") tD).used == []
#guard (pruneSlot0 (nextSheet "div" "i") tD).used == []

/-! ## A named slot rendered after the default slot -/

/-- **A render in which the specification keeps a selector that svelte removes**
    (legacy.slot.named, legacy.slot.default, sec-possibleelementsiblings step 2.a). When `C` is
    `<slot /><slot name="x" />`, `<div></div><C><section></section><i slot="x"></i></C>` renders
    `<div></div><section></section><i slot="x"></i>`, a render of `RendN`, and `section + i`
    matches `<i>`. The search of the specification from `<i slot="x">` finds `<section>` as its
    previous sibling, so PruneStyleSheet keeps `section + i` (`#guard` below, for `slot0` and
    `slotP`); svelte 5.59.2 reports it as unused and removes it, because its search from an
    element with a `slot` attribute skips the other children of the component. -/
theorem slotAfter_renders :
    RendersN noJs tD [divInstD, secInstD, iInstD] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "section" "i")
      ⟨iInstD, [⟨topI, [secInstD, divInstD], []⟩]⟩ = true := by
  refine ⟨?_, ?_⟩
  · have hL : Lay [[secInstD], [iInstD]] [secInstD, iInstD] := by
      simpa using Lay.piece (p := [secInstD]) (Lay.piece (p := [iInstD]) Lay.nil)
    have hc : RendN noJs (.node [⟨.root tD, 0, 1⟩] compDS) [secInstD, iInstD] :=
      RendN.compNamed (k := [secElD, iSlotC]) tD_default tD_named (List.Sublist.refl _)
        (List.Perm.refl _) hL
    simpa [RendersN, tD] using
      RendN.cons tD_div (RendN.cons hc (RendN.nil (o := .root tD) (fi := 0) (c := []) (j := 2)))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, secInstD, iInstD, ciEq]

#guard (pruneSlot0 (nextSheet "section" "i") tD).used.contains 10
#guard (pruneSlot (nextSheet "section" "i") tD).used.contains 10

/-! ## A named slot inside an element of the component, before the default slot -/

/-- The element instance of `<i slot="x">` in `tN` (sec-css-analysis-template). -/
def iInstN : Tree TRef :=
  .mk ⟨"i", [("slot", "x")], some ⟨iSlotC, [⟨compPS, 0, 1⟩, ⟨.root tN, 0, 0⟩]⟩, true⟩ []
/-- An element `<span>` of the markup of `C` with the named slot content inside
    (css.analysis.child-component). -/
def spanN : Tree TRef := .mk ⟨"span", [], none, false⟩ [iInstN]

/-- **A render with the named slot content inside an element of the component before the
    default slot content** (legacy.slot.named, legacy.slot.default): when `C` is
    `<span><slot name="x" /></span><slot />`, `<C><p></p><i slot="x"></i></C><b></b>` renders
    `<span><i slot="x"></i></span><p></p><b></b>`, a render of `RendN`. `RendI` places the
    element of the component's markup that holds `<i slot="x">` at the source position of
    `<i slot="x">`, after `<p>`. -/
theorem slotWrapPos_renders : RendersN noJs tN [spanN, pInstN, bInstN] := by
  have hp : RendN noJs (.node [⟨compPS, 0, 0⟩, ⟨.root tN, 0, 0⟩] pEl) [pInstN] :=
    RendN.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendN.nil
  have hi : RendN noJs (.node [⟨compPS, 0, 1⟩, ⟨.root tN, 0, 0⟩] iSlotC) [] :=
    RendN.slotNone (by simp [slotSkip, hasSlotAttr, ownerIsComp, compPS, ciEq, lower])
  have hD : RendN noJs (.frag compPS 0 [⟨.root tN, 0, 0⟩] 0 [pEl, iSlotC]) [pInstN] := by
    simpa using RendN.cons hp (RendN.cons hi (RendN.nil (o := compPS) (fi := 0) (c := [⟨.root tN, 0, 0⟩]) (j := 2)))
  have hN : NamedN noJs compPS [⟨.root tN, 0, 0⟩] 0 [pEl, iSlotC] [[iInstN]] :=
    NamedN.skip (NamedN.inst true (by simp [hasSlotAttr, ciEq, lower]) slotAttr_ok RendN.nil NamedN.nil)
  have hin : Lay [[iInstN]] [iInstN] := by simpa using Lay.piece (p := [iInstN]) Lay.nil
  have hout : Lay [[pInstN]] [pInstN] := by simpa using Lay.piece (p := [pInstN]) Lay.nil
  have hL : Lay [[iInstN], [pInstN]] [spanN, pInstN] := by
    simpa [spanN] using Lay.wrap (w := ⟨"span", [], none, false⟩) rfl rfl hin hout
  have hc : RendN noJs (.node [⟨.root tN, 0, 0⟩] compPS) [spanN, pInstN] :=
    RendN.compNamed (k := [pEl, iSlotC]) hD hN (List.Sublist.refl _) (List.Perm.swap _ _ []) hL
  have hb : RendN noJs (.node [⟨.root tN, 0, 1⟩] bEl') [bInstN] :=
    RendN.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendN.nil
  simpa [RendersN, tN] using
    RendN.cons hc (RendN.cons hb (RendN.nil (o := .root tN) (fi := 0) (c := []) (j := 2)))

/-! ## Markup between two renders of the children -/

/-- An element `<hr>` of the markup of `C` (css.analysis.child-component). -/
def hrF : Tree TRef := .mk ⟨"hr", [], none, false⟩ []

/-- **The hypotheses of `prune_sound_twice` can be met with markup between two renders of the
    children** (the NOTE of sec-css-selector-analysis, css.analysis.child-component): when `C` is
    `{@render children()}<hr>{@render children()}`, `<C><i></i></C>` renders
    `<i></i><hr><i></i>` (`iterAround` then `iterApp`), `i ~ i` matches the second `<i>` and
    pruning with `twiceP` keeps it, for every fuel and with or without `staticUsed`. -/
theorem tHr_kept (fuel : Nat) (sx : Bool) :
    (subSel "i" "i").id ∈ (pruneTwice (subSheet "i" "i") ExtCounter.tTwice fuel sx).used := by
  open ExtCounter in
  have hi : RendT noJs (.node [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩] iEl) [iInstC] :=
    RendT.el true (by simp [slotSkip, hasSlotAttr]) (fun _ _ h => by simp at h) RendT.nil
  open ExtCounter in
  have hf : RendT noJs (.frag compI 0 [⟨.root tTwice, 0, 0⟩] 0 [iEl]) [iInstC] := by
    simpa using RendT.cons hi (RendT.nil (o := compI) (fi := 0) (c := [⟨.root tTwice, 0, 0⟩]) (j := 1))
  open ExtCounter in
  have ha : Around [iInstC] [iInstC, hrF] := by
    simpa using Around.pad (P := []) (Q := [hrF]) (by simp) (by simpa [hrF] using foreign_leaf "hr")
      (Around.here (ts := [iInstC]))
  open ExtCounter in
  have hit : RendT noJs (.iter [⟨.root tTwice, 0, 0⟩] compI [iEl]) [iInstC, hrF, iInstC] := by
    simpa [compI] using RendT.iterApp (RendT.iterAround (k := [iEl]) (RendT.iterOne hf) ha) (RendT.iterOne hf)
  open ExtCounter in
  have hc : RendT noJs (.node [⟨.root tTwice, 0, 0⟩] compI) [iInstC, hrF, iInstC] :=
    RendT.comp hit Around.here
  open ExtCounter in
  have hR : RendersT noJs tTwice [iInstC, hrF, iInstC] := by
    simpa [RendersT, tTwice] using RendT.cons hc (RendT.nil (o := .root tTwice) (fi := 0) (c := []) (j := 1))
  open ExtCounter in
  refine prune_sound_twice noJs Opq.none tTwice (subSheet "i" "i") [subSel "i" "i"] [.decl "color" "red"]
    (by simp [subSheet]) (subSel "i" "i") (by simp) (by simp [subSel]) ?hok ?hab ?hT [iInstC, hrF, iInstC]
    hR topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨iInstC, [⟨topI, [hrF, iInstC], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [subSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, subSheet, subSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, ExtCounter.tTwice, ExtCounter.compI, ExtCounter.iEl] at hx
    subst hx
    exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, ExtCounter.iInstC, topI, hrF]
  case hm =>
    simp [matchesWith, subSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, ExtCounter.iInstC, hrF, ciEq]

#guard (pruneTwice (subSheet "i" "i") ExtCounter.tTwice).used.contains 10
#guard (pruneSlot (subSheet "i" "i") ExtCounter.tTwice).used == []

end SvelteStyle.IntegExamples
