/-
  Annex D.8 (SvelteStyle): the hypotheses of `sibHypDoc_sib` are met together on a template with a
  block, a `svelte:element` and a component, and each of its two hypotheses on renders and
  templates is necessary: a component that renders its children twice, a component in a block
  that renders nothing (a defect of the specification, see sec-annex-d-style-not-proved), and an
  element with a `slot` attribute inside a custom element (a defect of the specification, step
  2.a.i of sec-possibleelementsiblings, which the reference implementation follows) each give a render in which a selector with `+` matches an element
  instance but the corrected PossibleElementSiblings does not find its previous sibling, so
  `SibHypDoc` fails and the selector is removed (sec-possibleelementsiblings,
  sec-prunestylesheet).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.ExtSiblings

namespace SvelteStyle.ExtCounter

open SvelteStyle

theorem comb_next_beq : (Comb.next == Comb.next) = true := rfl

/-- The oracle of a template without expressions (sec-possibleattributevalues). -/
def noJs : AttrOracle := ⟨fun _ _ => False⟩
/-- The element the render is placed under (sec-css-analysis-template). -/
def topI : Info TRef := { tag := "main", attrs := [] }
/-- `a + b`, `a` and `b` type selectors (sec-normative-references-css). -/
def nextSel (a b : String) : Cx := ⟨10, [⟨11, none, [.type a none]⟩, ⟨12, some .next, [.type b none]⟩]⟩
/-- A style sheet with one rule `a + b { color: red }` (sec-style-sheet-abstract-syntax). -/
def nextSheet (a b : String) : List Item := [.rule [nextSel a b] [.decl "color" "red"]]

/-! ## The hypotheses can be met together -/

/-- `<i></i>` (sec-css-analysis-template) -/
def iEl : Node := .el 1 "i" [] []
/-- `<p></p>` (sec-css-analysis-template) -/
def pEl : Node := .el 2 "p" [] []
/-- `{#if x}<i></i>{/if}` (sec-if-block) -/
def ifI : Node := .cond [some [iEl], none] 0
/-- `<svelte:element this={tag} />` (sec-svelte-element) -/
def dynE : Node := .dyn 3 none [] []
/-- `<C><p></p></C>` (sec-component-instantiation) -/
def compP : Node := .comp [pEl]
/-- The template `{#if x}<i></i>{/if}<svelte:element this={tag} /><C><p></p></C>`
    (sec-css-analysis-template) -/
def tMix : List Node := [ifI, dynE, compP]
/-- The element instance of `<i>` (sec-css-analysis-template). -/
def iInst : Tree TRef := .mk ⟨"i", [], some ⟨iEl, [⟨ifI, 0, 0⟩, ⟨.root tMix, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInst : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨compP, 0, 0⟩, ⟨.root tMix, 0, 2⟩]⟩, true⟩ []

/-- A possible render of `tMix` in which the if block shows `<i>`, the `svelte:element` renders
    nothing and `C` renders its children once (sec-css-analysis-template). -/
theorem tMix_renders : RendersE noJs tMix [iInst, pInst] := by
  have hi : RendE noJs (.node [⟨ifI, 0, 0⟩, ⟨.root tMix, 0, 0⟩] iEl) [iInst] :=
    RendE.el true (fun _ _ h => by simp at h) RendE.nil
  have hp : RendE noJs (.node [⟨compP, 0, 0⟩, ⟨.root tMix, 0, 2⟩] pEl) [pInst] :=
    RendE.el true (fun _ _ h => by simp at h) RendE.nil
  have hif : RendE noJs (.node [⟨.root tMix, 0, 0⟩] ifI) [iInst] := by
    have := RendE.cond (O := noJs) (c := [⟨.root tMix, 0, 0⟩]) (fs := [some [iEl], none]) (pk := 0)
      (i := 0) (f := [iEl]) rfl (RendE.cons hi RendE.nil)
    simpa [ifI] using this
  have hc : RendE noJs (.node [⟨.root tMix, 0, 2⟩] compP) [pInst] := by
    have := RendE.comp (O := noJs) (c := [⟨.root tMix, 0, 2⟩]) (k := [pEl]) (RendE.cons hp RendE.nil)
    simpa [compP] using this
  have hd : RendE noJs (.node [⟨.root tMix, 0, 1⟩] dynE) [] := RendE.dynNone
  have := RendE.cons hif (RendE.cons hd (RendE.cons hc (RendE.nil (o := .root tMix) (fi := 0) (c := []) (j := 3))))
  simpa [RendersE, tMix] using this

/-- All the hypotheses of `prune_sound_sib` can be met together on a template with an if block, a
    `svelte:element` and a component: `i + p` matches the element instance of `<p>` in the render
    `<main><i></i><p></p></main>`, so the corrected analysis keeps it, for every fuel and with or
    without `staticUsed` (sec-prunestylesheet). -/
theorem tMix_kept (fuel : Nat) (sx : Bool) :
    (nextSel "i" "p").id ∈ (pruneFix (nextSheet "i" "p") tMix fuel sx).used := by
  refine prune_sound_sib noJs Opq.none tMix ?hslot (nextSheet "i" "p") [nextSel "i" "p"] [.decl "color" "red"]
    (by simp [nextSheet]) (nextSel "i" "p") (by simp) (by simp [nextSel]) ?hok ?hab ?hT [iInst, pInst]
    tMix_renders topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨pInst, [⟨topI, [iInst], []⟩]⟩ ?hp ?hm fuel sx
  case hslot =>
    intro x hx
    simp [elements, nodeElems, fragElems, fragsElems, optElems, tMix, ifI, dynE, compP, iEl, pEl] at hx
    rcases hx with rfl | rfl | rfl <;> rfl
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, fragsElems, optElems, tMix, ifI, dynE, compP, iEl, pEl] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨rfl, fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, iInst, pInst, topI]
  case hm =>
    simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInst, iInst, ciEq]

/-! ## A component that renders its children twice -/

/-- `<C><i></i></C>` (sec-css-analysis-template) -/
def compI : Node := .comp [iEl]
/-- The template `<C><i></i></C>` (sec-css-analysis-template) -/
def tTwice : List Node := [compI]
/-- The element instance of `<i>`; both renders of the children have the same source
    (sec-css-analysis-template). -/
def iInstC : Tree TRef := .mk ⟨"i", [], some ⟨iEl, [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩]⟩, true⟩ []

/-- **Counterexample (a component that renders its children twice, sec-possibleelementsiblings).**
    `<C><i></i></C>` has the render `<i></i><i></i>` with components (`RendC`), in which `i + i`
    matches the second element instance, each of its relative selectors matching an element
    instance; but `SibHypDoc` fails: PossibleElementSiblings finds no preceding sibling for `i`.
    The analysis removes `i + i` (`#guard` below; svelte 5.59.2 reports `css_unused_selector`):
    specified behavior, in the NOTE of sec-css-selector-analysis. What the analysis keeps for such
    renders is what `prune_sound_ext` proves without `SibHypDoc`: every selector of the extended
    fragment without sibling combinators. -/
theorem twice_counter :
    RendersC noJs tTwice [iInstC, iInstC] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "i" "i") ⟨iInstC, [⟨topI, [iInstC], []⟩]⟩ = true ∧
    ¬ SibHypDoc AParams.fix (.mk topI [iInstC, iInstC]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hi : RendC noJs (.node [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩] iEl) [iInstC] :=
      RendC.el true (fun _ _ h => by simp at h) RendC.nil
    have hf : RendC noJs (.frag compI 0 [⟨.root tTwice, 0, 0⟩] 0 [iEl]) [iInstC] := by
      simpa using RendC.cons hi (RendC.nil (o := compI) (fi := 0) (c := [⟨.root tTwice, 0, 0⟩]) (j := 1))
    have hc : RendC noJs (.node [⟨.root tTwice, 0, 0⟩] compI) [iInstC, iInstC] := by
      simpa [compI] using RendC.comp (k := [iEl]) (RendC.iterMore hf (RendC.iterOne hf))
    simpa [RendersC, tTwice] using RendC.cons hc (RendC.nil (o := .root tTwice) (fi := 0) (c := []) (j := 1))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, iInstC, ciEq]
  · intro h
    obtain ⟨b, hb⟩ := h ⟨iInstC, [⟨topI, [iInstC], []⟩]⟩ (by simp [treePos, kidsPos, iInstC])
      ⟨iEl, [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, iInstC]) .next
      (Or.inl rfl) ⟨iInstC, [⟨topI, [], [iInstC]⟩]⟩
      (by simp [combCands, Pos.prevSibs, prevAux])
      ⟨iEl, [⟨compI, 0, 0⟩, ⟨.root tTwice, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, iInstC])
    simp [AParams.fix, possibleSiblingsFix, TFrame.before, TFrame.nodes, sibScanFix, compI] at hb

-- the analysis removes `i + i` (the first version and the corrected one alike)
#guard (pruneFix (nextSheet "i" "i") tTwice).used == []
#guard (prune (nextSheet "i" "i") tTwice).used == []

/-! ## A component in a block that renders nothing -/

/-- `<a></a>` (sec-css-analysis-template) -/
def aEl : Node := .el 4 "a" [] []
/-- `<b></b>` (sec-css-analysis-template) -/
def bEl : Node := .el 5 "b" [] []
/-- `{#if x}<C><i></i></C>{:else}<b></b>{/if}` (sec-if-block) -/
def ifCB : Node := .cond [some [compI], some [bEl]] 0
/-- The template `<a></a>{#if x}<C><i></i></C>{:else}<b></b>{/if}<p></p>`
    (sec-css-analysis-template) -/
def tZero : List Node := [aEl, ifCB, pEl]
/-- The element instance of `<a>` (sec-css-analysis-template). -/
def aInstZ : Tree TRef := .mk ⟨"a", [], some ⟨aEl, [⟨.root tZero, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInstZ : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨.root tZero, 0, 2⟩]⟩, true⟩ []

/-- **Counterexample (a component in a block that renders nothing, sec-possibleelementsiblings).**
    `<a></a>{#if x}<C><i></i></C>{:else}<b></b>{/if}<p></p>` has the render `<a></a><p></p>` when
    `x` is true and `C` does not render its children (`RendC.compNone`), in which `a + p` matches
    the element instance of `<p>`; but `SibHypDoc` fails for the corrected analysis: in NestedSiblings
    (step 4.b) the definitely entry of `<i>`, contributed by `C`, makes the if block exhaustive, so
    step 2.a.ii.3 returns before `<a>` is reached. The corrected analysis removes `a + p`; the
    first version, like the reference implementation (which skips components in NestedSiblings),
    keeps it (`#guard` below). The NOTE of sec-css-selector-analysis assumes that a component
    renders its children once, in place, so read alone this is within its stated assumption; but
    step 2.a.ii.3 does not stop at a component ("n is not a component"), while step 4.b, as
    corrected for sec-annex-f-css-sibling-nested, keeps the definitely entries of the component's
    children, so the two steps disagree. A defect of the specification introduced by the
    correction of NestedSiblings (sec-annex-d-style-not-proved). -/
theorem zero_counter :
    RendersC noJs tZero [aInstZ, pInstZ] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "a" "p") ⟨pInstZ, [⟨topI, [aInstZ], []⟩]⟩ = true ∧
    ¬ SibHypDoc AParams.fix (.mk topI [aInstZ, pInstZ]) := by
  refine ⟨?_, ?_, ?_⟩
  · have ha : RendC noJs (.node [⟨.root tZero, 0, 0⟩] aEl) [aInstZ] :=
      RendC.el true (fun _ _ h => by simp at h) RendC.nil
    have hp : RendC noJs (.node [⟨.root tZero, 0, 2⟩] pEl) [pInstZ] :=
      RendC.el true (fun _ _ h => by simp at h) RendC.nil
    have hif : RendC noJs (.node [⟨.root tZero, 0, 1⟩] ifCB) [] := by
      have := RendC.cond (O := noJs) (c := [⟨.root tZero, 0, 1⟩]) (fs := [some [compI], some [bEl]])
        (pk := 0) (i := 0) (f := [compI]) rfl (RendC.cons RendC.compNone RendC.nil)
      simpa [ifCB] using this
    have := RendC.cons ha (RendC.cons hif (RendC.cons hp (RendC.nil (o := .root tZero) (fi := 0) (c := []) (j := 3))))
    simpa [RendersC, tZero] using this
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstZ, aInstZ, ciEq]
  · intro h
    obtain ⟨b, hb⟩ := h ⟨pInstZ, [⟨topI, [aInstZ], []⟩]⟩ (by simp [treePos, kidsPos, aInstZ, pInstZ])
      ⟨pEl, [⟨.root tZero, 0, 2⟩]⟩ (by simp [Pos.info, Tree.info, pInstZ]) .next
      (Or.inl rfl) ⟨aInstZ, [⟨topI, [], [pInstZ]⟩]⟩
      (by simp [combCands, Pos.prevSibs, prevAux])
      ⟨aEl, [⟨.root tZero, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, aInstZ])
    simp [AParams.fix, possibleSiblingsFix, TFrame.before, TFrame.nodes, Node.frag, Node.frags,
      sibScanFix, tZero, ifCB, compI, aEl, bEl, iEl, nestedFix, scanOneFix_comp, scanOneFix_el,
      scanBwdFix_cons, scanBwdFix_nil, nestedFragsFix_cons, nestedFragsFix_nil, nestedOptFix_some,
      hasDef, comb_next_beq] at hb

-- the corrected analysis removes `a + p`; the first version, like the reference, keeps it
#guard (pruneFix (nextSheet "a" "p") tZero).used == []
#guard (prune (nextSheet "a" "p") tZero).used == [10]

/-- `{#each xs as x}<C><i></i></C>{:else}<b></b>{/each}` with one iteration (sec-each-block) -/
def eachCB : Node := .each [compI] (some [bEl]) 1
/-- The template `<a></a>{#each xs as x}<C><i></i></C>{:else}<b></b>{/each}<p></p>`
    (sec-css-analysis-template): the same disagreement with an each block, whose body and
    `{:else}` fragment both have a definitely entry (NestedSiblings step 4.c). -/
def tZeroEach : List Node := [aEl, eachCB, pEl]

-- the corrected analysis removes `a + p`; the first version, like the reference, keeps it
#guard (pruneFix (nextSheet "a" "p") tZeroEach).used == []
#guard (prune (nextSheet "a" "p") tZeroEach).used == [10]

/-! ## An element with a `slot` attribute inside a custom element -/

/-- `<i slot="x"></i>` (sec-css-analysis-template) -/
def iSlot : Node := .el 1 "i" [.attr "slot" (.text "x")] []
/-- `<my-el><i slot="x"></i><p></p></my-el>`: a custom element renders its children in place, as
    a regular element (sec-custom-elements). -/
def ceEl : Node := .el 6 "my-el" [] [iSlot, pEl]
/-- The template `<my-el><i slot="x"></i><p></p></my-el>` (sec-css-analysis-template) -/
def tSlot : List Node := [ceEl]
/-- The element instance of `<i slot="x">` (sec-css-analysis-template). -/
def iInstS : Tree TRef := .mk ⟨"i", [("slot", "x")], some ⟨iSlot, [⟨ceEl, 0, 0⟩, ⟨.root tSlot, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInstS : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨ceEl, 0, 1⟩, ⟨.root tSlot, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<my-el>` (sec-css-analysis-template). -/
def ceInst : Tree TRef := .mk ⟨"my-el", [], some ⟨ceEl, [⟨.root tSlot, 0, 0⟩]⟩, true⟩ [iInstS, pInstS]

/-- **Counterexample (an element with a `slot` attribute, sec-possibleelementsiblings step
    2.a.i).** `<my-el><i slot="x"></i><p></p></my-el>` renders `<i>` and `<p>` as adjacent
    children of `<my-el>`, and `i + p` matches `<p>` (selectors match the tree of the document,
    whatever slot a shadow root assigns the elements to); but step 2.a.i skips the element with a
    `slot` attribute, so `SibHypDoc` fails and the analysis removes `i + p` (`#guard` below), as
    the reference implementation does (svelte 5.59.2: `css_unused_selector`). Step 2.a.i is meant
    for the named slots of a component's children (legacy slots), which are not rendered in place;
    under a custom element the `slot` attribute is an ordinary attribute
    (legacy.slot-attr.early.placement). The reference conforms to step 2.a.i, so this is a defect
    of the specification (sec-annex-d-style-not-proved). -/
theorem slot_counter :
    RendersC noJs tSlot [ceInst] ∧
    matchesWith Opq.none (fun _ q => q.info.bears) (nextSel "i" "p") ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ = true ∧
    ¬ SibHypDoc AParams.fix (.mk topI [ceInst]) := by
  refine ⟨?_, ?_, ?_⟩
  · have hAi : AttrsOK noJs [.attr "slot" (.text "x")] [("slot", "x")] := by
      intro n w hw
      cases hc : ciEq "slot" n
      · simp [hc] at hw
      · simp only [List.find?, hc, Option.map_some, Option.some.injEq] at hw
        subst hw
        exact ⟨.text "x", by simp [firstAttr, hc], rfl⟩
    have hi : RendC noJs (.node [⟨ceEl, 0, 0⟩, ⟨.root tSlot, 0, 0⟩] iSlot) [iInstS] :=
      RendC.el true hAi RendC.nil
    have hp : RendC noJs (.node [⟨ceEl, 0, 1⟩, ⟨.root tSlot, 0, 0⟩] pEl) [pInstS] :=
      RendC.el true (fun _ _ h => by simp at h) RendC.nil
    have hk : RendC noJs (.frag ceEl 0 [⟨.root tSlot, 0, 0⟩] 0 [iSlot, pEl]) [iInstS, pInstS] := by
      simpa using RendC.cons hi (RendC.cons hp (RendC.nil (o := ceEl) (fi := 0) (c := [⟨.root tSlot, 0, 0⟩]) (j := 2)))
    have hce : RendC noJs (.node [⟨.root tSlot, 0, 0⟩] ceEl) [ceInst] :=
      RendC.el true (fun _ _ h => by simp at h) hk
    simpa [RendersC, tSlot] using RendC.cons hce (RendC.nil (o := .root tSlot) (fi := 0) (c := []) (j := 1))
  · simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstS, iInstS, ciEq]
  · intro h
    obtain ⟨b, hb⟩ := h ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩
      (by simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS])
      ⟨pEl, [⟨ceEl, 0, 1⟩, ⟨.root tSlot, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, pInstS]) .next
      (Or.inl rfl) ⟨iInstS, [⟨ceInst.info, [], [pInstS]⟩, ⟨topI, [], []⟩]⟩
      (by simp [combCands, Pos.prevSibs, prevAux])
      ⟨iSlot, [⟨ceEl, 0, 0⟩, ⟨.root tSlot, 0, 0⟩]⟩ (by simp [Pos.info, Tree.info, iInstS])
    simp [AParams.fix, possibleSiblingsFix, TFrame.before, TFrame.nodes, Node.frag, Node.frags,
      sibScanFix, ceEl, iSlot, hasSlotAttr, ciEq, comb_next_beq] at hb

#guard (pruneFix (nextSheet "i" "p") tSlot).used == []

end SvelteStyle.ExtCounter
