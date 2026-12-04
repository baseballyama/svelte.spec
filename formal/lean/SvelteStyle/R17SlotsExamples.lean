/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the counterexamples of
  `IntegExamples.lean` under the analysis `slotU` (`R17Slots.lean`), and what `slotU` still
  removes, and the same for `slotV` (`R17SlotsOrder.lean`) (sec-possibleelementsiblings,
  legacy.slot.named).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Slots
import SvelteStyle.R17SlotsOrder
import SvelteStyle.IntegExamples

namespace SvelteStyle.IntegExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter

/-- The attributes of the elements of `tD` and `tA` are those the analysis sees
    (sec-possibleattributevalues): no attribute with an expression. -/
theorem attrsHyp_noExpr (t : List Node)
    (h : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧
      ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs → False) :
    AttrsHypG possibleValuesFix noJs (elements t) := fun x hx =>
  ⟨(h x hx).1, fun n cs hm => ((h x hx).2 n cs hm).elim⟩

/-- **`slotTop_counter` is kept by `slotU`** (sec-possibleelementsiblings, legacy.slot.named): when
    `C` is `<slot name="x" />`, `<div></div><C><section></section><i slot="x"></i></C>` renders
    `<div></div><i slot="x"></i>`; `div + i` matches `<i>` and is kept by `slotU` for every fuel
    and with or without `staticUsed` (`prune_sound_namedU`, every hypothesis discharged), while
    the specification (`slotP`, `slot0`) removes it. -/
theorem slotTop_keptU (fuel : Nat) (sx : Bool) :
    (nextSel "div" "i").id ∈ (pruneSlotU (nextSheet "div" "i") tD fuel sx).used := by
  refine prune_sound_namedU noJs Opq.none tD (nextSheet "div" "i") [nextSel "div" "i"]
    [.decl "color" "red"] (by simp [nextSheet]) (nextSel "div" "i") (by simp) (by simp [nextSel])
    ?hok ?hab ?hT [divInstD, iInstD] slotTop_counter.1 topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ⟨iInstD, [⟨topI, [divInstD], []⟩]⟩ ?hp slotTop_counter.2.2.1 fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    refine attrsHyp_noExpr tD fun x hx => ?_
    simp [elements, nodeElems, fragElems, tD, compDS, divElD, secElD, iSlotC] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, divInstD, iInstD, topI]

/-- **`slotAdjacent_counter` is kept by `slotU`** (sec-possibleelementsiblings,
    legacy.slot.named): when `C` is `<slot name="x" /><slot />`, `<C><i slot="x"></i><p></p></C>`
    renders `<i slot="x"></i><p></p>`; `i + p` matches `<p>` and is kept by `slotU`, while the
    specification and svelte 5.59.2 remove it. -/
theorem slotAdjacent_keptU (fuel : Nat) (sx : Bool) :
    (nextSel "i" "p").id ∈ (pruneSlotU (nextSheet "i" "p") tA fuel sx).used := by
  refine prune_sound_namedU noJs Opq.none tA (nextSheet "i" "p") [nextSel "i" "p"]
    [.decl "color" "red"] (by simp [nextSheet]) (nextSel "i" "p") (by simp) (by simp [nextSel])
    ?hok ?hab ?hT [iInstA, pInstA] slotAdjacent_rendersN.1 topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ⟨pInstA, [⟨topI, [iInstA], []⟩]⟩ ?hp slotAdjacent_counter.2.1 fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    refine attrsHyp_noExpr tA fun x hx => ?_
    simp [elements, nodeElems, fragElems, tA, compSP, pEl, iSlotC] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, pInstA, iInstA, topI]

/-- **`slotTop_counter` is kept by `slotV`** (sec-possibleelementsiblings, legacy.slot.named): when
    `C` is `<slot name="x" />`, `<div></div><C><section></section><i slot="x"></i></C>` renders
    `<div></div><i slot="x"></i>`; `div + i` matches `<i>` and is kept by `slotV` for every fuel
    and with or without `staticUsed` (`prune_sound_namedV`, every hypothesis discharged), while
    the specification (`slotP`, `slot0`) removes it. -/
theorem slotTop_keptV (fuel : Nat) (sx : Bool) :
    (nextSel "div" "i").id ∈ (pruneSlotV (nextSheet "div" "i") tD fuel sx).used := by
  refine prune_sound_namedV noJs Opq.none tD (nextSheet "div" "i") [nextSel "div" "i"]
    [.decl "color" "red"] (by simp [nextSheet]) (nextSel "div" "i") (by simp) (by simp [nextSel])
    ?hok ?hab ?hT [divInstD, iInstD] slotTop_counter.1 topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ⟨iInstD, [⟨topI, [divInstD], []⟩]⟩ ?hp slotTop_counter.2.2.1 fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    refine attrsHyp_noExpr tD fun x hx => ?_
    simp [elements, nodeElems, fragElems, tD, compDS, divElD, secElD, iSlotC] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, divInstD, iInstD, topI]

/-- **`slotAdjacent_counter` is kept by `slotV`** (sec-possibleelementsiblings,
    legacy.slot.named): when `C` is `<slot name="x" /><slot />`, `<C><i slot="x"></i><p></p></C>`
    renders `<i slot="x"></i><p></p>`; `i + p` matches `<p>` and is kept by `slotV`, while the
    specification and svelte 5.59.2 remove it. -/
theorem slotAdjacent_keptV (fuel : Nat) (sx : Bool) :
    (nextSel "i" "p").id ∈ (pruneSlotV (nextSheet "i" "p") tA fuel sx).used := by
  refine prune_sound_namedV noJs Opq.none tA (nextSheet "i" "p") [nextSel "i" "p"]
    [.decl "color" "red"] (by simp [nextSheet]) (nextSel "i" "p") (by simp) (by simp [nextSel])
    ?hok ?hab ?hT [iInstA, pInstA] slotAdjacent_rendersN.1 topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ⟨pInstA, [⟨topI, [iInstA], []⟩]⟩ ?hp slotAdjacent_counter.2.1 fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    refine attrsHyp_noExpr tA fun x hx => ?_
    simp [elements, nodeElems, fragElems, tA, compSP, pEl, iSlotC] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, pInstA, iInstA, topI]

-- The counterexamples of the specification: kept by `slotU`, removed by `slotP`.
#guard (pruneSlotU (nextSheet "i" "p") tA).used.contains 10
#guard (pruneSlot (nextSheet "i" "p") tA).used == []
#guard (pruneSlotU (nextSheet "div" "i") tD).used.contains 10
#guard (pruneSlot (nextSheet "div" "i") tD).used == []
-- The counterexample of the reference (`slotAfter_renders`, sec-annex-f-css-slot-group): kept by
-- all three.
#guard (pruneSlotU (nextSheet "section" "i") tD).used.contains 10
#guard (pruneSlot (nextSheet "section" "i") tD).used.contains 10
-- `slotNested_counter` (step 4.b): kept by `slotU` and `slotP`.
#guard (pruneSlotU (nextSheet "p" "b") tN).used.contains 10

/-! ## What `slotU` still removes -/

/-- `<div></div>` (sec-css-analysis-template) -/
def divElG : Node := .el 6 "div" [] [pEl]
/-- `<C><i slot="x"></i></C><div><p></p></div>`: the passed `<i>` and the `<p>` have different
    element ancestors (sec-css-analysis-template). -/
def tG : List Node := [.comp [iSlotC], divElG]

-- A passed element is a possible sibling only of elements with the same element ancestors:
-- `i + p` and `i ~ p` stay unused, since no render puts `<i>` next to the `<p>` inside `<div>`.
#guard (pruneSlotU (nextSheet "i" "p") tG).used == []
#guard (pruneSlotU (subSheet "i" "p") tG).used == []
-- `i + div` is kept: `C` may place the named slot last in its markup.
#guard (pruneSlotU (nextSheet "i" "div") tG).used.contains 10
#guard (pruneSlot (nextSheet "i" "div") tG).used.contains 10

/-- `<p></p><C><i slot="x"></i></C>`: the `<p>` before the component (sec-css-analysis-template). -/
def tH : List Node := [pEl, .comp [iSlotC]]

-- The cost of `slotU`: `i + p` is kept although `<i>` is placed after `<p>` in every render
-- (the component comes after `<p>`). The specification removes it.
#guard (pruneSlotU (nextSheet "i" "p") tH).used.contains 10
#guard (pruneSlot (nextSheet "i" "p") tH).used == []
-- Without passed elements the two analyses agree (`pruneSlotU_eq`).
#guard (pruneSlotU (nextSheet "i" "p") ExtCounter.tTwice).used == (pruneSlot (nextSheet "i" "p") ExtCounter.tTwice).used

/-! ## `slotV` -/

-- The counterexamples of the specification are kept by `slotV`, the selectors that `slotU` and
-- `slotV` both remove stay removed, and the cost of `slotU` in `tH` is gone: `<i>` is placed after
-- `<p>` in the template and they share no each block or component, so `i + p` is removed.
#guard (pruneSlotV (nextSheet "i" "p") tA).used.contains 10
#guard (pruneSlotV (nextSheet "div" "i") tD).used.contains 10
#guard (pruneSlotV (nextSheet "section" "i") tD).used.contains 10
#guard (pruneSlotV (nextSheet "p" "b") tN).used.contains 10
#guard (pruneSlotV (nextSheet "i" "p") tG).used == []
#guard (pruneSlotV (nextSheet "i" "div") tG).used.contains 10
#guard (pruneSlotV (nextSheet "i" "p") tH).used == []
#guard (pruneSlotV (subSheet "i" "p") tH).used == []

/-- `{#each xs as x}<C><i slot="x"></i></C><p></p>{/each}`: in the second iteration, `<i>` can
    follow the `<p>` of the first (sec-css-analysis-template). -/
def tE : List Node := [.each [.comp [iSlotC], pEl] none 2]

-- `i + p` and `p + i` are kept by `slotV`: both are in the body of one each block.
#guard (pruneSlotV (nextSheet "i" "p") tE).used.contains 10
#guard (pruneSlotV (nextSheet "p" "i") tE).used.contains 10

end SvelteStyle.IntegExamples
