/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: applications of `R17RootLead.lean`
  with every hypothesis discharged. `prune_sound_rootChild_integ` for `:root > i` on the render
  `IntegExamples.tW_renders` of `{@html s}<C><i></i></C><p></p>`, in which `<i>`, passed to the
  component, is a child of the document element; and `prune_rootPair_marks` for `:root + p`,
  `:root ~ p`, `:root > p` and `:root p` on `<p></p>` and `<div><p></p></div>`, with `#guard`
  checks that the executable analysis agrees (css.global.root, step 3.d and step 4.d of
  sec-applycombinator, sec-prunestylesheet).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17RootLead
import SvelteStyle.R17RootExamples
import SvelteStyle.R17GlobalExamples

namespace SvelteStyle.R17RootLeadExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples
  SvelteStyle.R17GlobalExamples

/-- `:root > i` (css.global.root, sec-style-sheet-abstract-syntax). -/
def rootChildISel : Cx := ⟨30, [⟨31, none, [.pc "root" none]⟩, ⟨32, some .child, [.type "i" none]⟩]⟩
/-- `:root > i { color: red }` (sec-style-sheet-abstract-syntax). -/
def rootChildISheet : List Item := [.rule [rootChildISel] [.decl "color" "red"]]

/-- **`prune_sound_rootChild_integ` applied with every hypothesis discharged** (css.global.root,
    step 3.d of sec-applycombinator): in the render `<em></em><b></b><i></i><b></b><p></p>` of
    `{@html s}<C><i></i></C><p></p>` placed as the children of the document element, `:root > i`
    matches the `<i>` passed to `C`, whose source has no element parent, and the analysis as
    specified keeps it, for every fuel and with or without `staticUsed`. -/
theorem tW_rootChild_kept (fuel : Nat) (sx : Bool) :
    rootChildISel.id ∈ (pruneSlot rootChildISheet tW fuel sx).used := by
  refine prune_sound_rootChild_integ noJs Opq.none tW rootChildISheet [rootChildISel]
    [.decl "color" "red"] (by simp [rootChildISheet]) rootChildISel (by simp)
    [⟨31, none, [.pc "root" none]⟩] [⟨32, some .child, [.type "i" none]⟩] rfl
    (by intro r hr; simp at hr; subst hr; exact leadGlobal_root)
    ⟨⟨31, none, [.pc "root" none]⟩, rfl, by simp⟩ ?hR (by simp) ?hab ?hT
    [emF, bF, iInstW, bF, pInstW] tW_renders topI rfl rfl reqLead ?hreq
    ⟨iInstW, [⟨topI, [bF, emF], [bF, pInstW]⟩]⟩ ?hp ?hm fuel sx
  case hR =>
    intro i r h
    rcases i with _ | i <;> simp at h
    subst h; exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r hr
    simp at hr; subst hr
    simp [afterBlockItems, rootChildISheet, rootChildISel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hreq =>
    intro r hr q hq
    simp at hr; subst hr
    simp [reqLead] at hq; exact Or.inl hq
  case hp =>
    simp [treePos, kidsPos, emF, bF, iInstW, pInstW, topI]
  case hm =>
    simp [matchesWith, rootChildISel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.ancestors, ancestorsAux, Pos.info, Tree.info, iInstW, reqLead, ciEq, Frame.parentTree]

/-! ## `:root <cb> p` on `<p></p>` and `<div><p></p></div>` -/

/-- `p` after the combinator `cb` (sec-style-sheet-abstract-syntax). -/
def pRel (cb : Comb) : Rel := ⟨22, some cb, [.type "p" none]⟩

theorem pRel_flat (cb : Comb) : ∀ s ∈ (pRel cb).sels, flatSimple s = true := by
  intro s hs; simp [pRel] at hs; subst hs; rfl

/-- **`:root + p`, `:root ~ p` and `:root > p` are kept on `<p></p>`, and `:root p` too; on
    `<div><p></p></div>` only `:root p` is kept** (`prune_rootPair_marks`, css.global.root, step 3.d
    and step 4.d of sec-applycombinator), for the analysis as specified and every fuel from 6 on. -/
theorem rootPair_examples (fuel : Nat) (hf : 6 ≤ fuel) (sx : Bool) :
    (∀ cb, (cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub) →
      20 ∈ (pruneSlot [.rule [rootPairCx 20 21 (pRel cb)] [.decl "color" "red"]]
        IntegExamples.tTopP fuel sx).used) ∧
    (∀ cb, (cb = .child ∨ cb = .next ∨ cb = .sub) →
      20 ∉ (pruneSlot [.rule [rootPairCx 20 21 (pRel cb)] [.decl "color" "red"]]
        IntegExamples.tInnerP fuel sx).used) ∧
    20 ∈ (pruneSlot [.rule [rootPairCx 20 21 (pRel .desc)] [.decl "color" "red"]]
        IntegExamples.tInnerP fuel sx).used := by
  have hblock : ∀ it ∈ [Item.decl "color" "red"], ∃ p v, it = Item.decl p v := by
    intro it h; simp at h; exact ⟨_, _, h⟩
  have key := fun (t : List Node) (cb : Comb) hcb =>
    (prune_rootPair_marks slotP t 20 21 (pRel cb) cb hcb rfl (pRel_flat cb)
      [.decl "color" "red"] hblock fuel (by simp [pRel]; omega) sx).1 20
  refine ⟨fun cb hcb => ?_, fun cb hcb => ?_, ?_⟩
  · rw [pruneSlot, key _ cb hcb]
    refine ⟨rfl, ⟨.el 1 "p" [] [], [⟨.root IntegExamples.tTopP, 0, 0⟩]⟩, by
      simp [elements, nodeElems, fragElems, IntegExamples.tTopP], ?_⟩
    rcases hcb with rfl | rfl | rfl | rfl <;>
      simp [rootPairHit, pRel, flatMight, TRef.tagIs, ciEq, elementParent?, Node.isElement]
  · have hcb' : cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub := by
      rcases hcb with h | h | h <;> simp [h]
    rw [pruneSlot, key _ cb hcb']
    rintro ⟨_, e, he, hh⟩
    simp [elements, nodeElems, fragElems, IntegExamples.tInnerP] at he
    rcases he with rfl | rfl
    · have hdiv : (String.map Char.toLower "div" = String.map Char.toLower "p") = False := by
        simp only [eq_iff_iff, iff_false]
        intro h
        have := congrArg String.length h
        simp only [String.length_map] at this
        exact absurd this (by decide)
      rcases hcb with rfl | rfl | rfl <;>
        simp [rootPairHit, pRel, flatMight, TRef.tagIs, TRef.isDyn, ciEq, lower, hdiv] at hh
    · have b1 : (Comb.child == Comb.desc) = false := rfl
      have b2 : (Comb.next == Comb.desc) = false := rfl
      have b3 : (Comb.sub == Comb.desc) = false := rfl
      rcases hcb with rfl | rfl | rfl <;>
        simp [rootPairHit, pRel, elementParent?, Node.isElement, b1, b2, b3] at hh
  · rw [pruneSlot, key _ .desc (Or.inl rfl)]
    refine ⟨rfl, ⟨.el 2 "p" [] [], [⟨.el 1 "div" [] [.el 2 "p" [] []], 0, 0⟩,
      ⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩, by
        simp [elements, nodeElems, fragElems, IntegExamples.tInnerP], ?_⟩
    simp [rootPairHit, pRel, flatMight, TRef.tagIs, ciEq]
    exact Or.inl rfl

-- The executable analysis agrees with `prune_rootPair_marks` on these templates, with the default
-- fuel: the scoped elements are the top-level `<p>` (id 1), or the nested one (id 2) for `:root p`.
#guard [Comb.child, .next, .sub].all fun cb =>
  (pruneSlot [.rule [rootPairCx 20 21 (pRel cb)] [.decl "color" "red"]] IntegExamples.tTopP).els == [1] &&
  (pruneSlot [.rule [rootPairCx 20 21 (pRel cb)] [.decl "color" "red"]] IntegExamples.tInnerP).els == []
#guard (pruneSlot [.rule [rootPairCx 20 21 (pRel .desc)] [.decl "color" "red"]] IntegExamples.tInnerP).els == [2]
#guard (pruneSlot [.rule [rootPairCx 20 21 (pRel .child)] [.decl "color" "red"]] IntegExamples.tTopP).rels == [22]

end SvelteStyle.R17RootLeadExamples
