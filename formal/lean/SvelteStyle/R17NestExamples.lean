/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: an application of `R17Nest.lean` with
  every hypothesis discharged. `prune_sound_nest_integ` for `my-el { p { color: red } }` on the
  render of `<my-el><i slot="x"></i><p></p></my-el>` (css.nesting.implicit, step 2 of
  sec-matchingselectors, sec-prunestylesheet), with `#guard` checks that the executable analysis
  agrees and removes `p` nested in `div`.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Nest
import SvelteStyle.IntegExamples

namespace SvelteStyle.R17NestExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples

/-- `p`, the selector of the nested rule (sec-style-sheet-abstract-syntax). -/
def pNestSel : Cx := ⟨40, [⟨41, none, [.type "p" none]⟩]⟩
/-- `a`, the selector of the parent rule (sec-style-sheet-abstract-syntax). -/
def parentSel (a : String) : Cx := ⟨42, [⟨43, none, [.type a none]⟩]⟩
/-- `a { p { color: red } }` (css.syntax.nested-rules, sec-style-sheet-abstract-syntax). -/
def nestSheet (a : String) : List Item :=
  [.rule [parentSel a] [.rule [pNestSel] [.decl "color" "red"]]]

/-- **`prune_sound_nest_integ` applied with every hypothesis discharged** (css.nesting.implicit,
    step 2 of sec-matchingselectors, step 1.i of sec-relativeselectormightapply): in the render of
    `<my-el><i slot="x"></i><p></p></my-el>`, `my-el p` matches the `<p>`, and the analysis as
    specified keeps the nested `p` of `my-el { p { color: red } }`, for every fuel and with or
    without `staticUsed`. -/
theorem tSlot_nest_kept (fuel : Nat) (sx : Bool) :
    pNestSel.id ∈ (pruneSlot (nestSheet "my-el") tSlot fuel sx).used := by
  refine prune_sound_nest_integ noJs Opq.none tSlot (nestSheet "my-el") [parentSel "my-el"]
    [.rule [pNestSel] [.decl "color" "red"]] (by simp [nestSheet])
    (by simp [isGlobalBlockRule, parentSel, Rel.startsBlock, Simple.isBareGlobal])
    [pNestSel] [.decl "color" "red"] (by simp) pNestSel (by simp) ?hok (by simp [pNestSel])
    (by simp [relsHasNest, pNestSel, selsHasNest, Simple.hasNest])
    (parentSel "my-el") (by simp) (by simp [parentSel]) ?hokP ?hab ?habP ?hT
    [ceInst] tSlot_rendersI topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | i <;> simp [pNestSel] at h
    subst h; exact ⟨⟨0, by decide⟩, by simp⟩
  case hokP =>
    intro i r h
    rcases i with _ | i <;> simp [parentSel] at h
    subst h; exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nestSheet, parentSel, pNestSel, Rel.startsBlock, Simple.isBareGlobal]
  case habP =>
    intro r _
    simp [afterBlockItems, nestSheet, parentSel, pNestSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tSlot, ceEl, iSlot, pEl] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS, topI]
  case hm =>
    simp [matchesWith, parentSel, pNestSel, nestTail, mRels_succ, mCmp_cons, mCmp_nil, mS,
      basicMatch, combCands, Pos.ancestors, ancestorsAux, Pos.info, Tree.info, Frame.parentTree,
      pInstS, ceInst, ciEq]

-- The executable analysis agrees, and removes `p` nested in `div`, which no element matches.
#guard (pruneSlot (nestSheet "my-el") tSlot).used.contains 40
#guard !(pruneSlot (nestSheet "div") tSlot).used.contains 40

end SvelteStyle.R17NestExamples
