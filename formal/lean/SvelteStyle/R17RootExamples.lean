/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: what the analysis decides for `:root`
  other than at the start of a complex selector, on the template `tA` of `IntegExamples.lean`
  (`<C><i slot="x"></i><p></p></C>`, `C` = `<slot name="x" /><slot />`), with every hypothesis of
  `prune_keep_trail_named` discharged, and executable checks of the other positions of `:root`
  (step 1 of sec-matchingselectors, step 4.d of sec-applycombinator, css.global.root).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Root
import SvelteStyle.R17SlotsExamples

namespace SvelteStyle.IntegExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter

/-- The relative selector `a` (sec-normative-references-css). -/
def typeRel (i : Nat) (cb : Option Comb) (a : String) : Rel := ⟨i, cb, [.type a none]⟩

/-- The relative selector `:root` after the combinator `cb` (sec-normative-references-css). -/
def rootRel (i : Nat) (cb : Option Comb) : Rel := ⟨i, cb, [.pc "root" none]⟩

/-- `a <cb> :root` (sec-normative-references-css). -/
def trailSel (a : String) (cb : Comb) : Cx := ⟨20, [typeRel 21 none a, rootRel 22 (some cb)]⟩

/-- `:root <cb> a` (sec-normative-references-css). -/
def leadSibSel (cb : Comb) (a : String) : Cx := ⟨20, [rootRel 21 none, typeRel 22 (some cb) a]⟩

/-- A style sheet with the one rule `c { color: red }` (sec-style-sheet-abstract-syntax). -/
def oneSheet (c : Cx) : List Item := [.rule [c] [.decl "color" "red"]]

/-- **`i + :root` is kept on `tA` by the analysis as specified, although it matches nothing**
    (step 1 of sec-matchingselectors, css.global.root, css.unused.warning). The `<i slot="x">` of
    `tA` is passed to the named slot of `C`; `prune_keep_trail_named` applies with every hypothesis
    discharged, so PruneStyleSheet keeps `i + :root` for every fuel and with or without
    `staticUsed`, and no `css_unused_selector` warning is reported for it. svelte 5.59.2 does the
    same (`90-formal-style-root`). -/
theorem rootAfterPassed_kept (fuel : Nat) (sx : Bool) :
    (trailSel "i" .next).id ∈ (pruneSlot (oneSheet (trailSel "i" .next)) tA fuel sx).used ∧
    ∀ (o : Opq TRef) (req : Rel → Pos TRef → Bool) (p : Pos TRef),
      matchesWith o req (trailSel "i" .next) p = false := by
  refine ⟨?_, fun o req p =>
    matchesWith_root_inner o req (trailSel "i" .next) 1 (rootRel 22 (some .next)) rfl (by omega)
      (by simp [rootRel]) p⟩
  refine prune_keep_trail_named noJs Opq.none tA (oneSheet (trailSel "i" .next)) [trailSel "i" .next]
    [.decl "color" "red"] (by simp [oneSheet]) (trailSel "i" .next) (by simp)
    [typeRel 21 none "i"] [rootRel 22 (some .next)] rfl (by simp)
    ?hTg ?hok ?hns ?hab ?hT [iInstA, pInstA] slotAdjacent_rendersN.1 topI rfl rfl
    (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h) ⟨iInstA, [⟨topI, [], [pInstA]⟩]⟩ ?hp ?hm
    fuel sx
  case hTg =>
    intro r hr
    simp only [List.mem_singleton] at hr
    subst hr
    decide
  case hok =>
    intro i r h
    rcases i with _ | i <;> simp [typeRel] at h <;> subst h
    exact ⟨⟨0, by decide⟩, by simp⟩
  case hns =>
    rintro ⟨r, hr, hc⟩
    simp only [List.mem_singleton] at hr
    subst hr
    simp [typeRel] at hc
  case hab =>
    intro r _
    simp [afterBlockItems, oneSheet, trailSel, typeRel, rootRel, Rel.startsBlock,
      Simple.isBareGlobal]
  case hT =>
    refine attrsHyp_noExpr tA fun x hx => ?_
    simp [elements, nodeElems, fragElems, tA, compSP, pEl, iSlotC] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, pInstA, iInstA, topI]
  case hm =>
    simp [matchesWith, typeRel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, Pos.info,
      Tree.info, iInstA, ciEq]

/-! ## Executable checks (the analysis as specified, `pruneSlot`)

`p :root`, `p > :root`, `p + :root` and `p ~ :root` are kept exactly when `p` is kept
(`truncate_trail`); `:root + p` and `:root ~ p` are decided by step 4.d of sec-applycombinator:
they are kept when some `p` has no element parent, and removed otherwise. -/

/-- `<p></p>` at the top level (sec-css-analysis-template). -/
def tTopP : List Node := [.el 1 "p" [] []]
/-- `<div><p></p></div>` (sec-css-analysis-template). -/
def tInnerP : List Node := [.el 1 "div" [] [.el 2 "p" [] []]]
/-- `<div></div>` (sec-css-analysis-template). -/
def tNoP : List Node := [.el 1 "div" [] []]

#guard [Comb.desc, .child, .next, .sub].all fun cb =>
  (pruneSlot (oneSheet (trailSel "p" cb)) tTopP).used.contains 20 &&
  (pruneSlot (oneSheet (trailSel "p" cb)) tInnerP).used.contains 20 &&
  !(pruneSlot (oneSheet (trailSel "p" cb)) tNoP).used.contains 20
#guard [Comb.next, .sub].all fun cb =>
  (pruneSlot (oneSheet (leadSibSel cb "p")) tTopP).used.contains 20 &&
  !(pruneSlot (oneSheet (leadSibSel cb "p")) tInnerP).used.contains 20
-- `i + :root` on `tA`: kept, and the scope requirement is added to `i` only.
#guard (pruneSlot (oneSheet (trailSel "i" .next)) tA).used.contains 20
#guard listText "S" (trailSel "i" .next |> fun c =>
  ((effectiveFix (oneSheet c) (pruneSlot (oneSheet c) tA)).head?.map (·.sel)).getD []) == "i.S + :root"

end SvelteStyle.IntegExamples
