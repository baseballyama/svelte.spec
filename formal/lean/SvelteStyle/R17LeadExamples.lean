/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: applications, with every hypothesis
  discharged, of the theorems of R17RootLead.lean, R17Nest.lean, R17Sheet.lean and
  R17NestLead.lean that `R17RootLeadExamples.lean` and `R17NestExamples.lean` do not apply:
  `prune_rootTrail_marks`, `prune_rootSheet_marks` (a style sheet of three rules),
  `prune_sound_rootChild_named` and `prune_sound_rootChild_namedV` (`:root > p` on the render of
  `RendN` `slotWrapPos_renders`, which is not a render of `RendI`), `prune_sound_nest_named`,
  `prune_sound_nestLead_integ` (`i { + p { ... } }` and `my-el { > p { ... } }`),
  `prune_sound_nestLead_named` and `prune_sound_nestLead_namedV` (`p { + b { ... } }` on
  `slotWrapPos_renders`), with `#guard` checks that the executable analysis agrees
  (css.global.root, css.nesting.implicit, css.selector.leading-combinator, legacy.slot.named,
  sec-applycombinator, sec-matchingselectors, sec-prunestylesheet).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NestLead
import SvelteStyle.R17Sheet
import SvelteStyle.R17RootLeadExamples
import SvelteStyle.R17NamedExamples

namespace SvelteStyle.R17LeadExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples
  SvelteStyle.R17GlobalExamples SvelteStyle.R17RootLeadExamples SvelteStyle.R17NamedExamples

/-! ## `X <cb> :root` and a style sheet of several rules -/

/-- `p` without combinator (sec-style-sheet-abstract-syntax). -/
def pRel0 (id : Nat) : Rel := ⟨id, none, [.type "p" none]⟩

theorem lower_ne_div_p : (String.map Char.toLower "div" = String.map Char.toLower "p") = False := by
  simp only [eq_iff_iff, iff_false]
  intro h
  have := congrArg String.length h
  simp only [String.length_map] at this
  exact absurd this (by decide)

/-- **`prune_rootTrail_marks` applied** (step 1 of Truncate in sec-matchingselectors,
    css.global.root): `p + :root` is kept on `<div><p></p></div>`, and it scopes the `<p>` (id 2)
    and the relative selector `p`, though it matches no element of any document. -/
theorem rootTrail_example (fuel : Nat) (hf : 3 ≤ fuel) (sx : Bool) :
    50 ∈ (pruneSlot [.rule [rootTrailCx 50 (pRel0 51) 52 .next] [.decl "color" "red"]]
      IntegExamples.tInnerP fuel sx).used ∧
    2 ∈ (pruneSlot [.rule [rootTrailCx 50 (pRel0 51) 52 .next] [.decl "color" "red"]]
      IntegExamples.tInnerP fuel sx).els ∧
    51 ∈ (pruneSlot [.rule [rootTrailCx 50 (pRel0 51) 52 .next] [.decl "color" "red"]]
      IntegExamples.tInnerP fuel sx).rels := by
  have hpe : ∃ e ∈ elements IntegExamples.tInnerP,
      (pRel0 51).sels.all (flatMight slotP.pav e) = true ∧ e.id = 2 :=
    ⟨⟨.el 2 "p" [] [], [⟨.el 1 "div" [] [.el 2 "p" [] []], 0, 0⟩, ⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩,
      by simp [elements, nodeElems, fragElems, IntegExamples.tInnerP],
      by simp [pRel0, flatMight, TRef.tagIs, ciEq], rfl⟩
  obtain ⟨h1, h2, h3⟩ := prune_rootTrail_marks slotP IntegExamples.tInnerP 50 (pRel0 51) 52 .next
    rfl (by intro s hs; simp [pRel0] at hs; subst hs; rfl) [.decl "color" "red"]
    (by intro it h; simp at h; exact ⟨_, _, h⟩) fuel (by simp [pRel0]; omega) sx
  have hels := (h2 2).mpr hpe
  obtain ⟨e, he, hh, _⟩ := hpe
  exact ⟨(h1 50).mpr ⟨rfl, e, he, hh⟩, hels, (h3 51).mpr ⟨rfl, e, he, hh⟩⟩

/-- `div + :root { color: blue }` (sec-style-sheet-abstract-syntax). -/
def trailDiv : RootForm × List Item :=
  (.trail 30 ⟨31, none, [.type "div" none]⟩ 32 .next, [.decl "color" "blue"])
/-- `p { outline-style: dotted }` (sec-style-sheet-abstract-syntax). -/
def oneP : RootForm × List Item := (.one 40 (pRel0 41), [.decl "outline-style" "dotted"])

/-- The style sheet `:root > p { ... } div + :root { ... } p { ... }`
    (sec-style-sheet-abstract-syntax). -/
def threeRules : List (RootForm × List Item) :=
  [(.pair 20 21 (pRel .child) .child, [.decl "color" "red"]), trailDiv, oneP]

/-- **`prune_rootSheet_marks` applied to a style sheet of three rules** (css.global.root, step 3.d
    of sec-applycombinator, step 1 of Truncate in sec-matchingselectors, sec-prunestylesheet): on
    `<div><p></p></div>`, `:root > p` is removed (the only `<p>` has an element parent),
    `div + :root` is kept, and `p` is kept, each as in a style sheet of its own; the scoped elements
    are the `<div>` (id 1, by `div + :root`) and the `<p>` (id 2, by `p`). -/
theorem rootSheet_example (fuel : Nat) (hf : 6 ≤ fuel) (sx : Bool) :
    20 ∉ (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP fuel sx).used ∧
    30 ∈ (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP fuel sx).used ∧
    40 ∈ (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP fuel sx).used ∧
    1 ∈ (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP fuel sx).els ∧
    2 ∈ (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP fuel sx).els := by
  have hok : ∀ f ∈ threeRules, f.1.Ok ∧ (∀ it ∈ f.2, ∃ p v, it = .decl p v) ∧
      f.1.x.sels.length + 5 ≤ fuel := by
    intro f hf'
    simp only [threeRules, trailDiv, oneP, List.mem_cons, List.mem_nil_iff, or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · refine ⟨⟨Or.inr (Or.inl rfl), rfl, pRel_flat .child⟩, ?_, ?_⟩
      · intro it h; simp at h; exact ⟨_, _, h⟩
      · simp [RootForm.x, pRel]; omega
    · refine ⟨⟨rfl, by intro s hs; simp at hs; subst hs; rfl⟩, ?_, ?_⟩
      · intro it h; simp at h; exact ⟨_, _, h⟩
      · simp [RootForm.x]; omega
    · refine ⟨⟨rfl, by intro s hs; simp [pRel0] at hs; subst hs; rfl⟩, ?_, ?_⟩
      · intro it h; simp at h; exact ⟨_, _, h⟩
      · simp [RootForm.x, pRel0]; omega
  obtain ⟨h1, h2, _⟩ := prune_rootSheet_marks slotP IntegExamples.tInnerP threeRules fuel hok sx
  have hdivE : (⟨.el 1 "div" [] [.el 2 "p" [] []], [⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩ : TRef) ∈
      elements IntegExamples.tInnerP := by
    simp [elements, nodeElems, fragElems, IntegExamples.tInnerP]
  have hpE : (⟨.el 2 "p" [] [], [⟨.el 1 "div" [] [.el 2 "p" [] []], 0, 0⟩,
      ⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩ : TRef) ∈ elements IntegExamples.tInnerP := by
    simp [elements, nodeElems, fragElems, IntegExamples.tInnerP]
  have hdivHit : (RootForm.trail 30 ⟨31, none, [.type "div" none]⟩ 32 .next).hit slotP.pav
      ⟨.el 1 "div" [] [.el 2 "p" [] []], [⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩ = true := by
    simp [RootForm.hit, flatMight, TRef.tagIs, ciEq]
  have hpHit : (RootForm.one 40 (pRel0 41)).hit slotP.pav
      ⟨.el 2 "p" [] [], [⟨.el 1 "div" [] [.el 2 "p" [] []], 0, 0⟩,
        ⟨.root IntegExamples.tInnerP, 0, 0⟩]⟩ = true := by
    simp [RootForm.hit, pRel0, flatMight, TRef.tagIs, ciEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pruneSlot, h1]
    rintro ⟨f, hf', hx, e, he, hh⟩
    simp only [threeRules, trailDiv, oneP, List.mem_cons, List.mem_nil_iff, or_false] at hf'
    rcases hf' with rfl | rfl | rfl
    · simp [elements, nodeElems, fragElems, IntegExamples.tInnerP] at he
      rcases he with rfl | rfl
      · simp [RootForm.hit, rootPairHit, pRel, flatMight, TRef.tagIs, TRef.isDyn, ciEq, lower,
          lower_ne_div_p] at hh
      · have b1 : (Comb.child == Comb.desc) = false := rfl
        simp [RootForm.hit, rootPairHit, pRel, elementParent?, Node.isElement, b1] at hh
    · simp [RootForm.cx, rootTrailCx] at hx
    · simp [RootForm.cx, flatOneCx] at hx
  · rw [pruneSlot, h1]
    exact ⟨trailDiv, by simp [threeRules], rfl, _, hdivE, hdivHit⟩
  · rw [pruneSlot, h1]
    exact ⟨oneP, by simp [threeRules], rfl, _, hpE, hpHit⟩
  · rw [pruneSlot, h2]
    exact ⟨trailDiv, by simp [threeRules], _, hdivE, hdivHit, rfl⟩
  · rw [pruneSlot, h2]
    exact ⟨oneP, by simp [threeRules], _, hpE, hpHit, rfl⟩

-- The executable analysis agrees, with the default fuel.
#guard (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP).used == [30, 40]
#guard (pruneSlot (rootSheet threeRules) IntegExamples.tInnerP).els == [1, 2]
#guard (pruneSlot [.rule [rootTrailCx 50 (pRel0 51) 52 .next] [.decl "color" "red"]]
  IntegExamples.tInnerP).used == [50]

/-! ## `:root > p` on a render of `RendN` -/

/-- `:root > p` (css.global.root, sec-style-sheet-abstract-syntax). -/
def rootChildPSel : Cx := ⟨30, [⟨31, none, [.pc "root" none]⟩, ⟨32, some .child, [.type "p" none]⟩]⟩
/-- `:root > p { color: red }` (sec-style-sheet-abstract-syntax). -/
def rootChildPSheet : List Item := [.rule [rootChildPSel] [.decl "color" "red"]]

theorem tN_hT : AttrsHypG possibleValuesFix noJs (elements tN) := by
  intro x hx
  simp [elements, nodeElems, fragElems, tN, compPS, iSlotC, pEl, bEl'] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩

theorem rootChildP_hR : OkChildRest [⟨32, some .child, [.type "p" none]⟩] := by
  intro i r h
  rcases i with _ | i <;> simp at h
  subst h; exact ⟨⟨0, by decide⟩, by simp⟩

theorem rootChildP_hab : ∀ r ∈ [(⟨32, some .child, [.type "p" none]⟩ : Rel)],
    (afterBlockItems rootChildPSheet).contains r.id = false := by
  intro r hr
  simp at hr; subst hr
  simp [afterBlockItems, rootChildPSheet, rootChildPSel, Rel.startsBlock, Simple.isBareGlobal]

theorem rootChildP_hm :
    matchesWith Opq.none reqLead rootChildPSel ⟨pInstN, [⟨topI, [spanN], [bInstN]⟩]⟩ = true := by
  simp [matchesWith, rootChildPSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
    Pos.ancestors, ancestorsAux, Pos.info, Tree.info, pInstN, reqLead, ciEq, Frame.parentTree]

/-- **`prune_sound_rootChild_named` applied with every hypothesis discharged** (css.global.root,
    step 3.d of sec-applycombinator, legacy.slot.named): on the render
    `<span><i slot="x"></i></span><p></p><b></b>` of `<C><p></p><i slot="x"></i></C><b></b>`
    (a render of `RendN` and not of `RendI`, `slotWrapPos_rendersN_not_rendersI`) placed as the
    children of the document element, `:root > p` matches the `<p>` passed to `C`, `R` has no
    sibling combinator, and the analysis as specified keeps it. -/
theorem tN_rootChild_kept (fuel : Nat) (sx : Bool) :
    rootChildPSel.id ∈ (pruneSlot rootChildPSheet tN fuel sx).used := by
  refine prune_sound_rootChild_named noJs Opq.none tN rootChildPSheet [rootChildPSel]
    [.decl "color" "red"] (by simp [rootChildPSheet]) rootChildPSel (by simp)
    [⟨31, none, [.pc "root" none]⟩] [⟨32, some .child, [.type "p" none]⟩] rfl
    (by intro r hr; simp at hr; subst hr; exact leadGlobal_root)
    ⟨⟨31, none, [.pc "root" none]⟩, rfl, by simp⟩ rootChildP_hR (by simp) rootChildP_hab tN_hT
    [spanN, pInstN, bInstN] slotWrapPos_renders topI rfl rfl reqLead ?hreq ?hgood
    ⟨pInstN, [⟨topI, [spanN], [bInstN]⟩]⟩ ?hp rootChildP_hm fuel sx
  case hreq =>
    intro r hr q hq
    simp at hr; subst hr
    simp [reqLead] at hq; exact Or.inl hq
  case hgood =>
    intro i r h hs
    exfalso
    rcases i with _ | i <;> simp at h
    subst h
    simp [SideSib] at hs
  case hp =>
    simp [treePos, kidsPos, spanN, iInstN, pInstN, bInstN, topI]

/-- **`prune_sound_rootChild_namedV` applied with every hypothesis discharged**
    (sec-possibleelementsiblings, css.global.root): the same with the analysis `slotV`, which
    needs no hypothesis on elements passed to slots. -/
theorem tN_rootChild_keptV (fuel : Nat) (sx : Bool) :
    rootChildPSel.id ∈ (pruneSlotV rootChildPSheet tN fuel sx).used := by
  refine prune_sound_rootChild_namedV noJs Opq.none tN rootChildPSheet [rootChildPSel]
    [.decl "color" "red"] (by simp [rootChildPSheet]) rootChildPSel (by simp)
    [⟨31, none, [.pc "root" none]⟩] [⟨32, some .child, [.type "p" none]⟩] rfl
    (by intro r hr; simp at hr; subst hr; exact leadGlobal_root)
    ⟨⟨31, none, [.pc "root" none]⟩, rfl, by simp⟩ rootChildP_hR (by simp) rootChildP_hab tN_hT
    [spanN, pInstN, bInstN] slotWrapPos_renders topI rfl rfl reqLead ?hreq
    ⟨pInstN, [⟨topI, [spanN], [bInstN]⟩]⟩ ?hp rootChildP_hm fuel sx
  case hreq =>
    intro r hr q hq
    simp at hr; subst hr
    simp [reqLead] at hq; exact Or.inl hq
  case hp =>
    simp [treePos, kidsPos, spanN, iInstN, pInstN, bInstN, topI]

#guard (pruneSlot rootChildPSheet tN).used.contains 30
#guard (pruneSlotV rootChildPSheet tN).used.contains 30

/-! ## Nested rules -/

/-- A selector list of one complex selector of one compound `a` (sec-style-sheet-abstract-syntax). -/
def oneSel (k r : Nat) (cb : Option Comb) (a : String) : Cx := ⟨k, [⟨r, cb, [.type a none]⟩]⟩
/-- `a { <cb> b { color: red } }` (css.syntax.nested-rules, css.selector.leading-combinator). -/
def leadSheet (a : String) (cb : Option Comb) (b : String) : List Item :=
  [.rule [oneSel 42 43 none a] [.rule [oneSel 40 41 cb b] [.decl "color" "red"]]]

theorem oneSel_ok (k r : Nat) (a : String) : OkRels (oneSel k r none a).rels := by
  intro i x h
  rcases i with _ | i <;> simp [oneSel] at h
  subst h; exact ⟨⟨0, by simp [Rel.okD, okFirst, okSimple, Simple.isPC]⟩, by simp⟩

theorem oneSel_okLead (k r : Nat) (cb : Comb) (hcb : cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub)
    (a : String) : OkRelsLead (oneSel k r (some cb) a).rels := by
  intro i x h
  rcases i with _ | i <;> simp [oneSel] at h
  subst h
  refine ⟨⟨0, by simp [Rel.okD, okFirst, okSimple, Simple.isPC]⟩, ?_⟩
  simp only [↓reduceIte]
  rcases hcb with rfl | rfl | rfl | rfl <;> simp

theorem leadSheet_ab (a : String) (cb : Option Comb) (b : String) :
    ∀ r ∈ (oneSel 40 41 cb b).rels ++ (oneSel 42 43 none a).rels,
      (afterBlockItems (leadSheet a cb b)).contains r.id = false := by
  intro r _
  simp [afterBlockItems, leadSheet, oneSel, Rel.startsBlock, Simple.isBareGlobal]

theorem tSlot_hT : AttrsHypG possibleValuesFix noJs (elements tSlot) := by
  intro x hx
  simp [elements, nodeElems, fragElems, tSlot, ceEl, iSlot, pEl] at hx
  rcases hx with rfl | rfl | rfl
  all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩

/-- **`prune_sound_nest_named` applied with every hypothesis discharged** (css.nesting.implicit,
    legacy.slot.named): on the render of `<my-el><i slot="x"></i><p></p></my-el>` as a render of
    `RendN` (`rendersN_of_rendersI`), `my-el p` matches the `<p>`, no relative selector is on a
    side of a sibling combinator, and the analysis as specified keeps the nested `p` of
    `my-el { p { color: red } }`. -/
theorem tSlot_nest_named_kept (fuel : Nat) (sx : Bool) :
    40 ∈ (pruneSlot (leadSheet "my-el" none "p") tSlot fuel sx).used := by
  have hab := leadSheet_ab "my-el" none "p"
  refine prune_sound_nest_named noJs Opq.none tSlot (leadSheet "my-el" none "p")
    [oneSel 42 43 none "my-el"] [.rule [oneSel 40 41 none "p"] [.decl "color" "red"]]
    (by simp [leadSheet])
    (by simp [isGlobalBlockRule, oneSel, Rel.startsBlock, Simple.isBareGlobal])
    [oneSel 40 41 none "p"] [.decl "color" "red"] (by simp) (oneSel 40 41 none "p") (by simp)
    (oneSel_ok 40 41 "p") (by simp [oneSel])
    (by simp [relsHasNest, oneSel, selsHasNest, Simple.hasNest])
    (oneSel 42 43 none "my-el") (by simp) (by simp [oneSel]) (oneSel_ok 42 43 "my-el")
    (fun r hr => hab r (List.mem_append_left _ hr)) (fun r hr => hab r (List.mem_append_right _ hr))
    tSlot_hT [ceInst] (rendersN_of_rendersI tSlot_rendersI) topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h) ?hgoodP ?hgood
    ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hgoodP =>
    intro i r h hs
    exfalso
    rcases i with _ | i <;> simp [oneSel] at h
    subst h; simp [SideSib, oneSel] at hs
  case hgood =>
    intro i r h hs
    exfalso
    rcases i with _ | i <;> simp [oneSel, nestTail] at h
    subst h; simp [SideSib, oneSel, nestTail] at hs
  case hp =>
    simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS, topI]
  case hm =>
    simp [matchesWith, oneSel, nestTail, mRels_succ, mCmp_cons, mCmp_nil, mS,
      basicMatch, combCands, Pos.ancestors, ancestorsAux, Pos.info, Tree.info, Frame.parentTree,
      pInstS, ceInst, ciEq]

/-- **`prune_sound_nestLead_integ` applied with every hypothesis discharged**
    (css.selector.leading-combinator, css.nesting.implicit, step 2 of sec-matchingselectors,
    step 4 of sec-applycombinator): on the render of `<my-el><i slot="x"></i><p></p></my-el>`,
    `i + p` matches the `<p>`, and the analysis as specified keeps the nested `+ p` of
    `i { + p { color: red } }`. -/
theorem tSlot_nestNext_kept (fuel : Nat) (sx : Bool) :
    40 ∈ (pruneSlot (leadSheet "i" (some .next) "p") tSlot fuel sx).used := by
  have hab := leadSheet_ab "i" (some .next) "p"
  refine prune_sound_nestLead_integ noJs Opq.none tSlot (leadSheet "i" (some .next) "p")
    [oneSel 42 43 none "i"] [.rule [oneSel 40 41 (some .next) "p"] [.decl "color" "red"]]
    (by simp [leadSheet])
    (by simp [isGlobalBlockRule, oneSel, Rel.startsBlock, Simple.isBareGlobal])
    [oneSel 40 41 (some .next) "p"] [.decl "color" "red"] (by simp) (oneSel 40 41 (some .next) "p")
    (by simp) (oneSel_okLead 40 41 .next (by simp) "p") (by simp [oneSel])
    (by simp [relsHasNest, oneSel, selsHasNest, Simple.hasNest])
    (oneSel 42 43 none "i") (by simp) (by simp [oneSel]) (oneSel_ok 42 43 "i")
    (fun r hr => hab r (List.mem_append_left _ hr)) (fun r hr => hab r (List.mem_append_right _ hr))
    tSlot_hT [ceInst] tSlot_rendersI topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h)
    ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hp =>
    simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS, topI]
  case hm =>
    simp [matchesWith, oneSel, nestTail, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch,
      combCands, Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstS, iInstS, ciEq]

/-- **`prune_sound_nestLead_integ` with a leading `>`** (css.selector.leading-combinator, step 3
    of sec-applycombinator): the nested `> p` of `my-el { > p { color: red } }` is kept. -/
theorem tSlot_nestChild_kept (fuel : Nat) (sx : Bool) :
    40 ∈ (pruneSlot (leadSheet "my-el" (some .child) "p") tSlot fuel sx).used := by
  have hab := leadSheet_ab "my-el" (some .child) "p"
  refine prune_sound_nestLead_integ noJs Opq.none tSlot (leadSheet "my-el" (some .child) "p")
    [oneSel 42 43 none "my-el"] [.rule [oneSel 40 41 (some .child) "p"] [.decl "color" "red"]]
    (by simp [leadSheet])
    (by simp [isGlobalBlockRule, oneSel, Rel.startsBlock, Simple.isBareGlobal])
    [oneSel 40 41 (some .child) "p"] [.decl "color" "red"] (by simp)
    (oneSel 40 41 (some .child) "p") (by simp) (oneSel_okLead 40 41 .child (by simp) "p")
    (by simp [oneSel]) (by simp [relsHasNest, oneSel, selsHasNest, Simple.hasNest])
    (oneSel 42 43 none "my-el") (by simp) (by simp [oneSel]) (oneSel_ok 42 43 "my-el")
    (fun r hr => hab r (List.mem_append_left _ hr)) (fun r hr => hab r (List.mem_append_right _ hr))
    tSlot_hT [ceInst] tSlot_rendersI topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h)
    ⟨pInstS, [⟨ceInst.info, [iInstS], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hp =>
    simp [treePos, kidsPos, ceInst, Tree.info, iInstS, pInstS, topI]
  case hm =>
    simp [matchesWith, oneSel, nestTail, mRels_succ, mCmp_cons, mCmp_nil, mS,
      basicMatch, combCands, Pos.ancestors, ancestorsAux, Pos.info, Tree.info, Frame.parentTree,
      pInstS, ceInst, ciEq]

theorem tN_nestNext_hm :
    matchesWith Opq.none reqNP ⟨40, (oneSel 42 43 none "p").rels ++
      nestTail (oneSel 40 41 (some .next) "b").rels⟩ ⟨bInstN, [⟨topI, [pInstN, spanN], []⟩]⟩ = true := by
  simp [matchesWith, oneSel, nestTail, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
    Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstN, bInstN, ciEq, reqNP, slotSkip,
    hasSlotAttr, Node.attrs, pEl, bEl']

/-- **`prune_sound_nestLead_named` applied with every hypothesis discharged**
    (css.selector.leading-combinator, legacy.slot.named, step 4 of sec-applycombinator): on the
    render `<span><i slot="x"></i></span><p></p><b></b>` of `RendN`, `p + b` matches the `<b>`,
    neither side is passed to a slot, and the analysis as specified keeps the nested `+ b` of
    `p { + b { color: red } }`. -/
theorem tN_nestNext_kept (fuel : Nat) (sx : Bool) :
    40 ∈ (pruneSlot (leadSheet "p" (some .next) "b") tN fuel sx).used := by
  have hab := leadSheet_ab "p" (some .next) "b"
  refine prune_sound_nestLead_named noJs Opq.none tN (leadSheet "p" (some .next) "b")
    [oneSel 42 43 none "p"] [.rule [oneSel 40 41 (some .next) "b"] [.decl "color" "red"]]
    (by simp [leadSheet])
    (by simp [isGlobalBlockRule, oneSel, Rel.startsBlock, Simple.isBareGlobal])
    [oneSel 40 41 (some .next) "b"] [.decl "color" "red"] (by simp)
    (oneSel 40 41 (some .next) "b") (by simp) (oneSel_okLead 40 41 .next (by simp) "b")
    (by simp [oneSel]) (by simp [relsHasNest, oneSel, selsHasNest, Simple.hasNest])
    (oneSel 42 43 none "p") (by simp) (by simp [oneSel]) (oneSel_ok 42 43 "p")
    (fun r hr => hab r (List.mem_append_left _ hr)) (fun r hr => hab r (List.mem_append_right _ hr))
    tN_hT [spanN, pInstN, bInstN] slotWrapPos_renders topI rfl rfl reqNP
    (fun _ _ q h => by simp only [reqNP, Bool.and_eq_true] at h; exact Or.inl h.1)
    (fun _ r _ _ q h e he => reqNP_good r q h e he)
    ⟨bInstN, [⟨topI, [pInstN, spanN], []⟩]⟩ ?hp tN_nestNext_hm fuel sx
  case hp =>
    simp [treePos, kidsPos, spanN, iInstN, pInstN, bInstN, topI]

/-- **`prune_sound_nestLead_namedV` applied with every hypothesis discharged**
    (sec-possibleelementsiblings, css.selector.leading-combinator): the same with the analysis
    `slotV`, without the hypothesis on passed elements. -/
theorem tN_nestNext_keptV (fuel : Nat) (sx : Bool) :
    40 ∈ (pruneSlotV (leadSheet "p" (some .next) "b") tN fuel sx).used := by
  have hab := leadSheet_ab "p" (some .next) "b"
  refine prune_sound_nestLead_namedV noJs Opq.none tN (leadSheet "p" (some .next) "b")
    [oneSel 42 43 none "p"] [.rule [oneSel 40 41 (some .next) "b"] [.decl "color" "red"]]
    (by simp [leadSheet])
    (by simp [isGlobalBlockRule, oneSel, Rel.startsBlock, Simple.isBareGlobal])
    [oneSel 40 41 (some .next) "b"] [.decl "color" "red"] (by simp)
    (oneSel 40 41 (some .next) "b") (by simp) (oneSel_okLead 40 41 .next (by simp) "b")
    (by simp [oneSel]) (by simp [relsHasNest, oneSel, selsHasNest, Simple.hasNest])
    (oneSel 42 43 none "p") (by simp) (by simp [oneSel]) (oneSel_ok 42 43 "p")
    (fun r hr => hab r (List.mem_append_left _ hr)) (fun r hr => hab r (List.mem_append_right _ hr))
    tN_hT [spanN, pInstN, bInstN] slotWrapPos_renders topI rfl rfl reqNP
    (fun _ _ q h => by simp only [reqNP, Bool.and_eq_true] at h; exact Or.inl h.1)
    ⟨bInstN, [⟨topI, [pInstN, spanN], []⟩]⟩ ?hp tN_nestNext_hm fuel sx
  case hp =>
    simp [treePos, kidsPos, spanN, iInstN, pInstN, bInstN, topI]

-- The executable analysis agrees; it removes `> p` nested in `i` (no `<p>` is a child of an `<i>`)
-- and `+ i` nested in `my-el`.
#guard (pruneSlot (leadSheet "my-el" none "p") tSlot).used.contains 40
#guard (pruneSlot (leadSheet "i" (some .next) "p") tSlot).used.contains 40
#guard (pruneSlot (leadSheet "my-el" (some .child) "p") tSlot).used.contains 40
#guard (pruneSlot (leadSheet "p" (some .next) "b") tN).used.contains 40
#guard (pruneSlotV (leadSheet "p" (some .next) "b") tN).used.contains 40
#guard !(pruneSlot (leadSheet "i" (some .child) "p") tSlot).used.contains 40
#guard !(pruneSlot (leadSheet "my-el" (some .next) "i") tSlot).used.contains 40

end SvelteStyle.R17LeadExamples
