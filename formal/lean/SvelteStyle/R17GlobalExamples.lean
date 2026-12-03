/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: applications of `prune_sound_lead` with
  every hypothesis discharged, for `:root p` (css.global.root) and `:global(main) i ~ p`
  (css.global.fn), and of `prune_sound_lead_integ` for `:host p`, which no element of the
  documents of the model matches (`hostP_no_match`), on the render `IntegExamples.tW_renders` of
  `{@html s}<C><i></i></C><p></p>` (sec-prunestylesheet, sec-applycombinator step 3.d,
  sec-everyisglobal).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Global
import SvelteStyle.IntegExamples

namespace SvelteStyle.R17GlobalExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples

/-- `:root p` (css.global.root, sec-style-sheet-abstract-syntax). -/
def rootPSel : Cx := ⟨30, [⟨31, none, [.pc "root" none]⟩, ⟨32, some .desc, [.type "p" none]⟩]⟩
/-- `:root p { color: red }` (sec-style-sheet-abstract-syntax). -/
def rootPSheet : List Item := [.rule [rootPSel] [.decl "color" "red"]]

/-- `:global(main) i ~ p` (css.global.fn, sec-style-sheet-abstract-syntax). -/
def globIPSel : Cx :=
  ⟨40, [⟨41, none, [.pc "global" (some [⟨1, [⟨2, none, [.type "main" none]⟩]⟩])]⟩,
    ⟨42, some .desc, [.type "i" none]⟩, ⟨43, some .sub, [.type "p" none]⟩]⟩
/-- `:global(main) i ~ p { color: red }` (sec-style-sheet-abstract-syntax). -/
def globIPSheet : List Item := [.rule [globIPSel] [.decl "color" "red"]]

/-- The requirement of a semantics in which the leading relative selector (`id` 31 or 41) is
    matched by any element and the others by elements that bear the scope (sec-styling-terms). -/
def reqLead (r : Rel) (q : Pos TRef) : Bool := r.id == 31 || r.id == 41 || q.info.bears

theorem leadGlobal_root : leadGlobal ⟨31, none, [.pc "root" none]⟩ = true := by decide
theorem leadGlobal_glob :
    leadGlobal ⟨41, none, [.pc "global" (some [⟨1, [⟨2, none, [.type "main" none]⟩]⟩])]⟩ = true := by
  decide

/-- **`prune_sound_lead` applied with every hypothesis discharged** (css.global.root,
    sec-prunestylesheet): `{@html s}<C><i></i></C><p></p>` renders
    `<em></em><b></b><i></i><b></b><p></p>` under the root element, `:root p` matches `<p>` with
    `:root` matched by the root element (no element of the template), and the analysis as specified
    keeps it, for every fuel and with or without `staticUsed`. -/
theorem tW_root_kept (fuel : Nat) (sx : Bool) :
    rootPSel.id ∈ (pruneSlot rootPSheet tW fuel sx).used := by
  refine prune_sound_lead noJs Opq.none tW rootPSheet [rootPSel] [.decl "color" "red"]
    (by simp [rootPSheet]) rootPSel (by simp) [⟨31, none, [.pc "root" none]⟩]
    [⟨32, some .desc, [.type "p" none]⟩] rfl (by simp)
    (by intro r hr; simp at hr; subst hr; exact leadGlobal_root) ?hok ?hab ?hT
    [emF, bF, iInstW, bF, pInstW] tW_renders topI rfl rfl reqLead ?hreq
    ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h hi
    rcases i with _ | _ | i <;> simp [rootPSel] at h hi
    subst h; exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r hr
    simp at hr; subst hr
    simp [afterBlockItems, rootPSheet, rootPSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hreq =>
    intro i r h hi q hq
    rcases i with _ | _ | i <;> simp [rootPSel] at h hi
    subst h; simp [reqLead] at hq; exact Or.inl hq
  case hp =>
    simp [treePos, kidsPos, emF, bF, iInstW, pInstW, topI]
  case hm =>
    simp [matchesWith, rootPSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.ancestors, ancestorsAux, Pos.info, Tree.info, pInstW, reqLead, ciEq, Frame.parentTree]

/-- **`prune_sound_lead` applied with a sibling combinator after the leading global selector**
    (css.global.fn, sec-prunestylesheet): `:global(main) i ~ p` matches `<p>` in the same render
    (`<i>` is in the markup of `C`, before `<p>` in the document) and the analysis as specified
    keeps it. -/
theorem tW_glob_kept (fuel : Nat) (sx : Bool) :
    globIPSel.id ∈ (pruneSlot globIPSheet tW fuel sx).used := by
  refine prune_sound_lead noJs Opq.none tW globIPSheet [globIPSel] [.decl "color" "red"]
    (by simp [globIPSheet]) globIPSel (by simp)
    [⟨41, none, [.pc "global" (some [⟨1, [⟨2, none, [.type "main" none]⟩]⟩])]⟩]
    [⟨42, some .desc, [.type "i" none]⟩, ⟨43, some .sub, [.type "p" none]⟩] rfl (by simp)
    (by intro r hr; simp at hr; subst hr; exact leadGlobal_glob) ?hok ?hab ?hT
    [emF, bF, iInstW, bF, pInstW] tW_renders topI rfl rfl reqLead ?hreq
    ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h hi
    rcases i with _ | _ | _ | i <;> simp [globIPSel] at h hi <;>
      subst h <;> exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r hr
    simp at hr
    rcases hr with rfl | rfl <;>
      simp [afterBlockItems, globIPSheet, globIPSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hreq =>
    intro i r h hi q hq
    rcases i with _ | _ | _ | i <;> simp [globIPSel] at h hi <;>
      subst h <;> simp [reqLead] at hq <;> exact Or.inl hq
  case hp =>
    simp [treePos, kidsPos, emF, bF, iInstW, pInstW, topI]
  case hm =>
    simp [matchesWith, globIPSel, mRels_succ, mCmp_cons, mCmp_nil, mS, mAny, basicMatch, combCands,
      Pos.ancestors, ancestorsAux, Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstW, iInstW, bF,
      emF, reqLead, ciEq, Frame.parentTree, topI]

/-- `:host p` (sec-style-sheet-abstract-syntax, sec-isgloballikerelativeselector). -/
def hostPSel : Cx := ⟨50, [⟨51, none, [.pc "host" none]⟩, ⟨52, some .desc, [.type "p" none]⟩]⟩
/-- `:host p { color: red }` (sec-style-sheet-abstract-syntax). -/
def hostPSheet : List Item := [.rule [hostPSel] [.decl "color" "red"]]

/-- In the documents of the model there is no shadow host, so `:host p` matches no element
    (sec-normative-references-css): a theorem that assumes a match of the whole selector says
    nothing about it. -/
theorem hostP_no_match (o : Opq TRef) (req : Rel → Pos TRef → Bool) (p : Pos TRef) :
    matchesWith o req hostPSel p = false := by
  simp [matchesWith, hostPSel, mRels_succ, mCmp_cons, mS]

/-- **`prune_sound_lead_integ` applied to `:host p`** (sec-prunestylesheet,
    sec-isgloballikerelativeselector, sec-applycombinator step 3.d): `p` matches `<p>` in
    `tW_renders`, so the analysis as specified keeps `:host p`, for every fuel and with or without
    `staticUsed`; this covers every document in which a shadow host is an ancestor of the `<p>`
    (a custom element, css.global.root). -/
theorem tW_host_kept (fuel : Nat) (sx : Bool) :
    hostPSel.id ∈ (pruneSlot hostPSheet tW fuel sx).used := by
  refine prune_sound_lead_integ noJs Opq.none tW hostPSheet [hostPSel] [.decl "color" "red"]
    (by simp [hostPSheet]) hostPSel (by simp) [⟨51, none, [.pc "host" none]⟩]
    [⟨52, some .desc, [.type "p" none]⟩] rfl (by simp)
    (by intro r hr; simp at hr; subst hr; decide) ?hok ?hab ?hT
    [emF, bF, iInstW, bF, pInstW] tW_renders topI rfl rfl (fun _ q => q.info.bears)
    (fun _ _ q h => Or.inl h)
    ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h hi
    rcases i with _ | _ | i <;> simp [hostPSel] at h hi
    subst h; exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r hr
    simp at hr; subst hr
    simp [afterBlockItems, hostPSheet, hostPSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, emF, bF, iInstW, pInstW, topI]
  case hm =>
    simp [matchesWith, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, Pos.info, Tree.info,
      pInstW, ciEq]

#guard (pruneSlot rootPSheet tW).used.contains 30
#guard (pruneSlot hostPSheet tW).used.contains 50
#guard (pruneSlot globIPSheet tW).used.contains 40

end SvelteStyle.R17GlobalExamples
