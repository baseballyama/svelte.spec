/-
  Annex D.8 (SvelteStyle), css.analysis.sibling-boundary and css.analysis.boundary-snippet: a
  `svelte:boundary` in the analyzed template (sec-css-analysis-template, sec-svelte-boundary).

  A `svelte:boundary` shows its content, or its `failed` or `pending` snippet in the place of the
  content, or nothing (when its content failed and it has no `failed` snippet). `Node.boundary`
  is this node: a block (`Node.cond`) whose fragments are the content without these snippets, the
  body of each snippet, and an absent fragment. The absent fragment makes NestedSiblings not
  exhaustive, as step 2 of NestedSiblings says for `svelte:boundary`, and the fragments of the
  snippets make the boundary their render site: the ancestors and the siblings of the boundary are
  those of the elements of the snippets. So every theorem on templates (`prune_sound_integ`,
  `prune_sound_named` and the others) covers templates with `svelte:boundary`, and the theorems of
  this file say that `Node.boundary` is what the specification describes:

  - `boundary_renders`: its possible renders;
  - `boundary_nested`: NestedSiblings of a boundary gives the possible siblings of each fragment,
    all probably (steps 1, 2 and 5 of NestedSiblings);
  - `boundary_inside_siblings`: from an element of the content or of a snippet, the search goes on
    with the siblings of the boundary (step 2.e of sec-possibleelementsiblings);
  - `boundary_ancestors`: AncestorElements of a node in the content or in a snippet are those of
    the boundary (sec-ancestorelements);
  - `tB_kept`, `tF_kept`: `prune_sound_integ` with every hypothesis discharged for `p + i`
    across the start of a boundary and for `div > i` in a `failed` snippet; `tW_html_kept`: `html_sibling_used` for `:global(em) ~ p`.

  Snippets that a boundary gets through `failed` and `pending` attributes, and the rendering of
  the same snippet elsewhere, are not represented (sec-annex-d-style-simplifications).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.HtmlSiblings
import SvelteStyle.IntegExamples

namespace SvelteStyle

/-- A `svelte:boundary` (sec-css-analysis-template, sec-svelte-boundary) with the content
    `content` (without the `failed` and `pending` snippets declared in it) and the bodies `snips`
    of these snippets. `pick` chooses the concrete render, as for blocks: 0 for the content, `i + 1`
    for the snippet `i`. -/
def Node.boundary (content : List Node) (snips : List (List Node)) (pick : Nat) : Node :=
  .cond (some content :: snips.map some ++ [none]) pick

namespace Integ

open SvelteStyle

/-- The fragments of a boundary: its content and the bodies of its snippets (step 1 of
    NestedSiblings, sec-possibleelementsiblings). -/
theorem boundary_frag (content : List Node) (snips : List (List Node)) (pk i : Nat) (f : List Node) :
    (some content :: snips.map some ++ [none])[i]? = some (some f) ↔
      (i = 0 ∧ f = content) ∨ ∃ j, i = j + 1 ∧ snips[j]? = some f := by
  have _ := pk
  rcases i with _ | j
  · simp [eq_comm]
  · simp only [List.cons_append, List.getElem?_cons_succ, Nat.add_one_ne_zero, false_and,
      Nat.add_right_cancel_iff, exists_eq_left', false_or]
    by_cases h : j < snips.length
    · rw [List.getElem?_append_left (by simpa using h)]
      simp
    · rw [List.getElem?_append_right (by simpa using h)]
      have h2 : snips[j]? = none := by simpa using h
      rw [h2]
      rcases hk : j - (snips.map some).length with _ | k <;> simp

/-- **The possible renders of a boundary** (sec-svelte-boundary, css.analysis.boundary-snippet):
    nothing, a render of its content, or a render of one of its snippets, at the place of the
    boundary. -/
theorem boundary_renders (O : AttrOracle) (c : List TFrame) (content : List Node)
    (snips : List (List Node)) (pk : Nat) (ts : List (Tree TRef)) :
    RendI O (.node c (.boundary content snips pk)) ts ↔
      ts = [] ∨ RendI O (.frag (.boundary content snips pk) 0 c 0 content) ts ∨
      ∃ j f, snips[j]? = some f ∧ RendI O (.frag (.boundary content snips pk) (j + 1) c 0 f) ts := by
  constructor
  · intro h
    unfold Node.boundary at h ⊢
    cases h with
    | condNone _ => exact Or.inl rfl
    | cond hi h =>
      rcases (boundary_frag content snips pk _ _).mp hi with ⟨rfl, rfl⟩ | ⟨j, rfl, hj⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, _, hj, h⟩)
  · rintro (rfl | h | ⟨j, f, hj, h⟩)
    · exact RendI.condNone (by simp)
    · exact RendI.cond ((boundary_frag content snips pk 0 content).mpr (Or.inl ⟨rfl, rfl⟩)) h
    · exact RendI.cond ((boundary_frag content snips pk (j + 1) f).mpr (Or.inr ⟨j, rfl, hj⟩)) h

/-- **NestedSiblings of a boundary** (css.analysis.sibling-boundary, steps 1, 2 and 5 of
    NestedSiblings, sec-possibleelementsiblings): every possible sibling is only probably there,
    and every element found in the content or in a snippet is a possible sibling. -/
theorem boundary_nested (adj : Bool) (c : List TFrame) (content : List Node)
    (snips : List (List Node)) (pk : Nat) :
    (∀ z ∈ nestedS .bwd adj c (.boundary content snips pk), z.2 = false) ∧
    (∀ s b, (s, b) ∈ (scanBwdS .bwd adj (.boundary content snips pk) 0 c 0 content).1 →
      (s, false) ∈ nestedS .bwd adj c (.boundary content snips pk)) ∧
    ∀ j f s b, snips[j]? = some f →
      (s, b) ∈ (scanBwdS .bwd adj (.boundary content snips pk) (j + 1) c 0 f).1 →
      (s, false) ∈ nestedS .bwd adj c (.boundary content snips pk) := by
  have hn := nestedFragsS_none adj (.boundary content snips pk) c
    (some content :: snips.map some ++ [none]) 0 (by simp)
  have he : nestedS .bwd adj c (.boundary content snips pk) = allProbably
      (nestedFragsS .bwd adj (.boundary content snips pk) c 0
        (some content :: snips.map some ++ [none])).1 := by
    unfold Node.boundary at hn ⊢
    simp only [nestedS, hn, Bool.false_eq_true, ↓reduceIte]
  rw [he]
  have hmem : ∀ i f s b, (some content :: snips.map some ++ [none])[i]? = some (some f) →
      (s, b) ∈ (scanBwdS .bwd adj (.boundary content snips pk) i c 0 f).1 →
      (s, false) ∈ allProbably (nestedFragsS .bwd adj (.boundary content snips pk) c 0
        (some content :: snips.map some ++ [none])).1 := by
    intro i f s b hi hs
    have := (nestedFragsS_get adj (.boundary content snips pk) c _ 0 i f hi).2 (s, b)
      (by simpa using hs)
    simp only [allProbably, List.mem_map]
    exact ⟨(s, b), this, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    simp only [allProbably, List.mem_map] at hz
    obtain ⟨_, _, rfl⟩ := hz
    rfl
  · intro s b hs
    exact hmem 0 content s b ((boundary_frag content snips pk 0 content).mpr (Or.inl ⟨rfl, rfl⟩)) hs
  · intro j f s b hj hs
    exact hmem (j + 1) f s b ((boundary_frag content snips pk (j + 1) f).mpr (Or.inr ⟨j, rfl, hj⟩)) hs

/-- **The siblings of a boundary are possible siblings of the elements inside it**
    (css.analysis.sibling-boundary, css.analysis.boundary-snippet, step 2.e of
    sec-possibleelementsiblings): from the start of the content or of a snippet (fragment `fi`),
    the search gives exactly what the search from the boundary gives. -/
theorem boundary_inside_siblings (adj : Bool) (c : List TFrame) (content : List Node)
    (snips : List (List Node)) (pk fi : Nat) :
    possibleSiblingsS .bwd adj (⟨.boundary content snips pk, fi, 0⟩ :: c) =
      possibleSiblingsS .bwd adj c :=
  psS_zero adj _ fi c

/-- **The ancestors of a node in the content or in a snippet of a boundary are those of the
    boundary** (css.analysis.boundary-snippet, sec-ancestorelements). -/
theorem boundary_ancestors (adj : Bool) (c : List TFrame) (content : List Node)
    (snips : List (List Node)) (pk fi j : Nat) :
    ancestorElements (⟨.boundary content snips pk, fi, j⟩ :: c) adj = ancestorElements c adj := by
  simp [ancestorElements, Node.boundary, Node.isElement]

end Integ

namespace BoundaryExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples

/-! ## `p + i` across the start of a boundary -/

/-- `<svelte:boundary><i></i></svelte:boundary>` (sec-svelte-boundary) -/
def bnd : Node := .boundary [iEl] [] 0
/-- The template `<p></p><svelte:boundary><i></i></svelte:boundary>`
    (sec-css-analysis-template) -/
def tB : List Node := [pEl, bnd]
/-- The element instance of `<p>` (sec-css-analysis-template). -/
def pInstB : Tree TRef := .mk ⟨"p", [], some ⟨pEl, [⟨.root tB, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<i>` (sec-css-analysis-template). -/
def iInstB : Tree TRef := .mk ⟨"i", [], some ⟨iEl, [⟨bnd, 0, 0⟩, ⟨.root tB, 0, 1⟩]⟩, true⟩ []

theorem tB_renders : RendersI noJs tB [pInstB, iInstB] := by
  have hp : RendI noJs (.node [⟨.root tB, 0, 0⟩] pEl) [pInstB] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
  have hi : RendI noJs (.node [⟨bnd, 0, 0⟩, ⟨.root tB, 0, 1⟩] iEl) [iInstB] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
  have hk : RendI noJs (.frag bnd 0 [⟨.root tB, 0, 1⟩] 0 [iEl]) [iInstB] := by
    simpa using RendI.cons hi (RendI.nil (o := bnd) (fi := 0) (c := [⟨.root tB, 0, 1⟩]) (j := 1))
  have hb : RendI noJs (.node [⟨.root tB, 0, 1⟩] bnd) [iInstB] :=
    (boundary_renders noJs _ [iEl] [] 0 _).mpr (Or.inr (Or.inl hk))
  have := RendI.cons hp (RendI.cons hb (RendI.nil (o := .root tB) (fi := 0) (c := []) (j := 2)))
  simpa [RendersI, tB] using this

/-- **`prune_sound_integ` applied to a template with a boundary, every hypothesis discharged**
    (css.analysis.sibling-boundary, sec-prunestylesheet): `p + i` matches `<i>` in
    `<p></p><svelte:boundary><i></i></svelte:boundary>` and is kept, for every fuel and with or
    without `staticUsed` (svelte 5.59.2 removes it, sec-annex-f-css-boundary-siblings). -/
theorem tB_kept (fuel : Nat) (sx : Bool) :
    (nextSel "p" "i").id ∈ (pruneSlot (nextSheet "p" "i") tB fuel sx).used := by
  refine prune_sound_integ noJs Opq.none tB (nextSheet "p" "i") [nextSel "p" "i"] [.decl "color" "red"]
    (by simp [nextSheet]) (nextSel "p" "i") (by simp) (by simp [nextSel]) ?hok ?hab ?hT
    [pInstB, iInstB] tB_renders topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨iInstB, [⟨topI, [pInstB], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, fragsElems, optElems, tB, bnd, Node.boundary, iEl, pEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, iInstB, pInstB, topI]
  case hm =>
    simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstB, iInstB, ciEq]

/-! ## `div > i` in a `failed` snippet -/

/-- `<svelte:boundary>t{#snippet failed()}<i></i>{/snippet}</svelte:boundary>`
    (sec-svelte-boundary) -/
def bndF : Node := .boundary [.text] [[iEl]] 1
/-- `<div>` with `bndF` as its content (sec-css-analysis-template). -/
def divF : Node := .el 3 "div" [] [bndF]
/-- The template with only `divF` (sec-css-analysis-template). -/
def tF : List Node := [divF]
/-- The element instance of `<i>` in the `failed` snippet (css.analysis.boundary-snippet). -/
def iInstF : Tree TRef :=
  .mk ⟨"i", [], some ⟨iEl, [⟨bndF, 1, 0⟩, ⟨divF, 0, 0⟩, ⟨.root tF, 0, 0⟩]⟩, true⟩ []
/-- The element instance of `<div>` (sec-css-analysis-template). -/
def divInstF : Tree TRef := .mk ⟨"div", [], some ⟨divF, [⟨.root tF, 0, 0⟩]⟩, true⟩ [iInstF]
/-- `div > i` (sec-style-sheet-abstract-syntax) -/
def childSel : Cx := ⟨10, [⟨11, none, [.type "div" none]⟩, ⟨12, some .child, [.type "i" none]⟩]⟩
/-- `div > i { color: red }` (sec-style-sheet-abstract-syntax) -/
def childSheet : List Item := [.rule [childSel] [.decl "color" "red"]]

theorem tF_renders : RendersI noJs tF [divInstF] := by
  have hi : RendI noJs (.node [⟨bndF, 1, 0⟩, ⟨divF, 0, 0⟩, ⟨.root tF, 0, 0⟩] iEl) [iInstF] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok RendI.nil
  have hk : RendI noJs (.frag bndF 1 [⟨divF, 0, 0⟩, ⟨.root tF, 0, 0⟩] 0 [iEl]) [iInstF] := by
    simpa using RendI.cons hi (RendI.nil (o := bndF) (fi := 1) (c := [⟨divF, 0, 0⟩, ⟨.root tF, 0, 0⟩]) (j := 1))
  have hb : RendI noJs (.node [⟨divF, 0, 0⟩, ⟨.root tF, 0, 0⟩] bndF) [iInstF] :=
    (boundary_renders noJs _ [.text] [[iEl]] 1 _).mpr (Or.inr (Or.inr ⟨0, [iEl], rfl, hk⟩))
  have hd : RendI noJs (.node [⟨.root tF, 0, 0⟩] divF) [divInstF] :=
    RendI.el true (by simp [slotSkip, hasSlotAttr]) noAttrs_ok
      (RendI.cons (ts2 := []) hb
        (RendI.nil (o := divF) (fi := 0) (c := [⟨.root tF, 0, 0⟩]) (j := 1)))
  have := RendI.cons hd (RendI.nil (o := .root tF) (fi := 0) (c := []) (j := 1))
  simpa [RendersI, tF] using this

/-- **`prune_sound_integ` applied to an element of a `failed` snippet, every hypothesis
    discharged** (css.analysis.boundary-snippet, sec-prunestylesheet): `div > i` matches the `<i>`
    that the boundary renders in the place of its content and is kept (svelte 5.59.2 removes it,
    sec-annex-f-css-boundary-snippets). -/
theorem tF_kept (fuel : Nat) (sx : Bool) : childSel.id ∈ (pruneSlot childSheet tF fuel sx).used := by
  refine prune_sound_integ noJs Opq.none tF childSheet [childSel] [.decl "color" "red"]
    (by simp [childSheet]) childSel (by simp) (by simp [childSel]) ?hok ?hab ?hT
    [divInstF] tF_renders topI rfl rfl (fun _ q => q.info.bears) (fun _ _ q h => Or.inl h)
    ⟨iInstF, [⟨divInstF.info, [], []⟩, ⟨topI, [], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [childSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, childSheet, childSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, fragsElems, optElems, tF, divF, bndF, Node.boundary, iEl] at hx
    rcases hx with rfl | rfl
    all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, divInstF, iInstF, topI, Tree.info]
  case hm =>
    simp [matchesWith, childSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.ancestors, ancestorsAux, Pos.info, Tree.info, divInstF, iInstF, ciEq, Frame.parentTree]

/-! ## `:global(em) ~ p` after an `{@html ...}` tag -/

/-- `:global(em)` (css.global.fn) -/
def emRel : Rel := ⟨11, none, [.pc "global" (some [⟨1, [⟨2, none, [.type "em" none]⟩]⟩])]⟩
/-- `:global(em) ~ p` (css.global.fn, sec-style-sheet-abstract-syntax) -/
def emPSel : Cx := ⟨10, [emRel, ⟨12, some .sub, [.type "p" none]⟩]⟩
/-- `:global(em) ~ p { color: red }` (sec-style-sheet-abstract-syntax) -/
def emPSheet : List Item := [.rule [emPSel] [.decl "color" "red"]]

/-- **`html_sibling_used` applied with every hypothesis discharged** (css.analysis.sibling-html):
    in the render `tW_renders` of `{@html s}<C><i></i></C><p></p>`, `:global(em) ~ p` matches `<p>`
    because of the `<em>` that the tag renders, no element of the template matches `em`, and the
    selector is kept. -/
theorem tW_html_kept (fuel : Nat) (sx : Bool) :
    matchesWith Opq.none (fun _ _ => true) emPSel ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ = true ∧
    (∀ x ∈ elements tW, x.tagIs "em" = false) ∧
    emPSel.id ∈ (pruneSlot emPSheet tW fuel sx).used := by
  refine ⟨?_, ?_, ?_⟩
  · simp [matchesWith, emPSel, emRel, mRels_succ, mCmp_cons, mCmp_nil, mS, mAny, basicMatch,
      combCands, Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstW, iInstW, bF, emF, ciEq]
  · intro x hx
    simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
    rcases hx with rfl | rfl <;> decide +kernel
  · refine html_sibling_used noJs Opq.none tW emPSheet [emPSel] [.decl "color" "red"]
      (by simp [emPSheet]) emPSel (by simp) emRel ⟨12, some .sub, [.type "p" none]⟩ rfl
      (by decide) (by decide) ⟨0, by decide⟩ (Or.inr rfl) ?hab ?hT
      ⟨pInstW, [⟨topI, [bF, iInstW, bF, emF], []⟩]⟩ ⟨pEl, [⟨.root tW, 0, 2⟩]⟩ rfl ?hl ?hm
      ⟨.root tW, 0, 2⟩ [] [compIW] [] rfl rfl (Or.inl rfl) fuel sx
    case hab =>
      simp [afterBlockItems, emPSheet, emPSel, emRel, Rel.startsBlock, Simple.isBareGlobal]
    case hT =>
      intro x hx
      simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl] at hx
      rcases hx with rfl | rfl
      all_goals exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
    case hl =>
      intro e he
      simp only [Pos.info, Tree.info, pInstW, Option.some.injEq] at he
      subst he
      exact ⟨by simp [elements, nodeElems, fragElems, tW, compIW, iEl, pEl], noAttrs_ok,
        Or.inl ⟨2, [], [], rfl⟩⟩
    case hm =>
      simp [mCmp_cons, mCmp_nil, mS, basicMatch, Pos.info, Tree.info, pInstW, ciEq]

/-! ## Checks -/

/-- `.x + p { color: red }` (sec-style-sheet-abstract-syntax) -/
private def xNext : List Item :=
  [.rule [⟨10, [⟨11, none, [.cls "x"]⟩, ⟨12, some .next, [.type "p" none]⟩]⟩] [.decl "color" "red"]]
/-- `:global(.x) + p { color: red }` (sec-style-sheet-abstract-syntax) -/
private def gNext : List Item :=
  [.rule [⟨10, [⟨11, none, [.pc "global" (some [⟨1, [⟨2, none, [.cls "x"]⟩]⟩])]⟩,
    ⟨12, some .next, [.type "p" none]⟩]⟩] [.decl "color" "red"]]

-- css.analysis.sibling-boundary, from inside and from outside, with `+` and `~`
#guard (pruneSlot (nextSheet "p" "i") tB).used == [10]
#guard (pruneSlot (subSheet "p" "i") tB).used == [10]
#guard (pruneSlot (nextSheet "i" "p") [bnd, pEl]).used == [10]
-- the content is only probably there: the element before the boundary is also a possible
-- adjacent sibling of the element after it
#guard (pruneSlot (nextSheet "b" "p") [.el 5 "b" [] [], bnd, pEl]).used == [10]
-- the content and a snippet are not shown together, but both are possible siblings of an element
-- after the boundary
#guard (pruneSlot (nextSheet "i" "p") [bndF, pEl]).used == [10]
#guard (pruneSlot (nextSheet "p" "i") [.boundary [pEl] [[iEl]] 0]).used == []
-- css.analysis.sibling-html, at the top level of a block and of a boundary
#guard (pruneSlot gNext [.el 1 "div" [] [.html, pEl]]).used.contains 10
#guard !(pruneSlot xNext [.el 1 "div" [] [.html, pEl]]).used.contains 10
#guard !(pruneSlot gNext [.el 1 "div" [] [.html, .el 3 "b" [] [], pEl]]).used.contains 10
#guard (pruneSlot gNext [.el 1 "div" [] [.cond [some [.html], none] 0, pEl]]).used.contains 10
#guard (pruneSlot gNext [.el 1 "div" [] [.boundary [.html] [] 0, pEl]]).used.contains 10

end BoundaryExamples

end SvelteStyle
