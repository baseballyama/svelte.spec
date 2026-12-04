/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: a PossibleElementSiblings that is sound
  for elements passed to named slots placed anywhere in the markup of a component (`RendN`,
  legacy.slot.named, legacy.slot.default, legacy.slot-attr.early.placement).

  Neither the specified search (`slotP`, step 2.a.i and step 4.b of sec-possibleelementsiblings
  as corrected for `slot` attributes) nor the reference's search (which starts at the component
  for an element with a `slot` attribute) is sound on `RendN` when an element passed to a slot is
  on one side of `+` or `~` (`IntegExamples.slotAdjacent_counter`, `IntegExamples.slotTop_counter`
  for the specification; `IntegExamples.slotAfter_renders`, sec-annex-f-css-slot-group, for the
  reference). The analysis cannot see the markup of the child component, so the only position
  of a passed element that it knows is its parent in the DOM: since a component is transparent
  to AncestorElements (css.analysis.descendant), the element instances that can be siblings of a
  passed element are exactly those of elements with the same element ancestors.

  `slotU` adds to the specified search, with the value probably, every analyzed element that has
  the same element ancestors as the start of the search (sec-ancestorelements) when either of
  the two is passed to a slot (`groupU`). Main theorems:

  - `sibHypDoc_namedU`: `SibHypDoc (slotU t)` holds for every render of `RendN` of every
    template, with no restriction on passed elements;
  - `prune_sound_namedU`: PruneStyleSheet with `slotU` keeps every complex selector of the
    extended fragment that matches an element of such a render (sibling combinators and passed
    elements included);
  - `slotU_eq_slotP`, `pruneSlotU_eq`: on a template without passed elements, `slotU` is the
    specified analysis, so the change affects no other template.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NamedPrune

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## The analysis -/

/-- The address of a level of a context in the template: the index of the fragment in its owner
    and the index of the node in the fragment (sec-css-analysis-template). -/
def frameAddr (f : TFrame) : Nat × Nat := (f.fi, f.idx)

/-- The element ancestors of a node with the context `c` (AncestorElements(node, false),
    sec-ancestorelements), each by the addresses of its context: two nodes of a template have the
    same element ancestors exactly when their keys are equal (sec-css-analysis-template). -/
def grpKey (c : List TFrame) : List (List (Nat × Nat)) :=
  (ancestorElements c false).map fun a => a.ctx.map frameAddr

/-- The node with the context `c` is an element passed to a slot: among the analyzed elements
    `S`, the element at that address has a `slot` attribute and the node that owns its fragment
    is a component (step 2.a.i of sec-possibleelementsiblings, legacy.slot-attr.early.placement). -/
def selfPassed (S : List TRef) (c : List TFrame) : Bool :=
  S.any fun x => x.ctx.map frameAddr == c.map frameAddr && slotSkip x.ctx x.node.attrs

/-- The proposed addition to PossibleElementSiblings for elements passed to slots
    (sec-possibleelementsiblings, legacy.slot.named): when the start of the search is passed to a
    slot, every analyzed element with the same element ancestors (sec-ancestorelements); otherwise
    every element passed to a slot with the same element ancestors; each with the value
    probably. -/
def groupU (S : List TRef) (c : List TFrame) : List Entry :=
  let self := selfPassed S c
  (S.filter fun x => grpKey x.ctx == grpKey c && (self || slotSkip x.ctx x.node.attrs)).map
    fun x => (Sib.el x, false)

/-- PossibleElementSiblings as specified (`possibleSiblingsS`: step 2.a.i and step 4.b corrected
    for `slot` attributes, sec-possibleelementsiblings) with the entries of `groupU` for the
    analyzed elements `S`. -/
def possibleSiblingsU (S : List TRef) (dir : Dir) (adj : Bool) (c : List TFrame) : List Entry :=
  possibleSiblingsS dir adj c ++ groupU S c

/-- The analysis with `possibleSiblingsU` over the analyzed elements of the template `t`
    (sec-css-selector-analysis, sec-css-analysis-template). -/
def slotU (t : List Node) : AParams := ⟨possibleSiblingsU (elements t), possibleValuesFix⟩

/-- PruneStyleSheet with the analysis `slotU` (sec-prunestylesheet). -/
def pruneSlotU (sheet : List Item) (t : List Node) (fuel : Nat := defaultFuel) (sx : Bool := true) :
    Marks :=
  pruneP (slotU t) sheet t fuel sx

/-! ## Precision: nothing changes without passed elements -/

/-- Without elements passed to a slot, `groupU` is empty (sec-possibleelementsiblings). -/
theorem groupU_nil (S : List TRef) (hS : ∀ x ∈ S, slotSkip x.ctx x.node.attrs = false)
    (c : List TFrame) : groupU S c = [] := by
  have hself : selfPassed S c = false := by
    simp only [selfPassed, List.any_eq_false, Bool.and_eq_true, beq_iff_eq, not_and]
    intro x hx _
    simp [hS x hx]
  simp only [groupU, hself, Bool.false_or, List.map_eq_nil_iff, List.filter_eq_nil_iff,
    Bool.and_eq_true, beq_iff_eq, not_and]
  intro x hx _
  simp [hS x hx]

/-- **Theorem (the change is invisible without passed elements; sec-possibleelementsiblings).**
    For a template none of whose analyzed elements is an element with a `slot` attribute in the
    children of a component, `slotU` is the analysis as specified (`slotP`). -/
theorem slotU_eq_slotP (t : List Node) (h : ∀ x ∈ elements t, slotSkip x.ctx x.node.attrs = false) :
    slotU t = slotP := by
  simp only [slotU, slotP, AParams.mk.injEq, and_true]
  funext dir adj c
  simp [possibleSiblingsU, groupU_nil _ h c]

/-- **Corollary (PruneStyleSheet; sec-prunestylesheet).** On such a template, `pruneSlotU` gives
    the marks of PruneStyleSheet as specified (`pruneSlot`): the same used selectors, scoped
    elements and warnings. -/
theorem pruneSlotU_eq (sheet : List Item) (t : List Node)
    (h : ∀ x ∈ elements t, slotSkip x.ctx x.node.attrs = false) (fuel : Nat) (sx : Bool) :
    pruneSlotU sheet t fuel sx = pruneSlot sheet t fuel sx := by
  simp only [pruneSlotU, pruneSlot, slotU_eq_slotP t h]

/-- **The specified search is part of `slotU`** (sec-possibleelementsiblings). -/
theorem possibleSiblingsS_sub_U (S : List TRef) (dir : Dir) (adj : Bool) (c : List TFrame)
    (z : Entry) (h : z ∈ possibleSiblingsS dir adj c) : z ∈ possibleSiblingsU S dir adj c :=
  List.mem_append_left _ h

/-! ## Siblings have the same element ancestors -/

/-- The element ancestors of a preceding sibling of a position are those of the position
    (sec-normative-references-dom). -/
theorem combCands_ancOf (p q : Pos TRef) (cb : Comb) (hcb : cb = .next ∨ cb = .sub)
    (hq : q ∈ combCands (some cb) p) : ancOf q.ctx = ancOf p.ctx := by
  rcases p with ⟨pt, pctx⟩
  have hq' : q ∈ Pos.prevSibs ⟨pt, pctx⟩ := by
    rcases hcb with rfl | rfl
    · simp only [combCands] at hq; exact List.mem_of_mem_take hq
    · simpa [combCands] using hq
  rcases pctx with _ | ⟨f, rest⟩
  · simp [Pos.prevSibs] at hq'
  simp only [Pos.prevSibs] at hq'
  obtain ⟨xs, s, ss, X, _, rfl, _⟩ := prevAux_mem pt f rest f.before [] q hq'
  simp [ancOf]

/-- In every document whose positions satisfy `GoodI`, the source of a preceding sibling of an
    element instance has the same element ancestors as the source of the element instance, and
    both are analyzed elements (sec-ancestorelements, sec-css-analysis-template). -/
theorem sib_grp {O : AttrOracle} {S : List TRef} (D : Tree TRef)
    (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx) (p : Pos TRef) (hp : p ∈ treePos [] D)
    (e : TRef) (he : p.info.src = some e) (cb : Comb) (hcb : cb = .next ∨ cb = .sub)
    (q : Pos TRef) (hq : q ∈ combCands (some cb) p) (e' : TRef) (he' : q.info.src = some e') :
    e ∈ S ∧ e' ∈ S ∧ ancestorElements e'.ctx false = ancestorElements e.ctx false := by
  have hg := hD p hp
  obtain ⟨_, q1, hq1, ha1⟩ := sib_agree D p.t p.ctx p hp ⟨rfl, agreeCtx_refl _⟩ cb hcb q hq
  have hg' : GoodI O S q.t q.ctx := goodI_agree q.ctx q1.ctx q.t q1.t ha1.1 ha1.2 (hD q1 hq1)
  refine ⟨(hg.2.1 e he).1, (hg'.2.1 e' he').1, ?_⟩
  rw [hg.2.2 e he, hg'.2.2 e' he', combCands_ancOf p q cb hcb hq]

/-- An analyzed element with the same element ancestors as the start of the search is found by
    `groupU` when one of the two is passed to a slot (sec-possibleelementsiblings). -/
theorem groupU_mem (S : List TRef) (e e' : TRef) (hmem : e ∈ S) (hmem' : e' ∈ S)
    (hk : ancestorElements e'.ctx false = ancestorElements e.ctx false)
    (hpass : slotSkip e.ctx e.node.attrs = true ∨ slotSkip e'.ctx e'.node.attrs = true) :
    (Sib.el e', false) ∈ groupU S e.ctx := by
  have hkey : grpKey e'.ctx = grpKey e.ctx := by simp only [grpKey, hk]
  simp only [groupU, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
    Prod.mk.injEq, and_true]
  refine ⟨e', ⟨hmem', hkey, ?_⟩, rfl⟩
  rcases hpass with h | h
  · left
    simp only [selfPassed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨e, hmem, rfl, h⟩
  · exact Or.inr h

/-! ## Soundness -/

/-- **Theorem (`slotU` over-approximates the preceding siblings with named slots anywhere;
    sec-possibleelementsiblings, css.analysis.sibling, legacy.slot.named).** For every template
    and every render `F` of it in `RendN`, in which components place their default slot content
    and their named slot contents anywhere in their own markup, each at most once,
    PossibleElementSiblings with the addition of `groupU` finds the source of the previous
    sibling (`+`) and of every preceding sibling (`~`) of every element instance, whether or not
    either is an element passed to a slot. -/
theorem sibHypDoc_namedU (O : AttrOracle) (t : List Node) (F : List (Tree TRef)) (hF : RendersN O t F)
    (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    SibHypDoc (slotU t) (.mk top F) := by
  intro p hp e he cb hcb q hq e' he'
  have hD := goodI_of_rendersN O t F hF top htop htopb
  cases hge : slotSkip e.ctx e.node.attrs <;> cases hge' : slotSkip e'.ctx e'.node.attrs
  case false.false =>
    obtain ⟨b, hb⟩ := sibHypDoc_named O t F hF top htop p hp e he hge cb hcb q hq e' he' hge'
    exact ⟨b, possibleSiblingsS_sub_U _ _ _ _ _ hb⟩
  all_goals
    obtain ⟨hm, hm', hk⟩ := sib_grp (.mk top F) hD p hp e he cb hcb q hq e' he'
    exact ⟨false, List.mem_append_right _ (groupU_mem _ e e' hm hm' hk (by first | exact Or.inl hge | exact Or.inr hge'))⟩

/-- **Theorem (PruneStyleSheet with `slotU` is sound with named slots anywhere in the markup of
    components; sec-prunestylesheet, sec-possibleelementsiblings, legacy.slot.named).** For every
    template and every render of `RendN`, PruneStyleSheet with the analysis `slotU` keeps every
    complex selector of the extended fragment of a rule at the top level of the style sheet that
    matches an element of the render with each of its relative selectors matching an element
    instance, including relative selectors on either side of `+` or `~` matched by elements
    passed to a slot; for every fuel and with or without `staticUsed`. This is
    `prune_sound_named` without its hypothesis `hgood`. -/
theorem prune_sound_namedU (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotU sheet t fuel sx).used :=
  prune_sound_doc (slotU t) O o t sheet sel block hrule c hc hne hok hab hT (.mk top F)
    (goodI_of_rendersN O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_namedU O t F hF top htop htopb) p hp hm fuel sx

/-- **Corollary (`slotU` over `RendI`; sec-prunestylesheet).** Every render of `RendI` is a render
    of `RendN` (`rendersN_of_rendersI`), so `prune_sound_namedU` holds for `RendI` too. -/
theorem prune_sound_integU (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotU sheet t fuel sx).used :=
  prune_sound_namedU O o t sheet sel block hrule c hc hne hok hab hT F (rendersN_of_rendersI hF)
    top htop htopb req hreq p hp hm fuel sx

end SvelteStyle.Integ
