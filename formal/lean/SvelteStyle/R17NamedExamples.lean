/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: an application of `prune_sound_named`
  with every hypothesis discharged (`tN_named_kept`), on a render of `RendN` that is not a render
  of `RendI` (`IntegExamples.slotWrapPos_renders`: the named slot content inside an element of the
  component's markup before its default slot content; `slotWrapPos_not_rendersI` proves that
  `RendI` does not produce it), with `#guard`s showing that the analysis before the correction of
  step 4.b removes the selector (sec-possibleelementsiblings, legacy.slot.named,
  legacy.slot.default). That the hypothesis on passed elements cannot be dropped is shown by
  `IntegExamples.slotAdjacent_counter` and `IntegExamples.slotTop_counter`, not here.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NamedPrune
import SvelteStyle.IntegExamples

namespace SvelteStyle.R17NamedExamples

open SvelteStyle SvelteStyle.Integ SvelteStyle.ExtCounter SvelteStyle.IntegExamples

/-- The requirement of a semantics in which every relative selector is matched by an element
    that bears the scope and is not the element instance of an element passed to a slot
    (sec-styling-terms, legacy.slot-attr.early.placement). -/
def reqNP (_ : Rel) (q : Pos TRef) : Bool :=
  q.info.bears && match q.info.src with
    | some e => !slotSkip e.ctx e.node.attrs
    | none => true

theorem reqNP_good (r : Rel) (q : Pos TRef) (h : reqNP r q = true) (e : TRef)
    (he : q.info.src = some e) : slotSkip e.ctx e.node.attrs = false := by
  simp only [reqNP, he, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  exact h.2

/-- **`prune_sound_named` applied with every hypothesis discharged** (sec-prunestylesheet,
    legacy.slot.named): with `C` = `<span><slot name="x" /></span><slot />`, the template
    `<C><p></p><i slot="x"></i></C><b></b>` renders `<span><i slot="x"></i></span><p></p><b></b>`
    (a render of `RendN`, not of `RendI`), `p + b` matches `<b>`, neither side is passed to a
    slot, and the analysis as specified keeps it, for every fuel and with or without
    `staticUsed`. -/
theorem tN_named_kept (fuel : Nat) (sx : Bool) :
    (nextSel "p" "b").id ∈ (pruneSlot (nextSheet "p" "b") tN fuel sx).used := by
  refine prune_sound_named noJs Opq.none tN (nextSheet "p" "b") [nextSel "p" "b"] [.decl "color" "red"]
    (by simp [nextSheet]) (nextSel "p" "b") (by simp) (by simp [nextSel]) ?hok ?hab ?hT
    [spanN, pInstN, bInstN] slotWrapPos_renders topI rfl rfl reqNP
    (fun _ _ q h => by simp only [reqNP, Bool.and_eq_true] at h; exact Or.inl h.1)
    (fun _ r _ _ q h e he => reqNP_good r q h e he)
    ⟨bInstN, [⟨topI, [pInstN, spanN], []⟩]⟩ ?hp ?hm fuel sx
  case hok =>
    intro i r h
    rcases i with _ | _ | i <;> simp [nextSel] at h <;> subst h <;>
      exact ⟨⟨0, by decide⟩, by simp⟩
  case hab =>
    intro r _
    simp [afterBlockItems, nextSheet, nextSel, Rel.startsBlock, Simple.isBareGlobal]
  case hT =>
    intro x hx
    simp [elements, nodeElems, fragElems, tN, compPS, iSlotC, pEl, bEl'] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
    · exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
    · exact ⟨by simp [attrsCore, Node.attrs], fun n cs hm => by simp [Node.attrs] at hm⟩
  case hp =>
    simp [treePos, kidsPos, spanN, iInstN, pInstN, bInstN, topI]
  case hm =>
    simp [matchesWith, nextSel, mRels_succ, mCmp_cons, mCmp_nil, mS, basicMatch, combCands,
      Pos.prevSibs, prevAux, Pos.info, Tree.info, pInstN, bInstN, ciEq, reqNP, slotSkip,
      hasSlotAttr, Node.attrs, pEl, bEl']

/-! ## The render of `tN_named_kept` is not a render of `RendI` -/

/-- **`Around` neither adds nor reorders anything when none of the trees it produces is an element
    of the component's own markup and there are at least two of them** (sec-css-analysis-template:
    the markup a component renders around its children). -/
theorem around_eq_of_nonforeign {ts G : List (Tree TRef)} (h : Around ts G) :
    (∀ t ∈ G, ¬ Foreign t) → 2 ≤ G.length → ts = G := by
  induction h with
  | here => intro _ _; rfl
  | @pad G P Q hP hQ _ ih =>
    intro hG hlen
    have hPe : P = [] := by
      cases P with
      | nil => rfl
      | cons x xs => exact absurd (hP x (by simp)) (hG x (by simp))
    have hQe : Q = [] := by
      cases Q with
      | nil => rfl
      | cons x xs => exact absurd (hQ x (by simp)) (hG x (by simp))
    subst hPe hQe
    simp only [List.nil_append, List.append_nil] at hG hlen ⊢
    exact ih hG hlen
  | wrap w _ _ _ _ => intro _ hlen; simp at hlen

/-- A tree whose element is an element instance is not an element of the component's own markup
    (css.analysis.child-component). -/
theorem not_foreign_src {i : Info TRef} {ks : List (Tree TRef)} (h : i.src ≠ none) :
    ¬ Foreign (.mk i ks) := by
  intro hf; cases hf with | mk hs _ _ => exact h hs

/-- The `<span>` of `slotWrapPos_renders` holds an element instance, so it is not made only of the
    component's own markup (css.analysis.child-component). -/
theorem spanN_not_foreign : ¬ Foreign spanN := by
  intro hf
  cases hf with
  | mk _ _ hk => exact not_foreign_src (by simp) (hk iInstN (by simp))

/-- **The render of `slotWrapPos_renders` is not a render of `RendI`** (legacy.slot.named,
    legacy.slot-attr.early.placement, sec-css-analysis-template): in `RendI` the component renders
    its children in template order (`<p>`, then the place of `<i slot="x">`) with its own markup
    only around them, so no render of `RendI` begins with the `<span>` that holds `<i slot="x">`
    followed by `<p>`. For every oracle. -/
theorem slotWrapPos_not_rendersI (O : AttrOracle) : ¬ RendersI O tN [spanN, pInstN, bInstN] := by
  intro h
  unfold RendersI at h
  generalize hF : [spanN, pInstN, bInstN] = F at h
  rw [show tN = [compPS, bEl'] from rfl] at h
  cases h with
  | cons h1 h2 =>
  cases h2 with
  | cons hb hn =>
  cases hn
  rw [show bEl' = Node.el 3 "b" [] [] from rfl] at hb
  cases hb with
  | slotNone hs => simp [slotSkip, hasSlotAttr] at hs
  | slotIn _ _ hs => simp [slotSkip, hasSlotAttr] at hs
  | el _ _ _ _ =>
  rw [show compPS = Node.comp [pEl, iSlotC] from rfl] at h1
  cases h1 with
  | compOwn hG =>
    have hp : pInstN ∈ [spanN, pInstN, bInstN] := by simp
    rw [hF] at hp
    simp only [List.append_nil, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | hp
    · exact not_foreign_src (by simp) (hG _ hp)
    · simp [pInstN] at hp
  | comp hk hA =>
    have hG := congrArg List.dropLast hF
    simp only [List.append_nil, List.dropLast_concat, List.dropLast_cons_cons,
      List.dropLast_singleton] at hG
    rw [← hG] at hA
    have hts := around_eq_of_nonforeign hA (by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact spanN_not_foreign
      · exact not_foreign_src (by simp)) (by simp)
    rw [show pEl = Node.el 2 "p" [] [] from rfl] at hk
    cases hk with
    | cons hp _ =>
    cases hp with
    | slotNone hs => simp [slotSkip, hasSlotAttr] at hs
    | slotIn _ _ hs => simp [slotSkip, hasSlotAttr] at hs
    | el _ _ _ _ => simp [spanN] at hts

/-- `slotWrapPos_renders` is a render of `RendN` and not of `RendI` (legacy.slot.named). -/
theorem slotWrapPos_rendersN_not_rendersI :
    RendersN noJs tN [spanN, pInstN, bInstN] ∧ ¬ RendersI noJs tN [spanN, pInstN, bInstN] :=
  ⟨slotWrapPos_renders, slotWrapPos_not_rendersI noJs⟩

#guard (pruneSlot (nextSheet "p" "b") tN).used.contains 10
-- The analysis before the correction of step 4.b (and svelte 5.59.2) removes it.
#guard !(pruneSlot0 (nextSheet "p" "b") tN).used.contains 10

end SvelteStyle.R17NamedExamples
