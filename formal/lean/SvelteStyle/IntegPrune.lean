/-
  Annex D.8 (SvelteStyle): PruneStyleSheet is sound on the extended fragment of `FullPrune.lean`
  for documents with elements that are not element instances (the markup of components and the
  content of `{@html ...}`), and, with step 2.a.i of PossibleElementSiblings as corrected for
  `slot` attributes and the same correction in step 4.b, for every render of `RendI` of every
  template, with sibling combinators and no hypothesis on PossibleElementSiblings
  (sec-prunestylesheet, sec-css-selector-analysis, css.unused.warning, css.scope.unused).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.IntegSiblings

namespace SvelteStyle.Integ

open SvelteStyle

theorem ancestorElements_adj : ∀ (c : List TFrame),
    ancestorElements c true = (ancestorElements c false).take 1
  | [] => rfl
  | f :: rest => by
    simp only [ancestorElements]
    split
    · simp
    · exact ancestorElements_adj rest

theorem ancOf_mem : ∀ (ctx : List (Frame TRef)) (t : Tree TRef) (q : Pos TRef),
    q ∈ ancestorsAux t ctx → ∀ e', q.info.src = some e' → e' ∈ ancOf ctx
  | [], _, q, hq => by simp [ancestorsAux] at hq
  | f :: rest, t, q, hq => by
    intro e' he'
    rw [ancestorsAux, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp only [Pos.info, Frame.parentTree, Tree.info] at he'
      simp [ancOf, he']
    · have := ancOf_mem rest _ q hq e' he'
      simp only [ancOf]
      split <;> simp [this]

theorem ancOf_agree : ∀ (ctx ctx0 : List (Frame TRef)), AgreeCtx ctx ctx0 → ancOf ctx = ancOf ctx0
  | [], [], _ => rfl
  | f :: r, f0 :: r0, ⟨hfi, _, hr⟩ => by simp only [ancOf, hfi, ancOf_agree r r0 hr]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem goodI_agree {O : AttrOracle} {S : List TRef} (ctx ctx0 : List (Frame TRef)) (t t0 : Tree TRef)
    (hi : t.info = t0.info) (ha : AgreeCtx ctx ctx0) (hg : GoodI O S t0 ctx0) : GoodI O S t ctx := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨by rw [hi]; exact h1, by rw [hi]; exact h2, fun e he => ?_⟩
  rw [ancOf_agree ctx ctx0 ha]
  exact h3 e (by rw [← hi]; exact he)

variable {O : AttrOracle} {S : List TRef}

/-- **A match in a document of `GoodI` positions gives a chain** (sec-applyselector,
    sec-applycombinator): `chain_of_doc` of `FullPrune.lean` for documents whose elements need
    not all be element instances. -/
theorem chain_of_docI (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (hok : OkRels rels) (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hsib : SibsIn rels → SibHypDoc P D) :
    ∀ k (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req rels (k + 1) ⟨t, ctx⟩ none = true → Chain P env rc rels k e := by
  have goodOf : ∀ (t : Tree TRef) (ctx : List (Frame TRef)),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → GoodI O S t ctx := by
    rintro t ctx ⟨p0, hp0, ha⟩
    exact goodI_agree ctx p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  intro k
  induction k with
  | zero =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ] at hm
    cases hr : rels[0]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
      rw [hr] at hm
      simp only [Bool.and_eq_true, ↓reduceIte] at hm
      obtain ⟨⟨d, hd⟩, hcomb⟩ := hok 0 r hr
      simp only [↓reduceIte] at hcomb
      exact Chain.first hr hcomb
        (mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hm.1.1)
  | succ k ih =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ] at hm
    cases hr : rels[k + 1]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
    rw [hr] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, _⟩, q', hq', hmq'⟩ := hm
    obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (k + 1) r hr
    simp only [Nat.add_one_ne_zero, ↓reduceIte] at hcomb
    have hma := mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hmc
    have hsrcOf : GoodI O S q'.t q'.ctx → ∃ e', q'.info.src = some e' := by
      intro hg'
      have := hmq'
      rw [mRels_succ] at this
      split at this
      · simp at this
      · rename_i r' hr'
        simp only [Bool.and_eq_true] at this
        have hb := hreq r' (List.mem_of_getElem? hr') q' this.1.2
        have : q'.t.info.src.isSome = true := by
          rcases hb with hb | hb
          · exact hg'.1 hb
          · exact hb
        rcases h : q'.t.info.src with _ | e'
        · rw [h] at this; simp at this
        · exact ⟨e', h⟩
    have hancInv : ∀ q ∈ ancestorsAux t ctx, ∃ p0 ∈ treePos [] D, Agree q p0 := by
      intro q hq
      obtain ⟨p0, hp0, ha⟩ := hinv
      obtain ⟨q0, hq0, ha'⟩ := ancestors_agree ctx p0.ctx t p0.t ha.2 q hq
      refine ⟨q0, ?_, ha'⟩
      apply mem_treePos_of_up
      rw [ancestors_up _ _ q0 hq0, treePos_up [] D p0 hp0]; rfl
    rcases hcomb with hc | hc | hc | hc
    · rw [hc] at hq'
      simp only [combCands, Pos.ancestors] at hq'
      have hi' := hancInv q' hq'
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hmem : e' ∈ ancestorElements e.ctx false := by
        rw [hg.2.2 e he]; exact ancOf_mem ctx t q' hq' e' he'
      exact Chain.desc hr hc hmem hma (ih q'.t q'.ctx e' hi' he' hmq')
    · rw [hc] at hq'
      simp only [combCands, Pos.ancestors] at hq'
      have hanc : q' ∈ ancestorsAux t ctx := List.mem_of_mem_take hq'
      have hi' := hancInv q' hanc
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hcand : e' ∈ ancestorElements e.ctx true := by
        cases ctx with
        | nil => simp [ancestorsAux] at hq'
        | cons f rest =>
          simp only [ancestorsAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at hq'
          subst hq'
          simp only [Pos.info, Frame.parentTree, Tree.info] at he'
          rw [ancestorElements_adj, hg.2.2 e he]
          simp [ancOf, he']
      exact Chain.child hr hc hcand hma (ih q'.t q'.ctx e' hi' he' hmq')
    all_goals
      have hs : SibHypDoc P D := hsib ⟨r, List.mem_of_getElem? hr, by simp [hc]⟩
      obtain ⟨c', hc', hcn⟩ : ∃ c', r.comb = some c' ∧ (c' = Comb.next ∨ c' = Comb.sub) :=
        ⟨_, hc, by simp⟩
      obtain ⟨p0, hp0, ha⟩ := hinv
      rw [hc'] at hq'
      obtain ⟨⟨q0, hq0, hqt⟩, q1, hq1, ha1⟩ := sib_agree D t ctx p0 hp0 ha c' hcn q' hq'
      have hi' : ∃ p0 ∈ treePos [] D, Agree ⟨q'.t, q'.ctx⟩ p0 := ⟨q1, hq1, ha1⟩
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have he0 : p0.info.src = some e := by
        simp only [Pos.info]; rw [← ha.1]; exact he
      obtain ⟨b, hb⟩ := hs p0 hp0 e he0 c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he')
      exact Chain.sib hr (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')

/-- **Theorem (PruneStyleSheet is sound on the extended fragment for documents with elements that
    are not element instances, sec-prunestylesheet).** `prune_sound_ext` with the document as a
    hypothesis: every position satisfies `GoodI` (an element that bears the scope is an element
    instance, and the element ancestors of the source of an element instance are the sources of
    the element instances among its ancestors), and, with a sibling combinator,
    PossibleElementSiblings over-approximates the preceding siblings (`SibHypDoc`). -/
theorem prune_sound_doc (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG P.pav O (elements t))
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O (elements t) p.t p.ctx)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn c.rels → SibHypDoc P D)
    (p : Pos TRef) (hp : p ∈ treePos [] D) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneP P sheet t fuel sx).used := by
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  unfold matchesWith at hm
  obtain ⟨n, hn⟩ : ∃ n, c.rels.length = n + 1 :=
    ⟨c.rels.length - 1, by have := List.length_pos_iff.mpr hne; omega⟩
  rw [hn] at hm
  have hsrc : ∃ e, pt.info.src = some e := by
    have h := hm
    rw [mRels_succ] at h
    split at h
    · simp at h
    · rename_i r hr
      simp only [Bool.and_eq_true] at h
      have hb := hreq r (List.mem_of_getElem? hr) _ h.1.2
      have : pt.info.src.isSome = true := by
        rcases hb with hb | hb
        · exact hg.1 hb
        · exact hb
      rcases hx : pt.info.src with _ | e
      · simp [hx] at this
      · exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hsrc
  have hmem := (hg.2.1 e he).1
  have hch := chain_of_docI P hT o (envOf sheet sx) [sel] c.rels hok req hreq D hD hsib n pt pctx e
    ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm
  have happ := chain_apply P (envOf sheet sx) [sel] c.rels n e hch
  have hokd : ∀ r ∈ c.rels, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (hok i r hi).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_ok (envOf sheet sx) c hne hokd hab]
  unfold pruneP
  exact rule_usedP P (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hn]; exact happ fuel) sheet hrule

/-- **Theorem (pruning is sound with `slot` attributes, `{@html ...}` and the markup of
    components, sec-prunestylesheet, sec-possibleelementsiblings).** With step 2.a.i of
    PossibleElementSiblings as corrected for `slot` attributes and the same correction in step
    4.b of NestedSiblings (`pruneSlot`), PruneStyleSheet keeps every complex selector of the
    extended fragment (sibling combinators included) of a rule at the top level of the style
    sheet that matches an element of a render of `RendI` of any template, each of its relative
    selectors matching an element instance, for every fuel and with or without `staticUsed`:
    no `css_unused_selector` warning is reported for it and it is not removed. -/
theorem prune_sound_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_doc slotP O o t sheet sel block hrule c hc hne hok hab hT (.mk top F)
    (goodI_of_rendersI O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_integ O t F hF top htop) p hp hm fuel sx

/-- **Corollary (no hypothesis on the analysis left).** `prune_sound_integ` for attribute values
    that are a single expression outside `class`, under an oracle faithful to ECMAScript
    (`pavSoundFix_single`, sec-possibleattributevalues). -/
theorem prune_sound_integ_js (O : AttrOracle) (hJ : JsFaithful O) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hA : ∀ x ∈ elements t, attrsCore x.node.attrs = true ∧ ∀ n cs, Attr.attr n (.chunks cs) ∈ x.node.attrs →
      ciEq n "class" = false ∧ ∃ g rt, cs = [.expr g rt])
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_integ O o t sheet sel block hrule c hc hne hok hab
    (fun x hx => ⟨(hA x hx).1, pavSoundFix_single O hJ x.node.attrs (hA x hx).2⟩)
    F hF top htop htopb req hreq p hp hm fuel sx

end SvelteStyle.Integ
