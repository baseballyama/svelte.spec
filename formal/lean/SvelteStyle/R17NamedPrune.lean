/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: PruneStyleSheet with named slots placed
  anywhere in the markup of components (`RendN`, legacy.slot.named). The analysis as specified
  (`pruneSlot`, sec-prunestylesheet, sec-possibleelementsiblings) keeps every complex selector of
  the extended fragment that matches an element of a render of `RendN`, when the elements on both
  sides of each sibling combinator are not elements with a `slot` attribute in the children of a
  component (`prune_sound_named`). `IntegExamples.slotAdjacent_counter` and
  `IntegExamples.slotTop_counter` are renders of `RendN` where the restriction is violated on one
  side and the selector is removed.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Named

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## Ancestors of element instances -/

/-- The elements of the template inside a target of `RendX` (sec-css-analysis-template). -/
def elemsOfN : NTgt → List TRef
  | .base T => elemsOf T
  | .named o c j ms => fragElems o 0 c j ms

/-- The element ancestors that the sources of the elements a target of `RendX` produces at its
    level have (sec-ancestorelements): for the named slot contents of a component, those of the
    component, since a component is transparent to AncestorElements. -/
def baseOfN : NTgt → List TRef
  | .base T => baseOf T false
  | .named o c j _ => ancestorElements (⟨o, 0, j⟩ :: c) false

theorem lay_ta (O : AttrOracle) (S : List TRef) {us : List (List (Tree TRef))} {G : List (Tree TRef)}
    (h : Lay us G) (anc : List TRef) (hu : ∀ u ∈ us, ∀ t ∈ u, TA O S anc t) : ∀ t ∈ G, TA O S anc t := by
  induction h with
  | nil => intro t ht; simp at ht
  | foreign hf _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact foreign_ta O S hf anc
    · exact ih hu t ht
  | piece _ ih =>
    intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hu _ (List.mem_cons_self ..) t ht
    · exact ih (fun u hu' => hu u (List.mem_cons_of_mem _ hu')) t ht
  | @wrap usA usB w G1 G2 hws hwb _ _ ih1 ih2 =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · refine TA.mk (fun h => by simp [hwb] at h) (fun e he => by simp [hws] at he)
        (fun e he => by simp [hws] at he) (fun k hk => ?_)
      simp only [hws]
      exact ih1 (fun u hu' => hu u (List.mem_append_left _ hu')) k hk
    · exact ih2 (fun u hu' => hu u (List.mem_append_right _ hu')) t ht

/-- **The element instances of a render of `RendX` and their ancestors** (sec-ancestorelements):
    `rendI_ta` for renders in which components place their slot contents anywhere in their
    markup. -/
theorem rendX_ta (O : AttrOracle) (S : List TRef) {nt : NTgt} {ts : List (Tree TRef)}
    (h : RendX O nt ts) : (∀ x ∈ elemsOfN nt, x ∈ S) → ∀ t ∈ ts, TA O S (baseOfN nt) t := by
  induction h with
  | @el c id tag as k d ts b _ hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    exact inst_ta O S b (hS _ (by simp [elemsOfN, elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOfN, elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
  | slotNone => intro _ t ht; simp at ht
  | @slotIn c id tag as k d ts G b w _ hws hwb hA _ hG ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hi := inst_ta O S b (hS _ (by simp [elemsOfN, elemsOf, nodeElems])) hA
      (ih fun x hx => hS x (by simp [elemsOfN, elemsOf, nodeElems] at hx ⊢; exact Or.inr hx))
    have hG' := around_ta O S hG _ (by simpa using hi)
    refine TA.mk (fun h => by simp [hwb] at h) (fun e he => by simp [hws] at he)
      (fun e he => by simp [hws] at he) (fun k hk => ?_)
    simp only [hws]
    exact hG' k hk
  | dynNone => intro _ t ht; simp at ht
  | @dyn c id rt as k d ts tag b hA _ ih =>
    intro hS t ht
    simp only [List.mem_singleton] at ht
    subst ht
    have hmem : (⟨.dyn id rt as k, c⟩ : TRef) ∈ S := hS _ (by simp [elemsOfN, elemsOf, nodeElems])
    have hk := ih fun x hx => hS x (by simp [elemsOfN, elemsOf, nodeElems] at hx ⊢; exact Or.inr hx)
    refine TA.mk (fun _ => rfl) ?_ (fun e he => by simp only [Option.some.injEq] at he; subst he; rfl)
      (fun t ht => ?_)
    · intro e he
      simp only [Option.some.injEq] at he
      subst he
      exact ⟨hmem, hA, Or.inr rfl⟩
    · have := hk t ht
      simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | condNone => intro _ t ht; simp at ht
  | @cond c fs pk i f ts hi _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
        simp only [elemsOfN, elemsOf, nodeElems]
        exact fragsElems_get _ _ f fs 0 i hi x (by simpa [elemsOfN, elemsOf] using hx))) t ht
    simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | eachNone => intro _ t ht; simp at ht
  | @eachAlt c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
      simp [elemsOfN, elemsOf, nodeElems, optElems] at hx ⊢; exact Or.inr hx)) t ht
    simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | @eachIter c b a pk ts _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by simp [elemsOfN, elemsOf, nodeElems] at hx ⊢; exact Or.inl hx)) t ht
    simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | compOwn hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | @comp c k ts G _ hG ih =>
    intro hS
    have hts := ih (fun x hx => hS x (by simpa [elemsOfN, elemsOf, nodeElems] using hx))
    refine around_ta O S hG _ (fun t ht => ?_)
    have := hts t ht
    simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | @compNamed c k D G Ns sel us _ _ hs hp hLay ihD ihN =>
    intro hS
    have hD := ihD (fun x hx => hS x (by simpa [elemsOfN, elemsOf, nodeElems] using hx))
    have hN := ihN (fun x hx => hS x (by simpa [elemsOfN, elemsOf, nodeElems] using hx))
    refine lay_ta O S hLay _ (fun u hu t ht => ?_)
    have hu' := hs.subset (hp.subset hu)
    rcases List.mem_cons.mp hu' with rfl | hu'
    · have := hD t ht
      simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
    · simp only [List.mem_map] at hu'
      obtain ⟨n, hn, rfl⟩ := hu'
      simp only [List.mem_singleton] at ht
      subst ht
      have := hN t hn
      simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  | html hG => intro _ t ht; exact foreign_ta O S (hG t ht) _
  | iterOne _ ih => intro hS t ht; exact ih hS t ht
  | iterMore _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 hS t ht
    · exact ih2 hS t ht
  | text => intro _ t ht; simp at ht
  | nil => intro _ t ht; simp at ht
  | @cons o fi c j m ms ts1 ts2 _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ih1 (fun x hx => hS x (by
        simp only [elemsOfN, elemsOf, fragElems, List.mem_append]; exact Or.inl hx)) t ht
    · have := ih2 (fun x hx => hS x (by
        simp only [elemsOfN, elemsOf, fragElems, List.mem_append]; exact Or.inr hx)) t ht
      simp only [baseOfN, baseOf] at this ⊢
      rwa [ancestorElements_frame o fi (j + 1) fi j c false] at this
  | nNil => intro _ t ht; simp at ht
  | @nSkip o c j m ms Ns _ ih =>
    intro hS t ht
    have := ih (fun x hx => hS x (by
      simp only [elemsOfN, fragElems, List.mem_append]; exact Or.inr hx)) t ht
    simp only [baseOfN] at this ⊢
    rwa [ancestorElements_frame o 0 (j + 1) 0 j c false] at this
  | @nInst o c j id tag as kk ms d ts Ns b _ hA _ _ ih1 ih2 =>
    intro hS t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact inst_ta O S b (hS _ (by simp [elemsOfN, fragElems, nodeElems])) hA
        (ih1 fun x hx => hS x (by
          simp only [elemsOfN, elemsOf, fragElems, nodeElems, List.mem_append, List.mem_cons] at hx ⊢
          exact Or.inl (Or.inr hx)))
    · have := ih2 (fun x hx => hS x (by
        simp only [elemsOfN, fragElems, List.mem_append]; exact Or.inr hx)) t ht
      simp only [baseOfN] at this ⊢
      rwa [ancestorElements_frame o 0 (j + 1) 0 j c false] at this

/-- **The document of a render of `RendN` satisfies `GoodI` at every position**
    (sec-css-analysis-template, sec-ancestorelements). -/
theorem goodI_of_rendersN (O : AttrOracle) (t : List Node) (F : List (Tree TRef))
    (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none) (htopb : top.bears = false) :
    ∀ p ∈ treePos [] (.mk top F), GoodI O (elements t) p.t p.ctx := by
  have hS : ∀ x ∈ elemsOfN (.base (.frag (.root t) 0 [] 0 t)), x ∈ elements t := fun x hx => by
    simpa [elemsOfN, elemsOf, elements, nodeElems] using hx
  have hR := rendX_ta O (elements t) (rendX_of_rendN hF) hS
  have hta : TA O (elements t) [] (.mk top F) := by
    refine TA.mk (fun h => by simp [htopb] at h) (fun e he => by simp [htop] at he)
      (fun e he => by simp [htop] at he) (fun k hk => ?_)
    simp only [htop]
    have := hR k hk
    simpa [baseOfN, baseOf, ancestorElements, Node.isElement] using this
  exact ta_treePos O _ hta [] rfl

/-! ## Chains with the restricted hypothesis on siblings -/

/-- The relative selector at index `i` is on one side of a sibling combinator: it has one, or the
    next relative selector has one (sec-style-sheet-abstract-syntax). -/
def SideSib (rels : List Rel) (i : Nat) : Prop :=
  (∃ r, rels[i]? = some r ∧ (r.comb = some .next ∨ r.comb = some .sub)) ∨
  (∃ r, rels[i + 1]? = some r ∧ (r.comb = some .next ∨ r.comb = some .sub))

variable {O : AttrOracle} {S : List TRef}

/-- **A match whose sibling steps avoid passed elements gives a chain** (sec-applyselector,
    sec-applycombinator): `chain_of_docI` with `SibHypDocN` instead of `SibHypDoc`, when every
    element matched by a relative selector on one side of a sibling combinator is the element
    instance of an element that is not passed to a slot. -/
theorem chain_of_docN (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (hok : OkRels rels) (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, rels[i]? = some r → SideSib rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hsib : SibsIn rels → SibHypDocN P D) :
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
    obtain ⟨⟨hmc, hreqr⟩, q', hq', hmq'⟩ := hm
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
      have hs : SibHypDocN P D := hsib ⟨r, List.mem_of_getElem? hr, by simp [hc]⟩
      obtain ⟨c', hc', hcn⟩ : ∃ c', r.comb = some c' ∧ (c' = Comb.next ∨ c' = Comb.sub) :=
        ⟨_, hc, by simp⟩
      have hside : r.comb = some .next ∨ r.comb = some .sub := by
        rcases hcn with rfl | rfl
        · exact Or.inl hc'
        · exact Or.inr hc'
      have hge : slotSkip e.ctx e.node.attrs = false :=
        hgood (k + 1) r hr (Or.inl ⟨r, hr, hside⟩) _ hreqr e he
      obtain ⟨p0, hp0, ha⟩ := hinv
      rw [hc'] at hq'
      obtain ⟨⟨q0, hq0, hqt⟩, q1, hq1, ha1⟩ := sib_agree D t ctx p0 hp0 ha c' hcn q' hq'
      have hi' : ∃ p0 ∈ treePos [] D, Agree ⟨q'.t, q'.ctx⟩ p0 := ⟨q1, hq1, ha1⟩
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hge' : slotSkip e'.ctx e'.node.attrs = false := by
        have := hmq'
        rw [mRels_succ] at this
        split at this
        · simp at this
        · rename_i r' hr'
          simp only [Bool.and_eq_true] at this
          exact hgood k r' hr' (Or.inr ⟨r, hr, hside⟩) q' this.1.2 e' he'
      have he0 : p0.info.src = some e := by
        simp only [Pos.info]; rw [← ha.1]; exact he
      obtain ⟨b, hb⟩ := hs p0 hp0 e he0 hge c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he') hge'
      exact Chain.sib hr (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')

/-- **Theorem (PruneStyleSheet as specified is sound with named slots anywhere in the markup of
    components, when no passed element is on a side of a sibling combinator;
    sec-prunestylesheet, sec-possibleelementsiblings, legacy.slot.named).** For every template
    and every render of `RendN` (components place their default slot content and their named
    slot contents anywhere in their own markup, at most once each), PruneStyleSheet with the
    analysis as specified (`pruneSlot`) keeps every complex selector of the extended fragment of
    a rule at the top level of the style sheet that matches an element of the render with each
    of its relative selectors matching an element instance, and each relative selector on one
    side of a sibling combinator matching the element instance of an element that is not an
    element with a `slot` attribute in the children of a component; for every fuel and with or
    without `staticUsed`. -/
theorem prune_sound_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (hne : c.rels ≠ []) (hok : OkRels c.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ c.rels, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, c.rels[i]? = some r → SideSib c.rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  have hD := goodI_of_rendersN O t F hF top htop htopb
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
  have hch := chain_of_docN slotP hT o (envOf sheet sx) [sel] c.rels hok req hreq hgood (.mk top F) hD
    (fun _ => sibHypDoc_named O t F hF top htop) n pt pctx e
    ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm
  have happ := chain_apply slotP (envOf sheet sx) [sel] c.rels n e hch
  have hokd : ∀ r ∈ c.rels, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (hok i r hi).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_ok (envOf sheet sx) c hne hokd hab]
  unfold pruneSlot pruneP
  exact rule_usedP slotP (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hn]; exact happ fuel) sheet hrule

end SvelteStyle.Integ
