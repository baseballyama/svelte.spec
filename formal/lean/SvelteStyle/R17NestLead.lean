/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: nested rules whose complex selector
  begins with a combinator (`p { > span { ... } }`, `p { + span { ... } }`,
  `p { ~ span { ... } }`; css.selector.leading-combinator, css.nesting.implicit, step 2 of
  sec-matchingselectors, step 1.i of sec-relativeselectormightapply, sec-applycombinator,
  sec-prunestylesheet), and the nesting and `:root > R` theorems for the analysis with `slotV`.

  CSS Nesting reads a nested complex selector `c` without `&` as `:is(sel) c`, with the descendant
  combinator before `c` when `c` begins with none and with its own leading combinator otherwise;
  `nestTail` is that reading. MatchingSelectors prepends `&` and keeps the leading combinator
  (step 2 of sec-matchingselectors), so the analysis decides `c` with `& <cb> ...`. The chain of
  ApplySelector for `c` starts at the element matched by the last relative selector of the parent's
  complex selector `Pj`, where RelativeSelectorMightApply of `&` applies the parent's selectors
  (step 1.i), and its first step is that of the leading combinator, which may be a sibling
  combinator: `chainB_of_docO1` is `chainB_of_docO` with the base one relative selector earlier in
  the matched selectors, so that the step after the base can be any combinator.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Nest
import SvelteStyle.R17SlotsOrder

namespace SvelteStyle.Integ

open SvelteStyle

variable {O : AttrOracle} {S : List TRef}

/-- **A match gives a chain with an arbitrary base, the analysis and the matched selectors
    agreeing after the base** (sec-applyselector, sec-applycombinator): `chainB_of_docO` when only
    the relative selectors after index `ga` of the analysis selectors `A` are those after index
    `gs` of the matched selectors `M`; the base itself may differ (`&` in `A`, the last relative
    selector of the parent's complex selector in `M`). -/
theorem chainB_of_docO1 (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (A M : List Rel) (ga gs : Nat) (hAM : ∀ i, A[ga + i + 1]? = M[gs + i + 1]?)
    (hok : ∀ i r, M[i]? = some r → gs < i → (∃ d, r.okD d = true) ∧
      (r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ i r, M[i]? = some r → gs ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (ok : TRef → Bool)
    (hgood : ∀ i r, M[i]? = some r → gs ≤ i → SideSib M i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → ok e = true)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hsib : SibHypDocQ ok P D)
    (hbase : ∀ (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req M (gs + 1) ⟨t, ctx⟩ none = true →
      ∀ fuel, (applySelectorP P env fuel A rc e .bwd 0 (ga + 1)).1 = true) :
    ∀ d (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req M (gs + d + 1) ⟨t, ctx⟩ none = true → ChainB P env rc A (ga + d) e := by
  have goodOf : ∀ (t : Tree TRef) (ctx : List (Frame TRef)),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → GoodI O S t ctx := by
    rintro t ctx ⟨p0, hp0, ha⟩
    exact goodI_agree ctx p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  intro d
  induction d with
  | zero =>
    intro t ctx e hinv he hm
    exact ChainB.base (hbase t ctx e hinv he hm)
  | succ k ih =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [show gs + (k + 1) + 1 = (gs + k + 1) + 1 by omega, mRels_succ] at hm
    rw [show ga + (k + 1) = (ga + k) + 1 by omega]
    cases hr : M[gs + k + 1]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
    have hrA : A[ga + k + 1]? = some r := by
      have := hAM k
      rw [hr] at this
      exact this
    rw [hr] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, hreqr⟩, q', hq', hmq'⟩ := hm
    obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (gs + k + 1) r hr (by omega)
    have hma := mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hmc
    have hprev : ∃ r', M[gs + k]? = some r' ∧ req r' q' = true := by
      have := hmq'
      rw [mRels_succ] at this
      split at this
      · simp at this
      · rename_i r' hr'
        simp only [Bool.and_eq_true] at this
        exact ⟨r', hr', this.1.2⟩
    have hsrcOf : GoodI O S q'.t q'.ctx → ∃ e', q'.info.src = some e' := by
      intro hg'
      obtain ⟨r', hr', hq'r⟩ := hprev
      have hb := hreq (gs + k) r' hr' (by omega) q' hq'r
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
      exact ChainB.desc hrA hc hmem hma (ih q'.t q'.ctx e' hi' he' hmq')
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
      exact ChainB.child hrA hc hcand hma (ih q'.t q'.ctx e' hi' he' hmq')
    all_goals
      obtain ⟨c', hc', hcn⟩ : ∃ c', r.comb = some c' ∧ (c' = Comb.next ∨ c' = Comb.sub) :=
        ⟨_, hc, by simp⟩
      have hside : r.comb = some .next ∨ r.comb = some .sub := by
        rcases hcn with rfl | rfl
        · exact Or.inl hc'
        · exact Or.inr hc'
      have hge : ok e = true :=
        hgood (gs + k + 1) r hr (by omega) (Or.inl ⟨r, hr, hside⟩) _ hreqr e he
      obtain ⟨p0, hp0, ha⟩ := hinv
      rw [hc'] at hq'
      obtain ⟨⟨q0, hq0, hqt⟩, q1, hq1, ha1⟩ := sib_agree D t ctx p0 hp0 ha c' hcn q' hq'
      have hi' : ∃ p0 ∈ treePos [] D, Agree ⟨q'.t, q'.ctx⟩ p0 := ⟨q1, hq1, ha1⟩
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hge' : ok e' = true := by
        obtain ⟨r', hr', hq'r⟩ := hprev
        exact hgood (gs + k) r' hr' (by omega) (Or.inr ⟨r, hr, hside⟩) q' hq'r e' he'
      have he0 : p0.info.src = some e := by
        simp only [Pos.info]; rw [← ha.1]; exact he
      obtain ⟨b, hb⟩ := hsib p0 hp0 e he0 hge c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he') hge'
      exact ChainB.sib hrA (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')


/-! ## Nested rules that begin with a combinator -/

/-- The relative selectors of a complex selector of a nested rule: of the extended fragment, the
    first without combinator or with a descendant, child, next-sibling or subsequent-sibling
    combinator (css.selector.leading-combinator), the others with one of these combinators
    (sec-style-sheet-abstract-syntax). -/
def OkRelsLead (rels : List Rel) : Prop :=
  ∀ i r, rels[i]? = some r → (∃ d, r.okD d = true) ∧
    (if i = 0 then r.comb = none ∨ r.comb = some .desc ∨ r.comb = some .child ∨
        r.comb = some .next ∨ r.comb = some .sub
     else r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub)

/-- `OkRels` (no leading combinator) is a case of `OkRelsLead`. -/
theorem okRelsLead_of_okRels (rels : List Rel) (h : OkRels rels) : OkRelsLead rels := by
  intro i r hr
  obtain ⟨hd, hc⟩ := h i r hr
  refine ⟨hd, ?_⟩
  split
  · rename_i hi; simp only [hi, ↓reduceIte] at hc; exact Or.inl hc
  · rename_i hi; simp only [hi, ↓reduceIte] at hc; exact hc

/-- **Theorem (pruning is sound for nested rules, with or without a leading combinator;
    css.selector.leading-combinator, css.nesting.implicit, step 2 of sec-matchingselectors,
    step 1.i of sec-relativeselectormightapply, sec-applycombinator, sec-prunestylesheet).**
    `prune_sound_nestQ` for a complex selector `c` of the nested rule whose first relative
    selector may have a descendant, child, next-sibling or subsequent-sibling combinator
    (`OkRelsLead`). The hypothesis on the sibling search now covers the sides of every sibling
    combinator of `Pj c` from the last relative selector of `Pj` on, since a leading `+` or `~`
    puts that one on a side. -/
theorem prune_sound_nestLeadQ (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRelsLead c.rels) (hne : c.rels ≠ [])
    (hnn : relsHasNest c.rels = false)
    (Pj : Cx) (hPj : Pj ∈ sel) (hneP : Pj.rels ≠ [])
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (habP : ∀ r ∈ Pj.rels, (afterBlockItems sheet).contains r.id = false)
    (hokP : ∀ r ∈ Pj.rels, ∃ d, r.okD d = true)
    (hT : AttrsHypG P.pav O (elements t))
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O (elements t) p.t p.ctx)
    (ok : TRef → Bool) (hsib : SibHypDocQ ok P D)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ Pj.rels ++ nestTail c.rels, ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length ≤ i + 1 →
      SideSib (Pj.rels ++ nestTail c.rels) i → ∀ q, req r q = true → ∀ e, q.info.src = some e →
      ok e = true)
    (hpar : ∀ (env : Env) (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req Pj.rels Pj.rels.length ⟨t, ctx⟩ none = true →
      Chain P env [sel] Pj.rels (Pj.rels.length - 1) e)
    (p : Pos TRef) (hp : p ∈ treePos [] D)
    (hm : matchesWith o req ⟨c.id, Pj.rels ++ nestTail c.rels⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneP P sheet t fuel sx).used := by
  obtain ⟨r0, rs, hcr⟩ : ∃ r0 rs, c.rels = r0 :: rs := by
    rcases h : c.rels with _ | ⟨r0, rs⟩
    · exact absurd h hne
    · exact ⟨r0, rs, rfl⟩
  have hnt : nestTail c.rels = { r0 with comb := r0.comb.orElse fun _ => some .desc } :: rs := by
    rw [hcr]; rfl
  have hr0 := hok 0 r0 (by rw [hcr]; rfl)
  simp only [↓reduceIte] at hr0
  obtain ⟨⟨d0, hd0⟩, hc0⟩ := hr0
  have hcd : ((r0.comb.orElse fun _ => some Comb.desc) = some .desc ∨
      (r0.comb.orElse fun _ => some Comb.desc) = some .child ∨
      (r0.comb.orElse fun _ => some Comb.desc) = some .next ∨
      (r0.comb.orElse fun _ => some Comb.desc) = some .sub) := by
    rcases hc0 with h | h | h | h | h <;> rw [h] <;> simp [Option.orElse]
  have hntIdx : ∀ i, 1 ≤ i → (nestTail c.rels)[i]? = c.rels[i]? := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hnt, hcr]; rfl
  have hntLen : (nestTail c.rels).length = c.rels.length := by rw [hnt, hcr]; rfl
  have hMidx : ∀ i, (Pj.rels ++ nestTail c.rels)[Pj.rels.length + i]? = (nestTail c.rels)[i]? := by
    intro i; rw [List.getElem?_append_right (by omega)]; simp
  have hPpos := List.length_pos_iff.mpr hneP
  have hAM : ∀ i, (nestRel :: nestTail c.rels)[0 + i + 1]? =
      (Pj.rels ++ nestTail c.rels)[Pj.rels.length - 1 + i + 1]? := by
    intro i
    rw [show Pj.rels.length - 1 + i + 1 = Pj.rels.length + i by omega, hMidx, Nat.zero_add]
    rfl
  -- MatchingSelectors of `Pj` and of `c`
  have hmsP : matchingSelectors (envOf sheet sx) [sel] Pj = Pj.rels := by
    unfold matchingSelectors
    simp [truncate_ok (envOf sheet sx) Pj hneP hokP habP]
  have hmsC : matchingSelectors (envOf sheet sx) [sel2, sel] c = (nestRel :: nestTail c.rels) := by
    unfold matchingSelectors
    have htr : truncate (envOf sheet sx) c = c.rels :=
      truncate_ok (envOf sheet sx) c hne (fun r hr => by
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
        exact (hok i r hi).1) hab
    have hnn' := hnn
    rw [hcr] at hnn'
    rw [htr, hcr]
    simp [hnn', nestTail]
  -- the chain for `c`, with base `&` at the element matched by the last relative selector of `Pj`
  have hok' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length - 1 < i →
      (∃ d, r.okD d = true) ∧
      (r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub) := by
    intro i r h hi
    obtain ⟨j, rfl⟩ : ∃ j, i = Pj.rels.length + j := ⟨i - Pj.rels.length, by omega⟩
    rw [hMidx] at h
    rcases j with _ | j
    · rw [hnt] at h
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨⟨d0, by rw [okD_comb]; exact hd0⟩, hcd⟩
    · rw [hntIdx (j + 1) (by omega)] at h
      have := hok (j + 1) r h
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at this
      exact this
  have hreq' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length - 1 ≤ i →
      ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true := by
    intro i r h _ q hq
    exact hreq r (List.mem_of_getElem? h) q hq
  have hgood' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length - 1 ≤ i →
      SideSib (Pj.rels ++ nestTail c.rels) i → ∀ q, req r q = true →
      ∀ e, q.info.src = some e → ok e = true := by
    intro i r h hi hs q hq e he
    exact hgood i r h (by omega) hs q hq e he
  have hbase : ∀ (t' : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t', ctx⟩ p0) → t'.info.src = some e →
      mRels o req (Pj.rels ++ nestTail c.rels) (Pj.rels.length - 1 + 1) ⟨t', ctx⟩ none = true →
      ∀ fuel, (applySelectorP P (envOf sheet sx) fuel (nestRel :: nestTail c.rels) [sel2, sel] e
        .bwd 0 (0 + 1)).1 = true := by
    intro t' ctx e hinv he hm1
    rw [show Pj.rels.length - 1 + 1 = Pj.rels.length by omega,
      mRels_append_prefix o req Pj.rels (nestTail c.rels) _ (Nat.le_refl _)] at hm1
    have hch := hpar (envOf sheet sx) t' ctx e hinv he hm1
    have happ := chain_apply P (envOf sheet sx) [sel] Pj.rels _ e hch
    have hP : ∀ fuel, (applySelectorP P (envOf sheet sx) fuel
        (matchingSelectors (envOf sheet sx) [sel] Pj) [sel] e .bwd 0
        (matchingSelectors (envOf sheet sx) [sel] Pj).length).1 = true := by
      intro fuel; rw [hmsP, show Pj.rels.length = Pj.rels.length - 1 + 1 by omega]; exact happ fuel
    exact nest_apply P (envOf sheet sx) sel2 sel [] (nestTail c.rels) e Pj hPj hP
  -- the match
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  have hlenM : (Pj.rels ++ nestTail c.rels).length = Pj.rels.length - 1 + c.rels.length + 1 := by
    rw [List.length_append, hntLen]; omega
  have hm' : mRels o req (Pj.rels ++ nestTail c.rels) (Pj.rels.length - 1 + c.rels.length + 1)
      ⟨pt, pctx⟩ none = true := by
    rw [← hlenM]; exact hm
  obtain ⟨e, he⟩ : ∃ e, pt.info.src = some e := by
    have h := hm'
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
  have hmem := (hg.2.1 e he).1
  have hch := chainB_of_docO1 P hT o (envOf sheet sx) [sel2, sel] (nestRel :: nestTail c.rels)
    (Pj.rels ++ nestTail c.rels) 0 (Pj.rels.length - 1) hAM hok' req hreq' ok hgood' D hD hsib
    hbase c.rels.length pt pctx e ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm'
  have happ := chainB_apply P (envOf sheet sx) [sel2, sel] (nestRel :: nestTail c.rels) _ e hch
  have hAlen : (nestRel :: nestTail c.rels).length = 0 + c.rels.length + 1 := by
    rw [List.length_cons, hntLen]; omega
  have hb : (applySelectorP P (envOf sheet sx) fuel (matchingSelectors (envOf sheet sx)
      (sel2 :: [sel]) c) (sel2 :: [sel]) e .bwd 0
      (matchingSelectors (envOf sheet sx) (sel2 :: [sel]) c).length).1 = true := by
    rw [hmsC, hAlen]; exact happ fuel
  have hin := rule_usedR P (envOf sheet sx) fuel (elements t) [sel] sel2 block2 c e hc hmem hb
    block hrule2
  unfold pruneP
  exact used_of_block P (envOf sheet sx) fuel (elements t) [] sel block hgb c.id hin sheet hrule

/-- **Theorem (the same on every render of `RendI`; css.selector.leading-combinator,
    css.nesting.implicit).** For the analysis as specified (`pruneSlot`): if `Pj c`, with `Pj` a
    complex selector of the top-level rule that is not a global block rule and `c` a complex
    selector without `&` of a rule in its block, which may begin with `>`, `+` or `~`, both of the
    extended fragment, matches an element of a render of `RendI` placed in a document whose other
    nodes are not elements, each relative selector matched by an element instance, then `c` is
    kept. -/
theorem prune_sound_nestLead_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRelsLead c.rels) (hne : c.rels ≠ [])
    (hnn : relsHasNest c.rels = false)
    (Pj : Cx) (hPj : Pj ∈ sel) (hneP : Pj.rels ≠ []) (hokP : OkRels Pj.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (habP : ∀ r ∈ Pj.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ Pj.rels ++ nestTail c.rels, ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F))
    (hm : matchesWith o req ⟨c.id, Pj.rels ++ nestTail c.rels⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  have hD := goodI_of_rendersI O t F hF top htop htopb
  have hsI := sibHypDoc_integ O t F hF top htop
  refine prune_sound_nestLeadQ slotP O o t sheet sel block hrule hgb sel2 block2 hrule2 c hc hok
    hne hnn Pj hPj hneP hab habP (okD_of_okRels _ hokP) hT (.mk top F) hD (fun _ => true)
    (sibHypDocQ_of_doc _ hsI) req hreq (fun _ _ _ _ _ _ _ _ _ => rfl) ?_ p hp hm fuel sx
  intro env t' ctx e hinv he hmP
  have hl : Pj.rels.length = Pj.rels.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hneP; omega
  rw [hl] at hmP
  exact chain_of_docI slotP hT o env [sel] Pj.rels hokP req
    (fun r hr => hreq r (List.mem_append_left _ hr)) (.mk top F) hD (fun _ => hsI) _ t' ctx e
    hinv he hmP

/-- **Theorem (the same on every render of `RendN`; legacy.slot.named).** With named slots placed
    anywhere in the markup of components: no relative selector of `Pj c` on a side of `+` or `~` is
    matched by the instance of an element with a `slot` attribute in the children of a
    component. -/
theorem prune_sound_nestLead_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRelsLead c.rels) (hne : c.rels ≠ [])
    (hnn : relsHasNest c.rels = false)
    (Pj : Cx) (hPj : Pj ∈ sel) (hneP : Pj.rels ≠ []) (hokP : OkRels Pj.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (habP : ∀ r ∈ Pj.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ Pj.rels ++ nestTail c.rels, ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r →
      SideSib (Pj.rels ++ nestTail c.rels) i → ∀ q, req r q = true → ∀ e, q.info.src = some e →
      slotSkip e.ctx e.node.attrs = false)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F))
    (hm : matchesWith o req ⟨c.id, Pj.rels ++ nestTail c.rels⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  have hD := goodI_of_rendersN O t F hF top htop htopb
  have hsN := sibHypDoc_named O t F hF top htop
  have hgoodP : ∀ i r, Pj.rels[i]? = some r → SideSib Pj.rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false := by
    intro i r h hs q hq e he
    have hi : i < Pj.rels.length := by
      rcases (List.getElem?_eq_some_iff.mp h) with ⟨hi, _⟩; exact hi
    refine hgood i r (by rw [List.getElem?_append_left hi]; exact h) ?_ q hq e he
    unfold SideSib at hs ⊢
    rcases hs with ⟨r', h1, h2⟩ | ⟨r', h1, h2⟩
    · exact Or.inl ⟨r', by rw [List.getElem?_append_left hi]; exact h1, h2⟩
    · have hi1 : i + 1 < Pj.rels.length := by
        rcases (List.getElem?_eq_some_iff.mp h1) with ⟨hi, _⟩; exact hi
      exact Or.inr ⟨r', by rw [List.getElem?_append_left hi1]; exact h1, h2⟩
  refine prune_sound_nestLeadQ slotP O o t sheet sel block hrule hgb sel2 block2 hrule2 c hc hok
    hne hnn Pj hPj hneP hab habP (okD_of_okRels _ hokP) hT (.mk top F) hD notPassed
    (sibHypDocQ_of_named hsN) req hreq
    (fun i r h _ hs q hq e he => by simp [notPassed, hgood i r h hs q hq e he]) ?_ p hp hm fuel sx
  intro env t' ctx e hinv he hmP
  have hl : Pj.rels.length = Pj.rels.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hneP; omega
  rw [hl] at hmP
  exact chain_of_docN slotP hT o env [sel] Pj.rels hokP req
    (fun r hr => hreq r (List.mem_append_left _ hr)) hgoodP (.mk top F) hD (fun _ => hsN) _ t' ctx e
    hinv he hmP

/-! ## With the corrected sibling search `slotV` -/

/-- **Theorem (with `slotV`, nested rules need no hypothesis on passed elements;
    sec-possibleelementsiblings, legacy.slot.named, css.selector.leading-combinator,
    css.nesting.implicit).** For the analysis with `slotV` (the sibling search that
    `prune_sound_namedV` proves sound): on every render of `RendN`, a nested complex selector `c`
    (with or without a leading combinator) is kept whenever `Pj c` matches, with no condition on
    elements passed to slots. -/
theorem prune_sound_nestLead_namedV (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRelsLead c.rels) (hne : c.rels ≠ [])
    (hnn : relsHasNest c.rels = false)
    (Pj : Cx) (hPj : Pj ∈ sel) (hneP : Pj.rels ≠ []) (hokP : OkRels Pj.rels)
    (hab : ∀ r ∈ c.rels, (afterBlockItems sheet).contains r.id = false)
    (habP : ∀ r ∈ Pj.rels, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ Pj.rels ++ nestTail c.rels, ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F))
    (hm : matchesWith o req ⟨c.id, Pj.rels ++ nestTail c.rels⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotV sheet t fuel sx).used := by
  have hD := goodI_of_rendersN O t F hF top htop htopb
  have hsV := sibHypDoc_namedV O t F hF top htop htopb
  refine prune_sound_nestLeadQ (slotV t) O o t sheet sel block hrule hgb sel2 block2 hrule2 c hc
    hok hne hnn Pj hPj hneP hab habP (okD_of_okRels _ hokP) hT (.mk top F) hD (fun _ => true)
    (sibHypDocQ_of_doc _ hsV) req hreq (fun _ _ _ _ _ _ _ _ _ => rfl) ?_ p hp hm fuel sx
  intro env t' ctx e hinv he hmP
  have hl : Pj.rels.length = Pj.rels.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hneP; omega
  rw [hl] at hmP
  exact chain_of_docI (slotV t) hT o env [sel] Pj.rels hokP req
    (fun r hr => hreq r (List.mem_append_left _ hr)) (.mk top F) hD (fun _ => hsV) _ t' ctx e
    hinv he hmP

/-- **Theorem (with `slotV`, `:root > R` needs no hypothesis on passed elements;
    sec-possibleelementsiblings, legacy.slot.named, css.global.root, step 3.d of
    sec-applycombinator).** `prune_sound_rootChild_named` for the analysis with `slotV`, without
    its hypothesis on elements passed to slots. -/
theorem prune_sound_rootChild_namedV (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R)
    (hG : ∀ r ∈ G, leadGlobal r = true)
    (hGroot : ∃ r0, G.getLast? = some r0 ∧ Simple.pc "root" none ∈ r0.sels)
    (hR : OkChildRest R) (hRne : R ≠ [])
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotV sheet t fuel sx).used :=
  prune_sound_rootChildQ (slotV t) O o t sheet sel block hrule c hc G R hcr hG hGroot hR hRne hab
    hT (.mk top F) (goodI_of_rendersN O t F hF top htop htopb) htop (fun _ => true)
    (sibHypDocQ_of_doc _ (sibHypDoc_namedV O t F hF top htop htopb)) req hreq
    (fun _ _ _ _ _ _ _ _ => rfl) p hp hm fuel sx

end SvelteStyle.Integ
