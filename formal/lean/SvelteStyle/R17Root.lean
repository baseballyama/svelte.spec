/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: `:root` other than at the start of a
  complex selector (css.global.root, sec-isgloballikerelativeselector, sec-matchingselectors).

  The document element has no ancestor, no parent and no sibling (DOM, Selectors Level 4), so a
  complex selector in which a relative selector other than the first has a bare `:root` among
  its simple selectors (`p :root`, `p > :root`, `p + :root`, `p ~ :root`), or whose first relative
  selector has `:root` and is followed by `+` or `~` (`:root + p`, `:root ~ p`), matches no element
  of any document (`mRels_root_inner`, `matchesWith_root_inner`, `matchesWith_root_sib`). Soundness
  of pruning is therefore empty for them; what this file proves instead is what the specification
  decides. Step 1 of Truncate (sec-matchingselectors) cuts trailing global-like relative selectors
  (`truncate_trail`), so `R :root` is kept, without a `css_unused_selector` warning, as soon as `R`
  matches an element of a render (`prune_keep_trail_doc`, `prune_keep_trail_integ`,
  `prune_keep_trail_named`, `prune_keep_trail_namedV`, `cssSlots_keep_trail`). The reference does
  the same (`p.svelte-x :root`, probed with svelte 5.59.2, and tests `90-formal-style-root`).
  Which `:root + X` the analysis keeps (step 4.d of sec-applycombinator) is only checked by
  `#guard`s in `R17RootExamples.lean` and by the generated tests.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17SlotsCommand

namespace SvelteStyle

variable {α : Type}

/-- `:root` matches the document element, the position without levels
    (sec-normative-references-css, css.global.root). -/
theorem mS_root (o : Opq α) (p : Pos α) : mS o p (.pc "root" none) = p.ctx.isEmpty := by
  rw [mS]; simp

/-- A compound selector with a bare `:root` matches only the document element
    (sec-normative-references-css). -/
theorem mCmp_root {o : Opq α} {p : Pos α} {sels : List Simple} (h : mCmp o p sels = true)
    (hr : Simple.pc "root" none ∈ sels) : p.ctx = [] := by
  rw [mCmp_eq_all, List.all_eq_true] at h
  have := h _ hr
  rw [mS_root] at this
  simpa using this

/-- The document element has no ancestor, parent, previous or preceding sibling
    (sec-normative-references-dom). -/
theorem combCands_root (c : Option Comb) (t : Tree α) : combCands c ⟨t, []⟩ = [] := by
  cases c with
  | none => simp [combCands, Pos.ancestors, ancestorsAux]
  | some c => cases c <;> simp [combCands, Pos.ancestors, ancestorsAux, Pos.prevSibs]

/-- **Theorem (`:root` after a combinator matches nothing; sec-normative-references-css,
    css.global.root).** If the relative selector at index `i ≥ 1` of `rels` has a bare `:root`,
    the relative selectors up to any index above `i` match at no position: the element that
    `:root` matches is the document element, which has no ancestor and no sibling for the
    relative selector before it. -/
theorem mRels_root_inner (o : Opq α) (req : Rel → Pos α → Bool) (rels : List Rel) (i : Nat) (r : Rel)
    (hi : rels[i]? = some r) (h1 : 1 ≤ i) (hr : Simple.pc "root" none ∈ r.sels) :
    ∀ k, i < k → ∀ (p : Pos α) (a : Option (Pos α)), mRels o req rels k p a = false := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
    intro hk p a
    rw [mRels_succ]
    have hk0 : k ≠ 0 := by omega
    rcases Nat.lt_or_ge i k with hlt | hge
    · cases hrk : rels[k]? with
      | none => rfl
      | some r' =>
        simp only [hk0, ↓reduceIte, Bool.and_eq_false_iff]
        right
        simp [ih hlt]
    · have hik : i = k := by omega
      subst hik
      rw [hi]
      simp only [hk0, ↓reduceIte, Bool.and_eq_false_iff]
      cases hm : mCmp o p r.sels
      · left; left; rfl
      · right
        rcases p with ⟨t, ctx⟩
        have hc : ctx = [] := mCmp_root hm hr
        subst hc
        simp [combCands_root]

/-- **Corollary.** A complex selector with a bare `:root` in a relative selector other than the
    first matches no element of any document (sec-normative-references-css, css.global.root). -/
theorem matchesWith_root_inner (o : Opq α) (req : Rel → Pos α → Bool) (c : Cx) (i : Nat) (r : Rel)
    (hi : c.rels[i]? = some r) (h1 : 1 ≤ i) (hr : Simple.pc "root" none ∈ r.sels) (p : Pos α) :
    matchesWith o req c p = false := by
  have hlt : i < c.rels.length := (List.getElem?_eq_some_iff.mp hi).1
  exact mRels_root_inner o req c.rels i r hi h1 hr _ hlt p none

/-- The preceding siblings of a position are not the document element
    (sec-normative-references-dom). -/
theorem prevSibs_ctx (p q : Pos TRef) (hq : q ∈ p.prevSibs) : q.ctx ≠ [] := by
  rcases p with ⟨t, ctx⟩
  rcases ctx with _ | ⟨f, rest⟩
  · simp [Pos.prevSibs] at hq
  · simp only [Pos.prevSibs] at hq
    obtain ⟨_, _, _, _, _, rfl, _⟩ := prevAux_mem t f rest f.before [] q hq
    simp

/-- **Theorem (`:root` before a sibling combinator matches nothing; sec-normative-references-css,
    css.global.root).** If the first relative selector of `c` has a bare `:root` and the second
    has `+` or `~`, `c` matches no element: the element that `:root` would match is a preceding
    sibling, which is never the document element. -/
theorem matchesWith_root_sib (o : Opq TRef) (req : Rel → Pos TRef → Bool) (c : Cx) (r0 r1 : Rel)
    (h0 : c.rels[0]? = some r0) (h1 : c.rels[1]? = some r1) (hr : Simple.pc "root" none ∈ r0.sels)
    (hc : r1.comb = some .next ∨ r1.comb = some .sub) (p : Pos TRef) :
    matchesWith o req c p = false := by
  have key : ∀ k, 1 ≤ k → ∀ (p : Pos TRef), mRels o req c.rels (k + 1) p none = false := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      intro p
      rw [mRels_succ]
      cases hrk : c.rels[k + 1]? with
      | none => rfl
      | some r =>
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Bool.and_eq_false_iff]
        right
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [h1] at hrk
          cases hrk
          simp only [List.any_eq_false]
          intro q hq
          rw [mRels_succ, h0]
          simp only [↓reduceIte]
          cases hm : mCmp o q r0.sels
          · simp
          · have hq' : q ∈ p.prevSibs := by
              rcases hc with hc | hc <;> rw [hc] at hq <;> simp only [combCands] at hq
              · exact List.mem_of_mem_take hq
              · exact hq
            exact absurd (mCmp_root hm hr) (prevSibs_ctx p q hq')
        · simp [ih hpos]
  rcases hlen : c.rels.length with _ | n
  · have := (List.getElem?_eq_some_iff.mp h1).1
    omega
  · have hn : 1 ≤ n := by
      have := (List.getElem?_eq_some_iff.mp h1).1
      omega
    unfold matchesWith
    rw [hlen]
    exact key n hn p

end SvelteStyle

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## What the analysis decides for trailing global-like relative selectors

`p :root`, `p > :root`, `p + :root` and `p ~ :root` match no element (`matchesWith_root_inner`),
so their soundness says nothing. What the specification decides for them is that the trailing
`:root` is not analyzed: step 1 of Truncate (sec-matchingselectors) cuts the complex selector after
its last relative selector that is not global-like (sec-isgloballikerelativeselector), so only the
relative selectors before `:root` are matched against the component. The theorems below prove
that consequence on renders: the selector is kept, without a `css_unused_selector` warning, as
soon as the part before the trailing global-like relative selectors matches an element, although
the whole selector matches none. -/

/-- **Truncate cuts trailing global-like relative selectors** (step 1 of sec-matchingselectors,
    sec-isgloballikerelativeselector): if `c` is made of relative selectors `R` of the extended
    fragment followed by relative selectors `T` that are global-like by themselves (`:root`
    without `:has`, `:host` or a view-transition pseudo-element followed only by pseudo-classes and
    pseudo-elements), Truncate returns `R`. -/
theorem truncate_trail (env : Env) (c : Cx) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hT : ∀ r ∈ T, r.globalLikeOwn = true) (hR : ∀ r ∈ R, ∃ d, r.okD d = true)
    (hab : ∀ r ∈ R, env.afterBlock.contains r.id = false) : truncate env c = R := by
  have keepR : ∀ r ∈ R, (!env.globalLike r && !r.startsBlock && !r.isGlobal) = true := by
    intro r hr
    obtain ⟨d, hd⟩ := hR r hr
    obtain ⟨h1, h2, h3, _⟩ := ok_rel d r hd
    have h4 := hab r hr
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h4
    simp [Env.globalLike, h4, h1, h2, h3]
  obtain ⟨R', x, hRx⟩ : ∃ R' x, R = R' ++ [x] :=
    ⟨R.dropLast, R.getLast hRne, (List.dropLast_concat_getLast hRne).symm⟩
  have hx : (!env.globalLike x && !x.startsBlock && !x.isGlobal) = true := keepR x (by simp [hRx])
  have hzip : c.rels.zipIdx = (R' ++ [x]).zipIdx ++ T.zipIdx (R'.length + 1) := by
    rw [hcr, hRx, List.zipIdx_append]
    simp
  have hTf : (T.zipIdx (R'.length + 1)).filter
      (fun (r, _) => !env.globalLike r && !r.startsBlock && !r.isGlobal) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rcases a with ⟨r, j⟩
    rw [List.mem_zipIdx_iff_le_and_getElem?_sub] at ha
    have hr : r ∈ T := List.mem_of_getElem? ha.2
    simp [Env.globalLike, hT r hr]
  have hlast : (c.rels.zipIdx.filter
      (fun (r, _) => !env.globalLike r && !r.startsBlock && !r.isGlobal)).getLast?
      = some (x, R'.length) := by
    rw [hzip, List.filter_append, hTf, List.append_nil, List.zipIdx_append, List.filter_append]
    simp [hx]
  unfold truncate
  simp only
  rw [hlast]
  simp only [Option.map_some]
  have htake : c.rels.take (R'.length + 1) = R := by
    rw [hcr, hRx, List.append_assoc, List.singleton_append, List.take_append,
      List.take_of_length_le (by omega)]
    simp
  rw [htake]
  conv => rhs; rw [← List.map_id R]
  apply List.map_congr_left
  intro r hr
  obtain ⟨d, hd⟩ := hR r hr
  simp [(ok_rel d r hd).2.2.2]

/-- **PruneStyleSheet keeps a complex selector with trailing global-like relative selectors as
    soon as the part before them matches** (sec-prunestylesheet, step 1 of sec-matchingselectors),
    for any analysis `P` and any document `D` whose positions satisfy `GoodI` and on which the
    search of `P` satisfies `SibHypDoc` when `R` has a sibling combinator: if `R`, as a complex
    selector of its own, matches an element of `D` with each relative selector matched by an
    element instance, PruneStyleSheet marks `R ++ T` as used. Nothing is required of `T`: with a
    bare `:root` in `T` the whole selector matches no element (`matchesWith_root_inner`). -/
theorem prune_keep_trail_doc (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hTg : ∀ r ∈ T, r.globalLikeOwn = true) (hok : OkRels R)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG P.pav O (elements t))
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O (elements t) p.t p.ctx)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hsib : SibsIn R → SibHypDoc P D)
    (p : Pos TRef) (hp : p ∈ treePos [] D) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneP P sheet t fuel sx).used := by
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  unfold matchesWith at hm
  obtain ⟨n, hn⟩ : ∃ n, R.length = n + 1 :=
    ⟨R.length - 1, by have := List.length_pos_iff.mpr hRne; omega⟩
  simp only at hm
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
  have hch := chain_of_docI P hT o (envOf sheet sx) [sel] R hok req hreq D hD hsib n pt pctx e
    ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm
  have happ := chain_apply P (envOf sheet sx) [sel] R n e hch
  have hokd : ∀ r ∈ R, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (hok i r hi).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = R := by
    unfold matchingSelectors
    simp [truncate_trail (envOf sheet sx) c R T hcr hRne hTg hokd hab]
  unfold pruneP
  exact rule_usedP P (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hn]; exact happ fuel) sheet hrule

/-- **Theorem (`p :root` is kept when `p` matches, on every render of `RendI`; step 1 of
    sec-matchingselectors, sec-prunestylesheet, css.global.root, css.unused.warning).** Let `c` be
    a complex selector of a rule at the top level of the style sheet made of relative selectors
    `R` of the extended fragment followed by relative selectors `T`, each global-like by itself
    (for example `p :root`, `p > :root`, `.a + p ~ :root`, `p + :root`). For every template and
    every render of `RendI`, if `R` matches an element of the document, PruneStyleSheet as
    specified keeps `c`, so no `css_unused_selector` warning is reported for it, although `c`
    itself matches no element when `T` has a bare `:root` (`matchesWith_root_inner`). -/
theorem prune_keep_trail_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hTg : ∀ r ∈ T, r.globalLikeOwn = true) (hok : OkRels R)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_keep_trail_doc slotP O o t sheet sel block hrule c hc R T hcr hRne hTg hok hab hT (.mk top F)
    (goodI_of_rendersI O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_integ O t F hF top htop) p hp hm fuel sx

/-- **Theorem (the same on every render of `RendN`, under the specified analysis, when `R` has no
    sibling combinator; legacy.slot.named, css.global.root).** With named slots placed anywhere
    in the markup of components, the specified analysis keeps `R ++ T` as soon as `R` matches an
    element, whatever elements passed to slots `R` names, when `R` has neither `+` nor `~` (the
    combinator before `T` may be `+` or `~`: `p + :root`). -/
theorem prune_keep_trail_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hTg : ∀ r ∈ T, r.globalLikeOwn = true) (hok : OkRels R) (hns : ¬ SibsIn R)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_keep_trail_doc slotP O o t sheet sel block hrule c hc R T hcr hRne hTg hok hab hT (.mk top F)
    (goodI_of_rendersN O t F hF top htop htopb) req hreq
    (fun h => absurd h hns) p hp hm fuel sx

/-- **Theorem (the same on every render of `RendN` with the proposed analysis `slotV`, for every
    `R`; legacy.slot.named, css.global.root).** -/
theorem prune_keep_trail_namedV (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hTg : ∀ r ∈ T, r.globalLikeOwn = true) (hok : OkRels R)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlotV sheet t fuel sx).used :=
  prune_keep_trail_doc (slotV t) O o t sheet sel block hrule c hc R T hcr hRne hTg hok hab hT
    (.mk top F) (goodI_of_rendersN O t F hF top htop htopb) req hreq
    (fun _ => sibHypDoc_namedV O t F hF top htop htopb) p hp hm fuel sx

/-- **Corollary (the executable `css-slots`; sec-annex-d-style-executable, css.global.root).**
    Under the hypotheses of `documentN_rendersN` (`renderOK`), if `R` matches an element below
    `main` of the document that `css-slots` renders, then `R ++ T` is kept by `slotV` (`used`)
    and, when `R` has no `+` or `~`, by the analysis as specified (`usedP`), while `R ++ T` itself
    matches no element of that document when `T` has a bare `:root` after `R`. These are the
    expectations of the generated tests `90-formal-style-root/trail-*`. -/
theorem cssSlots_keep_trail (O : AttrOracle) (o : Opq TRef) (lay : List LItem)
    (hlay : layOK lay = true) (html : List String) (t : List Node) (m : Marks)
    (hw : picksOKFrag t = true)
    (hA : ∀ x ∈ elements t, AttrsOK O x.node.attrs (concreteAttrs x.node.attrs))
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (R T : List Rel) (hcr : c.rels = R ++ T) (hRne : R ≠ [])
    (hTg : ∀ r ∈ T, r.globalLikeOwn = true) (hok : OkRels R)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (fuel : Nat) (sx : Bool) :
    ∃ F, documentN lay html t m =
        .mk { tag := "html", attrs := [] } [.mk { tag := "body", attrs := [] } [.mk mainI F]] ∧
      (∀ p ∈ treePos [] (.mk mainI F), matchesWith o req ⟨c.id, R⟩ p = true →
        c.id ∈ (pruneSlotV sheet t fuel sx).used ∧
        (¬ SibsIn R → c.id ∈ (pruneSlot sheet t fuel sx).used)) ∧
      ((∃ r ∈ T, Simple.pc "root" none ∈ r.sels) →
        ∀ p : Pos TRef, matchesWith o req c p = false) := by
  obtain ⟨F, hF, hdoc⟩ := documentN_rendersN O lay hlay html t m hw hA
  refine ⟨F, hdoc, fun p hp hm => ⟨?_, fun hns => ?_⟩, ?_⟩
  · exact prune_keep_trail_namedV O o t sheet sel block hrule c hc R T hcr hRne hTg hok hab hT F hF
      mainI rfl rfl req hreq p hp hm fuel sx
  · exact prune_keep_trail_named O o t sheet sel block hrule c hc R T hcr hRne hTg hok hns hab hT F
      hF mainI rfl rfl req hreq p hp hm fuel sx
  · rintro ⟨r, hr, hroot⟩ p
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
    have hRpos := List.length_pos_iff.mpr hRne
    exact matchesWith_root_inner o req c (R.length + j) r
      (by rw [hcr, List.getElem?_append_right (by omega)]; simpa using hj) (by omega) hroot p

end SvelteStyle.Integ
