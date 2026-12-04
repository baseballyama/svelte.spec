/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: nested rules (css.nesting.implicit,
  css.syntax.nested-rules, step 2 of sec-matchingselectors, step 1.i of
  sec-relativeselectormightapply, sec-prunestylesheet).

  A rule nested in the block of a rule with the selector list `sel`, whose complex selector `c` has
  no nesting selector, means `:is(sel) c` with the descendant combinator before `c` (CSS Nesting,
  `desugar`). For a complex selector `Pj` of `sel`, a match of `:is(Pj) c` is a match of `Pj c`, the
  concatenation of the relative selectors of `Pj` and of `c` with the descendant combinator before
  the first of `c`; with the scope requirement on each of them (the parent's and the child's
  effective selectors both have it), its relative selectors are matched by element instances.
  `prune_sound_nestQ` proves that PruneStyleSheet keeps `c` whenever `Pj c` matches an element of a
  document, with `Pj` and `c` of the extended fragment; `prune_sound_nest_integ` and
  `prune_sound_nest_named` instantiate it on the renders of `RendI` and `RendN`. The analysis
  decides `c` with MatchingSelectors, which prepends a relative selector `&` (step 2 of
  sec-matchingselectors), and RelativeSelectorMightApply of `&` at an ancestor applies the parent's
  selectors there (step 1.i): the proof joins a chain of ApplySelector for `Pj` at the ancestor with
  a chain for `c` whose base is that `&` (`ChainB`, with the analysis and the matched selectors at
  different offsets, `chainB_of_docO`).

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17RootLead

namespace SvelteStyle.Integ

open SvelteStyle

variable {O : AttrOracle} {S : List TRef}

/-- **A match gives a chain with an arbitrary base, the analysis and the matched selectors at
    different offsets** (sec-applyselector, sec-applycombinator): `chainB_of_doc` for analysis
    selectors `A` whose relative selectors from index `ga` on are those of the matched selectors
    `M` from index `gs` on. -/
theorem chainB_of_docO (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (A M : List Rel) (ga gs : Nat) (hAM : ∀ i, A[ga + i]? = M[gs + i]?)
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
      have := hAM (k + 1)
      rw [show ga + (k + 1) = ga + k + 1 by omega, show gs + (k + 1) = gs + k + 1 by omega, hr] at this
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

/-- A match of the first `k` relative selectors of `G ++ R`, with `k ≤ |G|`, is a match of the
    first `k` of `G` (sec-normative-references-css). -/
theorem mRels_append_prefix (o : Opq TRef) (req : Rel → Pos TRef → Bool) (G R : List Rel) :
    ∀ k, k ≤ G.length → ∀ p a, mRels o req (G ++ R) k p a = mRels o req G k p a := by
  intro k
  induction k with
  | zero => intro _ p a; rw [mRels_zero, mRels_zero]
  | succ k ih =>
    intro hk p a
    rw [mRels_succ, mRels_succ, List.getElem?_append_left (by omega)]
    cases G[k]? with
    | none => rfl
    | some r =>
      simp only
      congr 1
      split
      · rfl
      · congr 1
        funext q
        exact ih (by omega) q a

/-! ## The relative selector `&` that MatchingSelectors prepends -/

/-- **ApplySelector of the prepended `&` succeeds at an element to which a complex selector of the
    parent rule applies** (step 1.i of sec-relativeselectormightapply, step 2 of
    sec-matchingselectors, sec-applyselector): with `rc = sel2 :: sel :: prc`, if ApplySelector of
    MatchingSelectors of some complex selector `Pj` of `sel` is true at `a` for every fuel, then
    ApplySelector of `& R'` from index 0 to 1 is true at `a` for every fuel. -/
theorem nest_apply (P : AParams) (env : Env) (sel2 sel : List Cx) (prc : RCtx) (R' : List Rel)
    (a : TRef) (Pj : Cx) (hPj : Pj ∈ sel)
    (hP : ∀ fuel, (applySelectorP P env fuel (matchingSelectors env (sel :: prc) Pj) (sel :: prc) a
      .bwd 0 (matchingSelectors env (sel :: prc) Pj).length).1 = true) :
    ∀ fuel, (applySelectorP P env fuel (nestRel :: R') (sel2 :: sel :: prc) a .bwd 0 1).1 = true := by
  intro fuel
  cases fuel with
  | zero => rw [applySelectorP]
  | succ fuel =>
    rw [applySelectorP]
    simp only [show ¬ (1 ≤ 0) from by omega, ↓reduceIte]
    rw [show (1 : Nat) - 1 = 0 from rfl]
    simp only [show (nestRel :: R')[0]?.getD univRel = nestRel from rfl]
    have h1 : (mightApplyP P env fuel nestRel (sel2 :: sel :: prc) a .bwd).1 = true := by
      cases fuel with
      | zero => rw [mightApplyP]
      | succ fuel =>
        rw [mightApplyP]
        show (simplesApplyP P env fuel nestRel (sel2 :: sel :: prc) a .bwd [.nest]).1 = true
        cases fuel with
        | zero => rw [simplesApplyP]
        | succ fuel =>
          rw [simplesApplyP]
          simp only
          split
          · cases fuel <;> simp [simplesApplyP]
          · rename_i hneg
            exfalso; apply hneg
            rw [List.any_eq_true]
            exact ⟨_, List.mem_map_of_mem hPj, by simp [hP fuel]⟩
    rcases hma : mightApplyP P env fuel nestRel (sel2 :: sel :: prc) a .bwd with ⟨m1, k1⟩
    rw [hma] at h1; simp only at h1; subst h1
    simp only [↓reduceIte]
    have h2 : (applyCombinatorP P env fuel nestRel (nestRel :: R') 0 0 (sel2 :: sel :: prc) a
        .bwd).1 = true := by
      cases fuel <;> rw [applyCombinatorP] <;> simp [nestRel]
    rcases hac : applyCombinatorP P env fuel nestRel (nestRel :: R') 0 0 (sel2 :: sel :: prc) a
      .bwd with ⟨m2, k2⟩
    rw [hac] at h2; simp only at h2; subst h2
    rfl


/-! ## PruneStyleSheet in the block of a rule -/

/-- `rule_usedP` for rules with any rule context `rc` (sec-prunestylesheet). -/
theorem rule_usedR (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (c : Cx) (e : TRef) (hc : c ∈ sel) (he : e ∈ els)
    (hb : (applySelectorP P env fuel (matchingSelectors env (sel :: rc) c) (sel :: rc) e .bwd 0
      (matchingSelectors env (sel :: rc) c).length).1 = true) :
    ∀ l, Item.rule sel block ∈ l → c.id ∈ (pruneItemsP P env fuel els rc l).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      rw [pruneItemsP]
      simp only [Marks.used_append, List.mem_append]
      left; left
      refine foldl_used_of _ ?_ c.id c ?_ sel hc _
      · intro acc c' z hz
        apply foldl_used_mono
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · simp [Marks.used_append, hz]
      · intro acc
        refine foldl_used_of _ ?_ c.id e ?_ els he _
        · intro acc' y z' hz'
          try dsimp only
          split <;> simp [Marks.used_append, hz']
        · intro acc'
          try dsimp only
          simp [Marks.used_append, hb]
    · cases x with
      | rule sel' block' =>
        rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | «at» n pr b =>
        cases b with
        | none => rw [pruneItemsP] <;> simp_all
        | some b => rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | decl => rw [pruneItemsP] <;> simp_all

/-- What PruneStyleSheet marks as used in the block of a rule that is not a global block rule it
    marks as used in the style sheet (step 2 of sec-prunestylesheet: rules at any depth, except in
    the block of a global block rule). -/
theorem used_of_block (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx)
    (sel : List Cx) (block : List Item) (hgb : isGlobalBlockRule sel = false) (z : Nat)
    (hz : z ∈ (pruneItemsP P env fuel els (sel :: rc) block).used) :
    ∀ l, Item.rule sel block ∈ l → z ∈ (pruneItemsP P env fuel els rc l).used := by
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons x xs ih =>
    intro h
    rcases List.mem_cons.mp h with h1 | h1
    · subst h1
      rw [pruneItemsP]
      simp only [Marks.used_append, List.mem_append, hgb, Bool.false_eq_true, ↓reduceIte]
      left; right; exact hz
    · cases x with
      | rule sel' block' =>
        rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | «at» n pr b =>
        cases b with
        | none => rw [pruneItemsP] <;> simp_all
        | some b => rw [pruneItemsP]; simp only [Marks.used_append, List.mem_append]; right; exact ih h1
      | decl => rw [pruneItemsP] <;> simp_all

/-! ## Soundness for nested rules -/

/-- The relative selectors of a complex selector of a nested rule without a nesting selector, as
    CSS Nesting and step 2.a of MatchingSelectors read them: the first gets the descendant
    combinator if it has none (sec-matchingselectors, css.nesting.implicit). -/
def nestTail : List Rel → List Rel
  | [] => []
  | r :: rs => { r with comb := r.comb.orElse fun _ => some .desc } :: rs

theorem okD_comb (d : Nat) (r : Rel) (cb : Option Comb) :
    Rel.okD d { r with comb := cb } = r.okD d := rfl

/-- **Theorem (pruning is sound for nested rules; css.nesting.implicit, step 2 of
    sec-matchingselectors, step 1.i of sec-relativeselectormightapply, sec-prunestylesheet).** Let
    `sel` be the selector list of a rule at the top level of the style sheet that is not a global
    block rule, and `c` a complex selector of a rule in its block, without a nesting selector, with
    relative selectors of the extended fragment. Let `Pj` be a complex selector of `sel` of the
    extended fragment. For any analysis `P`, any document `D` whose positions satisfy `GoodI` and on
    which the search of `P` satisfies `SibHypDocQ ok` for the sides of the sibling combinators of
    `c`, and on which a match of `Pj` gives a chain of ApplySelector (`hpar`, which
    `chain_of_docI` and `chain_of_docN` provide), if `Pj c` (the meaning of `c` in CSS Nesting with
    the parent `Pj`, `nestTail`) matches an element of `D`, each of its relative selectors matched
    by an element instance, PruneStyleSheet marks `c` as used. -/
theorem prune_sound_nestQ (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRels c.rels) (hne : c.rels ≠ [])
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
    (hgood : ∀ i r, (nestTail c.rels)[i]? = some r → SideSib (nestTail c.rels) i → ∀ q,
      req r q = true → ∀ e, q.info.src = some e → ok e = true)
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
  have hcd : (r0.comb.orElse fun _ => some Comb.desc) = some .desc := by rw [hc0]; rfl
  have hc0' : ({ r0 with comb := r0.comb.orElse fun _ => some .desc } : Rel).comb = some .desc := hcd
  have hntIdx : ∀ i, 1 ≤ i → (nestTail c.rels)[i]? = c.rels[i]? := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [hnt, hcr]; rfl
  have hntLen : (nestTail c.rels).length = c.rels.length := by rw [hnt, hcr]; rfl
  have hMidx : ∀ i, (Pj.rels ++ nestTail c.rels)[Pj.rels.length + i]? = (nestTail c.rels)[i]? := by
    intro i; rw [List.getElem?_append_right (by omega)]; simp
  have hAM : ∀ i, (nestRel :: nestTail c.rels)[1 + i]? = (Pj.rels ++ nestTail c.rels)[Pj.rels.length + i]? := by
    intro i; rw [hMidx, Nat.add_comm]; rfl
  have hPpos := List.length_pos_iff.mpr hneP
  have hcpos := List.length_pos_iff.mpr hne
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
  -- the chain for `c`, with base `&`
  have hok' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length < i → (∃ d, r.okD d = true) ∧
      (r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub) := by
    intro i r h hi
    obtain ⟨j, rfl⟩ : ∃ j, i = Pj.rels.length + j := ⟨i - Pj.rels.length, by omega⟩
    rw [hMidx, hntIdx j (by omega)] at h
    have := hok j r h
    have hj : j ≠ 0 := by omega
    simp only [hj, ↓reduceIte] at this
    exact this
  have hreq' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true := by
    intro i r h _ q hq
    exact hreq r (List.mem_of_getElem? h) q hq
  have hgood' : ∀ i r, (Pj.rels ++ nestTail c.rels)[i]? = some r → Pj.rels.length ≤ i → SideSib (Pj.rels ++ nestTail c.rels) i → ∀ q, req r q = true →
      ∀ e, q.info.src = some e → ok e = true := by
    intro i r h hi hs q hq e he
    obtain ⟨j, rfl⟩ : ∃ j, i = Pj.rels.length + j := ⟨i - Pj.rels.length, by omega⟩
    rw [hMidx] at h
    have hs' : SideSib (nestTail c.rels) j := by
      unfold SideSib at hs ⊢
      rw [hMidx, show Pj.rels.length + j + 1 = Pj.rels.length + (j + 1) by omega, hMidx] at hs
      exact hs
    exact hgood j r h hs' q hq e he
  have hbase : ∀ (t' : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t', ctx⟩ p0) → t'.info.src = some e →
      mRels o req (Pj.rels ++ nestTail c.rels) (Pj.rels.length + 1) ⟨t', ctx⟩ none = true →
      ∀ fuel, (applySelectorP P (envOf sheet sx) fuel (nestRel :: nestTail c.rels) [sel2, sel] e .bwd 0 (1 + 1)).1 = true := by
    intro t' ctx e hinv he hm1
    have hg : GoodI O (elements t) t' ctx := by
      obtain ⟨p0, hp0, ha⟩ := hinv
      exact goodI_agree ctx p0.ctx t' p0.t ha.1 ha.2 (hD p0 hp0)
    rw [mRels_succ] at hm1
    have hM0 : (Pj.rels ++ nestTail c.rels)[Pj.rels.length]? = some ({ r0 with comb := r0.comb.orElse fun _ => some .desc } : Rel) := by
      rw [show Pj.rels.length = Pj.rels.length + 0 from rfl, hMidx, hnt]; rfl
    rw [hM0] at hm1
    have hPl : Pj.rels.length ≠ 0 := by omega
    simp only [Bool.and_eq_true, hPl, ↓reduceIte, List.any_eq_true] at hm1
    obtain ⟨⟨hmc, _⟩, q', hq', hmq'⟩ := hm1
    rw [hcd] at hq'
    simp only [combCands, Pos.ancestors] at hq'
    rw [mRels_append_prefix o req Pj.rels (nestTail c.rels) _ (Nat.le_refl _)] at hmq'
    have hi' : ∃ p0 ∈ treePos [] D, Agree q' p0 := by
      obtain ⟨p0, hp0, ha⟩ := hinv
      obtain ⟨q0, hq0, ha'⟩ := ancestors_agree ctx p0.ctx t' p0.t ha.2 q' hq'
      refine ⟨q0, ?_, ha'⟩
      apply mem_treePos_of_up
      rw [ancestors_up _ _ q0 hq0, treePos_up [] D p0 hp0]; rfl
    have hg' : GoodI O (elements t) q'.t q'.ctx := by
      obtain ⟨p0, hp0, ha⟩ := hi'
      exact goodI_agree q'.ctx p0.ctx q'.t p0.t ha.1 ha.2 (hD p0 hp0)
    obtain ⟨ea, hea⟩ : ∃ ea, q'.t.info.src = some ea := by
      have h := hmq'
      obtain ⟨n, hn⟩ : ∃ n, Pj.rels.length = n + 1 := ⟨Pj.rels.length - 1, by omega⟩
      rw [hn, mRels_succ] at h
      split at h
      · simp at h
      · rename_i r hr
        simp only [Bool.and_eq_true] at h
        have hb := hreq r (List.mem_append_left _ (List.mem_of_getElem? hr)) _ h.1.2
        have : q'.t.info.src.isSome = true := by
          rcases hb with hb | hb
          · exact hg'.1 hb
          · exact hb
        rcases hx : q'.t.info.src with _ | ea
        · simp [hx] at this
        · exact ⟨ea, rfl⟩
    have hch := hpar (envOf sheet sx) q'.t q'.ctx ea hi' hea
      (by rw [show Pj.rels.length = Pj.rels.length - 1 + 1 by omega] at hmq' ⊢; exact hmq')
    have happ := chain_apply P (envOf sheet sx) [sel] Pj.rels _ ea hch
    have hP : ∀ fuel, (applySelectorP P (envOf sheet sx) fuel (matchingSelectors (envOf sheet sx) [sel] Pj) [sel] ea .bwd 0
        (matchingSelectors (envOf sheet sx) [sel] Pj).length).1 = true := by
      intro fuel; rw [hmsP, show Pj.rels.length = Pj.rels.length - 1 + 1 by omega]; exact happ fuel
    have hnest := nest_apply P (envOf sheet sx) sel2 sel [] (nestTail c.rels) ea Pj hPj hP
    have hmem : ea ∈ ancestorElements e.ctx false := by
      rw [hg.2.2 e he]; exact ancOf_mem ctx t' q' hq' ea hea
    have hma := mightApplyP_sound P hT o (envOf sheet sx) [sel2, sel] e ⟨t', ctx⟩ he hg.2.1 d0 ({ r0 with comb := r0.comb.orElse fun _ => some .desc } : Rel) hd0 hmc
    have hA1 : (nestRel :: nestTail c.rels)[0 + 1]? = some ({ r0 with comb := r0.comb.orElse fun _ => some .desc } : Rel) := by rw [hnt]; rfl
    exact chainB_apply P (envOf sheet sx) [sel2, sel] (nestRel :: nestTail c.rels) 1 e
      (ChainB.desc hA1 hc0' hmem hma (ChainB.base hnest))
  -- the match
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  have hlenM : (Pj.rels ++ nestTail c.rels).length = Pj.rels.length + (c.rels.length - 1) + 1 := by
    rw [List.length_append, hntLen]; omega
  have hm' : mRels o req (Pj.rels ++ nestTail c.rels) (Pj.rels.length + (c.rels.length - 1) + 1) ⟨pt, pctx⟩ none = true := by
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
  have hch := chainB_of_docO P hT o (envOf sheet sx) [sel2, sel] (nestRel :: nestTail c.rels) (Pj.rels ++ nestTail c.rels) 1 Pj.rels.length hAM hok' req hreq' ok
    hgood' D hD hsib hbase (c.rels.length - 1) pt pctx e ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he
    hm'
  have happ := chainB_apply P (envOf sheet sx) [sel2, sel] (nestRel :: nestTail c.rels) _ e hch
  have hAlen : (nestRel :: nestTail c.rels).length = 1 + (c.rels.length - 1) + 1 := by
    rw [List.length_cons, hntLen]; omega
  have hb : (applySelectorP P (envOf sheet sx) fuel (matchingSelectors (envOf sheet sx) (sel2 :: [sel]) c) (sel2 :: [sel]) e .bwd 0
      (matchingSelectors (envOf sheet sx) (sel2 :: [sel]) c).length).1 = true := by
    rw [hmsC, hAlen]; exact happ fuel
  have hin := rule_usedR P (envOf sheet sx) fuel (elements t) [sel] sel2 block2 c e hc hmem hb block hrule2
  unfold pruneP
  exact used_of_block P (envOf sheet sx) fuel (elements t) [] sel block hgb c.id hin sheet hrule

/-- `OkRels` gives the fragment condition of `prune_sound_nestQ` on the parent's selector. -/
theorem okD_of_okRels (rels : List Rel) (h : OkRels rels) : ∀ r ∈ rels, ∃ d, r.okD d = true := by
  intro r hr
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
  exact (h i r hi).1

/-- **Theorem (pruning is sound for nested rules on every render of `RendI`;
    css.nesting.implicit, step 2 of sec-matchingselectors, sec-prunestylesheet).** For the analysis
    as specified (`pruneSlot`): if `Pj c`, with `Pj` a complex selector of the top-level rule that
    is not a global block rule and `c` a complex selector without `&` of a rule in its block, both
    of the extended fragment, matches an element of a render of `RendI` placed in a document whose
    other nodes are not elements, each relative selector matched by an element instance, then `c`
    is kept. -/
theorem prune_sound_nest_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRels c.rels) (hne : c.rels ≠ [])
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
  refine prune_sound_nestQ slotP O o t sheet sel block hrule hgb sel2 block2 hrule2 c hc hok hne hnn
    Pj hPj hneP hab habP (okD_of_okRels _ hokP) hT (.mk top F) hD (fun _ => true)
    (sibHypDocQ_of_doc _ hsI) req hreq (fun _ _ _ _ _ _ _ _ => rfl) ?_ p hp hm fuel sx
  intro env t' ctx e hinv he hmP
  have hl : Pj.rels.length = Pj.rels.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hneP; omega
  rw [hl] at hmP
  exact chain_of_docI slotP hT o env [sel] Pj.rels hokP req
    (fun r hr => hreq r (List.mem_append_left _ hr)) (.mk top F) hD (fun _ => hsI) _ t' ctx e hinv he hmP

/-- **Theorem (the same on every render of `RendN`; legacy.slot.named).** With named slots placed
    anywhere in the markup of components: no relative selector of `Pj` or of `c` on a side of `+`
    or `~` is matched by the instance of an element with a `slot` attribute in the children of a
    component. -/
theorem prune_sound_nest_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (hgb : isGlobalBlockRule sel = false)
    (sel2 : List Cx) (block2 : List Item) (hrule2 : Item.rule sel2 block2 ∈ block)
    (c : Cx) (hc : c ∈ sel2) (hok : OkRels c.rels) (hne : c.rels ≠ [])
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
    (hgoodP : ∀ i r, Pj.rels[i]? = some r → SideSib Pj.rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (hgood : ∀ i r, (nestTail c.rels)[i]? = some r → SideSib (nestTail c.rels) i → ∀ q,
      req r q = true → ∀ e, q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F))
    (hm : matchesWith o req ⟨c.id, Pj.rels ++ nestTail c.rels⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  have hD := goodI_of_rendersN O t F hF top htop htopb
  have hsN := sibHypDoc_named O t F hF top htop
  refine prune_sound_nestQ slotP O o t sheet sel block hrule hgb sel2 block2 hrule2 c hc hok hne hnn
    Pj hPj hneP hab habP (okD_of_okRels _ hokP) hT (.mk top F) hD notPassed
    (sibHypDocQ_of_named hsN) req hreq
    (fun i r h hs q hq e he => by simp [notPassed, hgood i r h hs q hq e he]) ?_ p hp hm fuel sx
  intro env t' ctx e hinv he hmP
  have hl : Pj.rels.length = Pj.rels.length - 1 + 1 := by
    have := List.length_pos_iff.mpr hneP; omega
  rw [hl] at hmP
  exact chain_of_docN slotP hT o env [sel] Pj.rels hokP req
    (fun r hr => hreq r (List.mem_append_left _ hr)) hgoodP (.mk top F) hD (fun _ => hsN) _ t' ctx e
    hinv he hmP

end SvelteStyle.Integ
