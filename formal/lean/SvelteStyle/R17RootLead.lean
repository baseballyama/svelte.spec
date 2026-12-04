/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: `:root` at the start of a complex
  selector followed by `>`, `+` or `~` (css.global.root, sec-isgloballikerelativeselector,
  step 3.d and step 4.d of sec-applycombinator).

  - `:root > R` (`prune_sound_rootChildQ`, `prune_sound_rootChild_integ`,
    `prune_sound_rootChild_named`): pruning is sound for complex selectors made of leading global
    or global-like relative selectors, the last of which has a bare `:root`, followed by `>` and
    relative selectors of the extended fragment. A match puts the element matched after `>` at the
    top of the document, below the document element, which is not an element instance; by
    `GoodI` its source has no element ancestor, so AncestorElements with adjacentOnly is empty
    and step 3.d of ApplyCombinator answers true (EveryIsGlobal). The proof uses a chain of
    ApplySelector with an arbitrary base (`ChainB`), built from a match of the whole selector
    (`chainB_of_doc`).
  - `:root <cb> X` with one compound selector `X` of type, id, class and attribute selectors,
    An+B, percentages, pseudo-elements and pseudo-classes without arguments (`flatSimple`)
    (`prune_rootPair_marks`, `prune_rootPair_used`): the marks of PruneStyleSheet are exactly
    known, for every sibling search `P.sib`, so in particular for the analysis as specified.
    `:root X` is kept iff some element might match `X`; `:root > X`, `:root + X` and `:root ~ X`
    are kept iff some element without an element parent might match `X` (step 3.d and step 4.d
    of sec-applycombinator); the scoped elements are exactly those elements, and the only scoped
    relative selector is `X`. `:root + X` and `:root ~ X` match no element (`matchesWith_root_sib`),
    `:root > X` matches only children of the document element.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17Root
import SvelteStyle.R17Global

namespace SvelteStyle.Integ

open SvelteStyle

variable {O : AttrOracle} {S : List TRef}

/-! ## Chains of ApplySelector with an arbitrary base -/

/-- A chain of ApplySelector (sec-applyselector, sec-applycombinator) whose base is any index `k`
    at which ApplySelector of the first `k + 1` relative selectors is true for every fuel, and
    whose steps are those of `ChainG`. -/
inductive ChainB (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) : Nat → TRef → Prop where
  | base {k : Nat} {e : TRef} :
      (∀ fuel, (applySelectorP P env fuel A rc e .bwd 0 (k + 1)).1 = true) → ChainB P env rc A k e
  | desc {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .desc →
      e' ∈ ancestorElements e.ctx false →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainB P env rc A k e' →
      ChainB P env rc A (k + 1) e
  | child {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .child →
      e' ∈ ancestorElements e.ctx true →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainB P env rc A k e' →
      ChainB P env rc A (k + 1) e
  | sib {k : Nat} {e e' : TRef} {r : Rel} {b : Bool} : A[k + 1]? = some r →
      (r.comb = some .next ∨ r.comb = some .sub) →
      (Sib.el e', b) ∈ P.sib .bwd (r.comb == some Comb.next) e.ctx →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainB P env rc A k e' →
      ChainB P env rc A (k + 1) e

/-- **ApplySelector succeeds along a chain with an arbitrary base** (sec-applyselector,
    sec-applycombinator). -/
theorem chainB_apply (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) :
    ∀ k e, ChainB P env rc A k e → ∀ fuel, (applySelectorP P env fuel A rc e .bwd 0 (k + 1)).1 = true := by
  intro k e h
  induction h with
  | base hb => exact hb
  | @desc k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.desc == some Comb.child) = false from rfl]; exact hanc)
            | (rw [show (Comb.desc == Comb.child) = false from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @child k e e' r hr hc hanc hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          simp only [hc]
          simp only [Bool.or_eq_true]
          left
          exact marks_any _ _ e' (by
            first
            | (rw [show (some Comb.child == some Comb.child) = true from rfl]; exact hanc)
            | (rw [show (Comb.child == Comb.child) = true from rfl]; exact hanc)
            | simpa using hanc) (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
  | @sib k e e' r b hr hc hs hm _ ih =>
    intro fuel
    cases fuel with
    | zero => rw [applySelectorP]
    | succ fuel =>
      rw [applySelectorP]
      simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
        Option.getD_some]
      have h1 := hm fuel
      rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
      rw [hma] at h1; simp only at h1; subst h1
      simp only [↓reduceIte]
      have h2 : (applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          rcases hc with hc | hc <;> rw [hc] at hs <;> simp only [hc] <;>
            simp only [Bool.or_eq_true] <;> left <;>
            exact marks_any _ _ (Sib.el e', b) hs (ih fuel)
      rcases hac : applyCombinatorP P env fuel r A 0 (k + 1) rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl

/-- **A match of a whole complex selector gives a chain with an arbitrary base**
    (sec-applyselector, sec-applycombinator): if every match of the first `g + 1` relative
    selectors at an element instance makes ApplySelector true there (`hbase`), a match of the
    first `g + d + 1` relative selectors gives a chain from index `g + d` down to that base. The
    relative selectors after index `g` are of the extended fragment, and the search satisfies
    `SibHypDocQ ok` for the elements on the sides of their sibling combinators. -/
theorem chainB_of_doc (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (g : Nat)
    (hok : ∀ i r, rels[i]? = some r → g < i → (∃ d, r.okD d = true) ∧
      (r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub))
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ i r, rels[i]? = some r → g ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (ok : TRef → Bool)
    (hgood : ∀ i r, rels[i]? = some r → g ≤ i → SideSib rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → ok e = true)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hsib : SibHypDocQ ok P D)
    (hbase : ∀ (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req rels (g + 1) ⟨t, ctx⟩ none = true →
      ∀ fuel, (applySelectorP P env fuel rels rc e .bwd 0 (g + 1)).1 = true) :
    ∀ d (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req rels (g + d + 1) ⟨t, ctx⟩ none = true → ChainB P env rc rels (g + d) e := by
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
    rw [show g + (k + 1) + 1 = (g + k + 1) + 1 by omega, mRels_succ] at hm
    rw [show g + (k + 1) = (g + k) + 1 by omega]
    cases hr : rels[g + k + 1]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
    rw [hr] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, hreqr⟩, q', hq', hmq'⟩ := hm
    obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (g + k + 1) r hr (by omega)
    have hma := mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hmc
    have hprev : ∃ r', rels[g + k]? = some r' ∧ req r' q' = true := by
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
      have hb := hreq (g + k) r' hr' (by omega) q' hq'r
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
      exact ChainB.desc hr hc hmem hma (ih q'.t q'.ctx e' hi' he' hmq')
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
      exact ChainB.child hr hc hcand hma (ih q'.t q'.ctx e' hi' he' hmq')
    all_goals
      obtain ⟨c', hc', hcn⟩ : ∃ c', r.comb = some c' ∧ (c' = Comb.next ∨ c' = Comb.sub) :=
        ⟨_, hc, by simp⟩
      have hside : r.comb = some .next ∨ r.comb = some .sub := by
        rcases hcn with rfl | rfl
        · exact Or.inl hc'
        · exact Or.inr hc'
      have hge : ok e = true :=
        hgood (g + k + 1) r hr (by omega) (Or.inl ⟨r, hr, hside⟩) _ hreqr e he
      obtain ⟨p0, hp0, ha⟩ := hinv
      rw [hc'] at hq'
      obtain ⟨⟨q0, hq0, hqt⟩, q1, hq1, ha1⟩ := sib_agree D t ctx p0 hp0 ha c' hcn q' hq'
      have hi' : ∃ p0 ∈ treePos [] D, Agree ⟨q'.t, q'.ctx⟩ p0 := ⟨q1, hq1, ha1⟩
      have hg' : GoodI O S q'.t q'.ctx := goodOf q'.t q'.ctx hi'
      obtain ⟨e', he'⟩ := hsrcOf hg'
      have hge' : ok e' = true := by
        obtain ⟨r', hr', hq'r⟩ := hprev
        exact hgood (g + k) r' hr' (by omega) (Or.inr ⟨r, hr, hside⟩) q' hq'r e' he'
      have he0 : p0.info.src = some e := by
        simp only [Pos.info]; rw [← ha.1]; exact he
      obtain ⟨b, hb⟩ := hsib p0 hp0 e he0 hge c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he') hge'
      exact ChainB.sib hr (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')

/-! ## `:root > R` -/

/-- The parent of a position of `D` whose only level is `f` is the document element of `D`
    (sec-normative-references-dom). -/
theorem frame_top_info (D : Tree TRef) (p0 : Pos TRef) (hp0 : p0 ∈ treePos [] D) (f0 : Frame TRef)
    (h : p0.ctx = [f0]) : f0.i = D.info := by
  have hu := treePos_up [] D p0 hp0
  rw [h] at hu
  simp only [upTree, Frame.parentTree] at hu
  rw [← hu]; rfl

/-- **An element whose parent is the document element of a document whose document element is
    not an element instance has no element parent in the template** (sec-css-analysis-template,
    sec-ancestorelements): AncestorElements of its source, with or without adjacentOnly, is
    empty. -/
theorem ancestorElements_top (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hDroot : D.info.src = none) (t : Tree TRef) (f : Frame TRef) (e : TRef)
    (hinv : ∃ p0 ∈ treePos [] D, Agree ⟨t, [f]⟩ p0) (he : t.info.src = some e) :
    ancestorElements e.ctx false = [] ∧ ancestorElements e.ctx true = [] := by
  obtain ⟨p0, hp0, ha⟩ := hinv
  have hg : GoodI O S t [f] := goodI_agree [f] p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  have hctx : ∃ f0, p0.ctx = [f0] ∧ f.i = f0.i := by
    rcases hc : p0.ctx with _ | ⟨f0, r0⟩
    · have := ha.2; rw [hc] at this; exact this.elim
    · have := ha.2; rw [hc] at this
      rcases r0 with _ | ⟨_, _⟩
      · exact ⟨f0, rfl, this.1⟩
      · exact this.2.2.elim
  obtain ⟨f0, hc, hfi⟩ := hctx
  have htop : f.i.src = none := by rw [hfi, frame_top_info D p0 hp0 f0 hc]; exact hDroot
  have h1 : ancestorElements e.ctx false = [] := by
    rw [hg.2.2 e he]; simp [ancOf, htop]
  exact ⟨h1, by rw [ancestorElements_adj, h1]; rfl⟩

/-- The leading relative selectors of `prune_sound_rootChildQ`: the first `g` relative selectors
    of `rels` are global or global-like, the last of them has a bare `:root`, and the relative
    selector at index `g` is of the extended fragment with the child combinator
    (sec-isgloballikerelativeselector, css.global.root). -/
def RootChildAt (rels : List Rel) (g : Nat) : Prop :=
  (∀ i, i < g → ∃ r, rels[i]? = some r ∧ leadGlobal r = true) ∧
  (∃ g' r0, g = g' + 1 ∧ rels[g']? = some r0 ∧ Simple.pc "root" none ∈ r0.sels) ∧
  (∃ r d, rels[g]? = some r ∧ r.okD d = true ∧ r.comb = some .child)

/-- **The base of a chain for `:root > R`** (sec-applyselector, step 3.d of sec-applycombinator,
    sec-everyisglobal): a match of the first `g + 1` relative selectors makes ApplySelector true at
    the element matched by the one at index `g`. -/
theorem rootChild_base (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (g : Nat) (hrc : RootChildAt rels g)
    (req : Rel → Pos TRef → Bool) (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hDroot : D.info.src = none) :
    ∀ (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req rels (g + 1) ⟨t, ctx⟩ none = true →
      ∀ fuel, (applySelectorP P env fuel rels rc e .bwd 0 (g + 1)).1 = true := by
  obtain ⟨hG, ⟨g', r0, rfl, hr0, hroot⟩, ⟨r, d, hr, hd, hc⟩⟩ := hrc
  intro t ctx e hinv he hm
  rw [mRels_succ, hr] at hm
  simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
  obtain ⟨⟨hmc, _⟩, q', hq', hmq'⟩ := hm
  rw [hc] at hq'
  simp only [combCands, Pos.ancestors] at hq'
  -- the element matched by `:root` is the document element: `ctx` has one level
  have hq'root : q'.ctx = [] := by
    rw [mRels_succ, hr0] at hmq'
    simp only [Bool.and_eq_true] at hmq'
    exact mCmp_root hmq'.1.1 hroot
  obtain ⟨f, hf⟩ : ∃ f, ctx = [f] := by
    rcases ctx with _ | ⟨f, rest⟩
    · simp [ancestorsAux] at hq'
    · simp only [ancestorsAux, List.take_succ_cons, List.take_zero, List.mem_singleton] at hq'
      subst hq'
      simp only at hq'root
      subst hq'root
      exact ⟨f, rfl⟩
  subst hf
  have hg : GoodI O S t [f] := by
    obtain ⟨p0, hp0, ha⟩ := hinv
    exact goodI_agree [f] p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  have hanc := (ancestorElements_top D hD hDroot t f e hinv he).2
  have hma := mightApplyP_sound P hS o env rc e ⟨t, [f]⟩ he hg.2.1 d r hd hmc
  intro fuel
  cases fuel with
  | zero => rw [applySelectorP]
  | succ fuel =>
    rw [applySelectorP]
    simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hr,
      Option.getD_some]
    have h1 := hma fuel
    rcases hmaf : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
    rw [hmaf] at h1; simp only at h1; subst h1
    simp only [↓reduceIte]
    have h2 : (applyCombinatorP P env fuel r rels 0 (g' + 1) rc e .bwd).1 = true := by
      cases fuel with
      | zero => rw [applyCombinatorP]
      | succ fuel =>
        rw [applyCombinatorP]
        simp only [hc]
        simp only [Bool.or_eq_true]
        right
        have hev := everyIsGlobal_lead env fuel rels (g' + 1) rc hG
        simp only [hev, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true]
        exact ⟨rfl, Or.inr (by rw [show (some Comb.child == some Comb.child) = true from rfl, hanc]; rfl)⟩
    rcases hac : applyCombinatorP P env fuel r rels 0 (g' + 1) rc e .bwd with ⟨m2, k2⟩
    rw [hac] at h2; simp only at h2; subst h2
    rfl

/-- The relative selectors after the leading ones: of the extended fragment, the first with the
    child combinator, the others with a descendant, child, next-sibling or subsequent-sibling
    combinator (sec-style-sheet-abstract-syntax). -/
def OkChildRest (R : List Rel) : Prop :=
  ∀ i r, R[i]? = some r → (∃ d, r.okD d = true) ∧
    (if i = 0 then r.comb = some .child
     else r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub)

/-- **Pruning keeps `:root > R` when it matches** (sec-prunestylesheet, step 3.d of
    sec-applycombinator, sec-everyisglobal, css.global.root), for any analysis `P` and any
    document `D` whose document element is not an element instance, whose positions satisfy
    `GoodI`, and on which the search of `P` satisfies `SibHypDocQ ok`: if `G ++ R` matches an
    element of `D`, where `G` are global or global-like relative selectors the last of which has a
    bare `:root`, and `R` are relative selectors of the extended fragment the first of which has
    the child combinator, with each relative selector of `R` matched by an element instance, then
    PruneStyleSheet marks `G ++ R` as used. -/
theorem prune_sound_rootChildQ (P : AParams) (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R)
    (hG : ∀ r ∈ G, leadGlobal r = true)
    (hGroot : ∃ r0, G.getLast? = some r0 ∧ Simple.pc "root" none ∈ r0.sels)
    (hR : OkChildRest R) (hRne : R ≠ [])
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG P.pav O (elements t))
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O (elements t) p.t p.ctx)
    (hDroot : D.info.src = none)
    (ok : TRef → Bool) (hsib : SibHypDocQ ok P D)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, R[i]? = some r → SideSib R i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → ok e = true)
    (p : Pos TRef) (hp : p ∈ treePos [] D) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneP P sheet t fuel sx).used := by
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  have hRpos := List.length_pos_iff.mpr hRne
  have hidx : ∀ i, c.rels[G.length + i]? = R[i]? := by
    intro i; rw [hcr, List.getElem?_append_right (by omega)]; simp
  have hlen : c.rels.length = G.length + (R.length - 1) + 1 := by
    rw [hcr, List.length_append]; omega
  obtain ⟨r0, hlast, hroot⟩ := hGroot
  have hGne : G ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  have hGpos := List.length_pos_iff.mpr hGne
  have hGi : ∀ i, i < G.length → ∃ r, c.rels[i]? = some r ∧ leadGlobal r = true := by
    intro i hi
    refine ⟨G[i], ?_, hG _ (List.getElem_mem hi)⟩
    rw [hcr, List.getElem?_append_left hi]
    simp [hi]
  have hrcA : RootChildAt c.rels G.length := by
    refine ⟨hGi, ⟨G.length - 1, r0, by omega, ?_, hroot⟩, ?_⟩
    · rw [hcr, List.getElem?_append_left (by omega)]
      rw [List.getLast?_eq_getElem?] at hlast; exact hlast
    · obtain ⟨⟨d, hd⟩, hcomb⟩ := hR 0 R[0] (by simp [hRpos])
      simp only [↓reduceIte] at hcomb
      exact ⟨R[0], d, by rw [← Nat.add_zero G.length, hidx]; simp [hRpos], hd, hcomb⟩
  have hok' : ∀ i r, c.rels[i]? = some r → G.length < i → (∃ d, r.okD d = true) ∧
      (r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub) := by
    intro i r h hi
    obtain ⟨j, rfl⟩ : ∃ j, i = G.length + j := ⟨i - G.length, by omega⟩
    rw [hidx] at h
    obtain ⟨hd, hcomb⟩ := hR j r h
    have hj : j ≠ 0 := by omega
    simp only [hj, ↓reduceIte] at hcomb
    exact ⟨hd, hcomb⟩
  have hreq' : ∀ i r, c.rels[i]? = some r → G.length ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true := by
    intro i r h hi q hq
    obtain ⟨j, rfl⟩ : ∃ j, i = G.length + j := ⟨i - G.length, by omega⟩
    rw [hidx] at h
    exact hreq r (List.mem_of_getElem? h) q hq
  have hgood' : ∀ i r, c.rels[i]? = some r → G.length ≤ i → SideSib c.rels i → ∀ q,
      req r q = true → ∀ e, q.info.src = some e → ok e = true := by
    intro i r h hi hs q hq e he
    obtain ⟨j, rfl⟩ : ∃ j, i = G.length + j := ⟨i - G.length, by omega⟩
    rw [hidx] at h
    have hs' : SideSib R j := by
      unfold SideSib at hs ⊢
      rw [hidx, show G.length + j + 1 = G.length + (j + 1) by omega, hidx] at hs
      exact hs
    exact hgood j r h hs' q hq e he
  have hm' : mRels o req c.rels (G.length + (R.length - 1) + 1) ⟨pt, pctx⟩ none = true := by
    rw [← hlen]; exact hm
  have hsrc : ∃ e, pt.info.src = some e := by
    have h := hm'
    rw [mRels_succ] at h
    split at h
    · simp at h
    · rename_i r hr
      simp only [Bool.and_eq_true] at h
      have hb := hreq' _ r hr (by omega) _ h.1.2
      have : pt.info.src.isSome = true := by
        rcases hb with hb | hb
        · exact hg.1 hb
        · exact hb
      rcases hx : pt.info.src with _ | e
      · simp [hx] at this
      · exact ⟨e, rfl⟩
  obtain ⟨e, he⟩ := hsrc
  have hmem := (hg.2.1 e he).1
  have hch := chainB_of_doc P hT o (envOf sheet sx) [sel] c.rels G.length hok' req hreq' ok
    hgood' D hD hsib
    (rootChild_base P hT o (envOf sheet sx) [sel] c.rels G.length hrcA req D hD hDroot)
    (R.length - 1) pt pctx e ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm'
  have happ := chainB_apply P (envOf sheet sx) [sel] c.rels _ e hch
  have hRok : ∀ r ∈ R, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    exact (hR i r hi).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_lead (envOf sheet sx) c G R hcr hRne hG hRok hab]
  unfold pruneP
  exact rule_usedP P (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hlen]; exact happ fuel) sheet hrule

/-- **Theorem (pruning is sound for `:root > R` on every render of `RendI`; sec-prunestylesheet,
    step 3.d of sec-applycombinator, sec-everyisglobal, css.global.root).** Let `c` be a complex
    selector of a rule at the top level of the style sheet made of relative selectors `G`, each
    global or global-like, the last of which has a bare `:root` (`:root > p`, `:root:not(.x) > p`,
    `:global(.y) :root > p`), followed by relative selectors `R` of the extended fragment, the
    first of which has the child combinator. For every template and every render of `RendI`
    placed as the children of the document element `top`, which is not an element instance, if
    `c` matches an element of the document with each relative selector of `R` matched by an
    element instance, the analysis as specified keeps `c`, for every fuel and with or without
    `staticUsed`. -/
theorem prune_sound_rootChild_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R)
    (hG : ∀ r ∈ G, leadGlobal r = true)
    (hGroot : ∃ r0, G.getLast? = some r0 ∧ Simple.pc "root" none ∈ r0.sels)
    (hR : OkChildRest R) (hRne : R ≠ [])
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_rootChildQ slotP O o t sheet sel block hrule c hc G R hcr hG hGroot hR hRne hab hT
    (.mk top F) (goodI_of_rendersI O t F hF top htop htopb) htop (fun _ => true)
    (sibHypDocQ_of_doc _ (sibHypDoc_integ O t F hF top htop)) req hreq
    (fun _ _ _ _ _ _ _ _ => rfl) p hp hm fuel sx

/-- **Theorem (the same on every render of `RendN`; legacy.slot.named).** With named slots placed
    anywhere in the markup of components, under the hypothesis of `prune_sound_named` on `R`: no
    relative selector of `R` on a side of `+` or `~` is matched by the instance of an element with
    a `slot` attribute in the children of a component. -/
theorem prune_sound_rootChild_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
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
    (hgood : ∀ i r, R[i]? = some r → SideSib R i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_rootChildQ slotP O o t sheet sel block hrule c hc G R hcr hG hGroot hR hRne hab hT
    (.mk top F) (goodI_of_rendersN O t F hF top htop htopb) htop notPassed
    (sibHypDocQ_of_named (sibHypDoc_named O t F hF top htop)) req hreq
    (fun i r h hs q hq e he => by simp [notPassed, hgood i r h hs q hq e he]) p hp hm fuel sx

end SvelteStyle.Integ

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## `:root <cb> X`: the exact marks -/

/-- The simple selectors of a compound `X` of `prune_rootPair_marks`: type, id, class and
    attribute selectors, An+B, percentages, pseudo-elements other than the view-transition ones,
    and pseudo-classes without arguments other than `:global`, `:root` and `:host`
    (sec-style-sheet-abstract-syntax). -/
def flatSimple : Simple → Bool
  | .type .. => true
  | .id _ => true
  | .cls _ => true
  | .attr .. => true
  | .nth _ => true
  | .pct _ => true
  | .pe n _ => !viewTransitionNames.contains n
  | .pc n none => n != "global" && n != "root" && n != "host"
  | _ => false

/-- What step 1 of RelativeSelectorMightApply decides for one simple selector of `flatSimple`
    (steps 1.b, 1.c, 1.d, 1.e, 1.f, 1.g and 1.h of sec-relativeselectormightapply), with the
    PossibleAttributeValues `pav`. -/
def flatMight (pav : Bool → List Chunk → Option (List String)) (e : TRef) : Simple → Bool
  | .type n _ => n == "*" || e.isDyn || e.tagIs n
  | .id n => ammP pav "id" (some n) (some .eq) false e.node.attrs
  | .cls n => ammP pav "class" (some n) (some .incl) false e.node.attrs
  | .attr name m v flags =>
    ((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") ||
      ammP pav name v m (htmlAttrCi name flags) e.node.attrs
  | _ => true

theorem mEls_app (a b : Marks) : (a ++ b).els = a.els ++ b.els := rfl
theorem mRels_app (a b : Marks) : (a ++ b).rels = a.rels ++ b.rels := rfl
theorem mUsed_app (a b : Marks) : (a ++ b).used = a.used ++ b.used := rfl
theorem mEls_empty : ({} : Marks).els = [] := rfl
theorem mRels_empty : ({} : Marks).rels = [] := rfl
theorem mUsed_empty : ({} : Marks).used = [] := rfl
theorem mEls_empty' : Marks.empty.els = [] := rfl
theorem mRels_empty' : Marks.empty.rels = [] := rfl
theorem mUsed_empty' : Marks.empty.used = [] := rfl

/-- Step 1 of RelativeSelectorMightApply on a compound of `flatSimple`, with enough fuel: its
    answer is `flatMight` of every simple selector, without marks
    (sec-relativeselectormightapply). -/
theorem simplesApplyP_flat (P : AParams) (env : Env) (r : Rel) (rc : RCtx) (e : TRef) (dir : Dir) :
    ∀ (ss : List Simple), (∀ s ∈ ss, flatSimple s = true) → ∀ fuel, ss.length ≤ fuel →
      (simplesApplyP P env fuel r rc e dir ss).1 = ss.all (flatMight P.pav e) ∧
      (simplesApplyP P env fuel r rc e dir ss).2.els = [] ∧
      (simplesApplyP P env fuel r rc e dir ss).2.rels = [] ∧
      (simplesApplyP P env fuel r rc e dir ss).2.used = [] := by
  intro ss
  induction ss with
  | nil =>
    intro _ fuel _
    cases fuel <;> simp [simplesApplyP] <;> rfl
  | cons s ss ih =>
    intro hf fuel hl
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hl; omega⟩
    have hs : flatSimple s = true := hf s (by simp)
    have ih' := ih (fun x hx => hf x (by simp [hx])) f (by simp at hl; omega)
    obtain ⟨h1, h2, h3, h4⟩ := ih'
    cases s with
    | type n ns =>
      by_cases hm : (n == "*" || e.isDyn || e.tagIs n) = true
      · simp only [simplesApplyP, hm, ↓reduceIte, List.all_cons, flatMight, Bool.true_and]
        exact ⟨h1, by simp [mEls_app, h2],
          by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
      · simp only [Bool.not_eq_true] at hm
        simp only [simplesApplyP, hm, List.all_cons, flatMight, Bool.false_and]
        simp
    | id n =>
      by_cases hm : ammP P.pav "id" (some n) (some .eq) false e.node.attrs = true
      · simp only [simplesApplyP, hm, ↓reduceIte, List.all_cons, flatMight, Bool.true_and]
        exact ⟨h1, by simp [mEls_app, h2],
          by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
      · simp only [Bool.not_eq_true] at hm
        simp only [simplesApplyP, hm, List.all_cons, flatMight, Bool.false_and]
        simp
    | cls n =>
      by_cases hm : ammP P.pav "class" (some n) (some .incl) false e.node.attrs = true
      · simp only [simplesApplyP, hm, ↓reduceIte, List.all_cons, flatMight, Bool.true_and]
        exact ⟨h1, by simp [mEls_app, h2],
          by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
      · simp only [Bool.not_eq_true] at hm
        simp only [simplesApplyP, hm, List.all_cons, flatMight, Bool.false_and]
        simp
    | attr name m v flags =>
      by_cases hm : (((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") ||
          ammP P.pav name v m (htmlAttrCi name flags) e.node.attrs) = true
      · simp only [List.all_cons, flatMight, hm, Bool.true_and]
        rcases Bool.or_eq_true _ _ ▸ hm with ho | ha
        · simp only [simplesApplyP, ho, ↓reduceIte]
          exact ⟨h1, by simp [mEls_app, h2],
            by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
        · by_cases ho : ((e.tagIs "details" || e.tagIs "dialog") && ciEq name "open") = true
          · simp only [simplesApplyP, ho, ↓reduceIte]
            exact ⟨h1, by simp [mEls_app, h2],
              by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
          · simp only [Bool.not_eq_true] at ho
            simp only [simplesApplyP, ho, ha, Bool.false_eq_true, ↓reduceIte]
            exact ⟨h1, by simp [mEls_app, h2],
              by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
      · simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hm
        simp only [simplesApplyP, hm.1, hm.2, List.all_cons, flatMight, Bool.false_and,
          Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        simp
    | nth x =>
      simp only [simplesApplyP, List.all_cons, flatMight, Bool.true_and]
      exact ⟨h1, by simp [mEls_app, h2],
        by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
    | pct x =>
      simp only [simplesApplyP, List.all_cons, flatMight, Bool.true_and]
      exact ⟨h1, by simp [mEls_app, h2],
        by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
    | pe n a =>
      simp only [simplesApplyP, List.all_cons, flatMight, Bool.true_and]
      exact ⟨h1, by simp [mEls_app, h2],
        by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
    | pc n a =>
      cases a with
      | some a => simp [flatSimple] at hs
      | none =>
        simp only [flatSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
        obtain ⟨⟨hg, hr⟩, hh⟩ := hs
        have hhr : (n == "host" || n == "root") = false := by simp [hh, hr]
        have hg' : (n == "global") = false := by simp [hg]
        simp only [simplesApplyP, hhr, hg', Bool.false_eq_true, ↓reduceIte, List.all_cons,
          flatMight, Bool.true_and]
        split <;> (try split) <;>
          exact ⟨h1, by simp [mEls_app, h2],
            by simp [mRels_app, h3], by simp [mUsed_app, h4]⟩
    | nest => simp [flatSimple] at hs
    | scope => simp [flatSimple] at hs


/-- A relative selector of `flatSimple` is not global, not global-like by itself, does not start
    a global block and is not marked as an outer `:global` (sec-isglobalrelativeselector,
    sec-isgloballikerelativeselector, sec-global-blocks, step 4.a of sec-applyselector). -/
theorem flat_not_global (r : Rel) (h : ∀ s ∈ r.sels, flatSimple s = true) :
    r.isGlobal = false ∧ r.globalLikeOwn = false ∧ r.startsBlock = false ∧
      r.isOuterGlobal = false := by
  have hroot : r.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro s hs
    have := h s hs
    cases s with
    | pc n a => cases a <;> simp_all [flatSimple, Simple.isPC]
    | _ => simp [Simple.isPC]
  rcases r with ⟨id, comb, sels⟩
  cases sels with
  | nil => simp [Rel.isGlobal, selsGlobal, Rel.globalLikeOwn, Rel.startsBlock, Rel.isOuterGlobal]
  | cons s ss =>
    have hs := h s (by simp)
    simp only at hroot
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [Rel.isGlobal]
      cases s with
      | pc n a =>
        cases a with
        | some _ => simp [flatSimple] at hs
        | none =>
          simp only [flatSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
          unfold selsGlobal
          split
          all_goals first | rfl | (rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hs.1.1)
      | _ => rfl
    · simp only [Rel.globalLikeOwn, hroot, Bool.false_and, Bool.or_false]
      cases s with
      | pc n a =>
        cases a with
        | some _ => simp [flatSimple] at hs
        | none =>
          simp only [flatSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
          simp [hs.2]
      | pe n a =>
        simp only [flatSimple, Bool.not_eq_eq_eq_not, Bool.not_true] at hs
        simp only [hs, Bool.and_false]
      | _ => simp
    · simp only [Rel.startsBlock]
      cases s with
      | pc n a =>
        cases a with
        | some _ => simp [flatSimple] at hs
        | none =>
          simp only [flatSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
          simp only [Simple.isBareGlobal]
          split
          · rename_i heq; simp only [Simple.pc.injEq] at heq; exact absurd heq.1 hs.1.1
          · rfl
      | _ => rfl
    · simp only [Rel.isOuterGlobal]
      cases s with
      | pc n a =>
        cases a with
        | some _ => simp [flatSimple] at hs
        | none =>
          simp only [flatSimple, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
          split
          · rename_i heq; simp only [List.cons.injEq, Simple.pc.injEq] at heq; exact absurd heq.1.1 hs.1.1
          · rfl
      | _ => rfl

theorem mapM_noneOrFalse (f : Simple → Option Bool) :
    ∀ ss : List Simple, (∀ s ∈ ss, f s = none ∨ f s = some false) →
      ∀ gs, ss.mapM f = some gs → gs.any id = false := by
  intro ss
  induction ss with
  | nil => intro _ gs h; simp at h; subst h; rfl
  | cons s ss ih =>
    intro h gs hm
    rw [List.mapM_cons] at hm
    rcases h s (by simp) with h1 | h1
    · rw [h1] at hm; simp at hm
    · rw [h1] at hm
      cases hr : ss.mapM f with
      | none => rw [hr] at hm; simp at hm
      | some gs' =>
        rw [hr] at hm
        simp at hm
        subst hm
        simp [ih (fun x hx => h x (by simp [hx])) gs' hr]

/-- **IsGlobalForMatching is false for a relative selector of `flatSimple`** (sec-everyisglobal),
    with some fuel and when it is not after a global block. -/
theorem isGlobalFM_flat (env : Env) (f : Nat) (r : Rel) (rc : RCtx)
    (h : ∀ s ∈ r.sels, flatSimple s = true) (hab : env.afterBlock.contains r.id = false) :
    isGlobalFM env (f + 1) r rc = false := by
  obtain ⟨hg, hl, _, _⟩ := flat_not_global r h
  unfold isGlobalFM
  simp only [hg, Env.globalLike, hab, hl, Bool.or_false, Bool.false_or]
  split
  · rfl
  · rename_i gs heq
    refine mapM_noneOrFalse _ r.sels ?_ gs heq
    intro s hs
    have := h s hs
    cases s with
    | pc n a =>
      cases a with
      | some _ => simp [flatSimple] at this
      | none => right; simp [Simple.unscopedPC]
    | _ => first | (left; simp; done) | simp [flatSimple] at this


/-- The relative selector `:root` without combinator (sec-normative-references-css). -/
def rootRel0 (a : Nat) : Rel := ⟨a, none, [.pc "root" none]⟩

/-- **ApplySelector of a bare `:root` is false for every element of the component, without marks**
    (step 1.c.i of sec-relativeselectormightapply, sec-applyselector), with some fuel. -/
theorem apply_root_false (P : AParams) (env : Env) (a : Nat) (rest : List Rel) (rc : RCtx)
    (p : TRef) (fuel : Nat) (hf : 3 ≤ fuel) :
    (applySelectorP P env fuel (rootRel0 a :: rest) rc p .bwd 0 1).1 = false ∧
    (applySelectorP P env fuel (rootRel0 a :: rest) rc p .bwd 0 1).2.els = [] ∧
    (applySelectorP P env fuel (rootRel0 a :: rest) rc p .bwd 0 1).2.rels = [] ∧
    (applySelectorP P env fuel (rootRel0 a :: rest) rc p .bwd 0 1).2.used = [] := by
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 3 := ⟨fuel - 3, by omega⟩
  simp [applySelectorP, mightApplyP, simplesApplyP, rootRel0, mEls_app, mRels_app, mUsed_app]

/-- A fold that appends the marks of results without marks leaves the marks unchanged
    (sec-applycombinator). -/
theorem foldl_noMarks (l : List (Bool × Marks)) (h : ∀ x ∈ l, x.2.els = [] ∧ x.2.rels = [] ∧ x.2.used = []) :
    ∀ init : Marks, (l.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) init).els = init.els ∧
      (l.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) init).rels = init.rels ∧
      (l.foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.2) init).used = init.used := by
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (fun y hy => h y (by simp [hy])) (init ++ x.2)
    obtain ⟨e1, e2, e3⟩ := h x (by simp)
    refine ⟨?_, ?_, ?_⟩
    · rw [h1, mEls_app, e1]; simp
    · rw [h2, mRels_app, e2]; simp
    · rw [h3, mUsed_app, e3]; simp

/-- AncestorElements with adjacentOnly is empty exactly when the node has no element parent
    (sec-ancestorelements, sec-css-analysis-template). -/
theorem ancestorElements_adj_nil (c : List TFrame) :
    (ancestorElements c true).isEmpty = (elementParent? c).isNone := by
  induction c with
  | nil => rfl
  | cons f rest ih =>
    simp only [ancestorElements, elementParent?]
    split <;> simp_all

theorem any_const_false {α : Type} (l : List α) : (l.any fun _ => false) = false := by
  induction l <;> simp_all

/-- The marks of the candidates of ApplyCombinator when every candidate gives false without marks
    (sec-applycombinator). -/
theorem map_noMarks {α : Type} (g : α → Bool × Marks)
    (hg : ∀ y, (g y).1 = false ∧ (g y).2.els = [] ∧ (g y).2.rels = [] ∧ (g y).2.used = [])
    (l : List α) :
    ((l.map g).any fun x => x.fst) = false ∧
    ((l.map g).foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.snd) Marks.empty).els = [] ∧
    ((l.map g).foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.snd) Marks.empty).rels = [] ∧
    ((l.map g).foldl (fun (acc : Marks) (x : Bool × Marks) => acc ++ x.snd) Marks.empty).used = [] := by
  have hf := foldl_noMarks (l.map g) (fun x hx => by
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact (hg y).2) Marks.empty
  refine ⟨?_, hf.1, hf.2.1, hf.2.2⟩
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  simp [(hg y).1]

/-- Whether the analysis keeps `:root <cb> X` because of the element `e`: `X` might apply to `e`
    and, unless `cb` is the descendant combinator, `e` has no element parent (step 3.d and step
    4.d of sec-applycombinator). -/
def rootPairHit (pav : Bool → List Chunk → Option (List String)) (cb : Comb) (ss : List Simple)
    (e : TRef) : Bool :=
  ss.all (flatMight pav e) && (cb == .desc || (elementParent? e.ctx).isNone)

/-- **ApplySelector of `:root <cb> X` at an element** (sec-applyselector, sec-applycombinator,
    sec-relativeselectormightapply): with enough fuel, for every sibling search, it is true exactly
    when `rootPairHit` is, and then it marks the element and `X` as scoped, and nothing else. -/
theorem apply_rootPair (P : AParams) (env : Env) (a : Nat) (r1 : Rel) (cb : Comb)
    (hcb : cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub) (hr1 : r1.comb = some cb)
    (hflat : ∀ s ∈ r1.sels, flatSimple s = true) (rc : RCtx) (e : TRef) (fuel : Nat)
    (hfuel : r1.sels.length + 5 ≤ fuel) :
    (applySelectorP P env fuel [rootRel0 a, r1] rc e .bwd 0 2).1 = rootPairHit P.pav cb r1.sels e ∧
    (applySelectorP P env fuel [rootRel0 a, r1] rc e .bwd 0 2).2.els =
      (if rootPairHit P.pav cb r1.sels e then [e.id] else []) ∧
    (applySelectorP P env fuel [rootRel0 a, r1] rc e .bwd 0 2).2.rels =
      (if rootPairHit P.pav cb r1.sels e then [r1.id] else []) ∧
    (applySelectorP P env fuel [rootRel0 a, r1] rc e .bwd 0 2).2.used = [] := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 3 + 2 := ⟨fuel - 5, by omega⟩
  obtain ⟨hm1, hk1e, hk1r, hk1u⟩ := simplesApplyP_flat P env r1 rc e .bwd r1.sels hflat (F + 3)
    (by omega)
  have hog := (flat_not_global r1 hflat).2.2.2
  have hevg : everyIsGlobal env (F + 3) [rootRel0 a, r1] 0 1 rc = true :=
    everyIsGlobal_lead env (F + 3) _ 1 rc (fun i hi => ⟨rootRel0 a, by
      obtain rfl : i = 0 := by omega
      rfl, by simp [leadGlobal, rootRel0, Rel.globalLikeOwn, Simple.isPC, Simple.isPseudo]⟩)
  have hsibF : ∀ p, (applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1).1 = false ∧
      (applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1).2.els = [] ∧
      (applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1).2.rels = [] ∧
      (applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1).2.used = [] :=
    fun p => apply_root_false P env a [r1] rc p (F + 3) (by omega)
  have b1 : (Comb.desc == Comb.child) = false := rfl
  have b2 : (Comb.desc == Comb.desc) = true := rfl
  have b3 : (Comb.child == Comb.child) = true := rfl
  have b4 : (Comb.child == Comb.desc) = false := rfl
  have b5 : (Comb.next == Comb.desc) = false := rfl
  have b6 : (Comb.sub == Comb.desc) = false := rfl
  have b0 : (Dir.bwd == Dir.bwd) = true := rfl
  -- the combinator step
  have hcomb : (applyCombinatorP P env (F + 4) r1 [rootRel0 a, r1] 0 1 rc e .bwd).1 =
        (cb == .desc || (elementParent? e.ctx).isNone) ∧
      (applyCombinatorP P env (F + 4) r1 [rootRel0 a, r1] 0 1 rc e .bwd).2.els = [] ∧
      (applyCombinatorP P env (F + 4) r1 [rootRel0 a, r1] 0 1 rc e .bwd).2.rels = [] ∧
      (applyCombinatorP P env (F + 4) r1 [rootRel0 a, r1] 0 1 rc e .bwd).2.used = [] := by
    rw [applyCombinatorP]
    simp only [hr1]
    rcases hcb with rfl | rfl | rfl | rfl
    · simp only
      have hl := foldl_noMarks ((ancestorElements e.ctx (some Comb.desc == some Comb.child)).map
        fun p => applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1)
        (fun x hx => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          exact (hsibF p).2) Marks.empty
      refine ⟨?_, hl.1, hl.2.1, hl.2.2⟩
      simp [hevg, hsibF, b0, b1, b2, Function.comp_def]
    · simp only
      have hl := foldl_noMarks ((ancestorElements e.ctx (some Comb.child == some Comb.child)).map
        fun p => applySelectorP P env (F + 3) [rootRel0 a, r1] rc p .bwd 0 1)
        (fun x hx => by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          exact (hsibF p).2) Marks.empty
      refine ⟨?_, hl.1, hl.2.1, hl.2.2⟩
      have hn := ancestorElements_adj_nil e.ctx
      simp only [show (some Comb.child == some Comb.child) = true from rfl] at hl ⊢
      simp [hevg, hsibF, hn, b0, b4, Function.comp_def, any_const_false]
    · simp only
      have hgl : (rootRel0 a).isGlobal = false := by simp [rootRel0, Rel.isGlobal, selsGlobal]
      have hk := map_noMarks (fun x : Entry => match x.fst with
          | Sib.comp => ((1 - 0 == 1 && (Option.map Rel.isGlobal [rootRel0 a, r1][0]?).getD false), ({} : Marks))
          | Sib.el p => applySelectorP P env (F + 3) [rootRel0 a, r1] rc p Dir.bwd 0 1)
        (fun y => by
          rcases y with ⟨s, b⟩
          cases s with
          | comp => simp [hgl]
          | el p => exact hsibF p) (P.sib Dir.bwd (some Comb.next == some Comb.next) e.ctx)
      refine ⟨?_, hk.2.1, hk.2.2.1, hk.2.2.2⟩
      generalize hA : ((List.map (β := Bool × Marks) _ (P.sib Dir.bwd (some Comb.next == some Comb.next) e.ctx)).any
        fun (x : Bool × Marks) => x.fst) = A
      have hA' : A = false := by rw [← hA]; exact hk.1
      subst hA'
      simp [hevg, b0, b5]
    · simp only
      have hgl : (rootRel0 a).isGlobal = false := by simp [rootRel0, Rel.isGlobal, selsGlobal]
      have hk := map_noMarks (fun x : Entry => match x.fst with
          | Sib.comp => ((1 - 0 == 1 && (Option.map Rel.isGlobal [rootRel0 a, r1][0]?).getD false), ({} : Marks))
          | Sib.el p => applySelectorP P env (F + 3) [rootRel0 a, r1] rc p Dir.bwd 0 1)
        (fun y => by
          rcases y with ⟨s, b⟩
          cases s with
          | comp => simp [hgl]
          | el p => exact hsibF p) (P.sib Dir.bwd (some Comb.sub == some Comb.next) e.ctx)
      refine ⟨?_, hk.2.1, hk.2.2.1, hk.2.2.2⟩
      generalize hA : ((List.map (β := Bool × Marks) _ (P.sib Dir.bwd (some Comb.sub == some Comb.next) e.ctx)).any
        fun (x : Bool × Marks) => x.fst) = A
      have hA' : A = false := by rw [← hA]; exact hk.1
      subst hA'
      simp [hevg, b0, b6]
  rw [show F + 3 + 2 = (F + 4) + 1 by omega, applySelectorP]
  simp only [show ¬ (2 ≤ 0) from by omega, ↓reduceIte]
  rw [show (2 : Nat) - 1 = 1 from rfl]
  simp only [show [rootRel0 a, r1][1]?.getD univRel = r1 from rfl]
  rw [show mightApplyP P env (F + 4) r1 rc e .bwd = simplesApplyP P env (F + 3) r1 rc e .bwd r1.sels from rfl]
  rcases hsa : simplesApplyP P env (F + 3) r1 rc e .bwd r1.sels with ⟨m1, k1⟩
  rw [hsa] at hm1 hk1e hk1r hk1u
  simp only at hm1 hk1e hk1r hk1u
  subst hm1
  rcases hac : applyCombinatorP P env (F + 4) r1 [rootRel0 a, r1] 0 1 rc e .bwd with ⟨m2, k2⟩
  rw [hac] at hcomb
  simp only at hcomb
  obtain ⟨hm2, hk2e, hk2r, hk2u⟩ := hcomb
  subst hm2
  unfold rootPairHit
  cases hall : r1.sels.all (flatMight P.pav e) <;>
    cases hc : (cb == .desc || (elementParent? e.ctx).isNone) <;>
    simp [hk1e, hk1r, hk1u, hk2e, hk2r, hk2u, hog, mEls_app, mRels_app, mUsed_app]


/-- The complex selector `:root <cb> X`, with `X` the relative selector `r1`
    (sec-style-sheet-abstract-syntax). -/
def rootPairCx (k a : Nat) (r1 : Rel) : Cx := ⟨k, [rootRel0 a, r1]⟩

theorem foldl_spec_mem (F : Marks → TRef → Marks) (E R U : TRef → List Nat)
    (hF : ∀ acc e, (F acc e).els = acc.els ++ E e ∧ (F acc e).rels = acc.rels ++ R e ∧
      (F acc e).used = acc.used ++ U e) :
    ∀ (els : List TRef) (init : Marks),
      (∀ x, x ∈ (els.foldl F init).els ↔ x ∈ init.els ∨ ∃ e ∈ els, x ∈ E e) ∧
      (∀ x, x ∈ (els.foldl F init).rels ↔ x ∈ init.rels ∨ ∃ e ∈ els, x ∈ R e) ∧
      (∀ x, x ∈ (els.foldl F init).used ↔ x ∈ init.used ∨ ∃ e ∈ els, x ∈ U e) := by
  intro els
  induction els with
  | nil => intro init; simp
  | cons e es ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2, h3⟩ := ih (F init e)
    obtain ⟨f1, f2, f3⟩ := hF init e
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [h1, f1]; simp only [List.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]
    · rw [h2, f2]; simp only [List.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]
    · rw [h3, f3]; simp only [List.mem_append, List.mem_cons, exists_eq_or_imp, or_assoc]

theorem pruneItemsP_decls (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) (rc : RCtx) :
    ∀ block : List Item, (∀ it ∈ block, ∃ p v, it = .decl p v) →
      (pruneItemsP P env fuel els rc block).els = [] ∧ (pruneItemsP P env fuel els rc block).rels = [] ∧
      (pruneItemsP P env fuel els rc block).used = [] := by
  intro block
  induction block with
  | nil => intro _; simp [pruneItemsP]
  | cons it is ih =>
    intro h
    obtain ⟨p, v, rfl⟩ := h it (by simp)
    have : pruneItemsP P env fuel els rc (.decl p v :: is) = pruneItemsP P env fuel els rc is := by
      simp [pruneItemsP]
    rw [this]
    exact ih (fun x hx => h x (by simp [hx]))

/-- **Theorem (the marks of `:root <cb> X`; step 3.d and step 4.d of sec-applycombinator,
    sec-prunestylesheet, css.global.root, css.scope.mark, css.unused.warning).** Let the style sheet
    be one rule whose selector is `:root <cb> X` (`cb` a descendant, child, next-sibling or
    subsequent-sibling combinator, `X` a compound of `flatSimple`) and whose block has only
    declarations. For every template, every sibling search and PossibleAttributeValues (`P`, in
    particular the analysis as specified, `slotP`), and every fuel from `|X| + 5` on,
    PruneStyleSheet marks `:root <cb> X` as used exactly when some element `e` of the component
    satisfies `rootPairHit`: `X` might apply to `e`, and `e` has no element parent unless `cb` is
    the descendant combinator. It marks as scoped exactly those elements, and the relative
    selector `X` (never `:root`) when there is one. Nothing about the siblings or the ancestors of
    `e` in the template matters: `:root` is never matched against an element of the component
    (step 1.c.i of sec-relativeselectormightapply), and `:root` is global-like, so step 3.d (for
    the descendant combinator always, for `>` when `e` has no element parent) and step 4.d (for
    `+` and `~` when `e` has no element parent) answer true. Since `:root + X` and `:root ~ X` match no
    element (`matchesWith_root_sib`), the analysis keeps a selector that never applies exactly
    when some element without an element parent might match `X`. -/
theorem prune_rootPair_marks (P : AParams) (t : List Node) (k a : Nat) (r1 : Rel) (cb : Comb)
    (hcb : cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub) (hr1 : r1.comb = some cb)
    (hflat : ∀ s ∈ r1.sels, flatSimple s = true) (block : List Item)
    (hblock : ∀ it ∈ block, ∃ p v, it = .decl p v) (fuel : Nat) (hfuel : r1.sels.length + 5 ≤ fuel)
    (sx : Bool) :
    (∀ x, x ∈ (pruneP P [.rule [rootPairCx k a r1] block] t fuel sx).used ↔
      x = k ∧ ∃ e ∈ elements t, rootPairHit P.pav cb r1.sels e = true) ∧
    (∀ x, x ∈ (pruneP P [.rule [rootPairCx k a r1] block] t fuel sx).els ↔
      ∃ e ∈ elements t, rootPairHit P.pav cb r1.sels e = true ∧ e.id = x) ∧
    (∀ x, x ∈ (pruneP P [.rule [rootPairCx k a r1] block] t fuel sx).rels ↔
      x = r1.id ∧ ∃ e ∈ elements t, rootPairHit P.pav cb r1.sels e = true) := by
  obtain ⟨hgl, hlo, hsb, _⟩ := flat_not_global r1 hflat
  have habB : ∀ b : List Item, (∀ it ∈ b, ∃ p v, it = .decl p v) → afterBlockItems b = [] := by
    intro b
    induction b with
    | nil => intro _; simp [afterBlockItems]
    | cons it is ih =>
      intro h
      obtain ⟨p, v, rfl⟩ := h it (by simp)
      simp only [afterBlockItems]
      exact ih (fun x hx => h x (by simp [hx]))
  have hsb0 : (rootRel0 a).startsBlock = false := by
    simp [rootRel0, Rel.startsBlock, Simple.isBareGlobal]
  have hab : afterBlockItems [.rule [rootPairCx k a r1] block] = [] := by
    simp [afterBlockItems, rootPairCx, hsb0, hsb, habB block hblock]
  have henv : envOf [.rule [rootPairCx k a r1] block] sx = { afterBlock := [], staticMarks := sx } := by
    simp [envOf, hab]
  have hgl0 : (rootRel0 a).globalLikeOwn = true := by
    simp [rootRel0, Rel.globalLikeOwn, Simple.isPC, Simple.isPseudo]
  have hroot1 : r1.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro s hs
    have := hflat s hs
    cases s with
    | pc n a => cases a <;> simp_all [flatSimple, Simple.isPC]
    | _ => simp [Simple.isPC]
  have htr : truncate { afterBlock := [], staticMarks := sx } (rootPairCx k a r1) = [rootRel0 a, r1] := by
    unfold truncate
    simp [rootPairCx, Env.globalLike, hgl0, hlo, hsb, hgl]
    intro x hx hr
    exact absurd (List.any_eq_true.mpr ⟨x, hx, hr⟩) (by simp [hroot1])
  have hms : matchingSelectors { afterBlock := [], staticMarks := sx } [[rootPairCx k a r1]]
      (rootPairCx k a r1) = [rootRel0 a, r1] := by
    simp [matchingSelectors, htr]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hev : everyIsGlobal { afterBlock := [], staticMarks := sx } (f + 1) [rootRel0 a, r1] 0 2
      [[rootPairCx k a r1]] = false := by
    simp [everyIsGlobal, isGlobalFM_flat { afterBlock := [], staticMarks := sx } f r1
      [[rootPairCx k a r1]] hflat (by simp)]
  have hnest : isNestedInGlobalParent (rootPairCx k a r1) [[rootPairCx k a r1]] = false := by
    simp [isNestedInGlobalParent]
  have hst : staticUsed { afterBlock := [], staticMarks := sx } (rootPairCx k a r1) = [] := by
    simp [staticUsed, rootPairCx, Env.globalLike, hgl, hlo, hsb, rootRel0,
      usedDeep.usedSels]
  have hgb : isGlobalBlockRule [rootPairCx k a r1] = false := by
    simp [isGlobalBlockRule, rootPairCx, hsb0, hsb]
  obtain ⟨hb1, hb2, hb3⟩ := pruneItemsP_decls P { afterBlock := [], staticMarks := sx } (f + 1)
    (elements t) [[rootPairCx k a r1]] block hblock
  unfold pruneP
  rw [henv, pruneItemsP]
  simp only [List.foldl_cons, List.foldl_nil, hms, List.length_cons, List.length_nil,
    Nat.zero_add, Nat.reduceAdd, hev, hnest, hst, hgb, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, ite_self, List.append_nil]
  have hA := fun e => apply_rootPair P { afterBlock := [], staticMarks := sx } a r1 cb hcb hr1 hflat
    [[rootPairCx k a r1]] e (f + 1) hfuel
  have hfs := foldl_spec_mem (fun acc e =>
      acc ++ (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [rootRel0 a, r1]
        [[rootPairCx k a r1]] e Dir.bwd 0 2).snd ++
      if (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [rootRel0 a, r1]
          [[rootPairCx k a r1]] e Dir.bwd 0 2).fst = true then
        ({ used := [(rootPairCx k a r1).id] } : Marks) else {})
    (fun e => if rootPairHit P.pav cb r1.sels e then [e.id] else [])
    (fun e => if rootPairHit P.pav cb r1.sels e then [r1.id] else [])
    (fun e => if rootPairHit P.pav cb r1.sels e then [k] else [])
    (by
      intro acc e
      obtain ⟨h1, h2, h3, h4⟩ := hA e
      rw [h1]
      have hk : (rootPairCx k a r1).id = k := rfl
      cases hh : rootPairHit P.pav cb r1.sels e <;>
        simp [mEls_app, mRels_app, mUsed_app, h2, h3, h4, hh, hk])
    (elements t) (Marks.empty ++ {})
  obtain ⟨hf1, hf2, hf3⟩ := hfs
  have hnil : pruneItemsP P { afterBlock := [], staticMarks := sx } (f + 1) (elements t) [] [] = {} := by
    simp [pruneItemsP]
  rw [hnil]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [mUsed_app, List.mem_append, hb3, hf3, mUsed_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨?_, e, he, ?_⟩ <;> cases hh : rootPairHit P.pav cb r1.sels e <;> simp_all)
    · rintro ⟨rfl, e, he, hh⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))
  · simp only [mEls_app, List.mem_append, hb1, hf1, mEls_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨e, he, ?_⟩; cases hh : rootPairHit P.pav cb r1.sels e <;> simp_all)
    · rintro ⟨e, he, hh, rfl⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))
  · simp only [mRels_app, List.mem_append, hb2, hf2, mRels_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨?_, e, he, ?_⟩ <;> cases hh : rootPairHit P.pav cb r1.sels e <;> simp_all)
    · rintro ⟨rfl, e, he, hh⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))


/-! ## `X <cb> :root`: the exact marks -/

/-- The relative selector `:root` after the combinator `cb` (sec-normative-references-css). -/
def rootRelC (b : Nat) (cb : Comb) : Rel := ⟨b, some cb, [.pc "root" none]⟩

/-- The complex selector `X <cb> :root`, with `X` the relative selector `x0`
    (sec-style-sheet-abstract-syntax). -/
def rootTrailCx (k : Nat) (x0 : Rel) (b : Nat) (cb : Comb) : Cx := ⟨k, [x0, rootRelC b cb]⟩

/-- **ApplySelector of one relative selector of `flatSimple` without combinator**
    (sec-applyselector, step 2 of sec-applycombinator): with enough fuel it is true exactly when
    `X` might apply, and then it marks the element and `X` as scoped, and nothing else. -/
theorem apply_flatOne (P : AParams) (env : Env) (x0 : Rel) (hx0 : x0.comb = none)
    (hflat : ∀ s ∈ x0.sels, flatSimple s = true) (rc : RCtx) (e : TRef) (fuel : Nat)
    (hfuel : x0.sels.length + 2 ≤ fuel) :
    (applySelectorP P env fuel [x0] rc e .bwd 0 1).1 = x0.sels.all (flatMight P.pav e) ∧
    (applySelectorP P env fuel [x0] rc e .bwd 0 1).2.els =
      (if x0.sels.all (flatMight P.pav e) then [e.id] else []) ∧
    (applySelectorP P env fuel [x0] rc e .bwd 0 1).2.rels =
      (if x0.sels.all (flatMight P.pav e) then [x0.id] else []) ∧
    (applySelectorP P env fuel [x0] rc e .bwd 0 1).2.used = [] := by
  obtain ⟨F, rfl⟩ : ∃ F, fuel = F + 1 + 1 := ⟨fuel - 2, by omega⟩
  obtain ⟨hm1, hk1e, hk1r, hk1u⟩ := simplesApplyP_flat P env x0 rc e .bwd x0.sels hflat F (by omega)
  have hog := (flat_not_global x0 hflat).2.2.2
  rw [applySelectorP]
  simp only [show ¬ (1 ≤ 0) from by omega, ↓reduceIte]
  rw [show (1 : Nat) - 1 = 0 from rfl]
  simp only [show [x0][0]?.getD univRel = x0 from rfl]
  rw [show mightApplyP P env (F + 1) x0 rc e .bwd = simplesApplyP P env F x0 rc e .bwd x0.sels from rfl]
  rcases hsa : simplesApplyP P env F x0 rc e .bwd x0.sels with ⟨m1, k1⟩
  rw [hsa] at hm1 hk1e hk1r hk1u
  simp only at hm1 hk1e hk1r hk1u
  subst hm1
  have hac : applyCombinatorP P env (F + 1) x0 [x0] 0 0 rc e .bwd = (true, {}) := by
    rw [applyCombinatorP]; simp [hx0]
  rw [hac]
  cases hall : x0.sels.all (flatMight P.pav e) <;>
    simp [hk1e, hk1r, hk1u, hog, mEls_app, mRels_app, mUsed_app] <;> rfl

/-- **Theorem (the marks of `X <cb> :root`; step 1 of sec-matchingselectors, sec-prunestylesheet,
    css.global.root, css.scope.mark, css.unused.warning).** Let the style sheet be one rule whose
    selector is `X <cb> :root` (`X` a compound of `flatSimple`, `cb` any combinator) and whose block
    has only declarations. For every template, every analysis `P` and every fuel from `|X| + 2` on,
    PruneStyleSheet marks the selector as used exactly when `X` might apply to some element, marks
    as scoped exactly the elements to which `X` might apply, and marks as scoped the relative
    selector `X` (never `:root`) when there is one: Truncate cuts the trailing `:root`, which is
    global-like, so it neither prevents a match nor scopes anything. The selector itself matches no
    element of any document (`matchesWith_root_inner`). -/
theorem prune_rootTrail_marks (P : AParams) (t : List Node) (k : Nat) (x0 : Rel) (b : Nat)
    (cb : Comb) (hx0 : x0.comb = none) (hflat : ∀ s ∈ x0.sels, flatSimple s = true)
    (block : List Item) (hblock : ∀ it ∈ block, ∃ p v, it = .decl p v) (fuel : Nat)
    (hfuel : x0.sels.length + 2 ≤ fuel) (sx : Bool) :
    (∀ x, x ∈ (pruneP P [.rule [rootTrailCx k x0 b cb] block] t fuel sx).used ↔
      x = k ∧ ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true) ∧
    (∀ x, x ∈ (pruneP P [.rule [rootTrailCx k x0 b cb] block] t fuel sx).els ↔
      ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true ∧ e.id = x) ∧
    (∀ x, x ∈ (pruneP P [.rule [rootTrailCx k x0 b cb] block] t fuel sx).rels ↔
      x = x0.id ∧ ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true) := by
  obtain ⟨hgl, hlo, hsb, _⟩ := flat_not_global x0 hflat
  have habB : ∀ b : List Item, (∀ it ∈ b, ∃ p v, it = .decl p v) → afterBlockItems b = [] := by
    intro b
    induction b with
    | nil => intro _; simp [afterBlockItems]
    | cons it is ih =>
      intro h
      obtain ⟨p, v, rfl⟩ := h it (by simp)
      simp only [afterBlockItems]
      exact ih (fun x hx => h x (by simp [hx]))
  have hsbR : (rootRelC b cb).startsBlock = false := by
    simp [rootRelC, Rel.startsBlock, Simple.isBareGlobal]
  have hab : afterBlockItems [.rule [rootTrailCx k x0 b cb] block] = [] := by
    simp [afterBlockItems, rootTrailCx, hsbR, hsb, habB block hblock]
  have henv : envOf [.rule [rootTrailCx k x0 b cb] block] sx = { afterBlock := [], staticMarks := sx } := by
    simp [envOf, hab]
  have hglR : (rootRelC b cb).globalLikeOwn = true := by
    simp [rootRelC, Rel.globalLikeOwn, Simple.isPC, Simple.isPseudo]
  have hroot0 : x0.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro s hs
    have := hflat s hs
    cases s with
    | pc n a => cases a <;> simp_all [flatSimple, Simple.isPC]
    | _ => simp [Simple.isPC]
  have htr : truncate { afterBlock := [], staticMarks := sx } (rootTrailCx k x0 b cb) = [x0] := by
    unfold truncate
    simp [rootTrailCx, Env.globalLike, hglR, hlo, hsb, hgl]
    intro x hx hr
    exact absurd (List.any_eq_true.mpr ⟨x, hx, hr⟩) (by simp [hroot0])
  have hms : matchingSelectors { afterBlock := [], staticMarks := sx } [[rootTrailCx k x0 b cb]]
      (rootTrailCx k x0 b cb) = [x0] := by
    simp [matchingSelectors, htr]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hev : everyIsGlobal { afterBlock := [], staticMarks := sx } (f + 1) [x0] 0 1
      [[rootTrailCx k x0 b cb]] = false := by
    simp [everyIsGlobal, isGlobalFM_flat { afterBlock := [], staticMarks := sx } f x0
      [[rootTrailCx k x0 b cb]] hflat (by simp)]
  have hnest : isNestedInGlobalParent (rootTrailCx k x0 b cb) [[rootTrailCx k x0 b cb]] = false := by
    simp [isNestedInGlobalParent]
  have hst : staticUsed { afterBlock := [], staticMarks := sx } (rootTrailCx k x0 b cb) = [] := by
    simp [staticUsed, rootTrailCx, Env.globalLike, hgl, hlo, hsb, rootRelC, usedDeep.usedSels]
  have hgb : isGlobalBlockRule [rootTrailCx k x0 b cb] = false := by
    simp [isGlobalBlockRule, rootTrailCx, hsbR, hsb]
  obtain ⟨hb1, hb2, hb3⟩ := pruneItemsP_decls P { afterBlock := [], staticMarks := sx } (f + 1)
    (elements t) [[rootTrailCx k x0 b cb]] block hblock
  unfold pruneP
  rw [henv, pruneItemsP]
  simp only [List.foldl_cons, List.foldl_nil, hms, List.length_cons, List.length_nil,
    Nat.zero_add, hev, hnest, hst, hgb, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, ite_self, List.append_nil]
  have hA := fun e => apply_flatOne P { afterBlock := [], staticMarks := sx } x0 hx0 hflat
    [[rootTrailCx k x0 b cb]] e (f + 1) hfuel
  have hfs := foldl_spec_mem (fun acc e =>
      acc ++ (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [x0]
        [[rootTrailCx k x0 b cb]] e Dir.bwd 0 1).snd ++
      if (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [x0]
          [[rootTrailCx k x0 b cb]] e Dir.bwd 0 1).fst = true then
        ({ used := [(rootTrailCx k x0 b cb).id] } : Marks) else {})
    (fun e => if x0.sels.all (flatMight P.pav e) then [e.id] else [])
    (fun e => if x0.sels.all (flatMight P.pav e) then [x0.id] else [])
    (fun e => if x0.sels.all (flatMight P.pav e) then [k] else [])
    (by
      intro acc e
      obtain ⟨h1, h2, h3, h4⟩ := hA e
      rw [h1]
      have hk : (rootTrailCx k x0 b cb).id = k := rfl
      cases hh : x0.sels.all (flatMight P.pav e) <;>
        simp [mEls_app, mRels_app, mUsed_app, h2, h3, h4, hh, hk])
    (elements t) (Marks.empty ++ {})
  obtain ⟨hf1, hf2, hf3⟩ := hfs
  have hnil : pruneItemsP P { afterBlock := [], staticMarks := sx } (f + 1) (elements t) [] [] = {} := by
    simp [pruneItemsP]
  rw [hnil]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
  · simp only [mUsed_app, List.mem_append, hb3, hf3, mUsed_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨?_, e, he, ?_⟩ <;> cases hh : x0.sels.all (flatMight P.pav e) <;> simp_all)
    · rintro ⟨rfl, e, he, hh⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))
  · simp only [mEls_app, List.mem_append, hb1, hf1, mEls_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨e, he, ?_⟩; cases hh : x0.sels.all (flatMight P.pav e) <;> simp_all)
    · rintro ⟨e, he, hh, rfl⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))
  · simp only [mRels_app, List.mem_append, hb2, hf2, mRels_empty']
    constructor
    · rintro ((((h | h) | ⟨e, he, hx⟩) | h) | h)
      all_goals first
        | (simp at h; done)
        | (refine ⟨?_, e, he, ?_⟩ <;> cases hh : x0.sels.all (flatMight P.pav e) <;> simp_all)
    · rintro ⟨rfl, e, he, hh⟩
      exact Or.inl (Or.inl (Or.inr ⟨e, he, by simp [hh]⟩))

end SvelteStyle.Integ
