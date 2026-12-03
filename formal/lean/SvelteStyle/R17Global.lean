/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: pruning is sound for complex selectors
  that begin with relative selectors that are global or global-like (`:root`, `:host`, the
  view-transition pseudo-elements, `:global(...)`), followed by the descendant combinator and
  relative selectors of the extended fragment (`:root p`, `:host .a > b`, `:global(.x) p + i`,
  `:root :global(.y) div p`). The analysis decides such a selector by ApplyCombinator at the
  descendant combinator after the leading relative selectors: its step 3.d (EveryIsGlobal,
  sec-everyisglobal) answers true because each of them is global or global-like
  (sec-applycombinator step 3.d, sec-isglobalrelativeselector, sec-isgloballikerelativeselector).
  So the theorems need no match of the leading relative selectors at all: whenever the remaining
  relative selectors `R`, as a complex selector of their own, match an element of a render, the
  whole selector is kept, whatever the leading ones match (the document element, a shadow host, an
  element outside the component, or nothing in the documents of the model, such as bare `:host`).
  The theorems are `prune_sound_lead_integ` (every render of `RendI`), `prune_sound_lead_named`
  (every render of `RendN`, with the hypothesis of `prune_sound_named` on `R`) and
  `prune_sound_lead` (the earlier statement, for a match of the whole selector), with the analysis
  as specified (`pruneSlot`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17NamedPrune

namespace SvelteStyle.Integ

open SvelteStyle

/-- A relative selector that may begin a complex selector of `prune_sound_lead`: it is global-like
    by itself (`:root` without `:has`, `:host` or a view-transition pseudo-element followed only by
    pseudo-classes and pseudo-elements, sec-isgloballikerelativeselector), or it is global
    (sec-isglobalrelativeselector) without `:root`. -/
def leadGlobal (r : Rel) : Bool :=
  r.globalLikeOwn || (r.isGlobal && !r.sels.any (Simple.isPC "root"))

/-- IsGlobalForMatching is true for such a relative selector, for every fuel (sec-everyisglobal). -/
theorem isGlobalFM_lead (env : Env) (fuel : Nat) (r : Rel) (rc : RCtx) (h : leadGlobal r = true) :
    isGlobalFM env fuel r rc = true := by
  cases fuel with
  | zero => simp [isGlobalFM]
  | succ f =>
    unfold isGlobalFM
    simp only [leadGlobal, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h, _⟩
    · simp [Env.globalLike, h]
    · simp [h]

/-- EveryIsGlobal of the leading relative selectors is true, for every fuel (sec-everyisglobal). -/
theorem everyIsGlobal_lead (env : Env) (fuel : Nat) (A : List Rel) (g : Nat) (rc : RCtx)
    (hG : ∀ i, i < g → ∃ r, A[i]? = some r ∧ leadGlobal r = true) :
    everyIsGlobal env fuel A 0 g rc = true := by
  unfold everyIsGlobal
  simp only [List.drop_zero, Nat.sub_zero, List.all_eq_true]
  intro x hx
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_take] at hi
  split at hi
  · rename_i hig
    obtain ⟨r, hr, hl⟩ := hG i hig
    rw [hr] at hi
    cases hi
    exact isGlobalFM_lead env fuel x rc hl
  · cases hi

/-- A chain of ApplySelector that starts after the first `g` relative selectors of `A`, which are
    global or global-like (sec-applyselector, sec-applycombinator): `Chain` with the base case
    `top`, in which the relative selector at index `g` has the descendant combinator and might
    apply to the element. -/
inductive ChainG (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) (g : Nat) : Nat → TRef → Prop where
  | top {e : TRef} {r : Rel} : A[g]? = some r → r.comb = some .desc →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainG P env rc A g g e
  | desc {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .desc →
      e' ∈ ancestorElements e.ctx false →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainG P env rc A g k e' →
      ChainG P env rc A g (k + 1) e
  | child {k : Nat} {e e' : TRef} {r : Rel} : A[k + 1]? = some r → r.comb = some .child →
      e' ∈ ancestorElements e.ctx true →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainG P env rc A g k e' →
      ChainG P env rc A g (k + 1) e
  | sib {k : Nat} {e e' : TRef} {r : Rel} {b : Bool} : A[k + 1]? = some r →
      (r.comb = some .next ∨ r.comb = some .sub) →
      (Sib.el e', b) ∈ P.sib .bwd (r.comb == some Comb.next) e.ctx →
      (∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) → ChainG P env rc A g k e' →
      ChainG P env rc A g (k + 1) e

/-- **ApplySelector succeeds along a chain after global or global-like relative selectors**
    (sec-applyselector, sec-applycombinator, sec-everyisglobal). -/
theorem chainG_apply (P : AParams) (env : Env) (rc : RCtx) (A : List Rel) (g : Nat)
    (hG : ∀ i, i < g → ∃ r, A[i]? = some r ∧ leadGlobal r = true) :
    ∀ k e, ChainG P env rc A g k e → ∀ fuel, (applySelectorP P env fuel A rc e .bwd 0 (k + 1)).1 = true := by
  intro k e h
  induction h with
  | @top e r hr hc hm =>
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
      have h2 : (applyCombinatorP P env fuel r A 0 g rc e .bwd).1 = true := by
        cases fuel with
        | zero => rw [applyCombinatorP]
        | succ fuel =>
          rw [applyCombinatorP]
          simp only [hc]
          simp only [Bool.or_eq_true]
          right
          simp [everyIsGlobal_lead env fuel A g rc hG] <;> exact ⟨rfl, Or.inl rfl⟩
      rcases hac : applyCombinatorP P env fuel r A 0 g rc e .bwd with ⟨m2, k2⟩
      rw [hac] at h2; simp only at h2; subst h2
      rfl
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

variable {O : AttrOracle} {S : List TRef}

/-- The relative selectors from index `g` on are of the extended fragment; the one at index `g`
    has the descendant combinator and the others have a descendant, child, next-sibling or
    subsequent-sibling combinator (sec-style-sheet-abstract-syntax). -/
def OkFrom (rels : List Rel) (g : Nat) : Prop :=
  ∀ i r, rels[i]? = some r → g ≤ i → (∃ d, r.okD d = true) ∧
    (if i = g then r.comb = some .desc
     else r.comb = some .desc ∨ r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub)

/-- `SibHypDoc` for the elements that satisfy `ok` (sec-possibleelementsiblings): the search finds
    every preceding sibling `e'` of an element instance `e` when both satisfy `ok`. `SibHypDoc`
    is the case `ok = fun _ => true`, `SibHypDocN` the case `notPassed`. -/
def SibHypDocQ (ok : TRef → Bool) (P : AParams) (D : Tree TRef) : Prop :=
  ∀ p ∈ treePos [] D, ∀ e, p.info.src = some e → ok e = true →
    ∀ c : Comb, (c = .next ∨ c = .sub) → ∀ q ∈ combCands (some c) p, ∀ e', q.info.src = some e' →
      ok e' = true → ∃ b, (Sib.el e', b) ∈ P.sib .bwd (some c == some Comb.next) e.ctx

/-- An element that is not an element with a `slot` attribute in the children of a component
    (step 2.a.i of sec-possibleelementsiblings, legacy.slot-attr.early.placement). -/
def notPassed (e : TRef) : Bool := !slotSkip e.ctx e.node.attrs

theorem sibHypDocQ_of_doc {P : AParams} {D : Tree TRef} (ok : TRef → Bool) (h : SibHypDoc P D) :
    SibHypDocQ ok P D :=
  fun p hp e he _ c hc q hq e' he' _ => h p hp e he c hc q hq e' he'

theorem sibHypDocQ_of_named {P : AParams} {D : Tree TRef} (h : SibHypDocN P D) :
    SibHypDocQ notPassed P D :=
  fun p hp e he hk c hc q hq e' he' hk' =>
    h p hp e he (by simpa [notPassed] using hk) c hc q hq e' he' (by simpa [notPassed] using hk')

/-- **A match of the relative selectors from index `g` on, as a complex selector of their own,
    gives a chain** (sec-applyselector, sec-applycombinator): `chain_of_docI` from index `g`,
    with no requirement at all on the first `g` relative selectors (they need not match anything),
    and `SibHypDocQ ok` for the elements matched on the sides of sibling combinators. -/
theorem chain_of_docQ (P : AParams) (hS : AttrsHypG P.pav O S) (o : Opq TRef) (env : Env)
    (rc : RCtx) (rels : List Rel) (g : Nat) (hok : OkFrom rels g) (req : Rel → Pos TRef → Bool)
    (hreq : ∀ i r, rels[i]? = some r → g ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (ok : TRef → Bool)
    (hgood : ∀ i r, rels[i]? = some r → g ≤ i → SideSib rels i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → ok e = true)
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O S p.t p.ctx)
    (hsib : SibsIn rels → SibHypDocQ ok P D) :
    ∀ d (t : Tree TRef) (ctx : List (Frame TRef)) (e : TRef),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → t.info.src = some e →
      mRels o req (rels.drop g) (d + 1) ⟨t, ctx⟩ none = true → ChainG P env rc rels g (g + d) e := by
  have goodOf : ∀ (t : Tree TRef) (ctx : List (Frame TRef)),
      (∃ p0 ∈ treePos [] D, Agree ⟨t, ctx⟩ p0) → GoodI O S t ctx := by
    rintro t ctx ⟨p0, hp0, ha⟩
    exact goodI_agree ctx p0.ctx t p0.t ha.1 ha.2 (hD p0 hp0)
  intro d
  induction d with
  | zero =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ, List.getElem?_drop, Nat.add_zero] at hm
    cases hr : rels[g]? with
    | none => rw [hr] at hm; simp at hm
    | some r =>
      rw [hr] at hm
      simp only [Bool.and_eq_true] at hm
      obtain ⟨⟨d, hd⟩, hcomb⟩ := hok g r hr (Nat.le_refl g)
      simp only [↓reduceIte] at hcomb
      rw [Nat.add_zero]
      exact ChainG.top hr hcomb
        (mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hm.1.1)
  | succ k ih =>
    intro t ctx e hinv he hm
    have hg := goodOf t ctx hinv
    rw [mRels_succ, List.getElem?_drop] at hm
    rw [show g + (k + 1) = (g + k) + 1 by omega]
    cases hr0 : rels[g + (k + 1)]? with
    | none => rw [hr0] at hm; simp at hm
    | some r =>
    have hr : rels[g + k + 1]? = some r := by rw [show g + k + 1 = g + (k + 1) by omega]; exact hr0
    rw [hr0] at hm
    simp only [Bool.and_eq_true, Nat.add_one_ne_zero, ↓reduceIte, List.any_eq_true] at hm
    obtain ⟨⟨hmc, hreqr⟩, q', hq', hmq'⟩ := hm
    obtain ⟨⟨d, hd⟩, hcomb⟩ := hok (g + k + 1) r hr (by omega)
    have hne : ¬ (g + k + 1 = g) := by omega
    simp only [hne, ↓reduceIte] at hcomb
    have hma := mightApplyP_sound P hS o env rc e ⟨t, ctx⟩ he hg.2.1 d r hd hmc
    have hprev : ∃ r', rels[g + k]? = some r' ∧ req r' q' = true := by
      have := hmq'
      rw [mRels_succ, List.getElem?_drop] at this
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
      exact ChainG.desc hr hc hmem hma (ih q'.t q'.ctx e' hi' he' hmq')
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
      exact ChainG.child hr hc hcand hma (ih q'.t q'.ctx e' hi' he' hmq')
    all_goals
      have hs : SibHypDocQ ok P D := hsib ⟨r, List.mem_of_getElem? hr, by simp [hc]⟩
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
      obtain ⟨b, hb⟩ := hs p0 hp0 e he0 hge c' hcn q0 hq0 e'
        (by simp only [Pos.info]; rw [hqt]; exact he') hge'
      exact ChainG.sib hr (by simp [hc]) (by rw [hc']; exact hb) hma (ih q'.t q'.ctx e' hi' he' hmq')

/-- Truncate keeps a complex selector made of leading global or global-like relative selectors and
    relative selectors of the extended fragment whole (sec-matchingselectors). -/
theorem truncate_lead (env : Env) (c : Cx) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hR : ∀ r ∈ R, ∃ d, r.okD d = true)
    (hab : ∀ r ∈ R, env.afterBlock.contains r.id = false) : truncate env c = c.rels := by
  have keepR : ∀ r ∈ R, (!env.globalLike r && !r.startsBlock && !r.isGlobal) = true := by
    intro r hr
    obtain ⟨d, hd⟩ := hR r hr
    obtain ⟨h1, h2, h3, _⟩ := ok_rel d r hd
    have h4 := hab r hr
    simp only [List.contains_eq_mem, decide_eq_false_iff_not] at h4
    simp [Env.globalLike, h4, h1, h2, h3]
  obtain ⟨R', x, hRx⟩ : ∃ R' x, R = R' ++ [x] := ⟨R.dropLast, R.getLast hRne, (List.dropLast_concat_getLast hRne).symm⟩
  have hx : (!env.globalLike x && !x.startsBlock && !x.isGlobal) = true := keepR x (by simp [hRx])
  have hlen : c.rels.length = G.length + R'.length + 1 := by simp [hcr, hRx]; omega
  have hzip : c.rels.zipIdx = (G ++ R').zipIdx ++ [(x, G.length + R'.length)] := by
    rw [hcr, hRx, ← List.append_assoc, List.zipIdx_append]
    simp
  have hlast : (c.rels.zipIdx.filter (fun (r, _) => !env.globalLike r && !r.startsBlock && !r.isGlobal)).getLast?
      = some (x, G.length + R'.length) := by
    rw [hzip, List.filter_append]
    simp [hx]
  unfold truncate
  simp only
  rw [hlast]
  simp only [Option.map_some]
  rw [show G.length + R'.length + 1 = c.rels.length by omega, List.take_length]
  conv => rhs; rw [← List.map_id c.rels]
  apply List.map_congr_left
  intro r hr
  rw [hcr] at hr
  rcases List.mem_append.mp hr with hr | hr
  · have hl := hG r hr
    simp only [leadGlobal, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hl
    rcases hl with hl | ⟨_, hl⟩
    · simp [Env.globalLike, hl]
    · simp [hl]
  · obtain ⟨d, hd⟩ := hR r hr
    simp [(ok_rel d r hd).2.2.2]


/-- **A match of a complex selector is a match of its last relative selectors**
    (sec-normative-references-css): if `G ++ R` matches the element at `p`, then `R`, as a complex
    selector of its own, matches it. -/
theorem mRels_drop_left (o : Opq TRef) (req : Rel → Pos TRef → Bool) (G R : List Rel) :
    ∀ n p, mRels o req (G ++ R) (G.length + n) p none = true → mRels o req R n p none = true := by
  intro n
  induction n with
  | zero => intro p _; exact mRels_zero o req R p none
  | succ n ih =>
    intro p h
    rw [show G.length + (n + 1) = (G.length + n) + 1 by omega, mRels_succ] at h
    rw [mRels_succ]
    have hidx : (G ++ R)[G.length + n]? = R[n]? := by
      rw [List.getElem?_append_right (by omega)]; simp
    rw [hidx] at h
    cases hr : R[n]? with
    | none => rw [hr] at h; simp at h
    | some r =>
      rw [hr] at h
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      by_cases hn : n = 0
      · simp [hn]
      · have hn' : ¬ (G.length + n = 0) := by omega
        simp only [hn, hn', ↓reduceIte, List.any_eq_true] at h ⊢
        obtain ⟨q, hq, hmq⟩ := h.2
        exact ⟨q, hq, ih q hmq⟩

/-- `matchesWith` form of `mRels_drop_left` (sec-normative-references-css). -/
theorem matchesWith_lead (o : Opq TRef) (req : Rel → Pos TRef → Bool) (c : Cx) (G R : List Rel)
    (hcr : c.rels = G ++ R) (p : Pos TRef) (h : matchesWith o req c p = true) :
    matchesWith o req ⟨c.id, R⟩ p = true := by
  unfold matchesWith at h
  rw [hcr, List.length_append] at h
  exact mRels_drop_left o req G R R.length p h

/-- **Pruning keeps a complex selector with leading global or global-like relative selectors as
    soon as the rest matches** (sec-prunestylesheet, sec-applycombinator step 3.d,
    sec-everyisglobal), for any document `D` whose positions satisfy `GoodI` and on which the
    search satisfies `SibHypDocQ ok`: if `R`, as a complex selector of its own, matches an element
    of `D` with each relative selector matched by an element instance, and with the elements on
    the sides of each sibling combinator satisfying `ok`, PruneStyleSheet as specified keeps
    `G ++ R`. No requirement is put on `G`: it need not match any element of `D`. -/
theorem prune_sound_leadQ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hok : OkFrom c.rels G.length)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (D : Tree TRef) (hD : ∀ p ∈ treePos [] D, GoodI O (elements t) p.t p.ctx)
    (ok : TRef → Bool) (hsib : SibHypDocQ ok slotP D)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, R[i]? = some r → SideSib R i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → ok e = true)
    (p : Pos TRef) (hp : p ∈ treePos [] D) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  have hg : GoodI O (elements t) p.t p.ctx := hD p hp
  rcases p with ⟨pt, pctx⟩
  have hRpos := List.length_pos_iff.mpr hRne
  have hdrop : c.rels.drop G.length = R := by rw [hcr]; simp
  have hidx : ∀ i, c.rels[G.length + i]? = R[i]? := by
    intro i; rw [hcr, List.getElem?_append_right (by omega)]; simp
  have hm' : mRels o req (c.rels.drop G.length) ((R.length - 1) + 1) ⟨pt, pctx⟩ none = true := by
    rw [hdrop, show R.length - 1 + 1 = R.length by omega]
    exact hm
  have hsrc : ∃ e, pt.info.src = some e := by
    have h := hm'
    rw [mRels_succ] at h
    split at h
    · simp at h
    · rename_i r hr
      simp only [Bool.and_eq_true] at h
      rw [hdrop] at hr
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
  have hGi : ∀ i, i < G.length → ∃ r, c.rels[i]? = some r ∧ leadGlobal r = true := by
    intro i hi
    refine ⟨G[i], ?_, hG _ (List.getElem_mem hi)⟩
    rw [hcr, List.getElem?_append_left hi]
    simp [hi]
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
  have hch := chain_of_docQ slotP hT o (envOf sheet sx) [sel] c.rels G.length hok req hreq' ok
    hgood' D hD (fun _ => hsib) (R.length - 1) pt pctx e
    ⟨⟨pt, pctx⟩, hp, rfl, agreeCtx_refl pctx⟩ he hm'
  have happ := chainG_apply slotP (envOf sheet sx) [sel] c.rels G.length hGi _ e hch
  have hlen : c.rels.length = G.length + (R.length - 1) + 1 := by
    rw [hcr, List.length_append]; omega
  have hRok : ∀ r ∈ R, ∃ d, r.okD d = true := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    rw [← hidx] at hi
    exact (hok _ r hi (by omega)).1
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_lead (envOf sheet sx) c G R hcr hRne hG hRok hab]
  unfold pruneSlot pruneP
  exact rule_usedP slotP (envOf sheet sx) fuel (elements t) sel block c e hc hmem
    (by rw [hms, hlen]; exact happ fuel) sheet hrule

/-- **Theorem (pruning is sound for complex selectors with leading global or global-like relative
    selectors, on every render of `RendI`; sec-prunestylesheet, sec-applycombinator step 3.d,
    sec-everyisglobal, css.global.root, css.global.fn).** Let `c` be a complex selector of a rule
    at the top level of the style sheet that is made of relative selectors `G`, each global-like
    by itself (`:root` without `:has`, `:host` or a view-transition pseudo-element, followed only
    by pseudo-classes and pseudo-elements) or global without `:root` (`:global(...)` first,
    followed by unscoped pseudo-classes and pseudo-elements), followed by relative selectors `R`
    of the extended fragment, the first of which has the descendant combinator. For every
    template and every render of `RendI` placed under an element `top`, if `R`, as a complex
    selector of its own, matches an element of the document with each of its relative selectors
    matched by an element instance, then PruneStyleSheet as specified marks `c` as used, for
    every fuel and with or without `staticUsed`. Nothing is required of `G`: the theorem covers
    every document in which `G` matches some ancestors of the match of `R` (the document element,
    a shadow host, an element outside the component), and also says that `c` is kept when `G`
    matches nothing. -/
theorem prune_sound_lead_integ (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hok : OkFrom c.rels G.length)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_leadQ O o t sheet sel block hrule c hc G R hcr hRne hG hok hab hT (.mk top F)
    (goodI_of_rendersI O t F hF top htop htopb) (fun _ => true)
    (sibHypDocQ_of_doc _ (sibHypDoc_integ O t F hF top htop)) req hreq
    (fun _ _ _ _ _ _ _ _ => rfl) p hp hm fuel sx

/-- **Theorem (the same on every render of `RendN`; sec-prunestylesheet, sec-applycombinator
    step 3.d, sec-possibleelementsiblings, legacy.slot.named).** `prune_sound_lead_integ` for
    renders in which components place their default and named slot contents anywhere in their
    markup, with the hypothesis of `prune_sound_named` on `R`: no relative selector of `R` on a
    side of `+` or `~` is matched by the instance of an element with a `slot` attribute in the
    children of a component. -/
theorem prune_sound_lead_named (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hok : OkFrom c.rels G.length)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersN O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ r ∈ R, ∀ q, req r q = true → q.info.bears = true ∨ q.info.src.isSome = true)
    (hgood : ∀ i r, R[i]? = some r → SideSib R i → ∀ q, req r q = true → ∀ e,
      q.info.src = some e → slotSkip e.ctx e.node.attrs = false)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req ⟨c.id, R⟩ p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_leadQ O o t sheet sel block hrule c hc G R hcr hRne hG hok hab hT (.mk top F)
    (goodI_of_rendersN O t F hF top htop htopb) notPassed
    (sibHypDocQ_of_named (sibHypDoc_named O t F hF top htop)) req hreq
    (fun i r h hs q hq e he => by simp [notPassed, hgood i r h hs q hq e he]) p hp hm fuel sx

/-- **Corollary (a match of the whole selector; sec-prunestylesheet, css.global.root,
    css.global.fn).** `prune_sound_lead_integ` for a match of `c` itself, with the requirement on
    matched elements stated for the indices of `R` in `c`. -/
theorem prune_sound_lead (O : AttrOracle) (o : Opq TRef) (t : List Node)
    (sheet : List Item) (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (G R : List Rel) (hcr : c.rels = G ++ R) (hRne : R ≠ [])
    (hG : ∀ r ∈ G, leadGlobal r = true) (hok : OkFrom c.rels G.length)
    (hab : ∀ r ∈ R, (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (F : List (Tree TRef)) (hF : RendersI O t F) (top : Info TRef) (htop : top.src = none)
    (htopb : top.bears = false)
    (req : Rel → Pos TRef → Bool)
    (hreq : ∀ i r, c.rels[i]? = some r → G.length ≤ i → ∀ q, req r q = true →
      q.info.bears = true ∨ q.info.src.isSome = true)
    (p : Pos TRef) (hp : p ∈ treePos [] (.mk top F)) (hm : matchesWith o req c p = true)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used :=
  prune_sound_lead_integ O o t sheet sel block hrule c hc G R hcr hRne hG hok hab hT F hF top htop
    htopb req
    (fun r hr q hq => by
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      exact hreq (G.length + i) r
        (by rw [hcr, List.getElem?_append_right (by omega)]; simpa using hi) (by omega) q hq)
    p hp (matchesWith_lead o req c G R hcr p hm) fuel sx

end SvelteStyle.Integ
