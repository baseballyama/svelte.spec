/-
  Annex D.8 (SvelteStyle), css.analysis.sibling-html: an `{@html ...}` tag is a possible sibling
  with unknown content, like a component (step 2.a.iii of sec-possibleelementsiblings, step 4.b of
  its NestedSiblings, step 4.c.i of sec-applycombinator).

  - `html_mem_before`: from an element after an `{@html ...}` tag of the same fragment, the search
    finds the tag, with `~` whatever lies between, and with `+` when no node between ends the
    search (`textOnly`: only text).
  - `apply_global_sib`, `html_sibling_used`: a complex selector `G + X` or `G ~ X` with `G` global
    (sec-isglobalrelativeselector) and `X` of the extended fragment is kept when `X` might apply to
    an element after an `{@html ...}` tag, for every template and style sheet, although no
    element of the template matches `G`.
  - `htmlEntry_not_global`: the entry of the tag never makes a selector match whose part before the
    combinator is not one global relative selector: the content of the tag is not scoped.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17RootLead

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## The search finds the tag -/

/-- The search over the preceding nodes `pre ++ .html :: post` finds the tag when no node of
    `pre` ends it (step 2.a of sec-possibleelementsiblings). -/
theorem sibScan_html (adj : Bool) (f : TFrame) (rest : List TFrame) (ix : Nat → Nat)
    (post : List Node) : ∀ (pre : List Node) (k : Nat),
    (∀ n ∈ pre, ∀ c, (sibNodeS adj c n).2 = false) →
    (Sib.comp, false) ∈ (sibScanG nestedS .bwd adj f rest ix k (pre ++ .html :: post)).1
  | [], k, _ => by
    rw [List.nil_append, sibScanS_cons]
    simp [sibNodeS]
  | n :: pre, k, h => by
    rw [List.cons_append, sibScanS_cons, h n (List.mem_cons_self ..)]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append]
    exact Or.inr (sibScan_html adj f rest ix post pre (k + 1)
      fun m hm => h m (List.mem_cons_of_mem _ hm))

/-- The nodes are text (sec-text). -/
def textOnly (ns : List Node) : Prop := ∀ n ∈ ns, n = .text

/-- **An `{@html ...}` tag before an element is a possible sibling** (css.analysis.sibling-html,
    step 2.a.iii of sec-possibleelementsiblings): if the nodes before an element in its fragment,
    nearest first, are `pre ++ .html :: post`, PossibleElementSiblings contains the entry of the
    tag, with adjacentOnly false for every `pre`, and with adjacentOnly true when `pre` is text. -/
theorem html_mem_before (adj : Bool) (f : TFrame) (rest : List TFrame) (pre post : List Node)
    (hb : f.before = pre ++ .html :: post) (hp : adj = false ∨ textOnly pre) :
    (Sib.comp, false) ∈ possibleSiblingsS .bwd adj (f :: rest) := by
  have hs : ∀ n ∈ pre, ∀ c, (sibNodeS adj c n).2 = false := by
    intro n hn c
    rcases hp with rfl | hp
    · exact sibNodeS_nostop c n
    · rw [hp n hn]; simp [sibNodeS]
  have hm := sibScan_html adj f rest (fun k => f.idx - 1 - k) post pre 0 hs
  rw [psS_cons, hb]
  split
  · exact hm
  · exact List.mem_append_left _ hm

/-! ## Global relative selectors before a sibling combinator -/

/-- **ApplySelector is true for `G + X` and `G ~ X`** (step 4.c.i of sec-applycombinator) at an
    element that `X` might apply to and that has a possible sibling with unknown content (a
    component or an `{@html ...}` tag), when `G` is global (sec-isglobalrelativeselector). -/
theorem apply_global_sib (P : AParams) (env : Env) (rc : RCtx) (g r : Rel) (e : TRef)
    (hg : g.isGlobal = true) (hc : r.comb = some .next ∨ r.comb = some .sub)
    (hs : (Sib.comp, false) ∈ P.sib .bwd (r.comb == some Comb.next) e.ctx)
    (hm : ∀ fuel, (mightApplyP P env fuel r rc e .bwd).1 = true) :
    ∀ fuel, (applySelectorP P env fuel [g, r] rc e .bwd 0 2).1 = true := by
  intro fuel
  show (applySelectorP P env fuel [g, r] rc e .bwd 0 (1 + 1)).1 = true
  cases fuel with
  | zero => rw [applySelectorP]
  | succ fuel =>
    rw [applySelectorP]
    simp only [Nat.le_zero, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    have h1 := hm fuel
    rcases hma : mightApplyP P env fuel r rc e .bwd with ⟨m1, k1⟩
    rw [hma] at h1; simp only at h1; subst h1
    simp only [↓reduceIte]
    have h2 : (applyCombinatorP P env fuel r [g, r] 0 1 rc e .bwd).1 = true := by
      cases fuel with
      | zero => rw [applyCombinatorP]
      | succ fuel =>
        rw [applyCombinatorP]
        rcases hc with hc | hc <;> rw [hc] at hs <;> simp only [hc] <;>
          simp only [Bool.or_eq_true] <;> left <;>
          exact marks_any _ _ (Sib.comp, false) hs (by simp [hg])
    rcases hac : applyCombinatorP P env fuel r [g, r] 0 1 rc e .bwd with ⟨m2, k2⟩
    rw [hac] at h2; simp only at h2; subst h2
    rfl

/-- **Selectors that are not global before the combinator are not affected**
    (css.analysis.sibling-html, step 4.c.i of sec-applycombinator): when every possible sibling of
    an element inside an element is an entry with unknown content (a component or an `{@html ...}`
    tag), `Y + X` and `Y ~ X` do not match it if `Y` is not global: the content of the tag is not
    scoped. -/
theorem htmlEntry_not_global (P : AParams) (env : Env) (rc : RCtx) (y r : Rel) (e : TRef)
    (hy : y.isGlobal = false) (hc : r.comb = some .next ∨ r.comb = some .sub)
    (hs : ∀ z ∈ P.sib .bwd (r.comb == some Comb.next) e.ctx, z.1 matches .comp)
    (hp : (elementParent? e.ctx).isNone = false) (fuel : Nat) :
    (applyCombinatorP P env (fuel + 1) r [y, r] 0 1 rc e .bwd).1 = false := by
  rw [applyCombinatorP]
  rcases hc with hc | hc <;> rw [hc] at hs <;> simp only [hc] <;>
    simp only [hp, Bool.and_false, Bool.false_and, Bool.or_false, List.any_eq_false,
      List.mem_map] <;>
    rintro _ ⟨⟨z, b⟩, hz, rfl⟩ <;>
    have := hs _ hz <;> cases z <;> simp_all

/-- **Theorem (css.analysis.sibling-html, sec-prunestylesheet).** Let `c` be the complex selector
    `G + X` or `G ~ X` of a rule at the top level of the style sheet, `G` global and `X` a
    relative selector of the extended fragment. If `X` matches an element instance `q` (at any
    place of any document) of an element of the template that comes after an `{@html ...}` tag in
    its fragment (with `+`, only text lies between them), PruneStyleSheet keeps `c`, for every
    fuel and with or without `staticUsed`: the tag may render an element that `G` matches. -/
theorem html_sibling_used (O : AttrOracle) (o : Opq TRef) (t : List Node) (sheet : List Item)
    (sel : List Cx) (block : List Item) (hrule : Item.rule sel block ∈ sheet)
    (c : Cx) (hc : c ∈ sel) (g r : Rel) (hcr : c.rels = [g, r])
    (hg : leadGlobal g = true) (hgg : g.isGlobal = true)
    (hr : ∃ d, r.okD d = true) (hcomb : r.comb = some .next ∨ r.comb = some .sub)
    (hab : (afterBlockItems sheet).contains r.id = false)
    (hT : AttrsHypG possibleValuesFix O (elements t))
    (q : Pos TRef) (x : TRef) (hx : q.info.src = some x) (hl : Loc O (elements t) q.info)
    (hm : mCmp o q r.sels = true)
    (f : TFrame) (rest : List TFrame) (pre post : List Node) (hctx : x.ctx = f :: rest)
    (hb : f.before = pre ++ .html :: post) (hp : r.comb = some .sub ∨ textOnly pre)
    (fuel : Nat) (sx : Bool) : c.id ∈ (pruneSlot sheet t fuel sx).used := by
  obtain ⟨d, hd⟩ := hr
  have hma := mightApplyP_sound slotP hT o (envOf sheet sx) [sel] x q hx hl d r hd hm
  have hs : (Sib.comp, false) ∈ slotP.sib .bwd (r.comb == some Comb.next) x.ctx := by
    rw [hctx]
    refine html_mem_before _ f rest pre post hb ?_
    rcases hp with hp | hp
    · left; rw [hp]; rfl
    · exact Or.inr hp
  have happ := apply_global_sib slotP (envOf sheet sx) [sel] g r x hgg hcomb hs hma
  have hms : matchingSelectors (envOf sheet sx) [sel] c = c.rels := by
    unfold matchingSelectors
    simp [truncate_lead (envOf sheet sx) c [g] [r] (by simpa using hcr) (by simp)
      (by intro a ha; simp at ha; subst ha; exact hg)
      (by intro a ha; simp at ha; subst ha; exact ⟨d, hd⟩)
      (by intro a ha; simp at ha; subst ha; exact hab)]
  unfold pruneSlot pruneP
  exact rule_usedP slotP (envOf sheet sx) fuel (elements t) sel block c x hc (hl x hx).1
    (by rw [hms, hcr]; exact happ fuel) sheet hrule

end SvelteStyle.Integ
