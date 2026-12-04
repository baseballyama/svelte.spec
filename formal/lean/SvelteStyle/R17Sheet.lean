/-
  Annex D.8 (SvelteStyle), row 17 of sec-annex-d-coverage: the exact marks of a style sheet of
  several rules made of `:root` and one compound selector (css.global.root, step 3.d and step 4.d
  of sec-applycombinator, step 1 of Truncate in sec-matchingselectors, sec-prunestylesheet,
  css.scope.mark, css.unused.warning).

  `prune_rootPair_marks` and `prune_rootTrail_marks` (R17RootLead.lean) give the marks of a style
  sheet of one rule. PruneStyleSheet visits the rules of a style sheet one after the other with the
  same rule context and concatenates their marks (sec-prunestylesheet), and the environment of
  the analysis depends on the style sheet only through the relative selectors after a global block
  (`afterBlockItems`, sec-global-blocks), of which these rules have none. So the marks of a style
  sheet of such rules, each `:root <cb> X`, `X <cb> :root` or `X` alone, are the union of the marks
  of its rules: `prune_rootSheet_marks`. This is the case of the generated tests in
  tests/suite/90-formal-style-row17, which have one or two such rules and the rule `.probe`.

  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.R17RootLead

namespace SvelteStyle.Integ

open SvelteStyle

/-! ## A complex selector of one compound -/

/-- The complex selector `X`, with `X` the relative selector `x0` (sec-style-sheet-abstract-syntax). -/
def flatOneCx (k : Nat) (x0 : Rel) : Cx := ⟨k, [x0]⟩

theorem afterBlockItems_decls : ∀ b : List Item, (∀ it ∈ b, ∃ p v, it = .decl p v) →
    afterBlockItems b = [] := by
  intro b
  induction b with
  | nil => intro _; simp [afterBlockItems]
  | cons it is ih =>
    intro h
    obtain ⟨p, v, rfl⟩ := h it (by simp)
    simp only [afterBlockItems]
    exact ih (fun x hx => h x (by simp [hx]))

/-- **Theorem (the marks of a complex selector of one compound; sec-prunestylesheet,
    sec-applyselector, css.scope.mark, css.unused.warning).** Let the style sheet be one rule whose
    selector is one compound `X` of `flatSimple` and whose block has only declarations. For every
    template, every analysis `P` and every fuel from `|X| + 2` on, PruneStyleSheet marks the
    selector as used exactly when `X` might apply to some element, and marks as scoped exactly
    those elements and the relative selector `X`. -/
theorem prune_flatOne_marks (P : AParams) (t : List Node) (k : Nat) (x0 : Rel)
    (hx0 : x0.comb = none) (hflat : ∀ s ∈ x0.sels, flatSimple s = true)
    (block : List Item) (hblock : ∀ it ∈ block, ∃ p v, it = .decl p v) (fuel : Nat)
    (hfuel : x0.sels.length + 2 ≤ fuel) (sx : Bool) :
    (∀ x, x ∈ (pruneP P [.rule [flatOneCx k x0] block] t fuel sx).used ↔
      x = k ∧ ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true) ∧
    (∀ x, x ∈ (pruneP P [.rule [flatOneCx k x0] block] t fuel sx).els ↔
      ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true ∧ e.id = x) ∧
    (∀ x, x ∈ (pruneP P [.rule [flatOneCx k x0] block] t fuel sx).rels ↔
      x = x0.id ∧ ∃ e ∈ elements t, x0.sels.all (flatMight P.pav e) = true) := by
  obtain ⟨hgl, hlo, hsb, _⟩ := flat_not_global x0 hflat
  have hab : afterBlockItems [.rule [flatOneCx k x0] block] = [] := by
    simp [afterBlockItems, flatOneCx, hsb, afterBlockItems_decls block hblock]
  have henv : envOf [.rule [flatOneCx k x0] block] sx = { afterBlock := [], staticMarks := sx } := by
    simp [envOf, hab]
  have hroot0 : x0.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false]
    intro s hs
    have := hflat s hs
    cases s with
    | pc n a => cases a <;> simp_all [flatSimple, Simple.isPC]
    | _ => simp [Simple.isPC]
  have htr : truncate { afterBlock := [], staticMarks := sx } (flatOneCx k x0) = [x0] := by
    unfold truncate
    simp [flatOneCx, Env.globalLike, hlo, hsb, hgl]
    intro x hx hr
    exact absurd (List.any_eq_true.mpr ⟨x, hx, hr⟩) (by simp [hroot0])
  have hms : matchingSelectors { afterBlock := [], staticMarks := sx } [[flatOneCx k x0]]
      (flatOneCx k x0) = [x0] := by
    simp [matchingSelectors, htr]
  obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
  have hev : everyIsGlobal { afterBlock := [], staticMarks := sx } (f + 1) [x0] 0 1
      [[flatOneCx k x0]] = false := by
    simp [everyIsGlobal, isGlobalFM_flat { afterBlock := [], staticMarks := sx } f x0
      [[flatOneCx k x0]] hflat (by simp)]
  have hnest : isNestedInGlobalParent (flatOneCx k x0) [[flatOneCx k x0]] = false := by
    simp [isNestedInGlobalParent]
  have hst : staticUsed { afterBlock := [], staticMarks := sx } (flatOneCx k x0) = [] := by
    simp [staticUsed, flatOneCx, Env.globalLike, hgl, hlo, hsb]
  have hgb : isGlobalBlockRule [flatOneCx k x0] = false := by
    simp [isGlobalBlockRule, flatOneCx, hsb]
  obtain ⟨hb1, hb2, hb3⟩ := pruneItemsP_decls P { afterBlock := [], staticMarks := sx } (f + 1)
    (elements t) [[flatOneCx k x0]] block hblock
  unfold pruneP
  rw [henv, pruneItemsP]
  simp only [List.foldl_cons, List.foldl_nil, hms, List.length_cons, List.length_nil,
    Nat.zero_add, hev, hnest, hst, hgb, Bool.false_or, Bool.false_eq_true,
    ↓reduceIte, ite_self, List.append_nil]
  have hA := fun e => apply_flatOne P { afterBlock := [], staticMarks := sx } x0 hx0 hflat
    [[flatOneCx k x0]] e (f + 1) hfuel
  have hfs := foldl_spec_mem (fun acc e =>
      acc ++ (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [x0]
        [[flatOneCx k x0]] e Dir.bwd 0 1).snd ++
      if (applySelectorP P { afterBlock := [], staticMarks := sx } (f + 1) [x0]
          [[flatOneCx k x0]] e Dir.bwd 0 1).fst = true then
        ({ used := [(flatOneCx k x0).id] } : Marks) else {})
    (fun e => if x0.sels.all (flatMight P.pav e) then [e.id] else [])
    (fun e => if x0.sels.all (flatMight P.pav e) then [x0.id] else [])
    (fun e => if x0.sels.all (flatMight P.pav e) then [k] else [])
    (by
      intro acc e
      obtain ⟨h1, h2, h3, h4⟩ := hA e
      rw [h1]
      have hk : (flatOneCx k x0).id = k := rfl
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

/-! ## Style sheets of several such rules -/

/-- The complex selectors of `prune_rootSheet_marks` (sec-style-sheet-abstract-syntax,
    css.global.root): `:root <cb> X` (`pair`), `X <cb> :root` (`trail`) and `X` alone (`one`), with
    `X` one compound. -/
inductive RootForm where
  | pair (k a : Nat) (r1 : Rel) (cb : Comb)
  | trail (k : Nat) (x0 : Rel) (b : Nat) (cb : Comb)
  | one (k : Nat) (x0 : Rel)

/-- The complex selector of a form (sec-style-sheet-abstract-syntax). -/
def RootForm.cx : RootForm → Cx
  | .pair k a r1 _ => rootPairCx k a r1
  | .trail k x0 b cb => rootTrailCx k x0 b cb
  | .one k x0 => flatOneCx k x0

/-- The relative selector `X` of a form (sec-style-sheet-abstract-syntax). -/
def RootForm.x : RootForm → Rel
  | .pair _ _ r1 _ => r1
  | .trail _ x0 _ _ => x0
  | .one _ x0 => x0

/-- The elements at which ApplySelector of the form succeeds (`rootPairHit` for `:root <cb> X`,
    step 3.d and step 4.d of sec-applycombinator; `X` might apply for the others, step 1 of
    Truncate in sec-matchingselectors, sec-relativeselectormightapply). -/
def RootForm.hit (pav : Bool → List Chunk → Option (List String)) : RootForm → TRef → Bool
  | .pair _ _ r1 cb, e => rootPairHit pav cb r1.sels e
  | .trail _ x0 _ _, e => x0.sels.all (flatMight pav e)
  | .one _ x0, e => x0.sels.all (flatMight pav e)

/-- The hypotheses of `prune_rootPair_marks`, `prune_rootTrail_marks` and `prune_flatOne_marks`
    on the form (sec-style-sheet-abstract-syntax): `X` is a compound of `flatSimple`, the combinator
    of `:root <cb> X` is a descendant, child, next-sibling or subsequent-sibling combinator. -/
def RootForm.Ok : RootForm → Prop
  | .pair _ _ r1 cb => (cb = .desc ∨ cb = .child ∨ cb = .next ∨ cb = .sub) ∧ r1.comb = some cb ∧
      ∀ s ∈ r1.sels, flatSimple s = true
  | .trail _ x0 _ _ => x0.comb = none ∧ ∀ s ∈ x0.sels, flatSimple s = true
  | .one _ x0 => x0.comb = none ∧ ∀ s ∈ x0.sels, flatSimple s = true

/-- The style sheet whose rules are the forms with their blocks, in order
    (sec-style-sheet-abstract-syntax). -/
def rootSheet (rules : List (RootForm × List Item)) : List Item :=
  rules.map fun f => .rule [f.1.cx] f.2

/-- The marks of one rule of a form, as `prune_rootPair_marks`, `prune_rootTrail_marks` and
    `prune_flatOne_marks` state them (sec-prunestylesheet). -/
theorem prune_form_marks (P : AParams) (t : List Node) (f : RootForm) (hf : f.Ok)
    (block : List Item) (hblock : ∀ it ∈ block, ∃ p v, it = .decl p v) (fuel : Nat)
    (hfuel : f.x.sels.length + 5 ≤ fuel) (sx : Bool) :
    (∀ x, x ∈ (pruneP P [.rule [f.cx] block] t fuel sx).used ↔
      x = f.cx.id ∧ ∃ e ∈ elements t, f.hit P.pav e = true) ∧
    (∀ x, x ∈ (pruneP P [.rule [f.cx] block] t fuel sx).els ↔
      ∃ e ∈ elements t, f.hit P.pav e = true ∧ e.id = x) ∧
    (∀ x, x ∈ (pruneP P [.rule [f.cx] block] t fuel sx).rels ↔
      x = f.x.id ∧ ∃ e ∈ elements t, f.hit P.pav e = true) := by
  cases f with
  | pair k a r1 cb =>
    obtain ⟨hcb, hr1, hfl⟩ := hf
    exact prune_rootPair_marks P t k a r1 cb hcb hr1 hfl block hblock fuel hfuel sx
  | trail k x0 b cb =>
    obtain ⟨hx0, hfl⟩ := hf
    exact prune_rootTrail_marks P t k x0 b cb hx0 hfl block hblock fuel
      (by simp only [RootForm.x] at hfuel; omega) sx
  | one k x0 =>
    obtain ⟨hx0, hfl⟩ := hf
    exact prune_flatOne_marks P t k x0 hx0 hfl block hblock fuel
      (by simp only [RootForm.x] at hfuel; omega) sx

/-- No relative selector of a form starts a global block (sec-global-blocks). -/
theorem form_startsBlock (f : RootForm) (hf : f.Ok) : ∀ r ∈ f.cx.rels, r.startsBlock = false := by
  cases f with
  | pair k a r1 cb =>
    have := (flat_not_global r1 hf.2.2).2.2.1
    intro r hr
    simp [RootForm.cx, rootPairCx] at hr
    rcases hr with rfl | rfl
    · simp [rootRel0, Rel.startsBlock, Simple.isBareGlobal]
    · exact this
  | trail k x0 b cb =>
    have := (flat_not_global x0 hf.2).2.2.1
    intro r hr
    simp [RootForm.cx, rootTrailCx] at hr
    rcases hr with rfl | rfl
    · exact this
    · simp [rootRelC, Rel.startsBlock, Simple.isBareGlobal]
  | one k x0 =>
    have := (flat_not_global x0 hf.2).2.2.1
    intro r hr
    simp [RootForm.cx, flatOneCx] at hr
    subst hr; exact this

theorem afterBlockItems_rootSheet (rules : List (RootForm × List Item))
    (hok : ∀ f ∈ rules, f.1.Ok ∧ ∀ it ∈ f.2, ∃ p v, it = .decl p v) :
    afterBlockItems (rootSheet rules) = [] := by
  induction rules with
  | nil => simp [rootSheet, afterBlockItems]
  | cons f fs ih =>
    have hf := hok f (by simp)
    have hdw : f.1.cx.rels.dropWhile (fun r => !r.startsBlock) = [] := by
      have hall := form_startsBlock f.1 hf.1
      generalize f.1.cx.rels = l at hall ⊢
      induction l with
      | nil => rfl
      | cons r rs ihl =>
        rw [List.dropWhile_cons, hall r (by simp)]
        simp only [Bool.not_false, ↓reduceIte]
        exact ihl (fun q hq => hall q (by simp [hq]))
    have hrest := ih (fun g hg => hok g (by simp [hg]))
    simp only [rootSheet, List.map_cons, afterBlockItems, List.flatMap_cons, List.flatMap_nil,
      hdw, List.drop_nil, List.map_nil, List.append_nil, afterBlockItems_decls f.2 hf.2,
      List.nil_append]
    exact hrest

/-- PruneStyleSheet of a rule followed by other items, at the top level, is the concatenation of
    the marks of the rule alone and those of the other items (sec-prunestylesheet). -/
theorem pruneItemsP_cons_rule (P : AParams) (env : Env) (fuel : Nat) (els : List TRef)
    (sel : List Cx) (block : List Item) (rest : List Item) :
    (∀ x, x ∈ (pruneItemsP P env fuel els [] (.rule sel block :: rest)).used ↔
      x ∈ (pruneItemsP P env fuel els [] [.rule sel block]).used ∨
        x ∈ (pruneItemsP P env fuel els [] rest).used) ∧
    (∀ x, x ∈ (pruneItemsP P env fuel els [] (.rule sel block :: rest)).els ↔
      x ∈ (pruneItemsP P env fuel els [] [.rule sel block]).els ∨
        x ∈ (pruneItemsP P env fuel els [] rest).els) ∧
    (∀ x, x ∈ (pruneItemsP P env fuel els [] (.rule sel block :: rest)).rels ↔
      x ∈ (pruneItemsP P env fuel els [] [.rule sel block]).rels ∨
        x ∈ (pruneItemsP P env fuel els [] rest).rels) := by
  have hnil : pruneItemsP P env fuel els [] [] = {} := by simp [pruneItemsP]
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    rw [pruneItemsP, pruneItemsP, hnil] <;>
    simp [mUsed_app, mEls_app, mRels_app, or_assoc]

/-- **Theorem (the marks of a style sheet of several rules made of `:root` and one compound;
    css.global.root, step 3.d and step 4.d of sec-applycombinator, step 1 of Truncate in
    sec-matchingselectors, sec-prunestylesheet, css.scope.mark, css.unused.warning).** Let the
    style sheet be rules, each with one complex selector `:root <cb> X`, `X <cb> :root` or `X`
    (`X` one compound of `flatSimple`, `cb` of `:root <cb> X` a descendant, child, next-sibling or
    subsequent-sibling combinator) and a block of declarations only. For every template, every
    analysis `P` (in particular the analysis as specified, `slotP`), and every fuel from `|X| + 5`
    on for each `X`, PruneStyleSheet marks as used exactly the selectors of the rules some element
    of the component hits (`RootForm.hit`: for `:root <cb> X`, `X` might apply to it and, unless
    `cb` is the descendant combinator, it has no element parent; for the others, `X` might apply
    to it), marks as scoped exactly the elements hit by some rule and the relative selectors `X`
    of the rules hit by some element, and never marks `:root`. The rules do not interact: each
    rule is decided as in a style sheet of its own (`prune_rootPair_marks`,
    `prune_rootTrail_marks`, `prune_flatOne_marks`). -/
theorem prune_rootSheet_marks (P : AParams) (t : List Node) (rules : List (RootForm × List Item))
    (fuel : Nat) (hok : ∀ f ∈ rules, f.1.Ok ∧ (∀ it ∈ f.2, ∃ p v, it = .decl p v) ∧
      f.1.x.sels.length + 5 ≤ fuel) (sx : Bool) :
    (∀ x, x ∈ (pruneP P (rootSheet rules) t fuel sx).used ↔
      ∃ f ∈ rules, x = f.1.cx.id ∧ ∃ e ∈ elements t, f.1.hit P.pav e = true) ∧
    (∀ x, x ∈ (pruneP P (rootSheet rules) t fuel sx).els ↔
      ∃ f ∈ rules, ∃ e ∈ elements t, f.1.hit P.pav e = true ∧ e.id = x) ∧
    (∀ x, x ∈ (pruneP P (rootSheet rules) t fuel sx).rels ↔
      ∃ f ∈ rules, x = f.1.x.id ∧ ∃ e ∈ elements t, f.1.hit P.pav e = true) := by
  have henv : envOf (rootSheet rules) sx = { afterBlock := [], staticMarks := sx } := by
    simp [envOf, afterBlockItems_rootSheet rules (fun f hf => ⟨(hok f hf).1, (hok f hf).2.1⟩)]
  unfold pruneP
  rw [henv]
  clear henv
  induction rules with
  | nil => simp [rootSheet, pruneItemsP]
  | cons f fs ih =>
    obtain ⟨hf, hb, hfu⟩ := hok f (by simp)
    have ih' := ih (fun g hg => hok g (by simp [hg]))
    have h1 : envOf [.rule [f.1.cx] f.2] sx = { afterBlock := [], staticMarks := sx } := by
      have := afterBlockItems_rootSheet [f] (fun g hg => by
        simp at hg; subst hg; exact ⟨hf, hb⟩)
      simp only [rootSheet, List.map_cons, List.map_nil] at this
      simp [envOf, this]
    obtain ⟨s1, s2, s3⟩ := prune_form_marks P t f.1 hf f.2 hb fuel hfu sx
    unfold pruneP at s1 s2 s3
    rw [h1] at s1 s2 s3
    obtain ⟨c1, c2, c3⟩ := pruneItemsP_cons_rule P { afterBlock := [], staticMarks := sx } fuel
      (elements t) [f.1.cx] f.2 (rootSheet fs)
    obtain ⟨i1, i2, i3⟩ := ih'
    have hs : rootSheet (f :: fs) = .rule [f.1.cx] f.2 :: rootSheet fs := rfl
    rw [hs]
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [c1, s1, i1]; simp
    · rw [c2, s2, i2]; simp
    · rw [c3, s3, i3]; simp

end SvelteStyle.Integ
