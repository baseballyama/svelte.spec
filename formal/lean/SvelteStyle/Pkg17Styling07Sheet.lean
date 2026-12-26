/-
  Annex D.8 (SvelteStyle), work package 17-styling-07: the effective style sheet with the selectors of
  `effSel`, global blocks (css.global.block, css.global.block-prefixed), and the requirements for the marks that
  PruneStyleSheet gives (`pruneU`), so for the rules that the executable applies.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Marks
import SvelteStyle.Pkg17Styling07Root

namespace SvelteStyle.Pkg17Styling07

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05

/-! ## The effective style sheet -/

mutual

/-- The effective style sheet (sec-effective-style-sheet) with nesting resolved: `effItemsU` of
    `Pkg17Styling08Sheet` with the effective selectors `effSel`, in which a `:global(...)` is replaced by its
    argument also when that is a list or has combinators. `Q` is the effective selector list of the parent rule,
    `bumped` the state and `inGlobal` whether the items are in the block of a global block rule. -/
def effItemsG (env : Env) (m : Marks) (Q : Option (List Cx)) (bumped inGlobal : Bool) : List Item → List FlatRule
  | [] => []
  | .rule sel block :: is =>
    let rest := effItemsG env m Q bumped inGlobal is
    if inGlobal then
      if isLoneGlobal sel then effItemsG env m Q bumped true block ++ rest else
      let eff := sel.flatMap (effSel Q [] [] bumped)
      { sel := eff, props := propsOf block } :: effItemsG env m (some eff) bumped true block ++ rest
    else if (usedOf m.used sel).isEmpty then rest
    else if isLoneGlobal sel then effItemsG env m Q bumped true block ++ rest
    else
      let eff := (usedOf m.used sel).flatMap (effSel Q (unusedArgs m.used sel) m.rels bumped)
      { sel := eff, props := propsOf block } ::
        effItemsG env m (some eff) (bumped || hasLocal env sel) (isGlobalBlockRule sel) block ++ rest
  | .at n _ (some b) :: is =>
    (if isKeyframes n then [] else effItemsG env m Q bumped inGlobal b) ++ effItemsG env m Q bumped inGlobal is
  | _ :: is => effItemsG env m Q bumped inGlobal is

end

/-- The effective style sheet of a style sheet with the marks `m` (sec-effective-style-sheet). -/
def effectiveG (sheet : List Item) (m : Marks) : List FlatRule := effItemsG (envOf sheet) m none false false sheet

/-! ## Global blocks -/

mutual

/-- Plain CSS nesting (sec-normative-references-css), without anything of Svelte: every rule with its selector list,
    in which `&` and the implied `& ` stand for the selector list `Q` of the parent rule. -/
def cssItems (Q : Option (List Cx)) : List Item → List FlatRule
  | [] => []
  | .rule sel block :: is =>
    { sel := sel.map (desugar Q), props := propsOf block } :: cssItems (some (sel.map (desugar Q))) block ++ cssItems Q is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else cssItems Q b) ++ cssItems Q is
  | _ :: is => cssItems Q is

end

/-- The items other than declarations. (A lone global block has no declarations: css.global-block.declaration.) -/
def noDecl (l : List Item) : List Item := l.filter fun i => match i with | .decl _ _ => false | _ => true

mutual

/-- The items without the `:global`s that are written in them, each `:global(...)` replaced by its argument, and each
    lone global block by the contents of its block (step 3 of sec-effective-style-sheet); no
    selector gets a scope requirement (`unwrapI_clean`), and without `:global` nothing changes (`unwrapI_plain`)
    (sec-global-blocks). -/
def unwrapI (hp b : Bool) : List Item → List Item
  | [] => []
  | .rule sel block :: is =>
    if isLoneGlobal sel then noDecl (unwrapI hp b block) ++ unwrapI hp b is
    else .rule (sel.flatMap (scC [] [] hp b)) (unwrapI true b block) :: unwrapI hp b is
  | .at n p (some bl) :: is => .at n p (some (unwrapI hp b bl)) :: unwrapI hp b is
  | i :: is => i :: unwrapI hp b is

end

mutual

/-- Some selector of the items contains `:global`. -/
def globI : List Item → Bool
  | [] => false
  | .rule sel block :: is => globL sel || globI block || globI is
  | .at _ _ (some b) :: is => globI b || globI is
  | _ :: is => globI is

/-- Some selector of the items contains the scope requirement (never so in source text). -/
def scopedI : List Item → Bool
  | [] => false
  | .rule sel block :: is => scopedL sel || scopedI block || scopedI is
  | .at _ _ (some b) :: is => scopedI b || scopedI is
  | _ :: is => scopedI is

end

theorem scC_plain (hp b : Bool) (c : Cx) (h : globR c.rels = false) : scC [] [] hp b c = [c] := by
  obtain ⟨i, l⟩ := c
  unfold scC
  rw [glob_lone h]
  simp only [scR_id _ _ l [] _ h, List.append_nil, List.reverse_reverse]

theorem flat_plain (hp b : Bool) : ∀ sel : List Cx, globL sel = false → sel.flatMap (scC [] [] hp b) = sel
  | [], _ => rfl
  | ⟨i, rels⟩ :: cs, h => by
    rw [globL, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, scC_plain hp b ⟨i, rels⟩ h.1, flat_plain hp b cs h.2]; rfl

theorem lone_glob {sel : List Cx} (h : isLoneGlobal sel = true) : globL sel = true := by
  obtain ⟨ci, j, k, rfl⟩ := lone_head h
  rfl

theorem unwrapI_plain (hp b : Bool) : ∀ items : List Item, globI items = false → unwrapI hp b items = items
  | [], _ => by rw [unwrapI]
  | .rule sel block :: is, h => by
    rw [globI, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    have hl : isLoneGlobal sel = false := by
      cases hl : isLoneGlobal sel with
      | false => rfl
      | true => rw [lone_glob hl] at h; simp at h
    rw [unwrapI, hl, flat_plain hp b sel h.1.1, unwrapI_plain true b block h.1.2, unwrapI_plain hp b is h.2]; rfl
  | .at n p (some bl) :: is, h => by
    rw [globI, Bool.or_eq_false_iff] at h
    rw [unwrapI, unwrapI_plain hp b bl h.1, unwrapI_plain hp b is h.2]
  | .at _ _ none :: is, h => by simp only [globI] at h; simp only [unwrapI, unwrapI_plain hp b is h]
  | .decl _ _ :: is, h => by simp only [globI] at h; simp only [unwrapI, unwrapI_plain hp b is h]

theorem flat_clean (hp b : Bool) : ∀ sel : List Cx, scopedL sel = false → scopedL (sel.flatMap (scC [] [] hp b)) = false
  | [], h => h
  | ⟨i, rels⟩ :: cs, h => by
    rw [scopedL, Bool.or_eq_false_iff] at h
    rw [List.flatMap_cons, scopedL_app, scC_clean [] hp b ⟨i, rels⟩ h.1, flat_clean hp b cs h.2]; rfl

theorem scopedI_app : ∀ a b : List Item, scopedI (a ++ b) = (scopedI a || scopedI b)
  | [], b => by rw [scopedI]; rfl
  | .rule sel block :: is, b => by rw [List.cons_append, scopedI, scopedI, scopedI_app is b]; simp only [Bool.or_assoc]
  | .at _ _ (some bl) :: is, b => by rw [List.cons_append, scopedI, scopedI, scopedI_app is b, Bool.or_assoc]
  | .at _ _ none :: is, b => by simp only [List.cons_append, scopedI, scopedI_app is b]
  | .decl _ _ :: is, b => by simp only [List.cons_append, scopedI, scopedI_app is b]

theorem noDecl_scoped : ∀ l : List Item, scopedI (noDecl l) = scopedI l
  | [] => rfl
  | .rule sel block :: is => by have := noDecl_scoped is; simp only [noDecl, List.filter_cons, ↓reduceIte, scopedI] at this ⊢; rw [this]
  | .at _ _ (some bl) :: is => by have := noDecl_scoped is; simp only [noDecl, List.filter_cons, ↓reduceIte, scopedI] at this ⊢; rw [this]
  | .at _ _ none :: is => by have := noDecl_scoped is; simp only [noDecl, List.filter_cons, ↓reduceIte, scopedI] at this ⊢; rw [this]
  | .decl _ _ :: is => by have := noDecl_scoped is; simp only [noDecl, List.filter_cons, Bool.false_eq_true, ↓reduceIte, scopedI] at this ⊢; rw [this]

theorem unwrapI_clean (hp b : Bool) : ∀ items : List Item, scopedI items = false → scopedI (unwrapI hp b items) = false
  | [], h => by rw [unwrapI]; exact h
  | .rule sel block :: is, h => by
    rw [scopedI, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at h
    rw [unwrapI]
    split
    · rw [scopedI_app, noDecl_scoped, unwrapI_clean hp b block h.1.2, unwrapI_clean hp b is h.2]; rfl
    · rw [scopedI, flat_clean hp b sel h.1.1, unwrapI_clean true b block h.1.2, unwrapI_clean hp b is h.2]; rfl
  | .at n p (some bl) :: is, h => by
    rw [scopedI, Bool.or_eq_false_iff] at h
    rw [unwrapI, scopedI, unwrapI_clean hp b bl h.1, unwrapI_clean hp b is h.2]; rfl
  | .at _ _ none :: is, h => by simp only [scopedI] at h; simp only [unwrapI, scopedI, unwrapI_clean hp b is h]
  | .decl _ _ :: is, h => by simp only [scopedI] at h; simp only [unwrapI, scopedI, unwrapI_clean hp b is h]

theorem flat_eff (Q : Option (List Cx)) (b : Bool) (sel : List Cx) :
    sel.flatMap (effSel Q [] [] b) = (sel.flatMap (scC [] [] Q.isSome b)).map (desugar Q) := by
  rw [List.map_flatMap]; rfl

theorem cssItems_app (Q : Option (List Cx)) : ∀ a b : List Item, cssItems Q (a ++ b) = cssItems Q a ++ cssItems Q b
  | [], b => by rw [cssItems]; rfl
  | .rule sel block :: is, b => by rw [List.cons_append, cssItems, cssItems, cssItems_app Q is b, List.append_assoc]
  | .at _ _ (some bl) :: is, b => by rw [List.cons_append, cssItems, cssItems, cssItems_app Q is b, List.append_assoc]
  | .at _ _ none :: is, b => by simp only [List.cons_append, cssItems, cssItems_app Q is b]
  | .decl _ _ :: is, b => by simp only [List.cons_append, cssItems, cssItems_app Q is b]

theorem noDecl_css (Q : Option (List Cx)) : ∀ l : List Item, cssItems Q (noDecl l) = cssItems Q l
  | [] => rfl
  | .rule sel block :: is => by have := noDecl_css Q is; simp only [noDecl, List.filter_cons, ↓reduceIte, cssItems] at this ⊢; rw [this]
  | .at _ _ (some bl) :: is => by have := noDecl_css Q is; simp only [noDecl, List.filter_cons, ↓reduceIte, cssItems] at this ⊢; rw [this]
  | .at _ _ none :: is => by have := noDecl_css Q is; simp only [noDecl, List.filter_cons, ↓reduceIte, cssItems] at this ⊢; rw [this]
  | .decl _ _ :: is => by have := noDecl_css Q is; simp only [noDecl, List.filter_cons, Bool.false_eq_true, ↓reduceIte, cssItems] at this ⊢; rw [this]

theorem propsOf_app (a b : List Item) : propsOf (a ++ b) = propsOf a ++ propsOf b := by simp [propsOf]

theorem noDecl_props : ∀ l : List Item, propsOf (noDecl l) = []
  | [] => rfl
  | .rule _ _ :: is => by simpa [noDecl, List.filter_cons, propsOf] using noDecl_props is
  | .at _ _ _ :: is => by simpa [noDecl, List.filter_cons, propsOf] using noDecl_props is
  | .decl _ _ :: is => by simpa [noDecl, List.filter_cons, propsOf] using noDecl_props is

/-- The declarations of a block are those of the block without `:global`s. -/
theorem unwrapI_props (hp b : Bool) (l : List Item) : propsOf (unwrapI hp b l) = propsOf l := by
  induction l with
  | nil => rw [unwrapI]
  | cons i is ih =>
    cases i with
    | rule =>
      rw [unwrapI]
      split
      · rw [propsOf_app, noDecl_props, ih]; simp [propsOf]
      · simpa [propsOf] using ih
    | «at» n p bl => cases bl <;> simp only [unwrapI] <;> simpa [propsOf] using ih
    | decl p v => simp only [unwrapI]; simp only [propsOf, List.filterMap_cons] at ih ⊢; rw [ih]

/-- In the block of a global block rule the effective rules are those of plain CSS nesting, for the rules as they are
    written without `:global` (sec-global-blocks). -/
theorem inGlobal_css (env : Env) (m : Marks) (b : Bool) : ∀ (items : List Item) (Q : Option (List Cx)),
    effItemsG env m Q b true items = cssItems Q (unwrapI Q.isSome b items)
  | [], Q => by rw [effItemsG, unwrapI, cssItems]
  | .rule sel block :: is, Q => by
    rw [effItemsG, unwrapI]
    simp only [↓reduceIte]
    split
    · rw [cssItems_app, noDecl_css, inGlobal_css env m b block, inGlobal_css env m b is]
    · rw [cssItems]
      simp only [flat_eff]
      rw [inGlobal_css env m b block, inGlobal_css env m b is, unwrapI_props]; rfl
  | .at n p (some bl) :: is, Q => by
    rw [effItemsG, unwrapI, cssItems, inGlobal_css env m b bl, inGlobal_css env m b is]
  | .at _ _ none :: is, Q => by simp only [effItemsG, unwrapI, cssItems]; exact inGlobal_css env m b is Q
  | .decl _ _ :: is, Q => by simp only [effItemsG, unwrapI, cssItems]; exact inGlobal_css env m b is Q

section
variable {P : AParams} {sheet : List Item} {t : List Node}

theorem ruleAt_all : ∀ {rc rc' : RCtx} {items block : List Item} {sel : List Cx}, RuleAt rc items rc' sel block →
    ∀ c ∈ sel, c ∈ allSel items := by
  have key : ∀ (items : List Item) (sel : List Cx) (block : List Item), (sel, block) ∈ rulesIn items →
      ∀ c, c ∈ sel ∨ c ∈ allSel block → c ∈ allSel items := by
    intro items
    induction items using allSel.induct with
    | case1 => intro _ _ h; simp [rulesIn] at h
    | case2 s b is ih1 ih2 =>
      intro sel block h c hc
      rw [rulesIn, List.mem_cons] at h
      simp only [allSel, List.mem_append]
      rcases h with h | h
      · cases h; exact Or.inl hc
      · exact Or.inr (ih2 _ _ h c hc)
    | case3 n p b is ih1 ih2 =>
      intro sel block h c hc
      rw [rulesIn, List.mem_append] at h
      simp only [allSel, List.mem_append]
      rcases h with h | h
      · split at h
        · simp at h
        · exact Or.inl (ih1 _ _ h c hc)
      · exact Or.inr (ih2 _ _ h c hc)
    | case4 i is h1 h2 ih =>
      intro sel block h c hc
      cases i with
      | rule s b => exact absurd rfl (h1 s b)
      | decl => simp only [rulesIn] at h; simp only [allSel]; exact ih _ _ h c hc
      | «at» n p b =>
        cases b with
        | none => simp only [rulesIn] at h; simp only [allSel]; exact ih _ _ h c hc
        | some b => exact absurd rfl (h2 n p b)
  intro rc rc' items block sel h
  induction h with
  | here h => intro c hc; exact key _ _ _ h c (Or.inl hc)
  | nested h _ _ ih => intro c hc; exact key _ _ _ h c (Or.inr (ih c hc))

/-- A lone global block is used, whatever the component (step 1 of sec-prunestylesheet). -/
theorem lone_used {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) (h : isLoneGlobal sel = true) :
    (usedOf (pruneU P sheet t).used sel).isEmpty = false := by
  obtain ⟨ci, j, k, rfl⟩ := lone_head h
  have hocc := ruleAt_occ (envOf sheet false) hat _ (mem_occL.mpr ⟨_, List.mem_singleton.mpr rfl, Or.inl rfl⟩)
  have := (global_not_reported (P := P) (t := t) hocc (by
    intro r hr
    left
    rw [List.mem_singleton.mp (show r ∈ [⟨j, k, [.pc "global" none]⟩] from hr)]
    simp [Rel.isGlobal, selsGlobal])).1
  have hu : ci ∈ (pruneU P sheet t).used := this
  simp [usedOf, hu]

/-- **css.global.block.** A lone global block `:global { block }`, at the top level or nested in a rule with the
    effective selector list `Q`, for the marks of the analysis: it gives exactly the rules that plain CSS nesting gives
    for its block, as it is written without `:global`s (`unwrapI`; a lone global block in it counts as its contents). No selector of them has a scope requirement: the rules apply to
    every element of the document that they match (that `Q` allows, in a nested rule). -/
theorem global_block {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) (h : isLoneGlobal sel = true)
    (env : Env) (Q : Option (List Cx)) (b : Bool) (is : List Item) :
    effItemsG env (pruneU P sheet t) Q b false (.rule sel block :: is) =
      cssItems Q (unwrapI Q.isSome b block) ++ effItemsG env (pruneU P sheet t) Q b false is ∧
    (globI block = false → unwrapI Q.isSome b block = block) ∧ (scopedI block = false → scopedI (unwrapI Q.isSome b block) = false) := by
  refine ⟨?_, unwrapI_plain _ _ block, unwrapI_clean _ _ block⟩
  rw [effItemsG]
  simp only [Bool.false_eq_true, ↓reduceIte, lone_used hat h, h, inGlobal_css]

theorem nestR_app (D : List Nat) (hp : Bool) (a b : List Rel) : nestR D hp (a ++ b) = (nestR D hp a || nestR D hp b) := by
  induction a with
  | nil => rw [nestR]; rfl
  | cons r rs ih => obtain ⟨_, _, _⟩ := r; rw [List.cons_append, nestR, nestR, ih, ← Bool.or_assoc]

theorem lone_long {a b : Rel} {l : List Rel} : loneArgs (a :: b :: l) = none := by
  obtain ⟨_, _, sels⟩ := a
  unfold loneArgs
  split
  · rename_i heq; simp at heq
  · rfl

/-- **css.global.block-prefixed.** A global block rule `X :global { block }` with a used selector gives the rule itself, with
    the effective selector list `eff`, and then exactly the rules that plain CSS nesting gives for its block, as it is
    written without `:global`s, in a rule with the selector list `eff`: `&` and the implied ancestor of the nested rules is
    `X`, and the nested selectors have no scope requirement. The elements of `eff` for an entry `X :global` are the elements
    that `X` denotes, with its scope requirements; so for the marks of the analysis, `X` is scoped as usual
    (`might_scoped`). -/
theorem global_block_prefixed (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool) (sel : List Cx) (block is : List Item)
    (hg : isGlobalBlockRule sel = true) (hl : isLoneGlobal sel = false) (hu : (usedOf m.used sel).isEmpty = false) :
    ∃ eff, eff = (usedOf m.used sel).flatMap (effSel Q (unusedArgs m.used sel) m.rels b) ∧
    effItemsG env m Q b false (.rule sel block :: is) =
      ⟨eff, propsOf block⟩ :: cssItems (some eff) (unwrapI true (b || hasLocal env sel) block) ++ effItemsG env m Q b false is ∧
    (globI block = false → unwrapI true (b || hasLocal env sel) block = block) ∧
    (scopedI block = false → scopedI (unwrapI true (b || hasLocal env sel) block) = false) ∧
    (∀ {α : Type} (o : Opq α) (p : Pos α), (eff.any fun x => matchCx o x p) = true ↔
      ∃ c ∈ usedOf m.used sel, elems o Q (unusedArgs m.used sel) m.rels c p = true) ∧
    ∀ {α : Type} (o : Opq α) (p : Pos α) (ci i : Nat) (r : Rel) (X : List Rel), r.startsBlock = false →
      elems o Q (unusedArgs m.used sel) m.rels ⟨ci, (r :: X) ++ [⟨i, some .desc, [.pc "global" none]⟩]⟩ p =
        fin (dR o Q m.rels (unusedArgs m.used sel) Q.isSome (startOf o Q (nestR (unusedArgs m.used sel) Q.isSome (r :: X))) (r :: X) none) p := by
  refine ⟨_, rfl, ?_, unwrapI_plain _ _ block, unwrapI_clean _ _ block, ?_, ?_⟩
  · rw [effItemsG]
    simp only [Bool.false_eq_true, ↓reduceIte, hu, hl, hg, inGlobal_css, Option.isSome_some]
  · intro α o p
    rw [List.any_flatMap, List.any_eq_true]
    simp only [eff_matches]
  · intro α o p ci i r X hb
    have hlone : loneArgs ((r :: X) ++ [⟨i, some .desc, [.pc "global" none]⟩]) = none := by cases X <;> exact lone_long
    rw [elems_eq o Q m.rels _ _ hlone]
    simp only
    rw [block_inline o Q m.rels _ Q.isSome _ r X [] i [] hb rfl, dR]
    have hn : nestR (unusedArgs m.used sel) Q.isSome ((r :: X) ++ [⟨i, some .desc, [.pc "global" none]⟩]) =
        nestR (unusedArgs m.used sel) Q.isSome (r :: X) := by
      rw [nestR_app, nestR, nestSs, nestS, nestSs, nestR] <;> simp [Simple.hasNest]
    rw [hn]
    generalize dR o Q m.rels _ _ _ (r :: X) none = s
    cases s <;> simp [andS, fin]

/-! ## The marks of the analysis -/

/-- **What might match is scoped** (css.scope.descendant, css.global.fn-compound, css.global.block-prefixed,
    css.global.block-inline). Let the selector `c` of a rule at any depth possibly match an element of the component. Then
    every relative selector that MatchingSelectors keeps is marked as scoped, unless it is an outer `:global` or global for
    the matching. -/
theorem applies_marked {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    (hk : combsOk c.rels = true) {e : TRef} (he : e ∈ elements t)
    (ha : Applies P (envOf sheet false) (sel :: rc) (matchingSelectors (envOf sheet false) (sel :: rc) c) e .bwd)
    {q : Rel} (hq : q ∈ matchingSelectors (envOf sheet false) (sel :: rc) c) (ho : q.isOuterGlobal = false)
    (hg : ¬ Glob (envOf sheet false) (sel :: rc) q) : q.id ∈ (pruneU P sheet t).rels := by
  obtain ⟨_, h2, _⟩ := matching_spec (envOf sheet false) (sel :: rc) c hk
  generalize hL : matchingSelectors (envOf sheet false) (sel :: rc) c = L at ha hq h2
  let N := 1 + cT (gCost rc) 0 q.sels
  let F := selCost (sel :: rc) L + 2 * L.length + N
  have hf : applySelectorP P (envOf sheet false) F L (sel :: rc) e .bwd 0 L.length = applyC P (envOf sheet false) (sel :: rc) L e .bwd :=
    apply_fuel (by omega) e .bwd
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hq
  have hlt : i < L.length := (List.getElem?_eq_some_iff.mp hi).1
  have hT := apply_marks P (envOf sheet false) (sel :: rc) L h2 N L.length F e (Nat.le_refl _) (by omega) (by rw [hf]; exact ha) i q hlt hi
  have hm : q.id ∈ (applyC P (envOf sheet false) (sel :: rc) L e .bwd).2.rels := by
    rw [← hf]
    rcases hT with h | h | ⟨f, hNf, h⟩
    · exact h
    · rw [ho] at h; simp at h
    · exact absurd ((glob_fuel (rc := sel :: rc) (r := q) hNf).mp h) hg
  have h1 := ruleAt_cost hat
  have h3 := matching_cost (env := envOf sheet false) (rc := rc) hc
  refine List.mem_append_left _ ((prune_at P (envOf sheet false) (itemsCost [] sheet) (elements t) hat c hc e he).1 _ ?_)
  rw [apply_fuel (by omega), hL]; exact hm

/-- A relative selector with a type, class, id or attribute selector, without `&`, that is not global or global-like
    receives the scope requirement when its complex selector might match an element of the component. -/
theorem might_scoped {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    (hk : combsOk c.rels = true) {e : TRef} (he : e ∈ elements t)
    (ha : Applies P (envOf sheet false) (sel :: rc) (matchingSelectors (envOf sheet false) (sel :: rc) c) e .bwd)
    {r : Rel} (hr : r ∈ c.rels) (h1 : r.isGlobal = false) (h2 : (envOf sheet false).globalLike r = false)
    (ho : r.sels.any isOutside = false) (hn : .nest ∉ r.sels) {s : Simple} (hs : s ∈ r.sels) (hp : s.isPseudo = false) :
    receives (pruneU P sheet t).rels r = true := by
  have hroot : r.sels.any (Simple.isPC "root") = false := by
    rw [List.any_eq_false] at ho ⊢
    intro x hx h
    refine ho x hx ?_
    cases x <;> simp [Simple.isPC, isOutside] at h ⊢
    simp [h]
  have hO := ordinary_named (envOf sheet false) (sel :: rc) r s hs hp (by rintro rfl; exact hn hs) h1 h2 hroot
  obtain ⟨k, hq⟩ := (matching_spec (envOf sheet false) (sel :: rc) c hk).2.2 r hr h1 h2 hroot
  have hm : r.id ∈ (pruneU P sheet t).rels := by
    refine applies_marked (P := P) hat hc hk he ha (q := ⟨r.id, k, r.sels⟩) hq hO.notOuter ?_
    intro h
    have h := glob_comb (r := r) (k := k) h
    unfold Glob at h
    rw [hO.notFM _ (Nat.le_add_right 1 _)] at h; simp at h
  simp only [receives, Rel.getsScope, h1, noScope_named ho hs hp, Bool.not_false, Bool.true_and, Bool.and_true, Bool.and_eq_true, List.contains_iff_mem]
  refine ⟨⟨hm, ?_⟩, ?_⟩
  · split
    · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
    · rename_i heq; rw [heq, List.mem_singleton] at hs; subst hs; simp [Simple.isPseudo] at hp
    · rfl
  · rw [Bool.not_eq_true', List.any_eq_false]
    intro x hx h
    cases x <;> simp at h
    exact hn hx

theorem argIds_deep : ∀ (n : Nat), (∀ a : List Cx, sizeOf a < n → ∀ j ∈ argIds a, j ∈ usedDeep a) ∧
    (∀ l : List Rel, sizeOf l < n → ∀ j ∈ argIdsRels l, j ∈ usedDeep.usedRels l) ∧
    ∀ l : List Simple, sizeOf l < n → ∀ j ∈ argIdsSels l, j ∈ usedDeep.usedSels l := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_⟩ <;> intro x h <;> omega
  | succ n ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a hn j hj
      cases a with
      | nil => simp [argIds] at hj
      | cons c cs =>
        obtain ⟨i, rels⟩ := c
        simp only [List.cons.sizeOf_spec, Cx.mk.sizeOf_spec] at hn
        rw [argIds] at hj
        rw [usedDeep]
        simp only [List.cons_append, List.mem_cons, List.mem_append] at hj ⊢
        exact hj.imp id fun h => h.imp (i2 rels (by omega) j) (i1 cs (by omega) j)
    · intro l hn j hj
      cases l with
      | nil => simp [argIdsRels] at hj
      | cons r rs =>
        obtain ⟨i, k, sels⟩ := r
        simp only [List.cons.sizeOf_spec, Rel.mk.sizeOf_spec] at hn
        rw [argIdsRels, List.mem_append] at hj
        rw [usedDeep.usedRels, List.mem_append]
        exact hj.imp (i3 sels (by omega) j) (i2 rs (by omega) j)
    · intro l hn j hj
      cases l with
      | nil => simp [argIdsSels] at hj
      | cons s ss =>
        simp only [List.cons.sizeOf_spec] at hn
        rw [argIdsSels, List.mem_append] at hj
        have hrest := i3 ss (by omega) j
        cases s with
        | pc x a =>
          cases a with
          | none => simp only [argIdsS, List.not_mem_nil, false_or] at hj; simp only [usedDeep.usedSels]; exact hrest hj
          | some a =>
            simp only [usedDeep.usedSels, List.mem_append]
            rcases hj with hj | hj
            · rw [argIdsS] at hj
              split at hj
              · exact Or.inl (i1 a (by simp only [Simple.pc.sizeOf_spec, Option.some.sizeOf_spec] at hn; omega) j hj)
              · simp at hj
            · exact Or.inr (hrest hj)
        | pe x a =>
          simp only [argIdsS, List.not_mem_nil, false_or] at hj
          cases a with
          | none => simp only [usedDeep.usedSels]; exact hrest hj
          | some a => simp only [usedDeep.usedSels, List.mem_append]; exact Or.inr (hrest hj)
        | _ => simp only [argIdsS, List.not_mem_nil, false_or] at hj; simp only [usedDeep.usedSels]; exact hrest hj

/-- The arguments of a global or global-like relative selector are used, so they are not removed
    (css.unused.global-arguments). -/
theorem kept_args {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    {r : Rel} (hr : r ∈ c.rels) (hg : r.isGlobal = true ∨ (envOf sheet false).globalLike r = true) :
    ∀ j ∈ argIdsSels r.sels, j ∉ unusedArgs (pruneU P sheet t).used sel := by
  intro j hj h
  have hocc := ruleAt_occ (envOf sheet false) hat _ (mem_occL.mpr ⟨c, hc, Or.inl rfl⟩)
  have hu := (global_arguments (P := P) (t := t) hocc hr hg j ((argIds_deep _).2.2 r.sels (Nat.lt_succ_self _) j hj)).1
  have h := (List.mem_filter.mp h).2
  simp [hu] at h

theorem startsBlock_isGlobal {r : Rel} (h : r.startsBlock = true) : r.isGlobal = true := by
  cases hg : r.isGlobal with
  | true => rfl
  | false => rw [startsBlock_false hg] at h; simp at h

theorem allows_free {α : Type} (o : Opq α) (Q : Option (List Cx)) (sc D : List Nat) (hp : Bool) : ∀ l : List Simple,
    (∀ i ∈ idsSs l, i ∉ sc) → (∀ j ∈ argIdsSels l, j ∉ D) → ∀ p,
    (l.all fun x => allows o Q sc D hp x p) = l.all fun x => allows o Q [] [] hp x p
  | [], _, _, _ => rfl
  | s :: ss, h1, h2, p => by
    rw [idsSs] at h1
    rw [argIdsSels] at h2
    rw [List.all_cons, List.all_cons, allows_free o Q sc D hp ss (fun i hi => h1 i (List.mem_append_right _ hi)) (fun j hj => h2 j (List.mem_append_right _ hj))]
    unfold allows
    rw [free_S o Q sc D hp s (fun i hi => h1 i (List.mem_append_left _ hi)) (fun j hj => h2 j (List.mem_append_left _ hj))]

theorem argIdsRels_mem {j : Nat} : ∀ {l : List Rel}, j ∈ argIdsRels l → ∃ r ∈ l, j ∈ argIdsSels r.sels
  | [], h => by simp [argIdsRels] at h
  | ⟨i, k, s⟩ :: rs, h => by
    rw [argIdsRels, List.mem_append] at h
    rcases h with h | h
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨r, hr, h⟩ := argIdsRels_mem h; exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

variable {α : Type} (o : Opq α) (Q : Option (List Cx))

/-- **css.global.block-inline, for the marks of the analysis.** Let a rule of the style sheet, at any depth, have the
    selector `X :global.y Y` (`y` may be empty). It matches the elements to which `Y`, as it is written, leads from the
    elements that `X` denotes, with the scope requirements of the analysis, and that `y` allows: from `:global` on nothing has
    a scope requirement (`dR` and `allows` without marks and without unused arguments; `dR_plain`: plain CSS if there is no
    further `:global`). `X :global.y` means `X.y`. -/
theorem global_block_inline (hu : Unique sheet) {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {r : Rel} {X Y : List Rel} {i : Nat} {y : List Simple}
    (hr : c.rels = (r :: X) ++ ⟨i, some .desc, .pc "global" none :: y⟩ :: Y) (hb : r.startsBlock = false) (hs : y.all single = true) (p : Pos α) :
    let m := pruneU P sheet t
    let D := unusedArgs m.used sel
    let start := startOf o Q (nestR D Q.isSome c.rels)
    elems o Q D m.rels c p =
      fin (dR o Q [] [] Q.isSome start Y (andS (dR o Q m.rels D Q.isSome start (r :: X) none) fun p => y.all fun x => allows o Q [] [] Q.isSome x p)) p := by
  intro m D start
  have hsb : Rel.startsBlock ⟨i, some .desc, .pc "global" none :: y⟩ = true := rfl
  have hca := ruleAt_all hat c hc
  have hun := after_unmarked (P := P) (t := t) hu hca hr hsb
  rw [idsR] at hun
  have hargs : ∀ j ∈ argIdsRels (⟨i, some .desc, .pc "global" none :: y⟩ :: Y), j ∉ D := by
    intro j hj
    obtain ⟨q, hq, hj⟩ := argIdsRels_mem hj
    refine kept_args (P := P) (t := t) hat hc (r := q) (by rw [hr]; exact List.mem_append_right _ hq) ?_ j hj
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (startsBlock_isGlobal hsb)
    · exact Or.inr (after_like hca hr hsb q hq)
  rw [argIdsRels] at hargs
  have hlone : loneArgs c.rels = none := by rw [hr]; cases X <;> exact lone_long
  rw [elems_eq o Q m.rels D c hlone]
  show fin (dR o Q m.rels D Q.isSome start c.rels none) p = _
  rw [hr, block_inline o Q m.rels D Q.isSome start r X Y i y hb hs]
  rw [free_R o Q m.rels D Q.isSome start Y (fun i hi => hun i (List.mem_append_right _ hi)) (fun j hj => hargs j (List.mem_append_right _ hj))]
  have : (fun p => y.all fun x => allows o Q m.rels D Q.isSome x p) = fun p => y.all fun x => allows o Q [] [] Q.isSome x p := by
    funext p
    refine allows_free o Q m.rels D Q.isSome y (fun j hj => ?_) (fun j hj => ?_) p
    · refine hun j (List.mem_append_left _ (List.mem_cons_of_mem _ ?_)); rw [idsSs]; exact List.mem_append_right _ hj
    · refine hargs j (List.mem_append_left _ ?_); rw [argIdsSels]; exact List.mem_append_right _ hj
  rw [this]

/-- **css.global.block-nested, for the marks of the analysis.** The selector `:global.x B` of a rule nested in a rule with the
    effective selector list `Pr`: it matches the elements to which `B`, as it is written, leads from the elements of the parent
    rule that `x` allows, without any scope requirement of its own. (`div { :global { ... } }` is `global_block` with
    `Q = some Pr`.) -/
theorem global_block_nested (hu : Unique sheet) {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) {B : List Rel} {i : Nat} {x : List Simple} (hr : c.rels = ⟨i, none, .pc "global" none :: x⟩ :: B)
    (hs : x.all single = true) (Pr : List Cx) (p : Pos α) :
    elems o (some Pr) (unusedArgs (pruneU P sheet t).used sel) (pruneU P sheet t).rels c p =
      fin (dR o (some Pr) [] [] true none B (some fun q => (Pr.any fun c => matchCx o c q) && x.all fun y => allows o (some Pr) [] [] true y q)) p := by
  have hsb : Rel.startsBlock ⟨i, none, .pc "global" none :: x⟩ = true := rfl
  have hca := ruleAt_all hat c hc
  have hun := after_unmarked (P := P) (t := t) hu hca (X := []) hr hsb
  rw [idsR] at hun
  have hargs : ∀ j ∈ argIdsRels (⟨i, none, .pc "global" none :: x⟩ :: B), j ∉ unusedArgs (pruneU P sheet t).used sel := by
    intro j hj
    obtain ⟨q, hq, hj⟩ := argIdsRels_mem hj
    refine kept_args (P := P) (t := t) hat hc (r := q) (by rw [hr]; exact hq) ?_ j hj
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Or.inl (startsBlock_isGlobal hsb)
    · exact Or.inr (after_like hca (X := []) hr hsb q hq)
  rw [argIdsRels] at hargs
  have hlone : loneArgs c.rels = none := by
    rw [hr]
    cases B with
    | nil =>
      unfold loneArgs
      split
      · rename_i heq; simp at heq
      · rfl
    | cons => exact lone_long
  rw [elems_eq o (some Pr) _ _ c hlone, hr]
  have hn : nestR (unusedArgs (pruneU P sheet t).used sel) (some Pr).isSome (⟨i, none, .pc "global" none :: x⟩ :: B) = true := by
    rw [nestR, hsb]; simp
  rw [hn]
  simp only [startOf, Option.isSome_some, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  rw [block_nested o (some Pr) _ _ ⟨i, none, .pc "global" none :: x⟩ B x rfl rfl hs,
    free_R o (some Pr) _ _ true none B (fun i hi => hun i (List.mem_append_right _ hi)) (fun j hj => hargs j (List.mem_append_right _ hj))]
  congr 3
  funext q
  rw [amp_some, allows_free o (some Pr) _ _ true x]
  · intro j hj; refine hun j (List.mem_append_left _ (List.mem_cons_of_mem _ ?_)); rw [idsSs]; exact List.mem_append_right _ hj
  · intro j hj; refine hargs j (List.mem_append_left _ ?_); rw [argIdsSels]; exact List.mem_append_right _ hj

theorem silentR_mid {i : Nat} {r : Rel} (hi : i ∈ silentSs r.sels) : ∀ A B : List Rel, i ∈ silentR (A ++ r :: B)
  | [], B => by obtain ⟨_, _, _⟩ := r; rw [List.nil_append, silentR]; exact List.mem_append_left _ hi
  | a :: as, B => by obtain ⟨_, _, _⟩ := a; rw [List.cons_append, silentR]; exact List.mem_append_right _ (silentR_mid hi as B)

/-- **css.global.fn, for the marks of the analysis.** In a selector `A r B` of a rule at any depth, let `r` be `:global(X)`
    followed by `others`, such that `r` satisfies IsGlobalRelativeSelector. `X`, as it is written, stands in the place of
    `:global(X)`, with no scope requirement, and neither do `others` have one; `A` and `B` keep theirs. (The selector that
    is only `:global(X)` is `global_fn_list`.) -/
theorem global_fn_marks (hu : Unique sheet) {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block)
    {c : Cx} (hc : c ∈ sel) (hlone : loneArgs c.rels = none) {A B : List Rel} {r f : Rel} {j : Nat} {rest : List Rel} {others : List Simple}
    (hr : c.rels = A ++ r :: B) (hs : r.sels = .pc "global" (some [⟨j, f :: rest⟩]) :: others) (hg : r.isGlobal = true)
    (hb : bareSs r.sels = false) (ho : others.all single = true) (p : Pos α) :
    let m := pruneU P sheet t
    let D := unusedArgs m.used sel
    let start := startOf o Q (nestR D Q.isSome c.rels)
    elems o Q D m.rels c p =
      fin (dR o Q m.rels D Q.isSome start B
        (andS (plain o Q start (dR o Q m.rels D Q.isSome start A none) ({ f with comb := f.comb.or r.comb } :: rest))
          fun p => others.all fun x => allows o Q [] [] Q.isSome x p)) p := by
  intro m D start
  rw [elems_eq o Q m.rels D c hlone]
  show fin (dR o Q m.rels D Q.isSome start c.rels none) p = _
  have hrc : r ∈ c.rels := by rw [hr]; simp
  rw [hr, global_fn o Q m.rels D Q.isSome start none A B r f j rest others hs hg hb ho]
  · intro i hi
    refine silent_unmarked (P := P) (t := t) hu (ruleAt_all hat c hc) i ?_
    rw [hr]
    exact silentR_mid hi A B
  · exact kept_args (P := P) (t := t) hat hc hrc (Or.inl hg)

/-- **css.global.root: `:root:has(p)` is marked.** A relative selector with `:root` and a `:has(...)` that Truncate keeps is
    marked as scoped when the complex selector might match for an element of the component, so that `root_specificity`
    applies: its arguments get `:where(.S)`. -/
theorem root_marked {rc : RCtx} {sel : List Cx} {block : List Item} (hat : RuleAt [] sheet rc sel block) {c : Cx} (hc : c ∈ sel)
    (hk : combsOk c.rels = true) {e : TRef} (he : e ∈ elements t)
    (ha : Applies P (envOf sheet false) (sel :: rc) (matchingSelectors (envOf sheet false) (sel :: rc) c) e .bwd)
    {r : Rel} (hr : r ∈ c.rels) (hroot : r.sels.any (Simple.isPC "root") = true) (hkeep : keeps (envOf sheet false) r = true) :
    r.id ∈ (pruneU P sheet t).rels := by
  obtain ⟨k, hq⟩ := matching_keeps (envOf sheet false) (sel :: rc) c hr hkeep
  simp only [keeps, Bool.and_eq_true, Bool.not_eq_true'] at hkeep
  have hlike := hkeep.1.1
  have hsels : (rootHas (envOf sheet false) r).sels = r.sels.filter (Simple.isPC "has") := by
    unfold rootHas; simp [hroot, hlike]
  have hall : ∀ s ∈ (rootHas (envOf sheet false) r).sels, ∃ a, s = .pc "has" a := by
    intro s hs
    rw [hsels] at hs
    have := (List.mem_filter.mp hs).2
    cases s <;> simp [Simple.isPC] at this
    exact ⟨_, by rw [this]⟩
  have hab : (envOf sheet false).afterBlock.contains r.id = false := by
    simp only [Env.globalLike, Bool.or_eq_false_iff] at hlike; exact hlike.1
  have hne : (rootHas (envOf sheet false) r).sels ≠ [] := by
    intro h
    rw [hsels, List.filter_eq_nil_iff] at h
    simp only [Env.globalLike, Bool.or_eq_false_iff, Rel.globalLikeOwn, hroot, Bool.true_and, Bool.not_eq_false', List.any_eq_true] at hlike
    obtain ⟨s, hs, h2⟩ := hlike.2.2
    exact h s hs h2
  generalize hl : (rootHas (envOf sheet false) r).sels = l at *
  obtain ⟨s, ss, rfl⟩ : ∃ s ss, l = s :: ss := by cases l with | nil => exact absurd rfl hne | cons s ss => exact ⟨s, ss, rfl⟩
  obtain ⟨a, rfl⟩ := hall s (by simp)
  refine applies_marked (P := P) hat hc hk he ha (q := ⟨r.id, k, .pc "has" a :: ss⟩) hq (by simp [Rel.isOuterGlobal]) ?_
  unfold Glob
  rw [Nat.add_comm, globalFM_succ]
  have h1 : Rel.isGlobal ⟨r.id, k, .pc "has" a :: ss⟩ = false := by simp [Rel.isGlobal, selsGlobal]
  have h2 : (envOf sheet false).globalLike ⟨r.id, k, .pc "has" a :: ss⟩ = false := by
    have : (Simple.pc "has" a :: ss).any (Simple.isPC "root") = false := by
      rw [List.any_eq_false]
      intro x hx h
      obtain ⟨b, rfl⟩ := hall x hx
      simp [Simple.isPC] at h
    simp only [Env.globalLike, hab, Rel.globalLikeOwn, this, Bool.false_and, Bool.or_false, Bool.false_or]
    simp
  have h3 : (Simple.pc "has" a :: ss).any (Pkg17Styling05.globS (envOf sheet false) (cT (gCost (sel :: rc).tail) 0 (Simple.pc "has" a :: ss)) (sel :: rc)) = false := by
    rw [List.any_eq_false]
    intro x hx h
    obtain ⟨b, rfl⟩ := hall x hx
    cases b <;> simp [Pkg17Styling05.globS] at h
  simp only [h1, h2, h3, Bool.and_false, Bool.or_self, Bool.false_eq_true, not_false_eq_true]

/-! ## The rules that apply -/

theorem effItemsG_sub (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool) (sel : List Cx)
    (bl : List Item) (hu : (usedOf m.used sel).isEmpty = false) (hg : isGlobalBlockRule sel = false) (x : FlatRule)
    (hx : x ∈ effItemsG env m (some ((usedOf m.used sel).flatMap (effSel Q (unusedArgs m.used sel) m.rels b)))
      (b || hasLocal env sel) false bl) :
    ∀ (items : List Item), (sel, bl) ∈ rulesIn items → x ∈ effItemsG env m Q b false items
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsG]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, lone_not_block hg, hg, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hx)
    · have := effItemsG_sub env m Q b sel bl hu hg x hx is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [effItemsG, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · simp at h
      · rename_i hk
        rw [ite_eq_right hk]
        exact effItemsG_sub env m Q b sel bl hu hg x hx bk h
    · exact Or.inr (effItemsG_sub env m Q b sel bl hu hg x hx is h)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_sub env m Q b sel bl hu hg x hx is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_sub env m Q b sel bl hu hg x hx is h

theorem effItemsG_here (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool) (sel : List Cx) (bl : List Item)
    (hu : (usedOf m.used sel).isEmpty = false) (hl : isLoneGlobal sel = false) : ∀ (items : List Item), (sel, bl) ∈ rulesIn items →
    ⟨(usedOf m.used sel).flatMap (effSel Q (unusedArgs m.used sel) m.rels b), propsOf bl⟩ ∈ effItemsG env m Q b false items
  | [], h => by rw [rulesIn] at h; simp at h
  | .rule sel' block :: is, h => by
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsG]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, hl, Bool.false_eq_true, ↓reduceIte]
      exact List.mem_append_left _ (List.mem_cons_self ..)
    · have := effItemsG_here env m Q b sel bl hu hl is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is, h => by
    rw [rulesIn, List.mem_append] at h
    rw [effItemsG, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · simp at h
      · rename_i hk
        rw [ite_eq_right hk]
        exact effItemsG_here env m Q b sel bl hu hl bk h
    · exact Or.inr (effItemsG_here env m Q b sel bl hu hl is h)
  | .at n p none :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_here env m Q b sel bl hu hl is h
  | .decl p v :: is, h => by
    simp only [rulesIn] at h
    simp only [effItemsG]; exact effItemsG_here env m Q b sel bl hu hl is h

/-- **A kept rule applies to the elements that its used selectors denote** (sec-effective-style-sheet,
    sec-scoped-styles-runtime): the effective style sheet has, for a rule at any depth whose ancestor rules are kept and are not
    global block rules, a rule with its declarations that applies to an element, of whatever component, if and only if
    `elems` holds for one of its used selectors. The theorems about `elems` are thereby about the rules that apply. -/
theorem kept_applies {m : Marks} {rc rc' : RCtx} {items block : List Item} {sel : List Cx} (env : Env)
    (h : KeptAt m.used rc items rc' sel block) (hu : (usedOf m.used sel).isEmpty = false) (hl : isLoneGlobal sel = false) :
    ∀ (Q : Option (List Cx)) (b : Bool), ∃ Q', (Q'.isSome = true ∨ rc' = rc ∧ Q' = Q) ∧ ∃ R ∈ effItemsG env m Q b false items, R.props = propsOf block ∧
      ∀ {α : Type} (o : Opq α) (p : Pos α), (R.sel.any fun x => matchCx o x p) = true ↔
        ∃ c ∈ usedOf m.used sel, elems o Q' (unusedArgs m.used sel) m.rels c p = true := by
  induction h with
  | here h =>
    intro Q b
    refine ⟨Q, Or.inr ⟨rfl, rfl⟩, _, effItemsG_here env m Q b _ _ hu hl _ h, rfl, ?_⟩
    intro α o p
    rw [List.any_flatMap, List.any_eq_true]
    simp only [eff_matches]
  | @nested rc items sel1 block1 rc' sel' block' h hg hk h' ih =>
    intro Q b
    obtain ⟨Q', hQ, R, hR, h1, h2⟩ := ih hu hl (some ((usedOf m.used sel1).flatMap (effSel Q (unusedArgs m.used sel1) m.rels b))) (b || hasLocal env sel1)
    refine ⟨Q', Or.inl ?_, R, effItemsG_sub env m Q b _ _ hk hg _ hR _ h, h1, h2⟩
    rcases hQ with hQ | ⟨_, hQ⟩
    · exact hQ
    · rw [hQ]; rfl

end
end SvelteStyle.Pkg17Styling07
