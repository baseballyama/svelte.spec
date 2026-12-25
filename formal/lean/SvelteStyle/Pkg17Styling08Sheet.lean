/-
  Annex D.8 (SvelteStyle), work package 17-styling-08: the specificities of the rules of the
  effective style sheet (css.scope.specificity-nested, css.global.nested-rules) and the cascade
  between them.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling08Where

namespace SvelteStyle.Pkg17Styling08

open SvelteStyle

/-! ## The effective style sheet without unused arguments -/

mutual

/-- The ids of the complex selectors in the arguments of `:is`, `:where`, `:has` and `:not`, at any
    depth: the ones that can be removed as unused (step 2 of sec-effective-style-sheet). The
    arguments of `:global(...)` and of other pseudo-classes are not visited. -/
def argIdsS : Simple → List Nat
  | .pc n (some a) => if n == "is" || n == "where" || n == "has" || n == "not" then argIds a else []
  | _ => []

/-- `argIdsS` for a list of complex selectors in arguments (sec-effective-style-sheet). -/
def argIds : List Cx → List Nat
  | [] => []
  | ⟨i, rels⟩ :: cs => i :: argIdsRels rels ++ argIds cs

/-- `argIdsS` for relative selectors (sec-effective-style-sheet). -/
def argIdsRels : List Rel → List Nat
  | [] => []
  | ⟨_, _, sels⟩ :: rs => argIdsSels sels ++ argIdsRels rs

/-- `argIdsS` for a compound selector (sec-effective-style-sheet). -/
def argIdsSels : List Simple → List Nat
  | [] => []
  | s :: ss => argIdsS s ++ argIdsSels ss

end

/-- The unused complex selectors in the arguments of a selector list, which the effective style sheet
    removes (step 2 of sec-effective-style-sheet). -/
def unusedArgs (used : List Nat) (sel : List Cx) : List Nat :=
  (sel.flatMap fun c => argIdsRels c.rels).filter fun i => !used.contains i

/-- The complex selectors of a rule's selector list that are used (step 2 of
    sec-effective-style-sheet). -/
def usedOf (used : List Nat) (sel : List Cx) : List Cx := sel.filter fun c => used.contains c.id

/-- The properties of the declarations of a block (sec-effective-style-sheet). -/
def propsOf (block : List Item) : List String :=
  block.filterMap fun | .decl p _ => some p | _ => none

mutual

/-- The effective style sheet (sec-effective-style-sheet) with nesting resolved: `effItemsFix`,
    with step 2 also applied to the selector lists in arguments (`unusedArgs`), which matters for
    the specificity of `:is(...)`, `:has(...)` and `:not(...)`. `Q` is the effective selector list of the
    parent rule, `bumped` the state (an ancestor rule has local selectors), and `inGlobal` whether
    the items are in the block of a global block rule. -/
def effItemsU (env : Env) (m : Marks) (Q : Option (List Cx)) (bumped inGlobal : Bool) :
    List Item → List FlatRule
  | [] => []
  | .rule sel block :: is =>
    let rest := effItemsU env m Q bumped inGlobal is
    if inGlobal then
      let eff := sel.map (effCx Q [] [] bumped)
      { sel := eff, props := propsOf block } :: effItemsU env m (some eff) bumped true block ++ rest
    else if (usedOf m.used sel).isEmpty then rest
    else if isLoneGlobal sel then effItemsU env m Q bumped true block ++ rest
    else
      let eff := (usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels bumped)
      { sel := eff, props := propsOf block } ::
        effItemsU env m (some eff) (bumped || hasLocal env sel) (isGlobalBlockRule sel) block ++ rest
  | .at n _ (some b) :: is =>
    (if isKeyframes n then [] else effItemsU env m Q bumped inGlobal b) ++
      effItemsU env m Q bumped inGlobal is
  | _ :: is => effItemsU env m Q bumped inGlobal is

end

/-- The effective style sheet of a style sheet with the marks `m` (sec-effective-style-sheet). -/
def effectiveU (sheet : List Item) (m : Marks) : List FlatRule :=
  effItemsU (envOf sheet) m none false false sheet

/-! ### Agreement with `effectiveFix` -/

mutual

theorem drop_nil_simple (s : Simple) : dropS [] s = s := by
  match s with
  | .pc n (some a) => rw [dropS, drop_nil_list a]
  | .pe n (some a) => rw [dropS, drop_nil_list a]
  | .pc n none => simp [dropS]
  | .pe n none => simp [dropS]
  | .nest => simp [dropS]
  | .type _ _ => simp [dropS]
  | .id _ => simp [dropS]
  | .cls _ => simp [dropS]
  | .attr _ _ _ _ => simp [dropS]
  | .nth _ => simp [dropS]
  | .pct _ => simp [dropS]
  | .scope => simp [dropS]

theorem drop_nil_list (l : List Cx) : dropList [] l = l := by
  match l with
  | [] => rw [dropList]
  | ⟨i, rels⟩ :: cs => rw [dropList, drop_nil_rels rels, drop_nil_list cs]; simp

theorem drop_nil_rels (l : List Rel) : dropRels [] l = l := by
  match l with
  | [] => rw [dropRels]
  | ⟨i, c, sels⟩ :: rs => rw [dropRels, drop_nil_sels sels, drop_nil_rels rs]

theorem drop_nil_sels (l : List Simple) : dropSels [] l = l := by
  match l with
  | [] => rw [dropSels]
  | s :: ss => rw [dropSels, drop_nil_simple s, drop_nil_sels ss]

end

mutual

/-- No selector list of the items has an unused complex selector in its arguments
    (sec-effective-style-sheet). -/
def argsUsed (used : List Nat) : List Item → Bool
  | [] => true
  | .rule sel block :: is => (unusedArgs used sel).isEmpty && argsUsed used block && argsUsed used is
  | .at _ _ (some b) :: is => argsUsed used b && argsUsed used is
  | _ :: is => argsUsed used is

end

theorem effCx_nil (Q : Option (List Cx)) (sc : List Nat) (b : Bool) (l : List Cx) :
    l.map (effCx Q [] sc b) = (scopeListFix sc Q.isSome b l).map (desugar Q) := by
  rw [scopeListFix_eq_map, List.map_map]
  apply List.map_congr_left
  intro c _
  simp only [effCx, drop_nil_rels, Function.comp]
  congr 1
  obtain ⟨i, rels⟩ := c
  simp [scopeCxFix, scopeListFix]

theorem effItemsU_fix (env : Env) (m : Marks) (Q : Option (List Cx)) (b g : Bool) (items : List Item)
    (h : argsUsed m.used items = true) : effItemsU env m Q b g items = effItemsFix env m Q b g items := by
  match items with
  | [] => rw [effItemsU, effItemsFix]
  | .rule sel block :: is =>
    rw [argsUsed, Bool.and_eq_true, Bool.and_eq_true] at h
    have hr := effItemsU_fix env m Q b g is h.2
    have hb := fun Q b g => effItemsU_fix env m Q b g block h.1.2
    have hu : unusedArgs m.used sel = [] := by simpa using h.1.1
    rw [effItemsU, effItemsFix, hr]
    simp only [hb, hu, effCx_nil, usedOf, propsOf]
    rfl
  | .at n p (some bl) :: is =>
    rw [argsUsed, Bool.and_eq_true] at h
    rw [effItemsU, effItemsFix, effItemsU_fix env m Q b g is h.2, effItemsU_fix env m Q b g bl h.1]
  | .at n p none :: is =>
    rw [argsUsed] at h
    · rw [effItemsU, effItemsFix, effItemsU_fix env m Q b g is h] <;> simp
    · simp
    · simp
  | .decl p v :: is =>
    rw [argsUsed] at h
    · rw [effItemsU, effItemsFix, effItemsU_fix env m Q b g is h] <;> simp
    · simp
    · simp

/-- When every complex selector in arguments is used, the effective style sheet is that of
    `effectiveFix`, which the other subcommands of the library use (sec-effective-style-sheet). -/
theorem effectiveU_eq (sheet : List Item) (m : Marks) (h : argsUsed m.used sheet = true) :
    effectiveU sheet m = effectiveFix sheet m :=
  effItemsU_fix _ m none false false sheet h

/-! ## Nested rules under a rule with local selectors -/

mutual

/-- The specificities that CSS nesting alone gives the rules of a block, in document order: for
    each rule, those of its complex selectors as written, with `&` counting as `P`, the most
    specific complex selector of the parent rule. The state [[Bumped]] and the marks of scoped
    relative selectors do not occur in this definition; `used` only decides which selectors the
    effective style sheet keeps (css.scope.specificity-nested, sec-effective-style-sheet). -/
def nestedSpcs (used : List Nat) (P : Option Spc) (inGlobal : Bool) : List Item → List (List Spc)
  | [] => []
  | .rule sel block :: is =>
    let rest := nestedSpcs used P inGlobal is
    if inGlobal then
      let l := sel.map (written P [])
      l :: nestedSpcs used (some (maxSpc l)) true block ++ rest
    else if (usedOf used sel).isEmpty then rest
    else if isLoneGlobal sel then nestedSpcs used P true block ++ rest
    else
      let l := (usedOf used sel).map (written P (unusedArgs used sel))
      l :: nestedSpcs used (some (maxSpc l)) (isGlobalBlockRule sel) block ++ rest
  | .at n _ (some b) :: is =>
    (if isKeyframes n then [] else nestedSpcs used P inGlobal b) ++ nestedSpcs used P inGlobal is
  | _ :: is => nestedSpcs used P inGlobal is

end

mutual

/-- The rules of the items have well-formed selectors (`wfCx`, `headOk`;
    sec-style-sheet-abstract-syntax, sec-style-early-errors-list). -/
def wfItems (used : List Nat) : List Item → Bool
  | [] => true
  | .rule sel block :: is =>
    (sel.all fun c => wfCx [] c && wfCx (unusedArgs used sel) c && headOk c) &&
      wfItems used block && wfItems used is
  | .at _ _ (some b) :: is => wfItems used b && wfItems used is
  | _ :: is => wfItems used is

end

theorem nestSpc_map (l : List Cx) : sList .zero [] l = maxSpc (l.map effSpc) := by
  induction l with
  | nil => rw [sList]; rfl
  | cons c cs ih =>
    obtain ⟨i, rels⟩ := c
    rw [sList, ih]
    rfl

/-- The specificities of the effective selector list of a rule with an ancestor rule that has local
    selectors (css.scope.specificity-nested). -/
theorem map_effSpc (Q : Option (List Cx)) (D sc : List Nat) (l : List Cx)
    (h : ∀ c ∈ l, wfCx D c = true ∧ headOk c = true) :
    (l.map (effCx Q D sc true)).map effSpc = l.map (written (Q.map (sList .zero [])) D) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro c hc
  exact scope_specificity_nested Q D sc c (h c hc).1 fun _ => (h c hc).2

theorem lone_head {sel : List Cx} (h : isLoneGlobal sel = true) :
    ∃ ci j comb, sel = [⟨ci, [⟨j, comb, [.pc "global" none]⟩]⟩] := by
  unfold isLoneGlobal at h
  split at h
  · exact ⟨_, _, _, rfl⟩
  · exact absurd h (by simp)

/-- **Theorem (css.scope.specificity-nested).** In the block of a rule that has local selectors, or
    that has an ancestor rule with local selectors (state true), every rule at every depth, also in
    at-rules, has in the effective style sheet exactly the specificities of CSS nesting applied to
    the effective selectors of the outer rule: none receives an additional (0,1,0). -/
theorem nested_specificity (env : Env) (m : Marks) (Q : Option (List Cx)) (g : Bool)
    (items : List Item) (hwf : wfItems m.used items = true) :
    (effItemsU env m Q true g items).map (fun r => r.sel.map effSpc) =
      nestedSpcs m.used (Q.map (sList .zero [])) g items := by
  match items with
  | [] => rw [effItemsU, nestedSpcs]; rfl
  | .rule sel block :: is =>
    rw [wfItems, Bool.and_eq_true, Bool.and_eq_true] at hwf
    have hr := nested_specificity env m Q g is hwf.2
    rw [effItemsU, nestedSpcs]
    cases g with
    | true =>
      have hsel := hwf.1.1
      rw [List.all_eq_true] at hsel
      have hsel' : ∀ c ∈ sel, wfCx [] c = true ∧ headOk c = true := by
        intro c hc
        have := hsel c hc
        simp only [Bool.and_eq_true] at this
        exact ⟨this.1.1, this.2⟩
      have hb := nested_specificity env m (some (sel.map (effCx Q [] [] true))) true block hwf.1.2
      simp only [↓reduceIte, List.map_append, List.map_cons, hr, hb, map_effSpc Q [] [] sel hsel',
        Option.map_some, nestSpc_map]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hr
      · split
        · have hb := nested_specificity env m Q true block hwf.1.2
          rw [List.map_append, hb, hr]
        · have hsel := hwf.1.1
          rw [List.all_eq_true] at hsel
          have hsel' : ∀ c ∈ usedOf m.used sel,
              wfCx (unusedArgs m.used sel) c = true ∧ headOk c = true := by
            intro c hc
            have := hsel c (List.mem_filter.mp hc).1
            simp only [Bool.and_eq_true] at this
            exact ⟨this.1.2, this.2⟩
          have hb := nested_specificity env m
            (some ((usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels true)))
            (isGlobalBlockRule sel) block hwf.1.2
          simp only [List.map_append, List.map_cons, hr, hb,
            map_effSpc Q (unusedArgs m.used sel) m.rels _ hsel', Option.map_some, nestSpc_map,
            Bool.true_or]
  | .at n p (some b) :: is =>
    rw [wfItems, Bool.and_eq_true] at hwf
    rw [effItemsU, nestedSpcs, List.map_append, nested_specificity env m Q g is hwf.2]
    split
    · rfl
    · rw [nested_specificity env m Q g b hwf.1]
  | .at n p none :: is =>
    rw [wfItems] at hwf
    · rw [effItemsU, nestedSpcs, nested_specificity env m Q g is hwf] <;> simp
    · simp
    · simp
  | .decl p v :: is =>
    rw [wfItems] at hwf
    · rw [effItemsU, nestedSpcs, nested_specificity env m Q g is hwf] <;> simp
    · simp
    · simp

/-- **Theorem (css.scope.specificity-nested), for a rule with local selectors.** The effective rules
    of a rule R with local selectors, which is not a lone global block and has used selectors, are
    the rule itself and then the rules in its block, and the specificities of the latter are those
    of CSS nesting with `&` as the most specific *effective* selector of R. Whatever the state for R
    itself is, so also when R is a top-level rule. -/
theorem local_rule_specificity (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool)
    (sel : List Cx) (block is : List Item) (hloc : hasLocal env sel = true)
    (hu : (usedOf m.used sel).isEmpty = false) (hlone : isLoneGlobal sel = false)
    (hwf : wfItems m.used block = true) :
    ∃ R inner, effItemsU env m Q b false (.rule sel block :: is) =
        (R :: inner) ++ effItemsU env m Q b false is ∧
      R.sel = (usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels b) ∧
      inner.map (fun r => r.sel.map effSpc) =
        nestedSpcs m.used (some (maxSpc (R.sel.map effSpc))) (isGlobalBlockRule sel) block := by
  rw [effItemsU]
  simp only [Bool.false_eq_true, ↓reduceIte, hu, hlone, hloc, Bool.or_true]
  refine ⟨_, _, rfl, rfl, ?_⟩
  rw [nested_specificity env m _ _ block hwf, Option.map_some, nestSpc_map]

/-! ## Rules nested in a rule with a global selector list -/

mutual

/-- The rules directly in a block: its nested rules, and those in the blocks of the at-rules in it
    other than keyframes, but not the rules nested in other rules (sec-effective-style-sheet). -/
def rulesIn : List Item → List (List Cx × List Item)
  | [] => []
  | .rule sel block :: is => (sel, block) :: rulesIn is
  | .at n _ (some b) :: is => (if isKeyframes n then [] else rulesIn b) ++ rulesIn is
  | _ :: is => rulesIn is

end

theorem mem_effItemsU (env : Env) (m : Marks) (Q : Option (List Cx)) (b : Bool)
    (sel : List Cx) (bl : List Item) (hu : (usedOf m.used sel).isEmpty = false)
    (hlone : isLoneGlobal sel = false) (items : List Item) (h : (sel, bl) ∈ rulesIn items) :
    ⟨(usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels b), propsOf bl⟩ ∈
      effItemsU env m Q b false items := by
  match items with
  | [] => rw [rulesIn] at h; exact absurd h (by simp)
  | .rule sel' block :: is =>
    rw [rulesIn, List.mem_cons] at h
    rw [effItemsU]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases h with h | h
    · cases h
      simp only [hu, hlone, Bool.false_eq_true, ↓reduceIte]
      simp
    · have := mem_effItemsU env m Q b sel bl hu hlone is h
      split
      · exact this
      · split
        · exact List.mem_append_right _ this
        · exact List.mem_append_right _ this
  | .at n p (some bk) :: is =>
    rw [rulesIn, List.mem_append] at h
    rw [effItemsU, List.mem_append]
    rcases h with h | h
    · left
      split at h
      · exact absurd h (by simp)
      · rename_i hk
        rw [ite_eq_right hk]
        exact mem_effItemsU env m Q b sel bl hu hlone bk h
    · exact Or.inr (mem_effItemsU env m Q b sel bl hu hlone is h)
  | .at n p none :: is =>
    rw [rulesIn] at h
    · rw [effItemsU]
      · exact mem_effItemsU env m Q b sel bl hu hlone is h
      · simp
      · simp
    · simp
    · simp
  | .decl p v :: is =>
    rw [rulesIn] at h
    · rw [effItemsU]
      · exact mem_effItemsU env m Q b sel bl hu hlone is h
      · simp
      · simp
    · simp
    · simp

/-- **Theorem (css.global.nested-rules).** Let R be a rule whose selector list is global (it has no
    local selectors), that is not a global block rule, and that has no ancestor rule with local
    selectors: for example a top-level `:global(.x) { ... }`. Every rule in its block (also inside
    `@media` and the like) that has used selectors is in the effective style sheet, scoped as a
    top-level rule is: each of its complex selectors with a scoped relative selector has the
    scope requirement as the class selector `.S`, exactly once, and the specificity of CSS nesting
    plus (0,1,0); if nothing in it is scoped outside of `:where(...)`, just that of CSS nesting. -/
theorem global_nested_specificity (env : Env) (m : Marks) (Q : Option (List Cx)) (sel : List Cx)
    (block is : List Item) (hglob : hasLocal env sel = false) (hgb : isGlobalBlockRule sel = false)
    (hu : (usedOf m.used sel).isEmpty = false) (sel' : List Cx) (block' : List Item)
    (hin : (sel', block') ∈ rulesIn block) (hu' : (usedOf m.used sel').isEmpty = false)
    (hlone' : isLoneGlobal sel' = false)
    (hwf : ∀ c ∈ sel', wfCx (unusedArgs m.used sel') c = true ∧ headOk c = true) :
    let Qe := (usedOf m.used sel).map (effCx Q (unusedArgs m.used sel) m.rels false)
    let D := unusedArgs m.used sel'
    ⟨(usedOf m.used sel').map (effCx (some Qe) D m.rels false), propsOf block'⟩ ∈
      effItemsU env m Q false false (.rule sel block :: is) ∧
    ∀ c ∈ usedOf m.used sel',
      (scopedAsClass m.rels c.rels = true →
        effSpc (effCx (some Qe) D m.rels false c) =
          (written (some (maxSpc (Qe.map effSpc))) D c).add ⟨0, 1, 0⟩ ∧
        bRels D (scopeCxFix m.rels true false c).rels = 1) ∧
      (outRels m.rels c.rels = false →
        effSpc (effCx (some Qe) D m.rels false c) = written (some (maxSpc (Qe.map effSpc))) D c) := by
  intro Qe D
  have hlone : isLoneGlobal sel = false := by
    cases h : isLoneGlobal sel with
    | false => rfl
    | true =>
      obtain ⟨_, _, _, rfl⟩ := lone_head h
      exact absurd hgb (by simp [isGlobalBlockRule, Rel.startsBlock, Simple.isBareGlobal])
  have hm := mem_effItemsU env m (some Qe) false sel' block' hu' hlone' block hin
  refine ⟨?_, ?_⟩
  · rw [effItemsU]
    simp only [Bool.false_eq_true, ↓reduceIte, hu, hlone, hglob, hgb, Bool.or_false]
    apply List.mem_append_left
    exact List.mem_cons_of_mem _ hm
  · intro c hc
    have hc' := hwf c (List.mem_filter.mp hc).1
    refine ⟨fun h => ⟨?_, (scopedAsClass_one _ _ _ c hc'.1 h).1⟩, fun h => ?_⟩
    · rw [scope_specificity _ _ _ c hc'.1 (fun _ => hc'.2) h, Option.map_some, nestSpc_map]
    · rw [scope_specificity_unscoped _ _ _ _ c hc'.1 (fun _ => hc'.2) h, Option.map_some, nestSpc_map]

/-! ## The cascade -/

/-- The specificity with which a rule applies to the element at `p`: that of its most specific
    matching complex selector, or `none` (sec-normative-references-css, sec-scoped-styles). -/
def ruleSpc {α : Type} (o : Opq α) (r : FlatRule) (p : Pos α) : Option Spc :=
  match r.sel.filter (fun c => matchCx o c p) with
  | [] => none
  | l => some (maxSpc (l.map effSpc))

/-- The rule whose declaration of the property `q` wins for the element at `p`, among rules of one
    origin and layer without `!important`: the most specific one, and the last one of these (CSS
    Cascading and Inheritance, sec-normative-references-css). -/
def winner {α : Type} (o : Opq α) (q : String) (p : Pos α) : List FlatRule → Option (Spc × FlatRule)
  | [] => none
  | r :: rs =>
    match ruleSpc o r p, r.props.contains q, winner o q p rs with
    | some s, true, some (s', r') => if s.le s' then some (s', r') else some (s, r)
    | some s, true, none => some (s, r)
    | _, _, w => w

/-- `winner` finds a rule that applies and declares the property, at least as specific as every other
    such rule (sec-normative-references-css, css.scope.specificity). -/
theorem winner_most_specific {α : Type} (o : Opq α) (q : String) (p : Pos α) (rules : List FlatRule)
    (r : FlatRule) (s : Spc) (hr : r ∈ rules) (hs : ruleSpc o r p = some s)
    (hq : r.props.contains q = true) :
    ∃ w s', winner o q p rules = some (s', w) ∧ w ∈ rules ∧ ruleSpc o w p = some s' ∧
      w.props.contains q = true ∧ s.le s' := by
  induction rules with
  | nil => exact absurd hr (by simp)
  | cons x xs ih =>
    have tail : ∀ s' w, winner o q p xs = some (s', w) →
        w ∈ xs ∧ ruleSpc o w p = some s' ∧ w.props.contains q = true := by
      clear ih hr
      induction xs with
      | nil => intro s' w h; simp [winner] at h
      | cons y ys ih2 =>
        intro s' w h
        rw [winner] at h
        split at h
        · rename_i s1 s2 r2 h1 h2 h3
          split at h
          · cases h
            have := ih2 _ _ h3
            exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
          · cases h
            exact ⟨List.mem_cons_self .., h1, h2⟩
        · rename_i s1 h1 h2 h3
          cases h
          exact ⟨List.mem_cons_self .., h1, h2⟩
        · have := ih2 _ _ h
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [winner, hs, hq]
      cases hw : winner o q p xs with
      | none => exact ⟨r, s, rfl, List.mem_cons_self .., hs, hq, Spc.le_refl _⟩
      | some x =>
        obtain ⟨s', w⟩ := x
        have ht := tail _ _ hw
        simp only
        split
        · rename_i hle
          exact ⟨w, s', rfl, List.mem_cons_of_mem _ ht.1, ht.2.1, ht.2.2, hle⟩
        · exact ⟨r, s, rfl, List.mem_cons_self .., hs, hq, Spc.le_refl _⟩
    · obtain ⟨w, s', h1, h2, h3, h4, h5⟩ := ih hr
      rw [winner, h1]
      split
      · rename_i s1 s2 r2 hx hx2 heq
        cases heq
        split
        · exact ⟨w, s', rfl, List.mem_cons_of_mem _ h2, h3, h4, h5⟩
        · rename_i hle
          exact ⟨x, s1, rfl, List.mem_cons_self .., hx, hx2,
            Spc.le_trans h5 ((Spc.le_total s1 s').resolve_left hle)⟩
      · rename_i heq; exact absurd heq (by simp)
      · exact ⟨w, s', rfl, List.mem_cons_of_mem _ h2, h3, h4, h5⟩

end SvelteStyle.Pkg17Styling08
