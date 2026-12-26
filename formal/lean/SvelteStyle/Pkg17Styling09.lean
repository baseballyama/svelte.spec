/-
  Annex D.8 (SvelteStyle), work package 17-styling-09: the effective style sheet as a style sheet
  (sec-effective-style-sheet), with its at-rules, preludes, declarations, their order, and its keyframes
  (sec-css-keyframes-effective).

  `effSheet` gives a list of items: `effItemsG` of `Pkg17Styling07Sheet` before nesting is resolved, after the
  keyframes part `kfSheet` of `FullSheet`. This module has the definitions, and the theorems that need no
  document: css.scope.at-rules, css.scope.at-rules-other, css.keyframes.unused-exempt.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.Pkg17Styling07Rules

namespace SvelteStyle.Pkg17Styling09

open SvelteStyle SvelteStyle.Pkg17Styling08 SvelteStyle.Pkg17Styling05 SvelteStyle.Pkg17Styling07

/-! ## The effective style sheet as items -/

/-- Steps 1 to 4 of sec-effective-style-sheet, and the first and last sentence of step 5: `hp` is whether the items are
    in the block of a rule (with a parent rule), `b` whether an ancestor rule has local selectors, `g` whether they are in
    the block of a global block rule. The items keep their order; at-rules keep their names and preludes; the content
    of keyframes at-rules is unchanged. -/
def scopeI (env : Env) (m : Marks) (hp b g : Bool) : List Item → List Item
  | [] => []
  | .rule sel block :: is =>
    if g then
      if isLoneGlobal sel then scopeI env m hp b true block ++ scopeI env m hp b g is
      else .rule (sel.flatMap (scC [] [] hp b)) (scopeI env m true b true block) :: scopeI env m hp b g is
    else if (usedOf m.used sel).isEmpty then scopeI env m hp b g is
    else if isLoneGlobal sel then scopeI env m hp b true block ++ scopeI env m hp b g is
    else
      .rule ((usedOf m.used sel).flatMap (scC m.rels (unusedArgs m.used sel) hp b))
        (scopeI env m true (b || hasLocal env sel) (isGlobalBlockRule sel) block) :: scopeI env m hp b g is
  | .at n p (some bl) :: is =>
    .at n p (some (if isKeyframes n then bl else scopeI env m hp b g bl)) :: scopeI env m hp b g is
  | .at n p none :: is => .at n p none :: scopeI env m hp b g is
  | .decl p v :: is => .decl p v :: scopeI env m hp b g is

/-- **The effective style sheet** (sec-effective-style-sheet) of a style sheet with the marks `m`, as a style sheet; `sk` gives
    the scoped keyframes names (sec-css-keyframes-effective). -/
def effSheet (sk : String → String) (sheet : List Item) (m : Marks) : List Item :=
  scopeI (envOf sheet) m false false false (kfSheet sk sheet)

/-! ## Rules inside at-rules -/

/-- The items with each at-rule that has a block, other than keyframes, replaced by the content of the block, at any
    depth: what is inside an at-rule is then beside it (css.scope.at-rules). -/
def splice : List Item → List Item
  | [] => []
  | .rule sel block :: is => .rule sel (splice block) :: splice is
  | .at n p (some b) :: is => if isKeyframes n then .at n p (some b) :: splice is else splice b ++ splice is
  | .at n p none :: is => .at n p none :: splice is
  | .decl p v :: is => .decl p v :: splice is

theorem scopeI_append (env : Env) (m : Marks) (hp b g : Bool) (l2 : List Item) : ∀ l1 : List Item,
    scopeI env m hp b g (l1 ++ l2) = scopeI env m hp b g l1 ++ scopeI env m hp b g l2
  | [] => by simp [scopeI]
  | .rule sel block :: is => by
    have ih := scopeI_append env m hp b g l2 is
    simp only [List.cons_append, scopeI, ih]
    repeat' split
    all_goals simp
  | .at n p (some bl) :: is => by simp only [List.cons_append, scopeI, scopeI_append env m hp b g l2 is]
  | .at n p none :: is => by simp only [List.cons_append, scopeI, scopeI_append env m hp b g l2 is]
  | .decl p v :: is => by simp only [List.cons_append, scopeI, scopeI_append env m hp b g l2 is]

theorem splice_append (l2 : List Item) : ∀ l1 : List Item, splice (l1 ++ l2) = splice l1 ++ splice l2
  | [] => by simp [splice]
  | .rule sel block :: is => by simp only [List.cons_append, splice, splice_append l2 is]
  | .at n p (some bl) :: is => by simp only [List.cons_append, splice, splice_append l2 is]; split <;> simp
  | .at n p none :: is => by simp only [List.cons_append, splice, splice_append l2 is]
  | .decl p v :: is => by simp only [List.cons_append, splice, splice_append l2 is]

theorem scopeI_splice (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g : Bool),
    scopeI env m hp b g (splice l) = splice (scopeI env m hp b g l)
  | [], _, _, _ => by simp [scopeI, splice]
  | .rule sel block :: is, hp, b, g => by
    have h1 := scopeI_splice env m block
    have h2 := scopeI_splice env m is
    simp only [splice, scopeI, h1, h2]
    repeat' split
    all_goals simp [splice, splice_append]
  | .at n p (some bl) :: is, hp, b, g => by
    have h1 := scopeI_splice env m bl
    have h2 := scopeI_splice env m is
    by_cases hk : isKeyframes n = true <;> simp [splice, scopeI, hk, h1, h2, scopeI_append]
  | .at n p none :: is, hp, b, g => by simp only [splice, scopeI, scopeI_splice env m is]
  | .decl p v :: is, hp, b, g => by simp only [splice, scopeI, scopeI_splice env m is]

theorem kfItems_append (sk : String → String) (L : List String) (g : Bool) (l2 : List Item) : ∀ l1 : List Item,
    kfItems sk L g (l1 ++ l2) = kfItems sk L g l1 ++ kfItems sk L g l2
  | [] => by simp [kfItems]
  | .rule sel block :: is => by simp only [List.cons_append, kfItems, kfItems_append sk L g l2 is]
  | .at n p none :: is => by simp only [List.cons_append, kfItems, kfItems_append sk L g l2 is]
  | .at n p (some b) :: is => by simp only [List.cons_append, kfItems, kfItems_append sk L g l2 is]
  | .decl p v :: is => by simp only [List.cons_append, kfItems, kfItems_append sk L g l2 is]

theorem kfItems_splice (sk : String → String) (L : List String) : ∀ (l : List Item) (g : Bool),
    kfItems sk L g (splice l) = splice (kfItems sk L g l)
  | [], _ => by simp [kfItems, splice]
  | .rule sel block :: is, g => by simp only [splice, kfItems, kfItems_splice sk L block, kfItems_splice sk L is]
  | .at n p (some bl) :: is, g => by
    have h1 := kfItems_splice sk L bl
    have h2 := kfItems_splice sk L is
    by_cases hk : isKeyframes n = true <;> simp [splice, kfItems, hk, h1, h2, kfItems_append]
  | .at n p none :: is, g => by
    have h2 := kfItems_splice sk L is
    by_cases hk : isKeyframes n = true <;> simp [splice, kfItems, hk, h2]
  | .decl p v :: is, g => by simp only [splice, kfItems, kfItems_splice sk L is]

theorem localKf_append (g : Bool) (l2 : List Item) : ∀ l1 : List Item,
    localKfItems g (l1 ++ l2) = localKfItems g l1 ++ localKfItems g l2
  | [] => by simp [localKfItems]
  | .rule sel block :: is => by simp only [List.cons_append, localKfItems, localKf_append g l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, localKfItems, localKf_append g l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, localKfItems, localKf_append g l2 is, List.append_assoc]
  | .decl p v :: is => by simp only [List.cons_append, localKfItems, localKf_append g l2 is]

theorem localKf_splice : ∀ (l : List Item) (g : Bool), localKfItems g (splice l) = localKfItems g l
  | [], _ => by simp [splice]
  | .rule sel block :: is, g => by simp only [splice, localKfItems, localKf_splice block, localKf_splice is]
  | .at n p (some bl) :: is, g => by
    have h1 := localKf_splice bl g
    have h2 := localKf_splice is g
    by_cases hk : isKeyframes n = true <;> simp [splice, localKfItems, hk, h1, h2, localKf_append]
  | .at n p none :: is, g => by simp only [splice, localKfItems, localKf_splice is]
  | .decl p v :: is, g => by simp only [splice, localKfItems, localKf_splice is]

theorem afterBlock_append (l2 : List Item) : ∀ l1 : List Item,
    afterBlockItems (l1 ++ l2) = afterBlockItems l1 ++ afterBlockItems l2
  | [] => by simp [afterBlockItems]
  | .rule sel block :: is => by simp only [List.cons_append, afterBlockItems, afterBlock_append l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, afterBlockItems, afterBlock_append l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, afterBlockItems, afterBlock_append l2 is]
  | .decl p v :: is => by simp only [List.cons_append, afterBlockItems, afterBlock_append l2 is]

theorem afterBlock_splice : ∀ l : List Item, afterBlockItems (splice l) = afterBlockItems l
  | [] => by simp [splice]
  | .rule sel block :: is => by simp only [splice, afterBlockItems, afterBlock_splice block, afterBlock_splice is]
  | .at n p (some bl) :: is => by
    have h1 := afterBlock_splice bl
    have h2 := afterBlock_splice is
    by_cases hk : isKeyframes n = true <;> simp [splice, afterBlockItems, hk, h1, h2, afterBlock_append]
  | .at n p none :: is => by simp only [splice, afterBlockItems, afterBlock_splice is]
  | .decl p v :: is => by simp only [splice, afterBlockItems, afterBlock_splice is]

theorem envOf_splice (sheet : List Item) (sx : Bool) : envOf (splice sheet) sx = envOf sheet sx := by
  simp only [envOf, afterBlock_splice]

theorem marks_assoc (a b c : Marks) : a ++ b ++ c = a ++ (b ++ c) := by
  show (⟨(a.els ++ b.els) ++ c.els, (a.rels ++ b.rels) ++ c.rels, (a.used ++ b.used) ++ c.used⟩ : Marks) =
    ⟨a.els ++ (b.els ++ c.els), a.rels ++ (b.rels ++ c.rels), a.used ++ (b.used ++ c.used)⟩
  simp only [List.append_assoc]

theorem marks_nil (a : Marks) : ({} : Marks) ++ a = a := rfl

section
variable (P : AParams) (env : Env) (fuel : Nat) (els : List TRef)

theorem prune_append (l2 : List Item) : ∀ (l1 : List Item) (rc : RCtx),
    pruneItemsP P env fuel els rc (l1 ++ l2) = pruneItemsP P env fuel els rc l1 ++ pruneItemsP P env fuel els rc l2
  | [], rc => by simp only [List.nil_append, pruneItemsP, marks_nil]
  | .rule sel block :: is, rc => by simp only [List.cons_append, pruneItemsP, prune_append l2 is, marks_assoc]
  | .at n p (some b) :: is, rc => by simp only [List.cons_append, pruneItemsP, prune_append l2 is, marks_assoc]
  | .at n p none :: is, rc => by simp only [List.cons_append, pruneItemsP, prune_append l2 is]
  | .decl p v :: is, rc => by simp only [List.cons_append, pruneItemsP, prune_append l2 is]

theorem prune_splice : ∀ (l : List Item) (rc : RCtx),
    pruneItemsP P env fuel els rc (splice l) = pruneItemsP P env fuel els rc l
  | [], rc => by simp [splice]
  | .rule sel block :: is, rc => by simp only [splice, pruneItemsP, prune_splice block, prune_splice is]
  | .at n p (some bl) :: is, rc => by
    have h1 := prune_splice bl
    have h2 := prune_splice is
    by_cases hk : isKeyframes n = true <;> simp [splice, pruneItemsP, hk, h1, h2, prune_append]
  | .at n p none :: is, rc => by simp only [splice, pruneItemsP, prune_splice is]
  | .decl p v :: is, rc => by simp only [splice, pruneItemsP, prune_splice is]

end

theorem cost_append (l2 : List Item) : ∀ (l1 : List Item) (rc : RCtx),
    itemsCost rc (l1 ++ l2) = max (itemsCost rc l1) (itemsCost rc l2)
  | [], rc => by simp [itemsCost]
  | .rule sel block :: is, rc => by simp only [List.cons_append, itemsCost, cost_append l2 is, Nat.max_assoc]
  | .at n p (some b) :: is, rc => by simp only [List.cons_append, itemsCost, cost_append l2 is, Nat.max_assoc]
  | .at n p none :: is, rc => by simp only [List.cons_append, itemsCost, cost_append l2 is]
  | .decl p v :: is, rc => by simp only [List.cons_append, itemsCost, cost_append l2 is]

theorem cost_splice : ∀ (l : List Item) (rc : RCtx), itemsCost rc (splice l) = itemsCost rc l
  | [], rc => by simp [splice]
  | .rule sel block :: is, rc => by simp only [splice, itemsCost, cost_splice block, cost_splice is]
  | .at n p (some bl) :: is, rc => by
    have h1 := cost_splice bl
    have h2 := cost_splice is
    by_cases hk : isKeyframes n = true <;> simp [splice, itemsCost, hk, h1, h2, cost_append]
  | .at n p none :: is, rc => by simp only [splice, itemsCost, cost_splice is]
  | .decl p v :: is, rc => by simp only [splice, itemsCost, cost_splice is]

theorem occ_append (env : Env) (l2 : List Item) : ∀ (l1 : List Item) (rc : RCtx),
    occItems env rc (l1 ++ l2) = occItems env rc l1 ++ occItems env rc l2
  | [], rc => by simp [occItems]
  | .rule sel block :: is, rc => by simp only [List.cons_append, occItems, occ_append env l2 is, List.append_assoc]
  | .at n p (some b) :: is, rc => by simp only [List.cons_append, occItems, occ_append env l2 is, List.append_assoc]
  | .at n p none :: is, rc => by simp only [List.cons_append, occItems, occ_append env l2 is]
  | .decl p v :: is, rc => by simp only [List.cons_append, occItems, occ_append env l2 is]

theorem occ_splice (env : Env) : ∀ (l : List Item) (rc : RCtx), occItems env rc (splice l) = occItems env rc l
  | [], rc => by simp [splice]
  | .rule sel block :: is, rc => by simp only [splice, occItems, occ_splice env block, occ_splice env is]
  | .at n p (some bl) :: is, rc => by
    have h1 := occ_splice env bl
    have h2 := occ_splice env is
    by_cases hk : isKeyframes n = true <;> simp [splice, occItems, hk, h1, h2, occ_append]
  | .at n p none :: is, rc => by simp only [splice, occItems, occ_splice env is]
  | .decl p v :: is, rc => by simp only [splice, occItems, occ_splice env is]

/-- The analysis gives the same marks to the selectors inside at-rules as if they were beside them
    (css.scope.at-rules, sec-prunestylesheet). -/
theorem pruneU_splice (P : AParams) (sheet : List Item) (t : List Node) : pruneU P (splice sheet) t = pruneU P sheet t := by
  simp only [pruneU, stepOne, envOf_splice, prune_splice, cost_splice, occ_splice]

theorem wItems_append (used : List Nat) (l2 : List Item) : ∀ l1 : List Item,
    wItems used (l1 ++ l2) = wItems used l1 ++ wItems used l2
  | [] => by simp [wItems]
  | .rule sel block :: is => by simp only [List.cons_append, wItems, wItems_append used l2 is, List.append_assoc]
  | .at n p (some b) :: is => by simp only [List.cons_append, wItems, wItems_append used l2 is, List.append_assoc]
  | .at n p none :: is => by simp only [List.cons_append, wItems, wItems_append used l2 is]
  | .decl p v :: is => by simp only [List.cons_append, wItems, wItems_append used l2 is]

theorem wItems_splice (used : List Nat) : ∀ l : List Item, wItems used (splice l) = wItems used l
  | [] => by simp [splice]
  | .rule sel block :: is => by simp only [splice, wItems, wItems_splice used block, wItems_splice used is]
  | .at n p (some bl) :: is => by
    have h1 := wItems_splice used bl
    have h2 := wItems_splice used is
    by_cases hk : isKeyframes n = true <;> simp [splice, wItems, hk, h1, h2, wItems_append]
  | .at n p none :: is => by simp only [splice, wItems, wItems_splice used is]
  | .decl p v :: is => by simp only [splice, wItems, wItems_splice used is]

/-- **css.scope.at-rules.** Take the rules out of the at-rules around them, at any depth (`splice`): the analysis marks
    and reports the same selectors, and the effective style sheet is the one of the style sheet as written, with its rules
    taken out of the at-rules in the same way. So a rule inside `@media`, `@supports`, `@layer` and `@container` (and in any
    other at-rule that is not a keyframes at-rule) is kept or removed, and gets the effective selectors, exactly as if
    it were written at the place of the at-rule: as a top-level rule, or as a nested rule if the at-rule is in a rule. (That the
    at-rule itself is kept around it is `rest_kept`.) -/
theorem at_as_top (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) :
    effSheet sk (splice sheet) (pruneU P (splice sheet) t) = splice (effSheet sk sheet (pruneU P sheet t)) ∧
      warnings P (splice sheet) t = warnings P sheet t := by
  constructor
  · simp only [effSheet, kfSheet, localKeyframes, envOf_splice, pruneU_splice, localKf_splice, kfItems_splice, scopeI_splice]
  · simp only [warnings, pruneU_splice, wItems_splice]

/-! ## At-rules, declarations and their order -/

/-- Steps 1 and 3 of sec-effective-style-sheet, and nothing else: the rules outside the blocks of global block rules
    without a used complex selector are removed with their blocks, and each lone global block is replaced by its contents. -/
def keptI (used : List Nat) (g : Bool) : List Item → List Item
  | [] => []
  | .rule sel block :: is =>
    if !g && (usedOf used sel).isEmpty then keptI used g is
    else if isLoneGlobal sel then keptI used true block ++ keptI used g is
    else .rule sel (keptI used (g || isGlobalBlockRule sel) block) :: keptI used g is
  | .at n p (some b) :: is => .at n p (some (if isKeyframes n then b else keptI used g b)) :: keptI used g is
  | .at n p none :: is => .at n p none :: keptI used g is
  | .decl p v :: is => .decl p v :: keptI used g is

/-- The items without what the effective style sheet changes: the selector lists of rules, the names of keyframes and the
    values of `animation` and `animation-name` declarations are left out; every item stays at its place. -/
def erase : List Item → List Item
  | [] => []
  | .rule _ block :: is => .rule [] (erase block) :: erase is
  | .at n p (some b) :: is => (if isKeyframes n then .at n "" (some b) else .at n p (some (erase b))) :: erase is
  | .at n p none :: is => .at n (if isKeyframes n then "" else p) none :: erase is
  | .decl p v :: is => .decl p (if isAnimationProp p then "" else v) :: erase is

theorem erase_append (l2 : List Item) : ∀ l1 : List Item, erase (l1 ++ l2) = erase l1 ++ erase l2
  | [] => by simp [erase]
  | .rule sel block :: is => by simp only [List.cons_append, erase, erase_append l2 is]
  | .at n p (some b) :: is => by simp only [List.cons_append, erase, erase_append l2 is]
  | .at n p none :: is => by simp only [List.cons_append, erase, erase_append l2 is]
  | .decl p v :: is => by simp only [List.cons_append, erase, erase_append l2 is]

theorem erase_scope (sk : String → String) (L : List String) (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g k : Bool),
    erase (scopeI env m hp b g (kfItems sk L k l)) = erase (keptI m.used g l)
  | [], _, _, _, _ => by simp [scopeI, kfItems, keptI]
  | .rule sel block :: is, hp, b, g, k => by
    have h1 := erase_scope sk L env m block
    have h2 := erase_scope sk L env m is
    cases g with
    | true =>
      simp only [kfItems, scopeI, keptI]
      by_cases hl : isLoneGlobal sel = true <;> simp [hl, erase, erase_append, h1, h2]
    | false =>
      simp only [kfItems, scopeI, keptI]
      by_cases hu : (usedOf m.used sel).isEmpty = true <;> by_cases hl : isLoneGlobal sel = true <;>
        simp [hu, hl, erase, erase_append, h1, h2]
  | .at n p (some bl) :: is, hp, b, g, k => by
    have h1 := erase_scope sk L env m bl
    have h2 := erase_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, keptI, erase, hk, h1, h2]
  | .at n p none :: is, hp, b, g, k => by
    have h2 := erase_scope sk L env m is
    by_cases hk : isKeyframes n = true <;> simp [kfItems, scopeI, keptI, erase, hk, h2]
  | .decl p v :: is, hp, b, g, k => by
    have h2 := erase_scope sk L env m is
    by_cases hk : isAnimationProp p = true <;> simp [kfItems, scopeI, keptI, erase, hk, h2]

/-- **css.scope.at-rules-other.** Apart from the selectors, the names of keyframes and the values of `animation` and
    `animation-name` declarations, the effective style sheet is the style sheet as written without its removed rules (`keptI`):
    every at-rule, known or unknown, with or without a block, in a rule or not, has its name and its prelude, its
    place and its order among the others (so `@layer` statements declare the layers in the same order), and the declarations
    and at-rules in its block; every other declaration of a rule is unchanged, also after an at-rule without a block; and the
    content of keyframes at-rules is unchanged. For all marks. -/
theorem rest_kept (sk : String → String) (sheet : List Item) (m : Marks) :
    erase (effSheet sk sheet m) = erase (keptI m.used false sheet) :=
  erase_scope sk _ _ m sheet false false false false

/-- The items without the at-rules that have no block, at any depth. -/
def noStmt : List Item → List Item
  | [] => []
  | .rule sel block :: is => .rule sel (noStmt block) :: noStmt is
  | .at n p (some b) :: is => .at n p (some (if isKeyframes n then b else noStmt b)) :: noStmt is
  | .at n p none :: is => if isKeyframes n then .at n p none :: noStmt is else noStmt is
  | .decl p v :: is => .decl p v :: noStmt is

theorem noStmt_append (l2 : List Item) : ∀ l1 : List Item, noStmt (l1 ++ l2) = noStmt l1 ++ noStmt l2
  | [] => by simp [noStmt]
  | .rule sel block :: is => by simp only [List.cons_append, noStmt, noStmt_append l2 is]
  | .at n p (some b) :: is => by simp only [List.cons_append, noStmt, noStmt_append l2 is]
  | .at n p none :: is => by simp only [List.cons_append, noStmt, noStmt_append l2 is]; split <;> simp
  | .decl p v :: is => by simp only [List.cons_append, noStmt, noStmt_append l2 is]

theorem scopeI_noStmt (env : Env) (m : Marks) : ∀ (l : List Item) (hp b g : Bool),
    scopeI env m hp b g (noStmt l) = noStmt (scopeI env m hp b g l)
  | [], _, _, _ => by simp [scopeI, noStmt]
  | .rule sel block :: is, hp, b, g => by
    have h1 := scopeI_noStmt env m block
    have h2 := scopeI_noStmt env m is
    simp only [noStmt, scopeI, h1, h2]
    repeat' split
    all_goals simp [noStmt, noStmt_append]
  | .at n p (some bl) :: is, hp, b, g => by
    have h1 := scopeI_noStmt env m bl
    have h2 := scopeI_noStmt env m is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, scopeI, hk, h1, h2]
  | .at n p none :: is, hp, b, g => by
    have h2 := scopeI_noStmt env m is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, scopeI, hk, h2]
  | .decl p v :: is, hp, b, g => by simp only [noStmt, scopeI, scopeI_noStmt env m is]

theorem kfItems_noStmt (sk : String → String) (L : List String) : ∀ (l : List Item) (g : Bool),
    kfItems sk L g (noStmt l) = noStmt (kfItems sk L g l)
  | [], _ => by simp [kfItems, noStmt]
  | .rule sel block :: is, g => by simp only [noStmt, kfItems, kfItems_noStmt sk L block, kfItems_noStmt sk L is]
  | .at n p (some bl) :: is, g => by
    have h1 := kfItems_noStmt sk L bl
    have h2 := kfItems_noStmt sk L is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, kfItems, hk, h1, h2]
  | .at n p none :: is, g => by
    have h2 := kfItems_noStmt sk L is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, kfItems, hk, h2]
  | .decl p v :: is, g => by simp only [noStmt, kfItems, kfItems_noStmt sk L is]

theorem localKf_noStmt : ∀ (l : List Item) (g : Bool), localKfItems g (noStmt l) = localKfItems g l
  | [], _ => by simp [noStmt]
  | .rule sel block :: is, g => by simp only [noStmt, localKfItems, localKf_noStmt block, localKf_noStmt is]
  | .at n p (some bl) :: is, g => by
    have h1 := localKf_noStmt bl g
    have h2 := localKf_noStmt is g
    by_cases hk : isKeyframes n = true <;> simp [noStmt, localKfItems, hk, h1, h2]
  | .at n p none :: is, g => by
    have h2 := localKf_noStmt is g
    by_cases hk : isKeyframes n = true <;> simp [noStmt, localKfItems, hk, h2]
  | .decl p v :: is, g => by simp only [noStmt, localKfItems, localKf_noStmt is]

theorem afterBlock_noStmt : ∀ l : List Item, afterBlockItems (noStmt l) = afterBlockItems l
  | [] => by simp [noStmt]
  | .rule sel block :: is => by simp only [noStmt, afterBlockItems, afterBlock_noStmt block, afterBlock_noStmt is]
  | .at n p (some bl) :: is => by
    have h1 := afterBlock_noStmt bl
    have h2 := afterBlock_noStmt is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, afterBlockItems, hk, h1, h2]
  | .at n p none :: is => by simp only [noStmt]; split <;> simp only [afterBlockItems, afterBlock_noStmt is]
  | .decl p v :: is => by simp only [noStmt, afterBlockItems, afterBlock_noStmt is]

theorem prune_noStmt (P : AParams) (env : Env) (fuel : Nat) (els : List TRef) : ∀ (l : List Item) (rc : RCtx),
    pruneItemsP P env fuel els rc (noStmt l) = pruneItemsP P env fuel els rc l
  | [], rc => by simp [noStmt]
  | .rule sel block :: is, rc => by
    simp only [noStmt, pruneItemsP, prune_noStmt P env fuel els block, prune_noStmt P env fuel els is]
  | .at n p (some bl) :: is, rc => by
    have h1 := prune_noStmt P env fuel els bl
    have h2 := prune_noStmt P env fuel els is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, pruneItemsP, hk, h1, h2]
  | .at n p none :: is, rc => by simp only [noStmt]; split <;> simp only [pruneItemsP, prune_noStmt P env fuel els is]
  | .decl p v :: is, rc => by simp only [noStmt, pruneItemsP, prune_noStmt P env fuel els is]

theorem cost_noStmt : ∀ (l : List Item) (rc : RCtx), itemsCost rc (noStmt l) = itemsCost rc l
  | [], rc => by simp [noStmt]
  | .rule sel block :: is, rc => by simp only [noStmt, itemsCost, cost_noStmt block, cost_noStmt is]
  | .at n p (some bl) :: is, rc => by
    have h1 := cost_noStmt bl
    have h2 := cost_noStmt is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, itemsCost, hk, h1, h2]
  | .at n p none :: is, rc => by simp only [noStmt]; split <;> simp only [itemsCost, cost_noStmt is]
  | .decl p v :: is, rc => by simp only [noStmt, itemsCost, cost_noStmt is]

theorem occ_noStmt (env : Env) : ∀ (l : List Item) (rc : RCtx), occItems env rc (noStmt l) = occItems env rc l
  | [], rc => by simp [noStmt]
  | .rule sel block :: is, rc => by simp only [noStmt, occItems, occ_noStmt env block, occ_noStmt env is]
  | .at n p (some bl) :: is, rc => by
    have h1 := occ_noStmt env bl
    have h2 := occ_noStmt env is
    by_cases hk : isKeyframes n = true <;> simp [noStmt, occItems, hk, h1, h2]
  | .at n p none :: is, rc => by simp only [noStmt]; split <;> simp only [occItems, occ_noStmt env is]
  | .decl p v :: is, rc => by simp only [noStmt, occItems, occ_noStmt env is]

/-- **css.scope.at-rules-other, at-rules without a block.** Leave out every at-rule without a block (`@apply --x;` in a rule,
    `@layer a, b;`, an unknown one), at any depth (`noStmt`): the marks are the same, and the effective style sheet is the
    effective style sheet of the style sheet as written with the same at-rules left out. So such an at-rule changes no
    selector, no declaration and no other rule. -/
theorem statement_at (sk : String → String) (P : AParams) (sheet : List Item) (t : List Node) :
    pruneU P (noStmt sheet) t = pruneU P sheet t ∧
      effSheet sk (noStmt sheet) (pruneU P sheet t) = noStmt (effSheet sk sheet (pruneU P sheet t)) := by
  constructor
  · simp only [pruneU, stepOne, envOf, afterBlock_noStmt, prune_noStmt, cost_noStmt, occ_noStmt]
  · simp only [effSheet, kfSheet, localKeyframes, envOf, afterBlock_noStmt, localKf_noStmt, kfItems_noStmt, scopeI_noStmt]

end SvelteStyle.Pkg17Styling09
