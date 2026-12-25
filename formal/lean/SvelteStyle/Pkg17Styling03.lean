/-
  Annex D.8 (SvelteStyle), work package 17-styling-03: the early errors of style sheets
  (sec-style-early-errors-list), stated for every style sheet.

  This file defines what the requirements speak about, independently of the checks of `sheetErrors`:
  the rules of a style sheet at any depth with the rules that contain them (`RuleIn`), the complex
  selectors in pseudo-class arguments at any depth (`ArgOf`), the occurrences of the nesting selector
  (`NestAt`), and one condition for each requirement. The theorems are in
  `Pkg17Styling03Iff.lean` (`sheetErrors`, the subcommand `css-errors`) and
  `Pkg17Styling03Static.lean` (`SvelteStatic.Css.sheetDiags`, the subcommand `check-codes`).
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullErrors

namespace SvelteStyle.Pkg17Styling03

open SvelteStyle

/-! ## Rules, complex selectors and nesting selectors of a style sheet -/

/-- `RuleIn anc items up sel block`: the rule with the selector list `sel` and the block `block`
    occurs in `items`, a style sheet or a block that the rules with the selector lists `anc` contain
    (the closest one first); `up` are the selector lists of the rules that contain the rule. The
    parent rule is the first of them (sec-style-sheet-abstract-syntax): the closest rule whose block
    contains the rule, directly or inside at-rules. A rule inside only at-rules has none. -/
inductive RuleIn : List (List Cx) → List Item → List (List Cx) → List Cx → List Item → Prop
  | here {anc items sel block} : .rule sel block ∈ items → RuleIn anc items anc sel block
  | rule {anc items p b up sel block} : .rule p b ∈ items → RuleIn (p :: anc) b up sel block →
      RuleIn anc items up sel block
  | at {anc items n q b up sel block} : .at n q (some b) ∈ items → RuleIn anc b up sel block →
      RuleIn anc items up sel block

/-- The rule `sel { block }` occurs in the style sheet, inside the rules with the selector lists `up`
    (sec-style-sheet-abstract-syntax). -/
def InSheet (sheet : List Item) (up : List (List Cx)) (sel : List Cx) (block : List Item) : Prop :=
  RuleIn [] sheet up sel block

/-- `ArgOf cs c`: the complex selector `c` is in the arguments of a pseudo-class of one of the complex
    selectors `cs`, or in those of a pseudo-class of such an argument, at any depth. The arguments of
    a pseudo-element are not examined (sec-style-early-errors-list). -/
inductive ArgOf : List Cx → Cx → Prop
  | here {cs c r n a c'} : c ∈ cs → r ∈ c.rels → .pc n (some a) ∈ r.sels → c' ∈ a → ArgOf cs c'
  | deep {cs c r n a c'} : c ∈ cs → r ∈ c.rels → .pc n (some a) ∈ r.sels → ArgOf a c' → ArgOf cs c'

/-- `c` is a complex selector of the selector list `sel` of a rule, at the top level or in
    pseudo-class arguments (sec-style-early-errors-list). -/
def Examined (sel : List Cx) (c : Cx) : Prop := c ∈ sel ∨ ArgOf sel c

/-- `NestAt cs p`: a nesting selector `&` occurs at the position `p` of the complex selectors `cs`. A
    position gives the indices of the complex selector, the relative selector and the simple selector,
    and goes on in the arguments of that simple selector if it is a pseudo-class
    (css.nesting.placement). -/
inductive NestAt : List Cx → List (Nat × Nat × Nat) → Prop
  | here {cs i j k c r} : cs[i]? = some c → c.rels[j]? = some r → r.sels[k]? = some .nest →
      NestAt cs [(i, j, k)]
  | arg {cs i j k c r n a p} : cs[i]? = some c → c.rels[j]? = some r →
      r.sels[k]? = some (.pc n (some a)) → NestAt a p → NestAt cs ((i, j, k) :: p)

/-- The nesting selector at the position `p` of the selector list `sel` is the one that
    css.nesting.placement allows: `sel` is one complex selector, whose first relative selector is
    exactly one `:global(...)`, and `p` is the first simple selector of the first relative selector of
    the first complex selector of its arguments (`:global(&)`, `:global(&.x) div`). -/
def Allowed (sel : List Cx) (p : List (Nat × Nat × Nat)) : Prop :=
  (∃ i j cb a rs, sel = [⟨i, ⟨j, cb, [.pc "global" (some a)]⟩ :: rs⟩]) ∧ p = [(0, 0, 0), (0, 0, 0)]

/-! ## Parts of selectors -/

/-- The relative selector starts a global block (sec-global-blocks). -/
def Starts (r : Rel) : Prop := ∃ ss, r.sels = .pc "global" none :: ss

/-- The complex selector is a lone `:global` (css.global-block.list). -/
def Lone (c : Cx) : Prop := ∃ r, c.rels = [r] ∧ r.sels = [.pc "global" none]

/-- The selector list is that of a lone global block (sec-global-blocks). -/
def LoneBlock (sel : List Cx) : Prop := ∃ c, sel = [c] ∧ Lone c

/-- `g` is the first relative selector of `c` that satisfies IsGlobalRelativeSelector; `pre` are the
    relative selectors before it and `post` those after it (sec-style-early-errors-global-function). -/
def FirstGlobal (c : Cx) (pre : List Rel) (g : Rel) (post : List Rel) : Prop :=
  c.rels = pre ++ g :: post ∧ g.isGlobal = true ∧ ∀ r ∈ pre, r.isGlobal = false

/-- The simple selector at position `k` of `r` is a `:global` pseudo-class with the arguments `a`
    (`none`: without arguments) (sec-style-early-errors-global-function). -/
def GlobalAt (r : Rel) (k : Nat) (a : Option (List Cx)) : Prop := r.sels[k]? = some (.pc "global" a)

/-! ## The conditions of the requirements -/

/-- css.global-block.modifier-start: in a rule without a parent rule, the first relative selector of
    a complex selector starts a global block and has more than one simple selector. -/
def ModifierStart (sheet : List Item) : Prop :=
  ∃ sel block, InSheet sheet [] sel block ∧
    ∃ c ∈ sel, ∃ r rs, c.rels = r :: rs ∧ Starts r ∧ 1 < r.sels.length

/-- css.global-block.modifier: a relative selector contains a bare `:global`, and the first one is not
    its first simple selector. -/
def Modifier (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c ∈ sel, ∃ r ∈ c.rels,
    ∃ pre post, r.sels = pre ++ .pc "global" none :: post ∧ .pc "global" none ∉ pre ∧ pre ≠ []

/-- css.global-block.combinator: a relative selector that starts a global block has the combinator
    `>`, `+`, `~` or `||`. -/
def BlockCombinator (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c ∈ sel, ∃ r ∈ c.rels, Starts r ∧
    (r.comb = some .child ∨ r.comb = some .next ∨ r.comb = some .sub ∨ r.comb = some .column)

/-- css.global-block.list: a lone `:global` in a selector list with more than one complex selector. -/
def LoneInList (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ 1 < sel.length ∧ ∃ c ∈ sel, Lone c

/-- css.global-block.list-mixed: a relative selector of the selector list starts a global block, and
    some complex selector of the list has none that does. -/
def MixedList (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ (∃ c ∈ sel, ∃ r ∈ c.rels, Starts r) ∧
    ∃ c ∈ sel, ∀ r ∈ c.rels, ¬ Starts r

/-- css.global-block.declaration: the block of a lone global block contains a declaration. -/
def LoneDeclaration (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ LoneBlock sel ∧ ∃ p v, .decl p v ∈ block

/-- css.global-block.nested-modifier-start: a rule contains a nesting selector, and its parent rule is
    a lone global block that has no parent rule. -/
def NestedStart (sheet : List Item) : Prop :=
  ∃ parent sel block, InSheet sheet [parent] sel block ∧ LoneBlock parent ∧ ∃ p, NestAt sel p

/-- css.global-block.placement: in a complex selector in pseudo-class arguments, the first relative
    selector that satisfies IsGlobalRelativeSelector starts with a bare `:global`. -/
def BlockPlacement (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, ArgOf sel c ∧
    ∃ pre g post, FirstGlobal c pre g post ∧ Starts g

/-- css.global.placement: the first relative selector g of a complex selector that satisfies
    IsGlobalRelativeSelector has arguments, is neither the first nor the last relative selector, and
    is followed by one that does not satisfy IsGlobalRelativeSelector. -/
def GlobalPlacement (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, Examined sel c ∧
    ∃ pre g post, FirstGlobal c pre g post ∧ (∃ a, GlobalAt g 0 (some a)) ∧ pre ≠ [] ∧ post ≠ [] ∧
      ∃ r ∈ post, r.isGlobal = false

/-- css.global.selector-list: a `:global(...)` that is not the first simple selector of its relative
    selector, and whose arguments begin with a type selector. -/
def TypeNotFirst (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, Examined sel c ∧ ∃ r ∈ c.rels, ∃ k a,
    GlobalAt r k (some a) ∧ k ≠ 0 ∧
    ∃ c' cs r' rs n ns ss, a = c' :: cs ∧ c'.rels = r' :: rs ∧ r'.sels = .type n ns :: ss

/-- css.global.type-after: a type selector immediately after a `:global` pseudo-class, with or
    without arguments. -/
def TypeAfter (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, Examined sel c ∧ ∃ r ∈ c.rels, ∃ k a n ns,
    GlobalAt r k a ∧ r.sels[k + 1]? = some (.type n ns)

/-- css.global.selector: a `:global(...)` with more than one complex selector in its arguments that is
    not the whole complex selector. -/
def SeveralArguments (sheet : List Item) : Prop :=
  ∃ up sel block, InSheet sheet up sel block ∧ ∃ c, Examined sel c ∧ ∃ r ∈ c.rels, ∃ k a,
    GlobalAt r k (some a) ∧ 1 < a.length ∧ (1 < c.rels.length ∨ 1 < r.sels.length)

/-- css.nesting.placement: a nesting selector, other than the one that `Allowed` describes, occurs in
    a rule that has no parent rule. -/
def NestingPlacement (sheet : List Item) : Prop :=
  ∃ sel block, InSheet sheet [] sel block ∧ ∃ p, NestAt sel p ∧ ¬ Allowed sel p

/-- css.selector.leading-combinator: a complex selector of the selector list of a rule without a
    parent rule begins with a combinator. -/
def LeadingCombinator (sheet : List Item) : Prop :=
  ∃ sel block, InSheet sheet [] sel block ∧ ∃ c ∈ sel, ∃ r rs, c.rels = r :: rs ∧ r.comb ≠ none

/-! ## IsGlobalRelativeSelector -/

/-- IsGlobalRelativeSelector(r) (sec-isglobalrelativeselector), as its algorithm states it: the first
    simple selector is a `:global` pseudo-class, and it has no arguments or every simple selector of r
    is a pseudo-element selector or satisfies IsUnscopedPseudoClass. -/
theorem isGlobal_iff (r : Rel) : r.isGlobal = true ↔
    ∃ a ss, r.sels = .pc "global" a :: ss ∧
      (a = none ∨ ∀ s ∈ r.sels, (∃ n b, s = .pe n b) ∨ s.unscopedPC = true) := by
  have hall : ∀ l : List Simple, selsUnscopedOrPE l = true ↔
      ∀ s ∈ l, (∃ n b, s = .pe n b) ∨ s.unscopedPC = true := by
    intro l
    induction l with
    | nil => simp [selsUnscopedOrPE]
    | cons s ss ih =>
      have : s.isPE = true ↔ ∃ n b, s = .pe n b := by cases s <;> simp [Simple.isPE]
      simp [selsUnscopedOrPE, ih, this]
  unfold Rel.isGlobal
  cases hs : r.sels with
  | nil => simp [selsGlobal]
  | cons s ss =>
    constructor
    · intro h
      unfold selsGlobal at h
      split at h
      · cases h
      · rename_i heq; cases heq; exact ⟨none, _, rfl, .inl rfl⟩
      · rename_i heq; cases heq
        refine ⟨_, _, rfl, .inr ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · right; simp [Simple.unscopedPC]
        · exact (hall _).mp h t ht
      · cases h
    · rintro ⟨a, ss', he, h⟩
      cases he
      cases a with
      | none => simp [selsGlobal]
      | some a =>
        simp only [reduceCtorEq, false_or] at h
        simp only [selsGlobal]
        exact (hall _).mpr fun t ht => h t (List.mem_cons_of_mem _ ht)

/-- IsUnscopedPseudoClass(s) (sec-isunscopedpseudoclass), as its algorithm states it. -/
theorem unscoped_iff (s : Simple) : s.unscopedPC = true ↔
    ∃ n a, s = .pc n a ∧ ∀ l, a = some l →
      (∀ c ∈ l, ∀ r ∈ c.rels, r.isGlobal = true) ∨
      (n ≠ "has" ∧ n ≠ "is" ∧ n ≠ "where" ∧ (n = "not" → ∀ c ∈ l, c.rels.length = 1)) := by
  have hrel : ∀ l : List Rel, relsAllGlobal l = true ↔ ∀ r ∈ l, r.isGlobal = true := by
    intro l
    induction l with
    | nil => simp [relsAllGlobal]
    | cons r rs ih => obtain ⟨i, cb, ss⟩ := r; simp [relsAllGlobal, ih, Rel.isGlobal]
  have hcx : ∀ l : List Cx, cxsAllGlobal l = true ↔ ∀ c ∈ l, ∀ r ∈ c.rels, r.isGlobal = true := by
    intro l
    induction l with
    | nil => simp [cxsAllGlobal]
    | cons c cs ih => obtain ⟨i, rs⟩ := c; simp [cxsAllGlobal, ih, hrel]
  have hsg : ∀ l : List Cx, cxsAllSingle l = true ↔ ∀ c ∈ l, c.rels.length = 1 := by
    intro l
    induction l with
    | nil => simp [cxsAllSingle]
    | cons c cs ih => simp [cxsAllSingle, ih]
  cases s with
  | pc n a =>
    cases a with
    | none => exact ⟨fun _ => ⟨n, none, rfl, by simp⟩, fun _ => by simp [Simple.unscopedPC]⟩
    | some l =>
      simp only [Simple.unscopedPC, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, hcx, hsg,
        Simple.pc.injEq]
      constructor
      · intro h
        refine ⟨n, some l, ⟨rfl, rfl⟩, ?_⟩
        intro l' hl; cases hl
        rcases h with h | h
        · exact .inl h
        · refine .inr ⟨h.1.1.1, h.1.1.2, h.1.2, fun hn => ?_⟩
          rcases h.2 with h2 | h2
          · exact absurd hn h2
          · exact h2
      · rintro ⟨n', a', ⟨rfl, rfl⟩, h⟩
        rcases h l rfl with h | ⟨h1, h2, h3, h4⟩
        · exact .inl h
        · refine .inr ⟨⟨⟨h1, h2⟩, h3⟩, ?_⟩
          by_cases hn : n = "not"
          · exact .inr (h4 hn)
          · exact .inl hn
  | _ => simp [Simple.unscopedPC]

end SvelteStyle.Pkg17Styling03
