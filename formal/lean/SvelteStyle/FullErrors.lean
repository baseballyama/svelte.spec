/-
  Annex D.8 (SvelteStyle): the early errors of style sheets (sec-style-early-errors-list): bare
  `:global` and global blocks, `:global(...)`, the nesting selector and leading combinators, on the
  model's selectors (`Item`, `Cx`). The syntax of a style sheet (sec-style-sheet-syntax) is the
  grammar of `SvelteSyntax`; this file starts from its abstract syntax.
  See spec/93-annex-d-formal/08-style.md.
-/
import SvelteStyle.FullAnalysis

namespace SvelteStyle

/-! ## Static properties -/

/-- The position of the first bare `:global` of a compound selector, if any
    (css.global-block.modifier). -/
def firstBareGlobal (sels : List Simple) : Option Nat := sels.findIdx? Simple.isBareGlobal

/-- The simple selector is a type selector, including `*` (css.global.selector-list,
    css.global.type-after). -/
def Simple.isType : Simple → Bool
  | .type .. => true
  | _ => false

/-- The relative selector is a lone `:global`: it consists of a bare `:global` only
    (css.global-block.list). -/
def Rel.loneBare (r : Rel) : Bool :=
  match r.sels with
  | [.pc "global" none] => true
  | _ => false

mutual

/-- The number of nesting selectors in a simple selector, including in the arguments of
    pseudo-classes, not in those of pseudo-elements (css.nesting.placement). -/
def Simple.nestCount : Simple → Nat
  | .nest => 1
  | .pc _ (some a) => cxsNestCount a
  | _ => 0

/-- The number of nesting selectors in complex selectors (css.nesting.placement). -/
def cxsNestCount : List Cx → Nat
  | [] => 0
  | ⟨_, rels⟩ :: cs => relsNestCount rels + cxsNestCount cs

/-- The number of nesting selectors in relative selectors (css.nesting.placement). -/
def relsNestCount : List Rel → Nat
  | [] => 0
  | ⟨_, _, sels⟩ :: rs => selsNestCount sels + relsNestCount rs

/-- The number of nesting selectors in simple selectors (css.nesting.placement). -/
def selsNestCount : List Simple → Nat
  | [] => 0
  | s :: ss => s.nestCount + selsNestCount ss

end

/-- The exception of css.nesting.placement: the selector list is one complex selector whose first
    relative selector is exactly one `:global(...)` whose argument list's first complex selector's
    first relative selector begins with a nesting selector (`:global(&)`, `:global(&.x) div`). -/
def nestException (sel : List Cx) : Bool :=
  match sel with
  | [⟨_, ⟨_, _, [.pc "global" (some (⟨_, ⟨_, _, .nest :: _⟩ :: _⟩ :: _))]⟩ :: _⟩] => true
  | _ => false

/-! ## The early errors of a complex selector -/

/-- The early errors of the `:global` simple selector at position `i` of the relative selector `r`
    of the complex selector `c` (sec-style-early-errors-global-function): css.global.selector-list,
    css.global.type-after and css.global.selector. -/
def globalSimpleErrs (c : Cx) (r : Rel) (i : Nat) (s : Simple) : List String :=
  match s with
  | .pc "global" a =>
    (match a with
      | some (⟨_, ⟨_, _, f :: _⟩ :: _⟩ :: _) =>
        if f.isType && i != 0 then ["css_global_invalid_selector_list"] else []
      | _ => []) ++
    (if (r.sels[i + 1]?.map Simple.isType).getD false then ["css_type_selector_invalid_placement"] else []) ++
    (match a with
      | some l => if l.length > 1 && (c.rels.length > 1 || r.sels.length > 1) then ["css_global_invalid_selector"] else []
      | none => [])
  | _ => []

/-- The early errors of a complex selector that do not depend on its rule beyond whether the rule
    has a parent rule (`hasParent`) and whether the complex selector is in pseudo-class arguments
    (`inArgs`): css.global-block.placement, css.global.placement, the errors of `:global` simple
    selectors (`globalSimpleErrs`) and css.selector.leading-combinator. -/
def cxOwnErrs (hasParent inArgs : Bool) (c : Cx) : List String :=
  let g := c.rels.findIdx? Rel.isGlobal
  (match g with
    | some i =>
      (if inArgs && ((c.rels[i]?.map Rel.startsBlock).getD false) then ["css_global_block_invalid_placement"] else []) ++
      (if ((c.rels[i]?.bind fun r => r.sels.head?).map fun s => match s with
            | .pc "global" (some _) => true
            | _ => false).getD false &&
          i != 0 && i + 1 != c.rels.length &&
          (c.rels.drop (i + 1)).any (fun r => !r.isGlobal)
        then ["css_global_invalid_placement"] else [])
    | none => []) ++
  (c.rels.flatMap fun r => (r.sels.zipIdx.flatMap fun (s, i) => globalSimpleErrs c r i s)) ++
  (if !inArgs && !hasParent && ((c.rels.head?.map fun r => r.comb.isSome).getD false)
    then ["css_selector_invalid"] else [])

mutual

/-- The early errors of the complex selectors `cs` and of the complex selectors in their
    pseudo-class arguments, at any depth (not in pseudo-element arguments,
    sec-style-early-errors-list). -/
def cxsErrs (hasParent inArgs : Bool) : List Cx → List String
  | [] => []
  | ⟨i, rels⟩ :: cs => cxOwnErrs hasParent inArgs ⟨i, rels⟩ ++ relsArgErrs hasParent rels ++
      cxsErrs hasParent inArgs cs

/-- The early errors in the pseudo-class arguments of relative selectors. -/
def relsArgErrs (hasParent : Bool) : List Rel → List String
  | [] => []
  | ⟨_, _, sels⟩ :: rs => selsArgErrs hasParent sels ++ relsArgErrs hasParent rs

/-- The early errors in the pseudo-class arguments of simple selectors. -/
def selsArgErrs (hasParent : Bool) : List Simple → List String
  | [] => []
  | .pc _ (some a) :: ss => cxsErrs hasParent true a ++ selsArgErrs hasParent ss
  | _ :: ss => selsArgErrs hasParent ss

end

/-! ## The early errors of a rule -/

/-- The parent rule of a rule, as the early errors see it: its selector list and whether it has a
    parent rule itself (sec-style-sheet-abstract-syntax). -/
structure ParentInfo where
  sel : List Cx
  hasParent : Bool

/-- The errors of bare `:global` of the relative selector `r` at index `idx` of a complex selector
    of the selector list `sel` of a rule with block `block` (sec-style-early-errors-global-block):
    css.global-block.modifier-start, css.global-block.modifier, css.global-block.combinator,
    css.global-block.list and css.global-block.declaration. -/
def bareGlobalErrs (hasParent : Bool) (sel : List Cx) (block : List Item) (c : Cx) (idx : Nat)
    (r : Rel) : List String :=
  match firstBareGlobal r.sels with
  | some 0 =>
    (if r.sels.length > 1 && idx == 0 && !hasParent then ["css_global_block_invalid_modifier_start"]
      else []) ++
    (if r.comb == some .child || r.comb == some .next || r.comb == some .sub || r.comb == some .column
      then ["css_global_block_invalid_combinator"] else []) ++
    (if c.rels.length == 1 && r.loneBare && sel.length > 1 then ["css_global_block_invalid_list"] else []) ++
    (if c.rels.length == 1 && r.loneBare && sel.length == 1 &&
        block.any (fun | .decl .. => true | _ => false)
      then ["css_global_block_invalid_declaration"] else [])
  | some _ => ["css_global_block_invalid_modifier"]
  | none => []

/-- The rule is a global block rule (sec-global-blocks) and some complex selector of its selector
    list has no relative selector that starts a global block (css.global-block.list-mixed). Both
    parts are properties of the set of complex selectors, so the order of the list does not
    matter. -/
def listMixed (sel : List Cx) : Bool :=
  isGlobalBlockRule sel && sel.any (fun c => !c.rels.any Rel.startsBlock)

/-- The early errors of a rule (sec-style-early-errors-list), whose parent rule is `parent`: the
    errors of its complex selectors, of bare `:global`, css.global-block.list-mixed, and those of
    nesting selectors (css.nesting.placement, css.global-block.nested-modifier-start). -/
def ruleErrs (parent : Option ParentInfo) (sel : List Cx) (block : List Item) : List String :=
  let hasParent := parent.isSome
  cxsErrs hasParent false sel ++
  sel.flatMap (fun c => c.rels.zipIdx.flatMap fun (r, idx) => bareGlobalErrs hasParent sel block c idx r) ++
  (if listMixed sel then ["css_global_block_invalid_list"] else []) ++
  (if !hasParent && cxsNestCount sel > (if nestException sel then 1 else 0)
    then ["css_nesting_selector_invalid_placement"] else []) ++
  (match parent with
    | some p => if cxsNestCount sel > 0 && !p.hasParent && isLoneGlobal p.sel
        then ["css_global_block_invalid_modifier_start"] else []
    | none => [])

mutual

/-- The early errors of the items of a style sheet or of a block whose enclosing rule is `parent`
    (sec-style-early-errors-list). -/
def itemsErrs (parent : Option ParentInfo) : List Item → List String
  | [] => []
  | .rule sel block :: is =>
    ruleErrs parent sel block ++ itemsErrs (some ⟨sel, parent.isSome⟩) block ++ itemsErrs parent is
  | .at _ _ (some b) :: is => itemsErrs parent b ++ itemsErrs parent is
  | _ :: is => itemsErrs parent is

end

/-- The codes of the early errors of a style sheet (sec-style-early-errors-list); when there are
    several, the code of the compile error is one of them, which one is implementation-defined. -/
def sheetErrors (sheet : List Item) : List String := itemsErrs none sheet

/-! ## Theorems -/

theorem cxsErrs_append (hp ia : Bool) (a b : List Cx) :
    cxsErrs hp ia (a ++ b) = cxsErrs hp ia a ++ cxsErrs hp ia b := by
  induction a with
  | nil => simp [cxsErrs]
  | cons c cs ih => obtain ⟨i, rels⟩ := c; simp [cxsErrs, ih, List.append_assoc]

theorem cxsErrs_perm (hp ia : Bool) {a b : List Cx} (h : a.Perm b) :
    (cxsErrs hp ia a).Perm (cxsErrs hp ia b) := by
  induction h with
  | nil => exact List.Perm.refl _
  | cons x _ ih =>
    obtain ⟨i, rels⟩ := x
    simp only [cxsErrs]
    exact List.Perm.append_left _ ih
  | swap x y l =>
    obtain ⟨i, rels⟩ := x
    obtain ⟨j, rels'⟩ := y
    simp only [cxsErrs]
    have := @List.perm_append_comm _ (cxOwnErrs hp ia ⟨i, rels⟩ ++ relsArgErrs hp rels)
      (cxOwnErrs hp ia ⟨j, rels'⟩ ++ relsArgErrs hp rels')
    have := List.Perm.append_right (cxsErrs hp ia l) this
    simpa only [List.append_assoc] using this.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem cxsNestCount_append (a b : List Cx) :
    cxsNestCount (a ++ b) = cxsNestCount a + cxsNestCount b := by
  induction a with
  | nil => simp [cxsNestCount]
  | cons c cs ih => obtain ⟨i, rels⟩ := c; simp [cxsNestCount, ih]; omega

theorem cxsNestCount_perm {a b : List Cx} (h : a.Perm b) : cxsNestCount a = cxsNestCount b := by
  induction h with
  | nil => rfl
  | cons x _ ih => obtain ⟨i, rels⟩ := x; simp [cxsNestCount, ih]
  | swap x y l => obtain ⟨i, rels⟩ := x; obtain ⟨j, rels'⟩ := y; simp [cxsNestCount]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem nestException_perm {a b : List Cx} (h : a.Perm b) : nestException a = nestException b := by
  have hl := h.length_eq
  match a, b, h with
  | [], [], _ => rfl
  | [x], [y], h =>
    have : x = y := by simpa using h.mem_iff.mp (List.mem_singleton_self x)
    subst this; rfl
  | x1 :: x2 :: xs, y1 :: y2 :: ys, _ => simp [nestException]
  | [], _ :: _, _ => simp at hl
  | _ :: _, [], _ => simp at hl
  | [_], _ :: _ :: _, _ => simp at hl
  | _ :: _ :: _, [_], _ => simp at hl

theorem isGlobalBlockRule_perm {a b : List Cx} (h : a.Perm b) :
    isGlobalBlockRule a = isGlobalBlockRule b := by
  simp only [isGlobalBlockRule]; exact h.any_eq

theorem listMixed_perm {a b : List Cx} (h : a.Perm b) : listMixed a = listMixed b := by
  simp only [listMixed, isGlobalBlockRule_perm h, h.any_eq]

theorem bareGlobalErrs_len (hp : Bool) {a b : List Cx} (block : List Item) (hl : a.length = b.length)
    (c : Cx) (idx : Nat) (r : Rel) : bareGlobalErrs hp a block c idx r = bareGlobalErrs hp b block c idx r := by
  simp [bareGlobalErrs, hl]

/-- **Theorem (css.global-block.list-mixed, css.global-block.list).** The early errors of a rule
    do not depend on the order of its selector list: reordering the complex selectors of the
    selector list gives the same codes (as a multiset). In particular `.x :global, .y { ... }` and
    `.y, .x :global { ... }` are both rejected with `css_global_block_invalid_list`; the reference
    implementation accepts the second (sec-style-early-errors-global-block, NOTE). -/
theorem ruleErrs_perm (parent : Option ParentInfo) {a b : List Cx} (block : List Item) (h : a.Perm b) :
    (ruleErrs parent a block).Perm (ruleErrs parent b block) := by
  unfold ruleErrs
  have hl := h.length_eq
  rw [listMixed_perm h, cxsNestCount_perm h, nestException_perm h]
  refine List.Perm.append_right _ (List.Perm.append_right _ (List.Perm.append_right _ ?_))
  refine List.Perm.append (cxsErrs_perm _ _ h) ?_
  have : (fun c : Cx => c.rels.zipIdx.flatMap fun (r, idx) => bareGlobalErrs parent.isSome a block c idx r) =
      (fun c : Cx => c.rels.zipIdx.flatMap fun (r, idx) => bareGlobalErrs parent.isSome b block c idx r) := by
    funext c; simp only [bareGlobalErrs_len parent.isSome block hl]
  rw [this]
  exact h.flatMap_right _

/-- A global block rule without early errors: every complex selector of its selector list has a
    relative selector that starts a global block (css.global-block.list-mixed). -/
theorem ruleErrs_globalBlock (parent : Option ParentInfo) (sel : List Cx) (block : List Item)
    (hne : ruleErrs parent sel block = []) (hg : isGlobalBlockRule sel = true) :
    ∀ c ∈ sel, c.rels.any Rel.startsBlock = true := by
  intro c hc
  cases hn : c.rels.any Rel.startsBlock
  · have hm : listMixed sel = true := by
      simp only [listMixed, hg, Bool.true_and, List.any_eq_true]
      exact ⟨c, hc, by simp [hn]⟩
    simp [ruleErrs, hm] at hne
  · rfl

/-- A rule without a parent rule and without early errors has no complex selector that begins
    with a combinator (css.selector.leading-combinator). -/
theorem ruleErrs_leading (sel : List Cx) (block : List Item) (hne : ruleErrs none sel block = []) :
    ∀ c ∈ sel, ∀ r ∈ c.rels.head?, r.comb = none := by
  intro c hc r hr
  have h1 : cxsErrs false false sel = [] := by
    simp only [ruleErrs, Option.isSome_none, List.append_eq_nil_iff] at hne; exact hne.1.1.1.1
  have key : ∀ (l : List Cx), cxsErrs false false l = [] → ∀ c ∈ l, cxOwnErrs false false c = [] := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      intro h c hc
      obtain ⟨i, rels⟩ := x
      simp only [cxsErrs, List.append_eq_nil_iff] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h.1.1
      · exact ih h.2 c hc
  have h2 := key sel h1 c hc
  simp only [cxOwnErrs, List.append_eq_nil_iff] at h2
  have h3 := h2.2
  rw [hr] at h3
  simp only [Option.map_some, Option.getD_some, Bool.not_false, Bool.true_and] at h3
  cases hc : r.comb
  · rfl
  · simp [hc] at h3

/-- A lone global block without early errors whose selector list has one complex selector has no
    declaration in its block (css.global-block.declaration). -/
theorem ruleErrs_lone_decl (parent : Option ParentInfo) (i j : Nat) (cb : Option Comb) (block : List Item)
    (hne : ruleErrs parent [⟨i, [⟨j, cb, [.pc "global" none]⟩]⟩] block = []) :
    ∀ x ∈ block, ∀ p v, x ≠ .decl p v := by
  intro x hx p v he
  subst he
  have hd : block.any (fun | .decl .. => true | _ => false) = true :=
    List.any_eq_true.mpr ⟨_, hx, rfl⟩
  have hf : firstBareGlobal [.pc "global" none] = some 0 := rfl
  simp only [ruleErrs, List.append_eq_nil_iff] at hne
  have h := hne.1.1.1.2
  simp [bareGlobalErrs, hf, Rel.loneBare, hd] at h

end SvelteStyle
