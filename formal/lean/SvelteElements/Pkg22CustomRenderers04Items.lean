/-
  Annex D.12 (SvelteElements), package "22-custom-renderers-04": the attribute items of a start tag.

  * `class_items`, `style_items`: the class and the style of a start tag are those of the DOM model
    (`startTag` of `SvelteRender/Pkg14ElementDirectives03Tree.lean` and `…04Tree.lean`) for the whole start
    tag, so leaving out the other items changes nothing;
  * `items_get`: the value of each item of `itemsX`: the class, the style, and for any other name the
    value of `elemItems`, except that a merged object gives no attribute named `on`;
  * `itemsX_keyed`: the items have distinct names.
-/
import SvelteElements.Pkg22CustomRenderers04

namespace SvelteElements.Pkg22CustomRenderers04

open SvelteCore SvelteRender SvelteRender.Unify SvelteRender.BindEventsExt
open SvelteRender.BindEventsExt.Markup (oget ohas oset merge lastOf oget_oset)
open SvelteElements.Pkg22CustomRenderers03
open SvelteRender.Lower (avalOf lowerAttrs identJs)
open SvelteRender.Pkg14ElementDirectives03 (bind_ok attrStep_class)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## The items that do not matter for the class -/

section cls
variable {V : Type}

/-- The lowered items that say something about the class. -/
def isClassR : RAttr → Bool
  | .classAttr _ _ | .classDir _ _ => true
  | _ => false

theorem class_own (its : List AttrItem) : Pkg14ElementDirectives03.ownItems (its.filter isClassItem) =
    (Pkg14ElementDirectives03.ownItems its).filter isClassItem := by
  simp only [Pkg14ElementDirectives03.ownItems, List.filter_filter, Bool.and_comm]

theorem lower_class : ∀ {its : List AttrItem} {as : List RAttr}, lowerAttrs its = .ok as →
    lowerAttrs (its.filter isClassItem) = .ok (as.filter isClassR)
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    rw [lowerAttrs] at h
    cases ht : lowerAttrs is with
    | error m => rw [ht] at h; cases h
    | ok tail =>
      rw [ht] at h
      have ih := lower_class ht
      simp only [bind, Except.bind] at h
      cases i with
      | «attribute» a =>
        dsimp only at h
        by_cases hc : (a.name == "class") = true
        · rw [List.filter_cons_of_pos (by exact hc), lowerAttrs, ih]
          simp only [bind, Except.bind]
          rw [ite_eq_left hc] at h ⊢
          cases h
          rfl
        · rw [List.filter_cons_of_neg (by exact hc), ih]
          rw [ite_eq_right hc] at h
          split at h
          · cases h; rfl
          · split at h
            · split at h <;> cases h <;> rfl
            · cases h; rfl
      | directive d =>
        dsimp only at h
        by_cases hc : d.kind = .class_
        · rw [List.filter_cons_of_pos (by simp [isClassItem, hc]; rfl), lowerAttrs, ih]
          simp only [bind, Except.bind, hc] at h ⊢
          cases h; rfl
        · rw [List.filter_cons_of_neg (by simp only [isClassItem]; intro h0; exact hc (by revert h0; cases d.kind <;> decide)), ih]
          cases hk : d.kind <;> simp only [hk] at h <;>
            first
            | exact absurd hk hc
            | (cases h; done)
            | (cases h; rfl)
            | (split at h <;> cases h; rfl)
      | attach e sp => cases h; exact ih
      | spread e sp => cases h

/-- Two accumulators with the same class. -/
def SameCls (a b : AttrAcc V) : Prop :=
  a.classBase = b.classBase ∧ a.classDirBase = b.classDirBase ∧ a.classDirs = b.classDirs

theorem step_other {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') (hn : isClassR a = false) : SameCls acc' acc := by
  obtain ⟨_, h2, h3⟩ := attrStep_class h
  refine ⟨?_, h3 (by rintro v c rfl; cases hn), h2 (by rintro n e rfl; cases hn)⟩
  cases a with
  | classAttr v c => cases hn
  | classDir n e => cases hn
  | attr n v =>
    unfold attrStep at h
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨s, -, h⟩ := bind_ok h; cases s <;> cases h <;> rfl
    · obtain ⟨w, -, h⟩ := bind_ok h; obtain ⟨s, -, h⟩ := bind_ok h; cases s <;> cases h <;> rfl
  | styleAttr v =>
    unfold attrStep at h
    cases dyn <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨s, -, h⟩ := bind_ok h; cases h; rfl
    · obtain ⟨w, -, h⟩ := bind_ok h; obtain ⟨s, -, h⟩ := bind_ok h; cases h; rfl
  | styleDir n v imp =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨b, -, h⟩ := bind_ok h
    split at h
    · cases h; rfl
    · obtain ⟨s, -, h⟩ := bind_ok h; cases h; rfl
  | event t e =>
    unfold attrStep at h; dsimp only at h
    obtain ⟨b, -, h⟩ := bind_ok h
    split at h <;> cases h <;> rfl

theorem step_class {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' b : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') (hs : SameCls acc b) (hc : isClassR a = true) :
    ∃ b', attrStep C dyn sc b a = .ok b' ∧ SameCls acc' b' := by
  obtain ⟨s1, s2, s3⟩ := hs
  cases a with
  | classAttr v c =>
    unfold attrStep at h ⊢
    cases dyn with
    | true =>
      simp only [ite_true] at h ⊢
      obtain ⟨w, h1, h⟩ := bind_ok h
      obtain ⟨b0, h2, h⟩ := bind_ok h
      cases h
      simp only [h1, h2, bind, Except.bind]
      exact ⟨_, rfl, rfl, rfl, s3⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨b0, h1, h⟩ := bind_ok h
      cases v with
      | bool =>
        obtain ⟨bd, h2, h⟩ := bind_ok h
        cases h
        simp only [h1, h2, bind, Except.bind]
        exact ⟨_, rfl, rfl, rfl, s3⟩
      | _ => cases h; simp only [h1, bind, Except.bind]; exact ⟨_, rfl, rfl, rfl, s3⟩
  | classDir n e =>
    unfold attrStep at h ⊢; dsimp only at h ⊢
    obtain ⟨v, h1, h⟩ := bind_ok h
    cases h
    simp only [h1, bind, Except.bind]
    exact ⟨_, rfl, s1, s2, by simp only [s3]⟩
  | _ => cases hc

theorem fold_class {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' b : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' → SameCls acc b →
      ∃ b', (as.filter isClassR).foldlM (attrStep C dyn sc) b = .ok b' ∧ SameCls acc' b'
  | [], acc, acc', b, h, hs => by cases h; exact ⟨b, rfl, hs⟩
  | a :: as, acc, acc', b, h, hs => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    by_cases hc : isClassR a = true
    · obtain ⟨b1, h2, h3⟩ := step_class h1 hs hc
      obtain ⟨b', h4, h5⟩ := fold_class h h3
      refine ⟨b', ?_, h5⟩
      rw [List.filter_cons_of_pos hc, List.foldlM_cons, h2]
      exact h4
    · obtain ⟨e1, e2, e3⟩ := step_other h1 (by simpa using hc)
      rw [List.filter_cons_of_neg hc]
      exact fold_class h ⟨e1.trans hs.1, e2.trans hs.2.1, e3.trans hs.2.2⟩

theorem merged_class {X : Pkg14ElementDirectives03.SX V} {C : RCtx V} {sc : Scope V} :
    ∀ {its : List AttrItem} {ps : List (String × V)}, Pkg14ElementDirectives03.mergedItems X C sc its = .ok ps →
      ∃ ps', Pkg14ElementDirectives03.mergedItems X C sc (its.filter isClassItem) = .ok ps' ∧
        lastOf ps' "class" = lastOf ps "class"
  | [], ps, h => by cases h; exact ⟨[], rfl, rfl⟩
  | i :: is, ps, h => by
    cases i with
    | «attribute» a =>
      obtain ⟨v, h1, h⟩ := bind_ok h
      obtain ⟨rest, h2, h⟩ := bind_ok h
      cases h
      obtain ⟨ps', h3, h4⟩ := merged_class h2
      by_cases hc : (a.name == "class") = true
      · refine ⟨(a.name, v) :: ps', ?_, by
          rw [show (a.name, v) :: ps' = [(a.name, v)] ++ ps' from rfl, show (a.name, v) :: rest = [(a.name, v)] ++ rest from rfl,
            last_append, last_append, h4]⟩
        rw [List.filter_cons_of_pos (by exact hc)]
        simp only [Pkg14ElementDirectives03.mergedItems, h1, h3]; rfl
      · refine ⟨ps', ?_, ?_⟩
        · rw [List.filter_cons_of_neg (by exact hc)]; exact h3
        · have : (a.name == "class") = false := by simpa using hc
          rw [show (a.name, v) :: rest = [(a.name, v)] ++ rest from rfl, last_append, h4,
            last_none (b := [(a.name, v)]) (by simpa using fun e : "class" = a.name => hc (by simp [← e]))]
          cases lastOf rest "class" <;> rfl
    | spread e sp =>
      obtain ⟨v, h1, h⟩ := bind_ok h
      obtain ⟨qs, h2, h⟩ := bind_ok h
      obtain ⟨rest, h3, h⟩ := bind_ok h
      cases h
      obtain ⟨ps', h4, h5⟩ := merged_class h3
      refine ⟨qs ++ ps', ?_, ?_⟩
      · rw [List.filter_cons_of_pos rfl]
        simp only [Pkg14ElementDirectives03.mergedItems, h1, h2, h4, bind, Except.bind]; rfl
      · rw [last_append, last_append, h5]
    | directive d =>
      obtain ⟨ps', h3, h4⟩ := merged_class (its := is) (ps := ps) h
      refine ⟨ps', ?_, h4⟩
      by_cases hc : isClassItem (.directive d) = true
      · rw [List.filter_cons_of_pos hc]; exact h3
      · rw [List.filter_cons_of_neg hc]; exact h3
    | attach e sp =>
      obtain ⟨ps', h3, h4⟩ := merged_class (its := is) (ps := ps) h
      exact ⟨ps', h3, h4⟩

theorem spread_class (its : List AttrItem) : (its.filter isClassItem).any Pkg14ElementDirectives03.isSpread =
    its.any Pkg14ElementDirectives03.isSpread := by
  induction its with
  | nil => rfl
  | cons i is ih =>
    rw [List.filter_cons]
    split
    · rw [List.any_cons, List.any_cons, ih]
    · rename_i h
      rw [ih, List.any_cons]
      cases i <;> first | rfl | exact absurd rfl h

/-- **The base and the directive values of ClassTokenSet for a whole start tag of the DOM model are those of
    its items about the class** (renderer.attr.class). -/
theorem class_items {X : Pkg14ElementDirectives03.SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V}
    {its : List AttrItem} {u : Option String × List (String × Bool)}
    (h : Pkg14ElementDirectives03.startTag X C dyn sc its = .ok u) :
    Pkg14ElementDirectives03.startTag X C dyn sc (its.filter isClassItem) = .ok u := by
  obtain ⟨as, h1, h⟩ := bind_ok h
  have hl : lowerAttrs (Pkg14ElementDirectives03.ownItems its) = .ok as := by
    unfold Pkg14ElementDirectives03.lowered at h1
    cases hl : lowerAttrs (Pkg14ElementDirectives03.ownItems its) with
    | error m => rw [hl] at h1; cases h1
    | ok as' => rw [hl] at h1; cases h1; rfl
  have hl' : Pkg14ElementDirectives03.lowered (V := V) (its.filter isClassItem) = .ok (as.filter isClassR) := by
    unfold Pkg14ElementDirectives03.lowered
    rw [class_own, lower_class hl]
  have hd : Pkg14ElementDirectives03.dirsOf (as.filter isClassR) = Pkg14ElementDirectives03.dirsOf as := by
    unfold Pkg14ElementDirectives03.dirsOf
    clear h h1 hl hl'
    induction as with
    | nil => rfl
    | cons b bs ih => rw [List.filter_cons]; cases b <;> simp_all [isClassR]
  unfold Pkg14ElementDirectives03.startTag
  rw [hl', spread_class]
  simp only [bind, Except.bind]
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    obtain ⟨ps, h2, h⟩ := bind_ok h
    obtain ⟨ds, h3, h⟩ := bind_ok h
    obtain ⟨b, h4, h⟩ := bind_ok h
    cases h
    obtain ⟨ps', h5, h6⟩ := merged_class h2
    rw [h5, hd]
    simp only [h3, h6, h4]
    rfl
  · rename_i hs
    rw [ite_eq_right hs]
    obtain ⟨acc, h2, h⟩ := bind_ok h
    cases h
    obtain ⟨b', h3, h4, h5, h6⟩ := fold_class h2 ⟨rfl, rfl, rfl⟩
    unfold Pkg14ElementDirectives03.classIn
    rw [h3]
    simp only [bind, Except.bind, h4, h5, h6]
    rfl

end cls

/-! ## The items that do not matter for the style -/

section sty
variable {V : Type}

/-- The lowered items that say something about the style. -/
def isStyleR : RAttr → Bool
  | .styleAttr _ | .styleDir _ _ _ => true
  | _ => false

theorem style_own (its : List AttrItem) : Pkg14ElementDirectives04.ownItems (its.filter isStyleItem) =
    (Pkg14ElementDirectives04.ownItems its).filter isStyleItem := by
  simp only [Pkg14ElementDirectives04.ownItems, List.filter_filter, Bool.and_comm]

theorem lower_style : ∀ {its : List AttrItem} {as : List RAttr}, lowerAttrs its = .ok as →
    lowerAttrs (its.filter isStyleItem) = .ok (as.filter isStyleR)
  | [], as, h => by cases h; rfl
  | i :: is, as, h => by
    rw [lowerAttrs] at h
    cases ht : lowerAttrs is with
    | error m => rw [ht] at h; cases h
    | ok tail =>
      rw [ht] at h
      have ih := lower_style ht
      simp only [bind, Except.bind] at h
      cases i with
      | «attribute» a =>
        dsimp only at h
        by_cases hs : (a.name == "style") = true
        · have hc : ¬ (a.name == "class") = true := by
            rw [beq_iff_eq] at hs ⊢; rw [hs]; decide
          rw [List.filter_cons_of_pos (by exact hs), lowerAttrs, ih]
          simp only [bind, Except.bind]
          rw [ite_eq_right hc, ite_eq_left hs] at h ⊢
          cases h; rfl
        · rw [List.filter_cons_of_neg (by exact hs), ih]
          split at h
          · cases h; rfl
          · split at h
            · split at h <;> cases h <;> rfl
            · cases h; rfl
      | directive d =>
        dsimp only at h
        by_cases hc : d.kind = .style
        · rw [List.filter_cons_of_pos (by simp [isStyleItem, hc]; rfl), lowerAttrs, ih]
          simp only [bind, Except.bind, hc] at h ⊢
          cases h; rfl
        · rw [List.filter_cons_of_neg (by simp only [isStyleItem]; intro h0; exact hc (by revert h0; cases d.kind <;> decide)), ih]
          cases hk : d.kind <;> simp only [hk] at h <;>
            first
            | exact absurd hk hc
            | (cases h; done)
            | (cases h; rfl)
            | (split at h <;> cases h; rfl)
      | attach e sp => cases h; exact ih
      | spread e sp => cases h

/-- Two accumulators with the same style. -/
def SameSty (a b : AttrAcc V) : Prop := a.styleBase = b.styleBase ∧ a.styleDirs = b.styleDirs

theorem step_otherS {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') (hn : isStyleR a = false) : SameSty acc' acc := by
  obtain ⟨h2, h3⟩ := Pkg14ElementDirectives04.attrStep_style h
  exact ⟨h3 (by rintro v rfl; cases hn), h2 (by rintro n v i rfl; cases hn)⟩

theorem step_style {C : RCtx V} {dyn : Bool} {sc : Scope V} {acc acc' b : AttrAcc V} {a : RAttr}
    (h : attrStep C dyn sc acc a = .ok acc') (hs : SameSty acc b) (hc : isStyleR a = true) :
    ∃ b', attrStep C dyn sc b a = .ok b' ∧ SameSty acc' b' := by
  obtain ⟨s1, s2⟩ := hs
  cases a with
  | styleAttr v =>
    unfold attrStep at h ⊢
    cases dyn with
    | true =>
      simp only [ite_true] at h ⊢
      obtain ⟨w, h1, h⟩ := bind_ok h
      obtain ⟨b0, h2, h⟩ := bind_ok h
      cases h
      simp only [h1, h2, bind, Except.bind]
      exact ⟨_, rfl, rfl, s2⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at h ⊢
      obtain ⟨b0, h1, h⟩ := bind_ok h
      cases h
      simp only [h1, bind, Except.bind]
      exact ⟨_, rfl, rfl, s2⟩
  | styleDir n v imp =>
    unfold attrStep at h ⊢; dsimp only at h ⊢
    obtain ⟨w, h1, h⟩ := bind_ok h
    simp only [h1, bind, Except.bind]
    split at h
    · rename_i hn; rw [ite_eq_left hn]; cases h; exact ⟨_, rfl, s1, by simp only [s2]⟩
    · rename_i hn; rw [ite_eq_right hn]
      obtain ⟨t, h2, h⟩ := bind_ok h
      cases h
      simp only [h2]
      exact ⟨_, rfl, s1, by simp only [s2]⟩
  | _ => cases hc

theorem fold_style {C : RCtx V} {dyn : Bool} {sc : Scope V} : ∀ {as : List RAttr} {acc acc' b : AttrAcc V},
    as.foldlM (attrStep C dyn sc) acc = .ok acc' → SameSty acc b →
      ∃ b', (as.filter isStyleR).foldlM (attrStep C dyn sc) b = .ok b' ∧ SameSty acc' b'
  | [], acc, acc', b, h, hs => by cases h; exact ⟨b, rfl, hs⟩
  | a :: as, acc, acc', b, h, hs => by
    rw [List.foldlM_cons] at h
    obtain ⟨acc1, h1, h⟩ := bind_ok h
    by_cases hc : isStyleR a = true
    · obtain ⟨b1, h2, h3⟩ := step_style h1 hs hc
      obtain ⟨b', h4, h5⟩ := fold_style h h3
      refine ⟨b', ?_, h5⟩
      rw [List.filter_cons_of_pos hc, List.foldlM_cons, h2]
      exact h4
    · obtain ⟨e1, e2⟩ := step_otherS h1 (by simpa using hc)
      rw [List.filter_cons_of_neg hc]
      exact fold_style h ⟨e1.trans hs.1, e2.trans hs.2⟩

theorem merged_style {X : Pkg14ElementDirectives04.SX V} {C : RCtx V} {sc : Scope V} :
    ∀ {its : List AttrItem} {ps : List (String × V)}, Pkg14ElementDirectives04.mergedItems X C sc its = .ok ps →
      ∃ ps', Pkg14ElementDirectives04.mergedItems X C sc (its.filter isStyleItem) = .ok ps' ∧
        lastOf ps' "style" = lastOf ps "style"
  | [], ps, h => by cases h; exact ⟨[], rfl, rfl⟩
  | i :: is, ps, h => by
    cases i with
    | «attribute» a =>
      obtain ⟨v, h1, h⟩ := bind_ok h
      obtain ⟨rest, h2, h⟩ := bind_ok h
      cases h
      obtain ⟨ps', h3, h4⟩ := merged_style h2
      by_cases hc : (a.name == "style") = true
      · refine ⟨(a.name, v) :: ps', ?_, by
          rw [show (a.name, v) :: ps' = [(a.name, v)] ++ ps' from rfl, show (a.name, v) :: rest = [(a.name, v)] ++ rest from rfl,
            last_append, last_append, h4]⟩
        rw [List.filter_cons_of_pos (by exact hc)]
        simp only [Pkg14ElementDirectives04.mergedItems, h1, h3]; rfl
      · refine ⟨ps', ?_, ?_⟩
        · rw [List.filter_cons_of_neg (by exact hc)]; exact h3
        · rw [show (a.name, v) :: rest = [(a.name, v)] ++ rest from rfl, last_append, h4,
            last_none (b := [(a.name, v)]) (by simpa using fun e : "style" = a.name => hc (by simp [← e]))]
          cases lastOf rest "style" <;> rfl
    | spread e sp =>
      obtain ⟨v, h1, h⟩ := bind_ok h
      obtain ⟨qs, h2, h⟩ := bind_ok h
      obtain ⟨rest, h3, h⟩ := bind_ok h
      cases h
      obtain ⟨ps', h4, h5⟩ := merged_style h3
      refine ⟨qs ++ ps', ?_, ?_⟩
      · rw [List.filter_cons_of_pos rfl]
        simp only [Pkg14ElementDirectives04.mergedItems, h1, h2, h4, bind, Except.bind]; rfl
      · rw [last_append, last_append, h5]
    | directive d =>
      obtain ⟨ps', h3, h4⟩ := merged_style (its := is) (ps := ps) h
      refine ⟨ps', ?_, h4⟩
      by_cases hc : isStyleItem (.directive d) = true
      · rw [List.filter_cons_of_pos hc]; exact h3
      · rw [List.filter_cons_of_neg hc]; exact h3
    | attach e sp =>
      obtain ⟨ps', h3, h4⟩ := merged_style (its := is) (ps := ps) h
      exact ⟨ps', h3, h4⟩

theorem spread_style (its : List AttrItem) : (its.filter isStyleItem).any Pkg14ElementDirectives04.isSpread =
    its.any Pkg14ElementDirectives04.isSpread := by
  induction its with
  | nil => rfl
  | cons i is ih =>
    rw [List.filter_cons]
    split
    · rw [List.any_cons, List.any_cons, ih]
    · rename_i h
      rw [ih, List.any_cons]
      cases i <;> first | rfl | exact absurd rfl h

/-- **The base and the directives of StyleDeclarations for a whole start tag of the DOM model are those of its
    items about the style** (renderer.attr.style). -/
theorem style_items {X : Pkg14ElementDirectives04.SX V} {C : RCtx V} {dyn : Bool} {sc : Scope V}
    {its : List AttrItem} {u : Option String × List (String × Option String × Bool)}
    (h : Pkg14ElementDirectives04.startTag X C dyn sc its = .ok u) :
    Pkg14ElementDirectives04.startTag X C dyn sc (its.filter isStyleItem) = .ok u := by
  obtain ⟨as, h1, h⟩ := bind_ok h
  have hl : lowerAttrs (Pkg14ElementDirectives04.ownItems its) = .ok as := by
    unfold Pkg14ElementDirectives04.lowered at h1
    cases hl : lowerAttrs (Pkg14ElementDirectives04.ownItems its) with
    | error m => rw [hl] at h1; cases h1
    | ok as' => rw [hl] at h1; cases h1; rfl
  have hl' : Pkg14ElementDirectives04.lowered (V := V) (its.filter isStyleItem) = .ok (as.filter isStyleR) := by
    unfold Pkg14ElementDirectives04.lowered
    rw [style_own, lower_style hl]
  have hd : Pkg14ElementDirectives04.dirsOf (as.filter isStyleR) = Pkg14ElementDirectives04.dirsOf as := by
    unfold Pkg14ElementDirectives04.dirsOf
    clear h h1 hl hl'
    induction as with
    | nil => rfl
    | cons b bs ih => rw [List.filter_cons]; cases b <;> simp_all [isStyleR]
  unfold Pkg14ElementDirectives04.startTag
  rw [hl', spread_style]
  simp only [bind, Except.bind]
  split at h
  · rename_i hs
    rw [ite_eq_left hs]
    obtain ⟨ps, h2, h⟩ := bind_ok h
    obtain ⟨ds, h3, h⟩ := bind_ok h
    obtain ⟨b, h4, h⟩ := bind_ok h
    obtain ⟨ps', h5, h6⟩ := merged_style h2
    rw [h5, hd]
    simp only [h3, h6, h4]
    exact h
  · rename_i hs
    rw [ite_eq_right hs]
    obtain ⟨w, h2, h⟩ := bind_ok h
    obtain ⟨ds, h3, h⟩ := bind_ok h
    obtain ⟨acc, h4, h2⟩ := bind_ok h2
    cases h2
    obtain ⟨b', h5, h6, h7⟩ := fold_style h4 ⟨rfl, rfl⟩
    unfold Pkg14ElementDirectives04.styleIn
    rw [h5]
    simp only [bind, Except.bind, pure, Except.pure, hd, h3]
    rw [← h6]
    exact h

end sty

/-! ## The items of a start tag -/

variable {V : Type} (x : CfgX V)

theorem putS_get (k : String) (s : Option (Option String)) (items : List (String × V)) (j : String) :
    oget (putS x k s items) j = match s with
      | some v => if j = k then some (ofOpt x.base v) else oget items j
      | none => oget items j := by
  cases s with
  | none => rfl
  | some v =>
    simp only [putS, oget_oset, beq_iff_eq]
    by_cases hj : k = j
    · simp [hj]
    · simp [hj, Ne.symm hj]

theorem putS_keyed (k : String) (s : Option (Option String)) {items : List (String × V)} (h : Keyed items) :
    Keyed (putS x k s items) := by
  cases s with
  | none => exact h
  | some v => exact SvelteRender.Unify.Spread.keyed_oset _ _ _ h

theorem oget_filter (items : List (String × V)) (k : String) :
    oget (items.filter (·.1 != "on")) k = if k = "on" then none else oget items k := by
  induction items with
  | nil => simp [oget]
  | cons p ps ih =>
    by_cases hp : p.1 = "on"
    · rw [List.filter_cons_of_neg (by simp [hp]), ih]
      by_cases hk : k = "on"
      · simp [hk]
      · simp only [hk, ite_false, oget, hp]
        rw [ite_eq_right (by simpa using fun e : "on" = k => hk e.symm)]
    · rw [List.filter_cons_of_pos (by simp [hp])]
      simp only [oget, ih]
      by_cases hq : p.1 = k
      · have hk : k ≠ "on" := hq ▸ hp
        simp [hq, hk]
      · simp [hq]

/-- **The items of an element** (renderer.attr.class, renderer.attr.style, renderer.attr.spread): the class
    of `classX`, the style of `styleX`, and for every other name the item of package 03, except that a
    merged object gives no attribute named `on`. -/
theorem items_get {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) :
    ∃ items0 raw sp c s, elemItems x.base dyn sc its = .ok items0 ∧
      rawVals x.base (spreadMode dyn its) sc its = .ok raw ∧
      rawVals x.base (spreadMode dyn its) sc (its.filter isSpread) = .ok sp ∧
      classX x dyn hash sc its raw = .ok c ∧
      styleX x dyn (sp.any (·.1 == "style")) sc its = .ok s ∧
      (∀ k, k ≠ "class" → k ≠ "style" → oget items k =
        if spreadMode dyn its = true ∧ k = "on" then none else oget items0 k) ∧
      (oget items "class" = match c with
        | some v => some (ofOpt x.base v)
        | none => oget items0 "class") ∧
      oget items "style" = match s with
        | some v => some (ofOpt x.base v)
        | none => oget items0 "style" := by
  unfold itemsX at h
  obtain ⟨items0, h1, h⟩ := E.bind_ok h
  obtain ⟨raw, h2, h⟩ := E.bind_ok h
  obtain ⟨sp, h3, h⟩ := E.bind_ok h
  obtain ⟨c, h4, h⟩ := E.bind_ok h
  obtain ⟨s, h5, h⟩ := E.bind_ok h
  cases E.pure_ok h
  have hb : ∀ k, oget (if spreadMode dyn its then items0.filter (·.1 != "on") else items0) k =
      if spreadMode dyn its = true ∧ k = "on" then none else oget items0 k := by
    intro k
    cases hm : spreadMode dyn its with
    | true => simp only [ite_true, oget_filter, true_and]
    | false => simp
  refine ⟨items0, raw, sp, c, s, h1, h2, h3, h4, h5, fun k hc hs => ?_, ?_, ?_⟩
  · rw [putS_get, putS_get, hb]
    cases c <;> cases s <;> simp [hc, hs]
  · rw [putS_get, putS_get, hb]
    cases c <;> cases s <;> simp
  · rw [putS_get, putS_get, hb]
    cases c <;> cases s <;> simp

/-- The items of an element have distinct names. -/
theorem itemsX_keyed {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items : List (String × V)} (h : itemsX x dyn hash sc its = .ok items) : Keyed items := by
  unfold itemsX at h
  obtain ⟨items0, h1, h⟩ := E.bind_ok h
  obtain ⟨raw, h2, h⟩ := E.bind_ok h
  obtain ⟨sp, h3, h⟩ := E.bind_ok h
  obtain ⟨c, h4, h⟩ := E.bind_ok h
  obtain ⟨s, h5, h⟩ := E.bind_ok h
  cases E.pure_ok h
  refine putS_keyed x _ _ (putS_keyed x _ _ ?_)
  have hk := elemItems_keyed x.base h1
  split
  · exact hk.sublist (List.filter_sublist.map _)
  · exact hk

/-- Without a `class:` directive, package 03 evaluates none. -/
theorem classDirs_nil (cfg : Cfg V) (sc : EScope V) : ∀ {its : List AttrItem},
    (∀ d, AttrItem.directive d ∈ its → d.kind ≠ .class_) → classDirs cfg sc its = .ok []
  | [], _ => rfl
  | i :: is, h => by
    have ih := classDirs_nil cfg sc (its := is) fun d hd => h d (List.mem_cons_of_mem _ hd)
    cases i with
    | directive d =>
      have hk : (d.kind == DirectiveKind.class_) = false := by
        have := h d List.mem_cons_self
        cases hk : d.kind <;> first | rfl | exact absurd hk this
      unfold classDirs
      rw [ih]
      simp only [bind, Except.bind, hk, Bool.false_eq_true, ite_false]; rfl
    | _ => exact ih

/-- A start tag has a class item exactly when it has a `class` value, a `class:` directive or a scoping
    class (renderer.attr.class). -/
theorem class_none {dyn : Bool} {hash : Option String} {sc : EScope V} {its : List AttrItem}
    {items0 raw : List (String × V)} (h0 : elemItems x.base dyn sc its = .ok items0)
    (hr : rawVals x.base (spreadMode dyn its) sc its = .ok raw)
    (hc : classX x dyn hash sc its raw = .ok none) : oget items0 "class" = none := by
  obtain ⟨u, h1, hc⟩ := E.bind_ok hc
  have hc := E.pure_ok hc
  obtain ⟨b, ds⟩ := u
  have hn := Pkg14ElementDirectives03.startTag_names h1
  unfold classOut at hc
  split at hc
  · rename_i he
    split at hc
    · cases hc
    · rename_i ha
      have ha : ¬ raw.any (·.1 == "class") = true := fun h => ha (by rw [h]; rfl)
      obtain ⟨raw', sp, c, s, g1, _, g3, g4, g5⟩ := elem_parts x.base h0
      rw [hr] at g1; cases g1
      have hd : classDirs x.base sc its = .ok [] := by
        refine classDirs_nil x.base sc fun d hd hk => ?_
        simp only [Bool.and_eq_true, List.isEmpty_iff] at he
        simp only [he.1, List.map_nil] at hn
        have : d.name ∈ Pkg14ElementDirectives03.classNames (its.filter isClassItem) :=
          Pkg14ElementDirectives03.class_mem_names
            (List.mem_filter.mpr ⟨hd, by simp [isClassItem, hk]; rfl⟩) hk
        rw [← hn] at this; cases this
      have hc0 : c = [] := by
        unfold classItem at g3
        rw [hd] at g3
        simp only [bind, Except.bind] at g3
        rw [ite_eq_right (by simpa using ha)] at g3
        cases g3; rfl
      subst hc0
      have hl : lastOf (raw ++ ([] ++ s)) "class" = none := by
        refine last_none fun hm => ?_
        obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
        rcases List.mem_append.mp hp with hp | hp
        · exact ha (List.any_eq_true.mpr ⟨p, hp, by simp [he]⟩)
        · rw [styleItem_key x.base g4 p hp] at he; exact absurd he (by decide)
      rw [g5, hl]
      split
      · split <;> rfl
      · rfl
  · cases hc

end SvelteElements.Pkg22CustomRenderers04
