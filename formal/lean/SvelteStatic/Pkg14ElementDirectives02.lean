/-
  Annex D.3 (SvelteStatic), work package 14-element-directives-02: acceptance of `use:`, `class:`
  and `style:` directives and of attach tags by the whole of `check` (use.syntax, class.syntax,
  style.syntax, attach.syntax).

  `ItemError` lists the early errors of these items (sec-use-directive-early-errors,
  sec-class-directive-early-errors, sec-style-directive-early-errors,
  sec-attach-tag-early-errors). `adds` proves that writing such an item in a start tag adds these
  errors to the diagnostics of the rules of its element and changes nothing else, in every
  context. `items_accepted` composes this with all other rules of `check`: a component whose
  template is one of the elements that the clauses list, with any number of these items, has no
  compile error exactly when none of the early errors applies.
  See spec/93-annex-d-formal/05-static.md.
-/
import SvelteStatic.Pkg91AnnexBLegacy01Forms
import SvelteStatic.Pkg14ElementDirectives01Rules

namespace SvelteStatic.Pkg14ElementDirectives02

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike RegularLike form_beq isRegularLike_iff
  isComponentLike_iff mem_ite)
open SvelteStatic.Pkg14ElementDirectives01 (SingleExpression BadStyleModifiers badStyleModifiers_iff
  isNone_iff_notSingle)
open SvelteStatic.Pkg91AnnexBLegacy01 (withItems mem_append_adds adds_nothing mem_directiveDiags_iff kind_beq
  Quiet PlainName PlainExpr Site SiteVisit site_visit attrFrags_js quiet_template NoEvents site_wide
  site_error visit_exists Accepted Bare bare_accepted ThisAttr)

/-- The items of a start tag that this file is about: `use:`, `class:` and `style:` directives and
    attach tags. -/
inductive ElementItem : AttrItem → Prop where
  | directive {d : Directive} : d.kind = .use ∨ d.kind = .class_ ∨ d.kind = .style →
      ElementItem (.directive d)
  | attach {ex : Js} {sp : Span} : ElementItem (.attach ex sp)

/-- The early errors of an item on the element `e`, one constructor for each clause:
    `use.name.missing`, `class.name.missing` and `style.name.missing`; `use.value.invalid` and
    `class.value.invalid`; `use.component`, `class.component` and `style.component`;
    `style.modifier.invalid`; `attach.component.sequence`. -/
inductive ItemError (syn : JsSyntax) (e : Element) : AttrItem → Diagnostic → Prop where
  | name {d : Directive} : d.name = "" →
      ItemError syn e (.directive d) (diag .directive_missing_name d.span)
  | value {d : Directive} {v : AttrValue} : d.kind = .use ∨ d.kind = .class_ → d.value = some v →
      ¬ SingleExpression v → ItemError syn e (.directive d) (diag .directive_invalid_value d.span)
  | component {d : Directive} : ComponentLike e →
      ItemError syn e (.directive d) (diag .component_invalid_directive d.span)
  | modifier {d : Directive} : d.kind = .style → BadStyleModifiers d.modifiers →
      ItemError syn e (.directive d) (diag .style_directive_invalid_modifier d.span)
  | sequence {ex : Js} {sp : Span} {ops : List Js} : ComponentLike e → syn.shape ex = .sequence ops →
      ItemError syn e (.attach ex sp) (diag .attribute_invalid_sequence_expression sp)

theorem ItemError.severity {syn : JsSyntax} {e : Element} {i : AttrItem} {D : Diagnostic}
    (h : ItemError syn e i D) : D.severity = .error := by cases h <;> rfl

/-! ## Lists with one more item -/

section
variable {α : Type} {l r : List AttrItem} {i : AttrItem}

theorem filterMap_skip (f : AttrItem → Option α) (h : f i = none) :
    (l ++ i :: r).filterMap f = (l ++ r).filterMap f := by simp [h]

theorem findSome_skip (f : AttrItem → Option α) (h : f i = none) :
    (l ++ i :: r).findSome? f = (l ++ r).findSome? f := by simp [List.findSome?_append, h]

theorem any_skip (f : AttrItem → Bool) (h : f i = false) :
    (l ++ i :: r).any f = (l ++ r).any f := by simp [h]

theorem mem_filterMap_ins (f : AttrItem → Option Diagnostic) (D : Diagnostic) :
    D ∈ (l ++ i :: r).filterMap f ↔ D ∈ (l ++ r).filterMap f ∨ f i = some D := by
  simp only [List.mem_filterMap, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨a, h | rfl | h, h'⟩
    · exact .inl ⟨a, .inl h, h'⟩
    · exact .inr h'
    · exact .inl ⟨a, .inr h, h'⟩
  · rintro (⟨a, h | h, h'⟩ | h')
    · exact ⟨a, .inl h, h'⟩
    · exact ⟨a, .inr (.inr h), h'⟩
    · exact ⟨i, .inr (.inl rfl), h'⟩

theorem mem_flatMap_ins (f : AttrItem → List Diagnostic) (D : Diagnostic) :
    D ∈ (l ++ i :: r).flatMap f ↔ D ∈ (l ++ r).flatMap f ∨ D ∈ f i := by
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons]
  constructor
  · rintro ⟨a, h | rfl | h, h'⟩
    · exact .inl ⟨a, .inl h, h'⟩
    · exact .inr h'
    · exact .inl ⟨a, .inr h, h'⟩
  · rintro (⟨a, h | h, h'⟩ | h')
    · exact ⟨a, .inl h, h'⟩
    · exact ⟨a, .inr (.inr h), h'⟩
    · exact ⟨i, .inr (.inl rfl), h'⟩
end

section
variable {α : Type} {l r : List AttrItem} {i : AttrItem} {g : AttrItem → Option Directive}

theorem flatMap_dirs (f : Directive → List α) (h : ∀ d, g i = some d → f d = []) :
    ((l ++ i :: r).filterMap g).flatMap f = ((l ++ r).filterMap g).flatMap f := by
  cases hg : g i with
  | none => simp [hg]
  | some d => simp [hg, h d hg]

theorem filter_dirs (p : Directive → Bool) (h : ∀ d, g i = some d → p d = false) :
    ((l ++ i :: r).filterMap g).filter p = ((l ++ r).filterMap g).filter p := by
  cases hg : g i with
  | none => simp [hg]
  | some d => simp [hg, h d hg]

theorem any_dirs (p : Directive → Bool) (h : ∀ d, g i = some d → p d = false) :
    ((l ++ i :: r).filterMap g).any p = ((l ++ r).filterMap g).any p := by
  cases hg : g i with
  | none => simp [hg]
  | some d => simp [hg, h d hg]
end

theorem kind_eq (a b : DirectiveKind) : (a == b) = decide (a = b) := by
  rw [Bool.eq_iff_iff, kind_beq, decide_eq_true_eq]

/-- The elements that a rule for their own items does not cover (sec-special-elements): not
    `svelte:head`, `svelte:boundary`, `svelte:fragment`, a slot element or the `title` element of
    `svelte:head`. The elements that use.syntax, class.syntax, style.syntax and attach.syntax list
    are such elements, and so are components, `svelte:component` and `svelte:self`. -/
structure Hosts (anc : List Anc) (e : Element) : Prop where
  head : e.form ≠ .special .head
  boundary : e.form ≠ .special .boundary
  fragment : e.form ≠ .special .fragment
  slot : Ctx.isSlotElement anc e = false
  title : Ctx.isTitleElement anc e = false

/-- `svelte:head`, `svelte:boundary` and the other rules of Annex B do not look at the items. -/
theorem legacy_same (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (l r : List AttrItem) {i : AttrItem} (hi : ElementItem i) (hh : Hosts v.ancestors e) :
    x.legacyElementDiags v ign (withItems e (l ++ i :: r)) =
      x.legacyElementDiags v ign (withItems e (l ++ r)) := by
  have ho : (withItems e (l ++ i :: r)).attributes = l ++ i :: r := rfl
  have hn : (withItems e (l ++ r)).attributes = l ++ r := rfl
  have h1 : ∀ i, (withItems e i).form = e.form := fun _ => rfl
  have h2 : ∀ i, (withItems e i).span = e.span := fun _ => rfl
  have h3 : ∀ i, (withItems e i).children = e.children := fun _ => rfl
  have h4 : ∀ i, (withItems e i).name = e.name := fun _ => rfl
  have h5 : ∀ i, Ctx.isSlotElement v.ancestors (withItems e i) = false := fun _ => hh.slot
  have hv : ∀ n, Ctx.attrValueOf (l ++ i :: r) n = Ctx.attrValueOf (l ++ r) n :=
    fun _ => findSome_skip _ (by cases hi <;> rfl)
  have ha : attrNames (l ++ i :: r) = attrNames (l ++ r) := by
    cases hi <;> simp [attrNames, List.filterMap_append]
  have hf : (e.form != .special .fragment) = true := by
    rw [bne, Bool.not_eq_true', ← Bool.not_eq_true, form_beq]; exact hh.fragment
  unfold Ctx.legacyElementDiags
  dsimp only
  simp only [ho, hn, h1, h2, h3, h4, h5, hv, ha, hf, Bool.not_false, ↓reduceIte]
  rw [any_skip _ ?_]
  cases hi with
  | attach => rfl
  | directive hk => rcases hk with h | h | h <;> simp only [h] <;> rfl

theorem directiveDiags_ins (e : Element) (l r : List AttrItem) (i : AttrItem) (D : Diagnostic) :
    D ∈ Ctx.directiveDiags (withItems e (l ++ i :: r)) ↔
      D ∈ Ctx.directiveDiags (withItems e (l ++ r)) ∨ D ∈ Ctx.directiveDiags (withItems e [i]) := by
  unfold Ctx.directiveDiags
  have h7 : ∀ i, Ctx.isRegularLike (withItems e i) = Ctx.isRegularLike e := fun _ => rfl
  simp only [h7]
  have : (withItems e (l ++ i :: r)).attributes = l ++ i :: r := rfl
  rw [this, mem_flatMap_ins]
  simp [withItems]

/-- `ItemError`, as the sum of what each group of rules of `Ctx.elementDiags` adds. -/
theorem itemError_iff {syn : JsSyntax} {e : Element} {i : AttrItem} (hi : ElementItem i)
    {D : Diagnostic} : ItemError syn e i D ↔
      (((((((((((False ∨ False) ∨ False) ∨
        (ComponentLike e ∧ ∃ d, i = .directive d ∧ diag .component_invalid_directive d.span = D)) ∨
        (∃ d, i = .directive d ∧ d.kind = .style ∧ BadStyleModifiers d.modifiers ∧
          diag .style_directive_invalid_modifier d.span = D)) ∨ False) ∨ False) ∨
        (ComponentLike e ∧ ∃ ex sp ops, i = .attach ex sp ∧ syn.shape ex = .sequence ops ∧
          diag .attribute_invalid_sequence_expression sp = D)) ∨ False) ∨ False) ∨ False) ∨
        D ∈ Ctx.directiveDiags (withItems e [i])) ∨ False := by
  simp only [or_false, false_or, mem_directiveDiags_iff]
  constructor
  · intro h
    cases h with
    | component h => exact .inl (.inl (.inl ⟨h, _, rfl, rfl⟩))
    | modifier h h' => exact .inl (.inl (.inr ⟨_, rfl, h, h', rfl⟩))
    | sequence h h' => exact .inl (.inr ⟨h, _, _, _, rfl, h', rfl⟩)
    | name h => exact .inr ⟨_, List.mem_singleton.mpr rfl, .inl ⟨h, rfl⟩⟩
    | value hk h h' =>
      exact .inr ⟨_, List.mem_singleton.mpr rfl,
        .inr (.inl ⟨(Pkg14ElementDirectives01.invalidValue_iff hk).mpr ⟨_, h, h'⟩, rfl⟩)⟩
  · rintro (((⟨h, d, rfl, rfl⟩ | ⟨d, rfl, h, h', rfl⟩) | ⟨h, ex, sp, ops, rfl, h', rfl⟩) | ⟨d, hd, h⟩)
    · exact .component h
    · exact .modifier h h'
    · exact .sequence h h'
    · cases List.mem_singleton.mp hd
      cases hi with
      | directive hk =>
        rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h1, _⟩
        · exact .name h
        · rcases hk with hk | hk | hk
          · obtain ⟨v, h1, h2⟩ := (Pkg14ElementDirectives01.invalidValue_iff (.inl hk)).mp h
            exact .value (.inl hk) h1 h2
          · obtain ⟨v, h1, h2⟩ := (Pkg14ElementDirectives01.invalidValue_iff (.inr hk)).mp h
            exact .value (.inr hk) h1 h2
          · unfold Ctx.invalidDirectiveValue at h
            cases hv : d.value <;> simp [hv, hk] at h
        · rcases hk with hk | hk | hk <;> rw [hk] at h1 <;> cases h1

/-- **use.syntax, class.syntax, style.syntax, attach.syntax, "subject to the early errors below"**:
    writing a `use:`, `class:` or `style:` directive or an attach tag at any place in the start tag
    of an element adds its early errors (`ItemError`) to the diagnostics of the rules of the element
    and changes nothing else; for every component, mode, enclosing elements, other items of the start
    tag and content. -/
theorem adds (x : Ctx) (v : FragVisit) (ign : List String) (e : Element) (l r : List AttrItem)
    {i : AttrItem} (hi : ElementItem i) (hh : Hosts v.ancestors e) (D : Diagnostic) :
    D ∈ x.elementDiags v ign (withItems e (l ++ i :: r)) ↔
      D ∈ x.elementDiags v ign (withItems e (l ++ r)) ∨ ItemError x.syn e i D := by
  have ho : (withItems e (l ++ i :: r)).attributes = l ++ i :: r := rfl
  have hn : (withItems e (l ++ r)).attributes = l ++ r := rfl
  have h1 : ∀ i, (withItems e i).form = e.form := fun _ => rfl
  have h2 : ∀ i, (withItems e i).span = e.span := fun _ => rfl
  have h3 : ∀ i, (withItems e i).children = e.children := fun _ => rfl
  have h4 : ∀ i, (withItems e i).name = e.name := fun _ => rfl
  have h5 : ∀ i, Ctx.isTitleElement v.ancestors (withItems e i) = false := fun _ => hh.title
  have h6 : ∀ i, Ctx.isComponentLike (withItems e i) = Ctx.isComponentLike e := fun _ => rfl
  have h7 : ∀ i, Ctx.isRegularLike (withItems e i) = Ctx.isRegularLike e := fun _ => rfl
  have h8 : Ctx.thisAttribute? (withItems e (l ++ i :: r)) =
      Ctx.thisAttribute? (withItems e (l ++ r)) := by
    unfold Ctx.thisAttribute?
    rw [ho, hn, filterMap_skip _ (by cases hi <;> rfl)]; rfl
  unfold Ctx.elementDiags
  dsimp only
  simp only [ho, hn, h1, h2, h3, h4, h5, h6, h7, h8]
  rw [itemError_iff hi]
  refine mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds
    (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds (mem_append_adds
    (mem_append_adds (mem_append_adds
      (adds_nothing ?special) (adds_nothing ?placement)) (adds_nothing ?title)) ?comp)
      ?style) (adds_nothing ?trans)) (adds_nothing ?attrs)) ?attached)
      (adds_nothing ?dep)) (adds_nothing ?textarea)) (adds_nothing ?snippets))
      (directiveDiags_ins e l r i D)) (adds_nothing (legacy_same x v ign e l r hi hh))
  case special =>
    obtain ⟨hh, hb, -, -, -⟩ := hh
    generalize hq : e.form = form at hh hb
    cases form with
    | special k =>
      cases k <;> first
        | exact absurd rfl hh
        | exact absurd rfl hb
        | rfl
        | (dsimp only; rw [any_skip _ ?_]; cases hi <;> rfl)
        | (dsimp only; rw [filterMap_skip _ ?_]; cases hi <;> rfl)
    | _ => rfl
  case placement => rfl
  case title => rfl
  case comp =>
    by_cases hc : ComponentLike e
    · rw [ite_eq_left ((isComponentLike_iff e).mpr hc), ite_eq_left ((isComponentLike_iff e).mpr hc),
        List.filterMap_filterMap, List.filterMap_filterMap, mem_filterMap_ins]
      refine or_congr Iff.rfl ?_
      simp only [hc, true_and]
      cases hi with
      | attach => simp
      | directive hk =>
        rcases hk with hk | hk | hk <;> simp [hk]
    · have hc' : ¬ Ctx.isComponentLike e = true := fun h => hc ((isComponentLike_iff e).mp h)
      rw [ite_eq_right hc', ite_eq_right hc']
      simp [hc]
  case style =>
    rw [List.filterMap_filterMap, List.filterMap_filterMap, mem_filterMap_ins]
    refine or_congr Iff.rfl ?_
    cases hi with
    | attach => simp
    | @directive d hk =>
      simp only [Option.bind_some, AttrItem.directive.injEq, BadStyleModifiers]
      constructor
      · intro h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, kind_beq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            bne_iff_ne] at hc
          exact ⟨d, rfl, hc.1, hc.2, Option.some.inj h⟩
        · cases h
      · rintro ⟨_, rfl, h1, h2, h3⟩
        rw [ite_eq_left, h3]
        simp only [Bool.and_eq_true, kind_beq, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true,
            bne_iff_ne]
        exact ⟨h1, h2⟩
  case attrs => rw [filterMap_skip _ ?_]; cases hi <;> rfl
  case attached =>
    by_cases hc : ComponentLike e
    · rw [ite_eq_left ((isComponentLike_iff e).mpr hc), ite_eq_left ((isComponentLike_iff e).mpr hc),
        mem_filterMap_ins]
      refine or_congr Iff.rfl ?_
      simp only [hc, true_and]
      cases hi with
      | directive => simp
      | @attach ex sp =>
        dsimp only
        split
        · rename_i ops h
          constructor
          · intro h'; exact ⟨ex, sp, ops, rfl, h, Option.some.inj h'⟩
          · rintro ⟨_, _, _, h1, _, h3⟩; cases h1; rw [h3]
        · rename_i h
          constructor
          · intro h'; cases h'
          · rintro ⟨_, _, ops, h1, h2, _⟩; cases h1; exact absurd h2 (h ops)
    · have hc' : ¬ Ctx.isComponentLike e = true := fun h => hc ((isComponentLike_iff e).mp h)
      rw [ite_eq_right hc', ite_eq_right hc']
      simp [hc]
  case textarea => rw [filterMap_skip _ ?_]; cases hi <;> rfl
  case dep =>
    split
    · refine flatMap_dirs _ fun d hd => ite_eq_right ?_
      cases hi with
      | attach => cases hd
      | directive hk => cases hd; rcases hk with hk | hk | hk <;> rw [hk] <;> decide
    · rfl
  case trans =>
    have hno : ∀ k : DirectiveKind, k ≠ .use → k ≠ .class_ → k ≠ .style → ∀ g : AttrItem → Option Directive,
        (∀ d, g (.directive d) = some d) → (∀ ex s, g (.attach ex s) = none) →
        ∀ d, g i = some d → (d.kind == k) = false := by
      intro k h1 h2 h3 g h4 h5 d hd
      rw [kind_eq, decide_eq_false_iff_not]
      cases hi with
      | attach => rw [h5] at hd; cases hd
      | directive hk =>
        rw [h4] at hd; cases hd
        rcases hk with hk | hk | hk <;> rw [hk]
        · exact Ne.symm h1
        · exact Ne.symm h2
        · exact Ne.symm h3
    rw [filter_dirs (fun d => d.kind == .transition) (hno _ (by decide) (by decide) (by decide) _ (fun _ => rfl) (fun _ _ => rfl)),
      filter_dirs (fun d => d.kind == .in_) (hno _ (by decide) (by decide) (by decide) _ (fun _ => rfl) (fun _ _ => rfl)),
      filter_dirs (fun d => d.kind == .out) (hno _ (by decide) (by decide) (by decide) _ (fun _ => rfl) (fun _ _ => rfl)),
      filter_dirs (fun d => d.kind == .animate) (hno _ (by decide) (by decide) (by decide) _ (fun _ => rfl) (fun _ _ => rfl))]
  case snippets =>
    have hbind : ∀ g : AttrItem → Option Directive, (∀ d, g (.directive d) = some d) →
        (∀ ex s, g (.attach ex s) = none) → ∀ n : String,
        ((l ++ i :: r).filterMap g).any (fun d => d.kind == .bind && d.name == n) =
          ((l ++ r).filterMap g).any (fun d => d.kind == .bind && d.name == n) := by
      intro g h4 h5 n
      refine any_dirs _ fun d hd => ?_
      cases hi with
      | attach => rw [h5] at hd; cases hd
      | directive hk =>
        rw [h4] at hd; cases hd
        rcases hk with hk | hk | hk <;> rw [hk] <;> rfl
    have hat : ∀ g : AttrItem → Option Attribute, (∀ d, g (.directive d) = none) →
        (∀ ex s, g (.attach ex s) = none) → (l ++ i :: r).filterMap g = (l ++ r).filterMap g := by
      intro g h4 h5
      refine filterMap_skip _ ?_
      cases hi with
      | attach => exact h5 _ _
      | directive => exact h4 _
    rw [hat _ (fun _ => rfl) (fun _ _ => rfl)]
    simp (discharger := intros; rfl) only [hbind]

end SvelteStatic.Pkg14ElementDirectives02
