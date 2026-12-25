/-
  Annex D.3 (SvelteStatic), package 14-element-directives-01: consequences for `check` that the
  other files do not state.

  * use.name.scope, "counts as a reference to the binding it resolves to": `use_non_reactive` and
    `use_not_unused`, for the two warnings that depend on whether the template refers to a binding.
  * use.sequence, class.sequence, style.sequence, attach.element.sequence: `value_irrelevant` and
    `attach_irrelevant`: no rule for an element, whatever its code, looks at the expression of the
    item, so none can reject it for being a sequence expression.
-/
import SvelteStatic.Pkg14ElementDirectives01Rules
import SvelteStatic.Pkg14ElementDirectives01Scope

namespace SvelteStatic.Pkg14ElementDirectives01

open SvelteCore
open SvelteStatic.Pkg15Components02 (ComponentLike form_beq)

variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- A binding is the same declaration as itself (sec-scopes). -/
theorem sameBinding_self (b : Binding) : sameBinding b b = true := by simp [sameBinding]

/-- The reference of a `use:` directive is a reference of the template outside every function, with
    the binding that its first part denotes (use.name.scope). -/
theorem use_occ {e : Element} {env : Env} (he : ElementScope st c e env) {d : Directive}
    (hd : .directive d ∈ e.attributes) (hk : d.kind = .use) :
    ∃ r ∈ refOccs syn st c, r.ref = actionReference d ∧ r.occ.place = .template ∧
      r.occ.role = .expression ∧ r.binding = resolve env (firstSegment d.name) := by
  obtain ⟨v, hv, hn, rfl⟩ := (elementScope_iff st c e env).mpr he
  refine ⟨⟨actionReference d, ⟨⟨.expression, d.nameSpan, firstSegment d.name⟩, v.env, .template,
    .expression, v.ancestors⟩⟩, ?_, rfl, rfl, rfl, rfl⟩
  have h : (⟨actionReference d, ⟨⟨.expression, d.nameSpan, firstSegment d.name⟩, v.env, .template,
      .expression, v.ancestors⟩⟩ : RefOcc) ∈ (fragVisits st c).flatMap nameRefs := by
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_flatMap.mpr ⟨_, hn, ?_⟩⟩
    dsimp only
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hd, ?_⟩)
    simp only [hk]
    exact List.mem_singleton.mpr rfl
  simp [refOccs, h]

/-- **use.name.scope, "counts as a reference"**, runes mode: a plain `let` or `var` variable of a
    script that is reassigned gets the warning `non_reactive_update` when the first part of the name
    of an action denotes it, unless a `svelte-ignore` comment suppresses the warning
    (state.warn.non-reactive-update). -/
theorem use_non_reactive (hr : (mkCtx syn st o c).runes = true) {e : Element} {env : Env}
    (he : ElementScope st c e env) {d : Directive} (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .use) {b : Binding} (hb : resolve env (firstSegment d.name) = some b)
    (hf : b.form = .let_ ∨ b.form = .var_) (hn : bindingRune syn c b = none)
    (hs : b ∈ (instanceFrame st c).bindings ∨
      b ∈ (mkCtx syn st o c).modItems.flatMap (itemBindings .module))
    (ha : (mkCtx syn st o c).reassigned b = true)
    (hi : (mkCtx syn st o c).suppressed (diag .non_reactive_update b.span) = false) :
    diag .non_reactive_update b.span ∈ check syn st o c := by
  have h : diag .non_reactive_update b.span ∈ (mkCtx syn st o c).checkNonReactive := by
    obtain ⟨r, hr', href, hp, hro, hbi⟩ := use_occ syn st c he hd hk
    unfold Ctx.checkNonReactive
    rw [ite_eq_right (by simp [hr])]
    dsimp only
    refine List.mem_filterMap.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_append.mpr hs, ?_⟩, ?_⟩
    · have : (b.form == .let_ || b.form == .var_) = true := by rcases hf with h | h <;> rw [h] <;> rfl
      rw [this]; simp only [mkCtx, hn]; rfl
    · rw [ite_eq_left]
      rw [Bool.and_eq_true]
      refine ⟨by rw [ha]; rfl, List.any_eq_true.mpr ⟨r, hr', ?_⟩⟩
      rw [hp, href, hro, hbi, hb]
      simp [actionReference, sameBinding_self]
  unfold check
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, by rw [hi]; rfl⟩
  simp [Ctx.base, h]

/-- **use.name.scope, "counts as a reference"**, legacy mode: the rule for unused props
    (legacy.props.unused, the only one that gives `export_let_unused`) does not report a prop that
    the first part of the name of an action denotes. `hsp`: the instance script declares no other
    name at the position of `b`. `hx`: the directive is not inside an export declaration of the
    script. Both hold for every source text. -/
theorem use_not_unused {e : Element} {env : Env}
    (he : ElementScope st c e env) {d : Directive} (hd : .directive d ∈ e.attributes)
    (hk : d.kind = .use) {b : Binding} (hb : resolve env (firstSegment d.name) = some b)
    (hsp : ∀ b' ∈ (mkCtx syn st o c).instItems.flatMap (itemBindings .instance),
      b'.span = b.span → b'.name = b.name)
    (hx : ∀ specs code, .exportNamed specs none code ∈ (mkCtx syn st o c).instItems →
      code.span.contains d.nameSpan = false) :
    diag .export_let_unused b.span ∉ (mkCtx syn st o c).checkLegacy := by
  intro h
  unfold Ctx.checkLegacy at h
  dsimp only at h
  have slot : ∀ {p : Bool} {l : List Span},
      diag .export_let_unused b.span ∉ (if p then l.map (diag .slot_snippet_conflict) else []) := by
    intro p l h
    split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · cases h
  split at h
  · exact slot h
  simp only [List.mem_append] at h
  rcases h with (((h | h) | h) | h) | h
  · exact slot h
  · split at h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · cases h
  · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
  · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h <;> cases h
    · cases h
  · obtain ⟨b', hb', h⟩ := List.mem_filterMap.mp h
    split at h
    · cases h
    · rename_i hused
      have hs : b'.span = b.span := by
        have := Option.some.inj h
        exact congrArg Diagnostic.span this
      have hmem : b' ∈ (mkCtx syn st o c).instItems.flatMap (itemBindings .instance) := by
        obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp hb'
        split at h
        · split at h
          · cases h
          · exact List.mem_flatMap.mpr ⟨_, hit, h⟩
        · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
          exact (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
        · cases h
      apply hused
      obtain ⟨r, hr, href, -, -, hbi⟩ := use_occ syn st c he hd hk
      refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
      rw [Bool.or_eq_true, Bool.and_eq_true]
      refine .inl ⟨by rw [hbi, hb]; simp [sameBinding, hs, hsp b' hmem hs], ?_⟩
      rw [Bool.not_eq_true', List.any_eq_false]
      intro sp hsp'
      obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp hsp'
      split at h
      · cases h
        rw [href]; simpa [actionReference] using hx _ _ hit
      · cases h

/-! ## The expression of a value is not looked at -/

/-- A list with an element is not empty (use.sequence). -/
theorem isEmpty_mid {α : Type} (l r : List α) (a : α) : (l ++ a :: r).isEmpty = false := by
  cases l <;> rfl

/-- **use.sequence, class.sequence, style.sequence**, acceptance: the rules for an element
    (`Ctx.elementDiags`: every rule for start tags, whatever its code) give the same diagnostics
    when the expression of a `use:`, `class:` or `style:` directive is replaced by any other, for
    example a sequence expression by one of its operands. So none of them rejects the directive for
    the form of its expression. (`w`, `w'`: the two values, each a single expression value.) -/
theorem value_irrelevant (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (l r : List AttrItem) (d : Directive) (hk : ElementDirective d.kind) {w w' : AttrValue}
    (hw : SingleExpression w) (hw' : SingleExpression w') :
    x.elementDiags v ign { e with attributes := l ++ .directive { d with value := some w } :: r } =
      x.elementDiags v ign { e with attributes := l ++ .directive { d with value := some w' } :: r } := by
  have hi : ∀ u : AttrValue, SingleExpression u →
      Ctx.invalidDirectiveValue { d with value := some u } = false := by
    rintro u ⟨ex, sp, hu⟩
    have hsome := (singleExpression_iff u ex).mpr ⟨sp, hu⟩
    unfold Ctx.invalidDirectiveValue
    rcases hk with h | h | h <;> simp [h, hsome]
  have ht : (d.kind == .transition) = false := by rcases hk with h | h | h <;> rw [h] <;> rfl
  have hin : (d.kind == .in_) = false := by rcases hk with h | h | h <;> rw [h] <;> rfl
  have ho : (d.kind == .out) = false := by rcases hk with h | h | h <;> rw [h] <;> rfl
  have ha : (d.kind == .animate) = false := by rcases hk with h | h | h <;> rw [h] <;> rfl
  unfold Ctx.elementDiags Ctx.legacyElementDiags Ctx.directiveDiags
  simp only [ht, hin, ho, ha, Bool.false_eq_true, ↓reduceIte, Ctx.isTitleElement, Ctx.isComponentLike, Ctx.isRegularLike, Ctx.isSlotElement,
    Ctx.attrValueOf, Ctx.thisAttribute?, attrNames, List.filterMap_append, List.filterMap_cons,
    List.any_append, List.any_cons, List.flatMap_append, List.flatMap_cons, List.findSome?_append,
    List.findSome?_cons, List.filter_append, List.filter_cons, isEmpty_mid, hi _ hw, hi _ hw']
  rfl

/-- **attach.element.sequence**, acceptance: the same for the expression of an attach tag on an
    element that is not a component. -/
theorem attach_irrelevant (x : Ctx) (v : FragVisit) (ign : List String) (e : Element)
    (hc : ¬ ComponentLike e) (l r : List AttrItem) (ex ex' : Js) (sp : Span) :
    x.elementDiags v ign { e with attributes := l ++ .attach ex sp :: r } =
      x.elementDiags v ign { e with attributes := l ++ .attach ex' sp :: r } := by
  have hf : Ctx.isComponentLike e = false := by
    rw [← Bool.not_eq_true]
    simpa [Ctx.isComponentLike, ComponentLike, form_beq, or_assoc] using hc
  unfold Ctx.elementDiags Ctx.legacyElementDiags Ctx.directiveDiags
  unfold Ctx.isComponentLike at hf ⊢
  simp only [Ctx.isTitleElement, hf, Ctx.isRegularLike, Ctx.isSlotElement,
    Ctx.attrValueOf, Ctx.thisAttribute?, attrNames, List.filterMap_append, List.filterMap_cons,
    List.any_append, List.any_cons, List.flatMap_append, List.flatMap_cons, List.findSome?_append,
    List.findSome?_cons, List.filter_append, isEmpty_mid, Bool.false_eq_true, ↓reduceIte]
  rfl

end SvelteStatic.Pkg14ElementDirectives01
