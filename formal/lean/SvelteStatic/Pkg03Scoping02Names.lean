/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: exactly where `check` reports
  `invalid_arguments_usage` (scope.arguments), `dollar_binding_invalid` and
  `dollar_prefix_invalid` (scope.dollar.binding, scope.dollar.prefix, scope.dollar.depth,
  scope.dollar.runes-declarations, scope.dollar.params-exempt, scope.dollar.type-import-exempt,
  scope.dollar.unchecked), and `global_reference_invalid` (scope.dollar.global-reference), for
  every component and all answers of the oracles. Pkg03Scoping02Es.lean replaces the answers of
  the oracles by the scope analysis of the syntax trees.
-/
import SvelteStatic.Pkg03Scoping02Shadow

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The names of `classRefOccs` start with `$` and do not resolve (scope.dollar.class-expression). -/
theorem classRef_dollar {r : RefOcc} (hr : r ∈ classRefOccs syn st c) :
    r.name.startsWith "$" = true ∧ r.binding = none := by
  unfold classRefOccs at hr
  obtain ⟨f, _, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  have := (List.mem_filter.mp hi).2
  rw [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
  exact this

/-! ## scope.arguments -/

/-- **Where `arguments` is an error** (scope.arguments), for `check` as a whole and in both
    directions: `invalid_arguments_usage` is reported at `sp` exactly when a reference of the
    component (in either script or in the template, sec-identifier-resolution) at `sp` is named
    `arguments` and no function declaration or function expression contains it. -/
theorem arguments_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (sp : Span) :
    diag .invalid_arguments_usage sp ∈ check syn st o c ↔
      ∃ r ∈ refOccs syn st c, r.name = "arguments" ∧ r.ref.inNonArrowFunction = false ∧
        r.ref.span = sp := by
  have key : ∀ x : Ctx, diag .invalid_arguments_usage sp ∈ scopeGroups x ↔
      ∃ r ∈ x.refs, r.name = "arguments" ∧ r.ref.inNonArrowFunction = false ∧ r.ref.span = sp := by
    intro x
    simp only [scopeGroups, List.mem_append]
    constructor
    · rintro (((((h | h) | h) | h) | h) | h)
      · exfalso
        unfold Ctx.checkDuplicates at h
        simp only [List.mem_append] at h
        rcases h with ((((h | h) | h) | h) | h)
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
          obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
        · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
          split at h <;> cases h
        · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
          split at h <;> cases h
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
          split at h
          · obtain ⟨_, _, h⟩ := List.mem_filterMap.mp h
            split at h <;> cases h
          · cases h
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
          obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
      · rcases code_checkDollarNames h with h | h <;> cases h
      · cases code_checkGlobalRefs h
      · obtain ⟨r, hr, hn, hf, hd⟩ := (checkArguments_iff x _).mp h
        exact ⟨r, hr, hn, hf, by cases hd; rfl⟩
      · cases code_checkStores h rfl
      · cases ((mem_checkDollarSnippets _ _).mp h).1
    · rintro ⟨r, hr, hn, hf, rfl⟩
      exact .inl (.inl (.inr ((checkArguments_iff x _).mpr ⟨r, hr, hn, hf, rfl⟩)))
  rw [mem_check_iff syn st o c rfl]
  constructor
  · rintro (h | ⟨r, hr, _, h | ⟨h, _⟩⟩)
    · exact (key _).mp h
    · obtain ⟨r', hr', hn, h⟩ := (key _).mp h
      rcases List.mem_append.mp hr' with hr' | hr'
      · exact ⟨r', hr', hn, h⟩
      · rw [List.mem_singleton] at hr'; subst hr'
        have := (classRef_dollar hr).1
        rw [hn] at this; simp at this
    · cases h
  · intro h; exact .inl ((key _).mpr h)

/-! ## CheckDeclaredName (sec-checkdeclaredname) -/

/-- The declarations that scope.dollar.runes-declarations covers: variable declarators, function
    declarations and class declarations. -/
def RunesForm (f : DeclForm) : Prop :=
  f = .var_ ∨ f = .let_ ∨ f = .const_ ∨ f = .function_ ∨ f = .class_

instance (f : DeclForm) : Decidable (RunesForm f) := by unfold RunesForm; infer_instance

/-- CheckDeclaredName is applied to the declaration `b` of the fragment `f`: it is not the name of
    a class expression (scope.dollar.class-expression treats it as a reference) nor a name that a
    template construct other than a declaration tag declares (scope.dollar.unchecked: a
    declaration of a pattern or parameter list outside the functions in it), and either its
    declaring scope has FunctionDepth at most 1 (scope.dollar.depth; `Ctx.baseDepth` is the
    FunctionDepth of the scope of the fragment and `b.depth` the number of function bodies of the
    fragment around the declaration, see `functionDepth_le_one_iff` in Pkg03Scoping02Es.lean), or
    the component is in runes mode and a variable declarator, a function declaration or a class
    declaration declares it (scope.dollar.runes-declarations). -/
def Checked (x : Ctx) (f : FragOcc) (b : JsBinding) : Prop :=
  b.form ≠ .className ∧ (f.role = .pattern → 0 < b.depth) ∧
    (x.baseDepth f + b.depth ≤ 1 ∨ (x.mode = .runes ∧ RunesForm b.form))

/-- The forms that CheckDeclaredName exempts (sec-checkdeclaredname steps 1 and 2):
    scope.dollar.params-exempt and scope.dollar.type-import-exempt. -/
def ExemptForm (f : DeclForm) : Prop := f = .parameter ∨ f = .typeImport

instance (f : DeclForm) : Decidable (ExemptForm f) := by unfold ExemptForm; infer_instance

theorem exempt_beq (f : DeclForm) :
    (f == .parameter || f == .typeImport) = true ↔ ExemptForm f := by cases f <;> decide

theorem checkDeclaredName_binding {f : DeclForm} {n : String} :
    Ctx.checkDeclaredName f n = some .dollar_binding_invalid ↔ ¬ExemptForm f ∧ n = "$" := by
  unfold Ctx.checkDeclaredName
  simp only [exempt_beq, beq_iff_eq]
  by_cases h1 : ExemptForm f <;> by_cases h2 : n = "$" <;>
    by_cases h3 : n.startsWith "$" = true <;> simp only [h1, h2, h3, ↓reduceIte, reduceCtorEq,
      not_true_eq_false, not_false_eq_true, false_and, true_and, Bool.false_eq_true] <;> decide

theorem checkDeclaredName_prefix {f : DeclForm} {n : String} :
    Ctx.checkDeclaredName f n = some .dollar_prefix_invalid ↔
      ¬ExemptForm f ∧ n ≠ "$" ∧ n.startsWith "$" = true := by
  unfold Ctx.checkDeclaredName
  simp only [exempt_beq, beq_iff_eq]
  by_cases h1 : ExemptForm f <;> by_cases h2 : n = "$" <;>
    by_cases h3 : n.startsWith "$" = true <;> simp only [h1, h2, h3, ↓reduceIte, reduceCtorEq,
      not_true_eq_false, not_false_eq_true, false_and, and_false, and_true, ne_eq,
      Bool.false_eq_true, Option.some.injEq] <;> simp

theorem mode_beq {m : Mode} : (m == .runes) = true ↔ m = .runes := by cases m <;> decide

/-- `checkDollarNames` applies CheckDeclaredName exactly to the declarations that `Checked`
    describes. -/
theorem mem_checkDollarNames (x : Ctx) (code : Code) (sp : Span) :
    diag code sp ∈ x.checkDollarNames ↔ ∃ f ∈ x.frags, ∃ b ∈ x.syn.declarations f.js,
      Checked x f b ∧ Ctx.checkDeclaredName b.form b.name = some code ∧ b.span = sp := by
  unfold Ctx.checkDollarNames
  simp only [List.mem_flatMap, List.mem_filterMap]
  refine exists_congr fun f => and_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => ?_
  have hc : ((b.form != .className && (f.role != .pattern || b.depth > 0) &&
      ((x.baseDepth f + b.depth ≤ 1) || (x.runes && (b.form == .var_ || b.form == .let_ ||
        b.form == .const_ || b.form == .function_ || b.form == .class_)))) = true) ↔
      Checked x f b := by
    have h1 : (b.form != .className) = true ↔ b.form ≠ .className := declForm_ne
    have h2 : (f.role != .pattern) = true ↔ f.role ≠ .pattern := by
      cases f.role <;> simp <;> rfl
    have h3 : (b.form == .var_ || b.form == .let_ || b.form == .const_ || b.form == .function_ ||
        b.form == .class_) = true ↔ RunesForm b.form := by
      cases b.form <;> decide
    unfold Checked Ctx.runes
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3 ⊢
    rw [h1, h2, h3, mode_beq]
    refine ⟨fun ⟨⟨a, p⟩, q⟩ => ⟨a, fun hr => ?_, q⟩, fun ⟨a, p, q⟩ => ⟨⟨a, ?_⟩, q⟩⟩
    · rcases p with p | p
      · exact absurd hr p
      · exact p
    · by_cases hr : f.role = .pattern
      · exact .inr (p hr)
      · exact .inl hr
  split
  · rename_i h
    have h := hc.mp h
    constructor
    · intro hm
      obtain ⟨c', hc', he⟩ := Option.map_eq_some_iff.mp hm
      cases he; exact ⟨h, hc', rfl⟩
    · rintro ⟨_, hm, rfl⟩; rw [hm]; rfl
  · rename_i h
    refine ⟨fun h => (by cases h), fun ⟨hk, _⟩ => absurd (hc.mpr hk) h⟩

/-- CheckDeclaredName gives the code `code` for the name declared at `sp`: a declaration of a
    fragment of the component at `sp`, to which it is applied, has a form that is not exempt and a
    name that `named` describes. -/
def DeclaredName (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (named : String → Prop) (sp : Span) : Prop :=
  ∃ f ∈ fragOccs st c, ∃ b ∈ syn.declarations f.js, Checked (mkCtx syn st o c) f b ∧
    ¬ExemptForm b.form ∧ named b.name ∧ b.span = sp

theorem code_checkDuplicates {d : Diagnostic}
    (h : d ∈ (mkCtx syn st o c).checkDuplicates) : d.code = .declaration_duplicate ∨
      d.code = .declaration_duplicate_module_import := by
  rcases (mem_checkDuplicates syn st o c d).mp h with ⟨h, _⟩ | ⟨h, _⟩
  · exact .inl h
  · exact .inr h

theorem dollar_groups {code : Code}
    (hc : code = .dollar_binding_invalid ∨ code = .dollar_prefix_invalid) (sp : Span) :
    diag code sp ∈ scopeGroups (mkCtx syn st o c) ↔
      diag code sp ∈ (mkCtx syn st o c).checkDollarNames := by
  have hw : watched code = true := by rcases hc with rfl | rfl <;> rfl
  simp only [scopeGroups, List.mem_append]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · rcases hc with rfl | rfl <;> rcases code_checkDuplicates h with h | h <;> cases h
    · exact h
    · have := code_checkGlobalRefs h
      rcases hc with rfl | rfl <;> cases this
    · have := code_checkArguments h
      rcases hc with rfl | rfl <;> cases this
    · have := code_checkStores h hw
      rcases hc with rfl | rfl <;> cases this
    · have := ((mem_checkDollarSnippets _ _).mp h).1
      rcases hc with rfl | rfl <;> cases this
  · intro h; exact .inl (.inl (.inl (.inl (.inr h))))

/-- **scope.dollar.binding, scope.dollar.depth, scope.dollar.runes-declarations**, for `check` as a
    whole and in both directions: `dollar_binding_invalid` is reported at `sp` exactly when a
    declaration at `sp` to which CheckDeclaredName is applied (`Checked`) is named `$` and is
    neither a parameter nor a type-only import. -/
theorem dollar_binding_iff {sp : Span} (hcls : NoClassNameAt syn st c sp) :
    diag .dollar_binding_invalid sp ∈ check syn st o c ↔
      DeclaredName syn st o c (· = "$") sp := by
  rw [mem_check_groups rfl hcls, dollar_groups (.inl rfl), mem_checkDollarNames]
  simp only [checkDeclaredName_binding, and_assoc]
  rfl

/-- **scope.dollar.prefix, scope.dollar.depth, scope.dollar.runes-declarations**: the same for
    `dollar_prefix_invalid` and the names that start with `$` and are not `$` (names that start
    with `$$` included). -/
theorem dollar_prefix_iff {sp : Span} (hcls : NoClassNameAt syn st c sp) :
    diag .dollar_prefix_invalid sp ∈ check syn st o c ↔
      DeclaredName syn st o c (fun n => n ≠ "$" ∧ n.startsWith "$" = true) sp := by
  rw [mem_check_groups rfl hcls, dollar_groups (.inr rfl), mem_checkDollarNames]
  simp only [checkDeclaredName_prefix, DeclaredName, and_assoc]
  rfl

/-- The error direction without a hypothesis on class expressions (scope.dollar.binding,
    scope.dollar.prefix, scope.dollar.depth, scope.dollar.runes-declarations): every declaration to
    which CheckDeclaredName is applied, that is not exempt and whose name starts with `$`, is
    rejected, with the code of its name. -/
theorem dollar_name_rejected {f : FragOcc} (hf : f ∈ fragOccs st c) {b : JsBinding}
    (hb : b ∈ syn.declarations f.js) (hk : Checked (mkCtx syn st o c) f b)
    (he : ¬ExemptForm b.form) (hn : b.name.startsWith "$" = true) :
    diag (if b.name = "$" then .dollar_binding_invalid else .dollar_prefix_invalid) b.span ∈
      check syn st o c := by
  split
  · rename_i h
    refine (mem_check_iff syn st o c rfl).mpr (.inl ((dollar_groups (.inl rfl) _).mpr ?_))
    exact (mem_checkDollarNames _ _ _).mpr ⟨f, hf, b, hb, hk, checkDeclaredName_binding.mpr ⟨he, h⟩, rfl⟩
  · rename_i h
    refine (mem_check_iff syn st o c rfl).mpr (.inl ((dollar_groups (.inr rfl) _).mpr ?_))
    exact (mem_checkDollarNames _ _ _).mpr
      ⟨f, hf, b, hb, hk, checkDeclaredName_prefix.mpr ⟨he, h, hn⟩, rfl⟩

/-- `check` reports neither code of CheckDeclaredName at `sp` (scope.dollar.unchecked: "MAY start
    with `$`"). -/
def NameAccepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (sp : Span) :
    Prop :=
  diag .dollar_binding_invalid sp ∉ check syn st o c ∧
    diag .dollar_prefix_invalid sp ∉ check syn st o c

/-- **scope.dollar.unchecked**: a name is accepted when no declaration at its position is covered by
    scope.dollar.depth or scope.dollar.runes-declarations, or when the declaration there is exempt. -/
theorem name_accepted {sp : Span} (hcls : NoClassNameAt syn st c sp)
    (h : ∀ f ∈ fragOccs st c, ∀ b ∈ syn.declarations f.js, b.span = sp →
      ExemptForm b.form ∨ ¬Checked (mkCtx syn st o c) f b) : NameAccepted syn st o c sp := by
  constructor
  · rw [dollar_binding_iff hcls]
    rintro ⟨f, hf, b, hb, hk, he, _, hs⟩
    rcases h f hf b hb hs with h | h
    · exact he h
    · exact h hk
  · rw [dollar_prefix_iff hcls]
    rintro ⟨f, hf, b, hb, hk, he, _, hs⟩
    rcases h f hf b hb hs with h | h
    · exact he h
    · exact h hk

/-- Every declaration of a fragment at the position of the declaration `b` of `f` is `b`, in the same
    place, and no class expression has its name there (sec-annex-d-core: one token is one
    occurrence). -/
def OnlyDeclarationAt (syn : JsSyntax) (st : JsStatic) (c : Component) (f : FragOcc)
    (b : JsBinding) : Prop :=
  NoClassNameAt syn st c b.span ∧ ∀ f' ∈ fragOccs st c, ∀ b' ∈ syn.declarations f'.js,
    b'.span = b.span → f'.place = f.place ∧ b' = b

instance (syn : JsSyntax) (st : JsStatic) (c : Component) (f : FragOcc) (b : JsBinding) :
    Decidable (OnlyDeclarationAt syn st c f b) := by
  unfold OnlyDeclarationAt NoClassNameAt; infer_instance

/-- **scope.dollar.params-exempt, scope.dollar.type-import-exempt**: a parameter of a function,
    method or arrow function and a type-only import may have any name, at any depth and in either
    mode: neither code is reported at its position. -/
theorem exempt_accepted {f : FragOcc} {b : JsBinding} (hu : OnlyDeclarationAt syn st c f b)
    (he : ExemptForm b.form) : NameAccepted syn st o c b.span :=
  name_accepted hu.1 fun f' hf' b' hb' hs => .inl (by rw [(hu.2 f' hf' b' hb' hs).2]; exact he)

/-- **scope.dollar.unchecked in legacy mode**: a declaration inside a function body of a fragment of
    the instance script (`0 < b.depth`), in a component in legacy mode, may have any name. -/
theorem legacy_function_accepted {f : FragOcc} {b : JsBinding}
    (hu : OnlyDeclarationAt syn st c f b) (hp : f.place = .instanceScript)
    (hm : determineMode syn st o c ≠ .runes) (hd : 0 < b.depth) :
    NameAccepted syn st o c b.span :=
  name_accepted hu.1 fun f' hf' b' hb' hs => .inr (by
    obtain ⟨hpl, rfl⟩ := hu.2 f' hf' b' hb' hs
    rintro ⟨_, _, h | ⟨h, _⟩⟩
    · unfold Ctx.baseDepth at h; rw [hpl, hp] at h; dsimp only at h; split at h <;> omega
    · exact hm h)

/-- The names that the constructs of the template declare are at positions where no JavaScript
    fragment declares a name, except the pattern or parameter list itself, outside the functions in
    it (sec-template-declarations; sec-annex-d-core: one token is one occurrence). It is evaluated
    by the subcommand `scope-errors` on every input. -/
def TemplateNamesApart (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop :=
  ∀ v ∈ fragVisits st c, ∀ d ∈ (v.env.headD ⟨.template, []⟩).bindings,
    d.form = .declLet ∨ d.form = .declConst ∨
      (NoClassNameAt syn st c d.span ∧ ∀ f ∈ fragOccs st c, ∀ b ∈ syn.declarations f.js,
        b.span = d.span → f.role = .pattern ∧ b.depth = 0)

/-- **scope.dollar.unchecked in the template**: every name that a scope of the template declares,
    other than by a declaration tag, may start with `$`: the names of each contexts and indexes, of
    snippet blocks and their parameters, of `{@const}` tags, of `{:then}` and `{:catch}` patterns
    and of `let:` directives (the contents of the scopes are given by `each_scope_contents`,
    `snippet_scope_contents`, `await_scope_contents` and `plain_scope_contents`). -/
theorem template_names_accepted (hap : TemplateNamesApart syn st c) {F : Scoped}
    (hF : InTemplate st c F) {fr : Frame} {env : Env} (he : F.env = fr :: env) {d : Binding}
    (hd : d ∈ fr.bindings) (h1 : d.form ≠ .declLet) (h2 : d.form ≠ .declConst) :
    NameAccepted syn st o c d.span := by
  obtain ⟨v, hv, _, hb⟩ := mem_template_spans hF he
  rcases hap v hv d (by rw [hb]; exact hd) with h | h | ⟨hcls, h⟩
  · exact absurd h h1
  · exact absurd h h2
  · refine name_accepted hcls fun f hf b hb hs => .inr ?_
    obtain ⟨hr, h0⟩ := h f hf b hb hs
    rintro ⟨_, hp, _⟩
    have := hp hr
    omega

/-! ## scope.dollar.global-reference -/

/-- The names that scope.dollar.global-reference reserves: `$`, and the names that start with `$$`
    other than `$$props`, `$$restProps` and `$$slots`. -/
def GlobalName (n : String) : Prop :=
  n = "$" ∨ (n.startsWith "$$" = true ∧ n ≠ "$$props" ∧ n ≠ "$$restProps" ∧ n ≠ "$$slots")

/-- **scope.dollar.global-reference**, for `check` as a whole and in both directions:
    `global_reference_invalid` is reported at `sp` exactly when a reference of the component at
    `sp` does not resolve to a binding and has one of the names `GlobalName`, or `sp` is the first
    reference to a store subscription for which ClassifyDollarReferences takes step f or g.i
    (store.sub.global; its name is `$` followed by a name without `$` in front, so the two cases
    are different references). -/
theorem global_reference_iff {sp : Span} (hcls : NoClassNameAt syn st c sp) :
    diag .global_reference_invalid sp ∈ check syn st o c ↔
      (∃ r ∈ refOccs syn st c, r.binding = none ∧ GlobalName r.name ∧ r.ref.span = sp) ∨
        StoreGlobal (mkCtx syn st o c) sp := by
  rw [mem_check_groups rfl hcls]
  simp only [scopeGroups, List.mem_append]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h)
    · rcases code_checkDuplicates h with h | h <;> cases h
    · rcases code_checkDollarNames h with h | h <;> cases h
    · obtain ⟨r, hr, hb, hn, hd⟩ := (checkGlobalRefs_iff _ _).mp h
      exact .inl ⟨r, hr, hb, hn, by cases hd; rfl⟩
    · cases code_checkArguments h
    · exact .inr ((mem_checkStores _ rfl).mp h).2
    · cases ((mem_checkDollarSnippets _ _).mp h).1
  · rintro (⟨r, hr, hb, hn, rfl⟩ | h)
    · exact .inl (.inl (.inl (.inr ((checkGlobalRefs_iff _ _).mpr ⟨r, hr, hb, hn, rfl⟩))))
    · exact .inl (.inr ((mem_checkStores _ rfl).mpr ⟨rfl, h⟩))

/-- The error direction without a hypothesis: every unresolved reference with a reserved name is
    rejected (scope.dollar.global-reference). -/
theorem global_reference_reported {r : RefOcc} (hr : r ∈ refOccs syn st c) (hb : r.binding = none)
    (hn : GlobalName r.name) : diag .global_reference_invalid r.ref.span ∈ check syn st o c := by
  refine (mem_check_iff syn st o c rfl).mpr (.inl ?_)
  simp only [scopeGroups, List.mem_append]
  exact .inl (.inl (.inl (.inr ((checkGlobalRefs_iff _ _).mpr ⟨r, hr, hb, hn, rfl⟩))))

end SvelteStatic.Pkg03Scoping02
