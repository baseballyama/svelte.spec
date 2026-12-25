/-
  Annex D.5 (SvelteStatic), package 03-scoping-02: the requirements of this package for Svelte
  modules, for every syntax tree of a module and in both directions.

  * `module_arguments_tree_iff` (scope.arguments);
  * `module_dollar_binding_iff`, `module_dollar_prefix_iff`, `module_exempt_accepted`
    (scope.dollar.binding, scope.dollar.prefix, scope.dollar.depth,
    scope.dollar.runes-declarations, scope.dollar.params-exempt, scope.dollar.type-import-exempt);
  * `module_reference_iff`, `module_global_reference_iff` (scope.dollar.global-reference) and
    `module_class_rune_iff` (scope.dollar.class-expression: "In a
    module, it is an early error only if such a reference is an error, with the same code");
  * `module_duplicate_iff` (scope.duplicate);
  * `checkModuleU_ofE`, `checkModuleU_ofBase`: the unified check of a module, which the subcommand
    `check-module-unified` runs, reports exactly these.
-/
import SvelteStatic.UnifiedModule
import SvelteStatic.UnifiedWF
import SvelteStatic.Pkg03Scoping02Es

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## The unified check of a module -/

/-- The diagnostics of `moduleDiags` in the unified check of a module, with their code. -/
theorem checkModuleU_ofE (m : ModuleInput) (a : Bool) (side : SideTable) (d : EDiag) :
    UDiag.ofE d ∈ checkModuleU m a side ↔ d ∈ moduleDiags m := by
  unfold checkModuleU
  simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
    UCode.es.injEq, reduceCtorEq, false_and, and_false, exists_const, or_false]
  constructor
  · rintro (⟨d', hd, h1, h2⟩ | h)
    · obtain ⟨c, s⟩ := d; obtain ⟨c', s'⟩ := d'; cases h1; cases h2; exact hd
    · exfalso; revert h; split <;> simp
  · intro h; exact .inl ⟨d, h, rfl, rfl⟩

/-- The diagnostics of the runes of a module and of `moduleScopeDiags` in the unified check. -/
theorem checkModuleU_ofBase (m : ModuleInput) (a : Bool) (side : SideTable) (d : Diagnostic) :
    UDiag.ofBase d ∈ checkModuleU m a side ↔
      d ∈ moduleRuneDiags m.roots ∨ d ∈ moduleScopeDiags m := by
  unfold checkModuleU
  simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
    UCode.base.injEq, reduceCtorEq, false_and, and_false, exists_const, false_or, or_false]
  constructor
  · rintro (⟨d', hd, h1, h2⟩ | h)
    · obtain ⟨c, s⟩ := d; obtain ⟨c', s'⟩ := d'; cases h1; cases h2; exact hd
    · exfalso; revert h; split <;> simp
  · intro h; exact .inl ⟨d, h, rfl, rfl⟩

/-! ## scope.arguments -/

/-- **scope.arguments for a module**, in both directions: `invalid_arguments_usage` is reported at
    `s` exactly when an identifier reference `arguments` at `s`, that no declaration of the module
    declares, is not contained in a function declaration or function expression of the syntax tree
    (`module_arguments_iff` with the functions of the analysis replaced by those of the tree). -/
theorem module_arguments_tree_iff (m : ModuleInput) (s : Span) :
    (⟨.invalid_arguments_usage, s⟩ : EDiag) ∈ moduleDiags m ↔
      ∃ r ∈ refs (analyze m.roots), r.sp = s ∧ r.name = "arguments" ∧
        r.resolved (decls (analyze m.roots)) = none ∧ ¬InFunction m.roots (refItem r) := by
  rw [module_arguments_iff]
  refine exists_congr fun r => and_congr_right fun hr => ?_
  rw [all_arrows_iff (mem_refs.mp hr) rfl]

/-! ## Which part of `moduleDiags` reports the codes of sec-scoping -/

/-- The codes of sec-dollar-prefix and sec-svelte-modules-early-errors for a name in a module. -/
def watchedE : ECode → Bool
  | .dollar_binding_invalid | .dollar_prefix_invalid | .global_reference_invalid
  | .store_invalid_subscription_module => true
  | _ => false

theorem not_importDiags {roots : List Es} {d : EDiag} (hw : watchedE d.code = true) :
    d ∉ importDiags roots := by
  intro h
  unfold importDiags at h
  obtain ⟨e, _, h⟩ := List.mem_flatMap.mp h
  split at h
  · rcases List.mem_append.mp h with h | h
    · split at h
      · rw [List.mem_singleton] at h; subst h; cases hw
      · cases h
    · split at h
      · rw [List.mem_singleton] at h; subst h; cases hw
      · cases h
  · cases h

/-- The conditions of an error for an unresolved reference `n` whose name starts with `$`, in a
    module (source.module.dollar-dollar, scope.dollar.global-reference;
    source.module.store-subscription). `declared` says which names the top level of the module
    declares. -/
def RefError (declared : String → Prop) (code : ECode) (n : String) : Prop :=
  (code = .global_reference_invalid ∧ GlobalName n) ∨
    (code = .store_invalid_subscription_module ∧ ¬GlobalName n ∧ n.startsWith "$" = true ∧
      1 < n.length ∧ isRuneRef n = false ∧ declared (dropChars n 1))

/-- The names that the top level of the module declares. -/
def TopDeclared (ds : List Decl) (n : String) : Prop := ∃ d ∈ ds, d.name = n ∧ d.scope.tag = .outer

theorem topDeclared_iff (ds : List Decl) (n : String) :
    ds.any (fun d => d.name == n && d.scope.tag == .outer) = true ↔ TopDeclared ds n := by
  have ht : ∀ t : ScopeTag, (t == .outer) = true ↔ t = .outer := by intro t; cases t <;> decide
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, ht, TopDeclared]

/-- The part of `moduleDiags` for one unresolved name: the error of a reference `n` at `sp`. -/
def nameError (ds : List Decl) (n : String) (sp : Span) : Option EDiag :=
  if n == "$" || (n.startsWith "$$" && n != "$$props" && n != "$$restProps" && n != "$$slots") then
    some ⟨.global_reference_invalid, sp⟩
  else if n.startsWith "$" && n.length > 1 && !isRuneRef n &&
      ds.any (fun d => d.name == dropChars n 1 && d.scope.tag == .outer) then
    some ⟨.store_invalid_subscription_module, sp⟩
  else none

theorem nameError_iff (ds : List Decl) (n : String) (sp : Span) (code : ECode) (s : Span) :
    nameError ds n sp = some ⟨code, s⟩ ↔ RefError (TopDeclared ds) code n ∧ sp = s := by
  have h1 : (n == "$" || (n.startsWith "$$" && n != "$$props" && n != "$$restProps" &&
      n != "$$slots")) = true ↔ GlobalName n := by
    unfold GlobalName
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, and_assoc]
  have h2 : (n.startsWith "$" && n.length > 1 && !isRuneRef n &&
      ds.any (fun d => d.name == dropChars n 1 && d.scope.tag == .outer)) = true ↔
      n.startsWith "$" = true ∧ 1 < n.length ∧ isRuneRef n = false ∧
        TopDeclared ds (dropChars n 1) := by
    rw [Bool.and_eq_true, topDeclared_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', and_assoc, gt_iff_lt]
  unfold nameError RefError
  split
  · rename_i h
    have h := h1.mp h
    simp only [Option.some.injEq, EDiag.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, h⟩, rfl⟩
    · rintro ⟨⟨rfl, _⟩ | ⟨_, h', _⟩, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd h h'
  · rename_i h
    have h : ¬GlobalName n := fun hg => h (h1.mpr hg)
    split
    · rename_i h'
      have h' := h2.mp h'
      simp only [Option.some.injEq, EDiag.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨.inr ⟨rfl, h, h'⟩, rfl⟩
      · rintro ⟨⟨_, hg⟩ | ⟨rfl, _⟩, rfl⟩
        · exact absurd hg h
        · exact ⟨rfl, rfl⟩
    · rename_i h'
      refine ⟨fun h => (by cases h), ?_⟩
      rintro ⟨⟨_, hg⟩ | ⟨_, _, hs⟩, _⟩
      · exact absurd hg h
      · exact absurd (h2.mpr hs) h'

theorem not_classRules {A : List Item} {d : EDiag} (hw : watchedE d.code = true) :
    d ∉ classRules A := by
  intro h
  simp only [classRules, List.mem_flatMap] at h
  obtain ⟨it, _, h⟩ := h
  have key : ∀ members sp, d ∉ classDiags members sp := by
    intro members sp hd
    simp only [classDiags, List.mem_append] at hd
    revert hd
    repeat' split
    all_goals
      intro hd
      simp only [List.not_mem_nil, List.mem_singleton, or_false, false_or] at hd
      try exact hd
    all_goals first
      | (rcases hd with (hd | hd) | hd <;> (subst hd; cases hw))
      | (rcases hd with hd | hd <;> (subst hd; cases hw))
      | (subst hd; cases hw)
  split at h
  · exact key _ _ h
  · cases h

theorem not_perfDiags {p : Es.Place} {A : List Item} {d : EDiag} (hw : watchedE d.code = true) :
    d ∉ perfDiags p A := by
  intro h
  simp only [perfDiags, List.mem_filterMap] at h
  obtain ⟨it, _, h⟩ := h
  repeat' split at h
  all_goals first | (cases h; cases hw) | cases h

theorem not_referencedLocally {A : List Item} {ρ : Decl → Bool} {d : EDiag}
    (hw : watchedE d.code = true) : d ∉ referencedLocally A ρ := by
  intro h
  obtain ⟨_, _, _, rfl⟩ := (referencedLocally_mem A ρ _).mp h
  cases hw

/-- **The codes of sec-dollar-prefix in a module**: `moduleDiags` reports one of them for an
    unresolved reference, for the name of a class expression that does not resolve, by the same
    rule (`nameError`), or for a declared name (CheckDeclaredName), and for nothing else. -/
theorem mem_moduleDiags_iff (m : ModuleInput) {d : EDiag} (hw : watchedE d.code = true) :
    d ∈ moduleDiags m ↔
      (∃ r ∈ refs (analyze m.roots), r.resolved (decls (analyze m.roots)) = none ∧
        nameError (decls (analyze m.roots)) r.name r.sp = some d) ∨
      (∃ n sp cx, Item.classExpr n sp cx ∈ analyze m.roots ∧
        resolveIn (decls (analyze m.roots)) cx.chain n = none ∧
        nameError (decls (analyze m.roots)) n sp = some d) ∨
      ∃ b ∈ decls (analyze m.roots), checkDeclaredName b = some d := by
  unfold moduleDiags
  simp only [List.mem_append]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · obtain ⟨r, hr, h⟩ := List.mem_filterMap.mp h
      refine .inl ⟨r, hr, ?_⟩
      split at h
      · cases h
      · rename_i hres
        refine ⟨by simpa using hres, ?_⟩
        split at h
        · split at h
          · cases h; cases hw
          · cases h
        · exact h
    · obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp h
      split at h
      · rename_i n sp cx
        split at h
        · cases h
        · rename_i hres
          exact .inr (.inl ⟨n, sp, cx, hit, by simpa using hres, h⟩)
      · cases h
    · obtain ⟨i, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hw) | cases h
    · exact absurd h (not_importDiags hw)
    · obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
      exact .inr (.inr ⟨b, hb, h⟩)
    · exact absurd h (not_classRules hw)
    · exact absurd h (not_perfDiags hw)
    · exact absurd h (not_referencedLocally hw)
  · rintro (⟨r, hr, hres, h⟩ | ⟨n, sp, cx, hit, hres, h⟩ | ⟨b, hb, h⟩)
    · refine .inl (.inl (.inl (.inl (.inl (.inl (.inl (List.mem_filterMap.mpr ⟨r, hr, ?_⟩)))))))
      have hna : (r.name == "arguments") = false := by
        rw [beq_eq_false_iff_ne]
        intro hn
        obtain ⟨c, s⟩ := d
        rcases ((nameError_iff _ _ _ _ _).mp h).1 with ⟨_, h⟩ | ⟨_, _, h, _⟩
        · rw [hn] at h; revert h; unfold GlobalName; simp
        · rw [hn] at h; simp at h
      simp only [hres, hna, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact h
    · refine .inl (.inl (.inl (.inl (.inl (.inl (.inr (List.mem_filterMap.mpr ⟨_, hit, ?_⟩)))))))
      simp only [hres, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact h
    · exact .inl (.inl (.inl (.inr (List.mem_filterMap.mpr ⟨b, hb, h⟩))))

/-! ## CheckDeclaredName in a module -/

/-- CheckDeclaredName is applied to the declaration `d` of a module, and does not exempt it: `d` is
    not the name of a class expression, a parameter or a type-only import, and FunctionDepth of its
    declaring scope (`functionDepth` on the chain of its scopes, sec-functiondepth) is at most 1
    (scope.dollar.depth), or a variable declarator, a function declaration or a class declaration
    declares it (scope.dollar.runes-declarations: "in a module ... at any depth"), or an import
    declaration does (which is always at the top level, at depth 0). -/
def ModuleChecked (d : Decl) : Prop :=
  d.form ≠ .className ∧ ¬ExemptForm d.form ∧
    (functionDepthOf [.module] d ≤ 1 ∨ RunesForm d.form ∨ d.form = .import_)

/-- The declarations to which `checkDeclaredName` is applied. -/
def checkedForm (d : Decl) : Bool :=
  match d.form with
  | .var_ | .let_ | .const_ | .function_ | .class_ | .import_ => true
  | .catchParameter | .functionName => decide (declFunctionDepth d ≤ 1)
  | _ => false

theorem checkDeclaredName_eq (d : Decl) : checkDeclaredName d =
    if checkedForm d = true then
      if d.name = "$" then some ⟨.dollar_binding_invalid, d.sp⟩
      else if d.name.startsWith "$" = true then some ⟨.dollar_prefix_invalid, d.sp⟩ else none
    else none := by
  unfold checkDeclaredName checkedForm
  cases d.form
  case catchParameter =>
    by_cases h : declFunctionDepth d ≤ 1 <;> simp [h]
  case functionName =>
    by_cases h : declFunctionDepth d ≤ 1 <;> simp [h]
  all_goals simp

theorem checkDeclaredName_iff {roots : List Es} {d : Decl} (h : d ∈ decls (analyze roots))
    (code : ECode) (s : Span) : checkDeclaredName d = some ⟨code, s⟩ ↔
      ModuleChecked d ∧ d.sp = s ∧ ((code = .dollar_binding_invalid ∧ d.name = "$") ∨
        (code = .dollar_prefix_invalid ∧ d.name ≠ "$" ∧ d.name.startsWith "$" = true)) := by
  have hdepth : functionDepthOf [.module] d = declFunctionDepth d := functionDepthOf_eq _ h
  have hck : checkedForm d = true ↔ ModuleChecked d := by
    unfold ModuleChecked checkedForm
    rw [hdepth]
    cases d.form <;> simp [ExemptForm, RunesForm]
  rw [checkDeclaredName_eq]
  split
  · rename_i hm
    have hm := hck.mp hm
    simp only [hm, true_and]
    by_cases hn : d.name = "$"
    · simp only [hn, ↓reduceIte, Option.some.injEq, EDiag.mk.injEq, ne_eq, not_true_eq_false,
        false_and, and_false, or_false, and_true]
      exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
    · by_cases hs : d.name.startsWith "$" = true
      · simp only [hn, hs, ↓reduceIte, Option.some.injEq, EDiag.mk.injEq, ne_eq,
          not_false_eq_true, and_false, false_or, and_true]
        exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm⟩, fun ⟨a, b⟩ => ⟨b.symm, a⟩⟩
      · simp only [hn, hs, ↓reduceIte, reduceCtorEq, and_false, or_self, Bool.false_eq_true]
  · rename_i hm
    refine ⟨fun h => (by cases h), fun ⟨h, _⟩ => absurd (hck.mpr h) hm⟩

/-- **scope.dollar.binding, scope.dollar.depth, scope.dollar.runes-declarations for a module**, in
    both directions. -/
theorem module_dollar_binding_iff (m : ModuleInput) (s : Span) :
    (⟨.dollar_binding_invalid, s⟩ : EDiag) ∈ moduleDiags m ↔
      ∃ d ∈ decls (analyze m.roots), ModuleChecked d ∧ d.sp = s ∧ d.name = "$" := by
  rw [mem_moduleDiags_iff m rfl]
  constructor
  · rintro (⟨r, _, _, h⟩ | ⟨n, sp, cx, _, _, h⟩ | ⟨d, hd, h⟩)
    · rcases ((nameError_iff _ _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases ((nameError_iff _ _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · obtain ⟨hm, hs, ⟨_, hn⟩ | ⟨h, _⟩⟩ := (checkDeclaredName_iff hd _ _).mp h
      · exact ⟨d, hd, hm, hs, hn⟩
      · cases h
  · rintro ⟨d, hd, hm, hs, hn⟩
    exact .inr (.inr ⟨d, hd, (checkDeclaredName_iff hd _ _).mpr ⟨hm, hs, .inl ⟨rfl, hn⟩⟩⟩)

/-- **scope.dollar.prefix, scope.dollar.depth, scope.dollar.runes-declarations for a module**, in
    both directions. -/
theorem module_dollar_prefix_iff (m : ModuleInput) (s : Span) :
    (⟨.dollar_prefix_invalid, s⟩ : EDiag) ∈ moduleDiags m ↔
      ∃ d ∈ decls (analyze m.roots), ModuleChecked d ∧ d.sp = s ∧ d.name ≠ "$" ∧
        d.name.startsWith "$" = true := by
  rw [mem_moduleDiags_iff m rfl]
  constructor
  · rintro (⟨r, _, _, h⟩ | ⟨n, sp, cx, _, _, h⟩ | ⟨d, hd, h⟩)
    · rcases ((nameError_iff _ _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · rcases ((nameError_iff _ _ _ _ _).mp h).1 with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
    · obtain ⟨hm, hs, ⟨h, _⟩ | ⟨_, hn⟩⟩ := (checkDeclaredName_iff hd _ _).mp h
      · cases h
      · exact ⟨d, hd, hm, hs, hn⟩
  · rintro ⟨d, hd, hm, hs, hn⟩
    exact .inr (.inr ⟨d, hd, (checkDeclaredName_iff hd _ _).mpr ⟨hm, hs, .inr ⟨rfl, hn⟩⟩⟩)

/-- **scope.dollar.params-exempt and scope.dollar.type-import-exempt for a module**: a parameter of
    a function, method or arrow function and a type-only import may have any name, at any depth.
    `hwf` (one position is one name of the tree) is a property of the trees of the parser, which
    the subcommand `scope-errors` evaluates. -/
theorem module_exempt_accepted (m : ModuleInput) (hwf : (nameSpansL m.roots).Nodup) {d : Decl}
    (hd : d ∈ decls (analyze m.roots)) (he : ExemptForm d.form) :
    (⟨.dollar_binding_invalid, d.sp⟩ : EDiag) ∉ moduleDiags m ∧
      (⟨.dollar_prefix_invalid, d.sp⟩ : EDiag) ∉ moduleDiags m := by
  have hnd : (Unified.declSpans (analyze m.roots)).Nodup := (analyze_declSpans _).nodup hwf
  have uniq : ∀ d' ∈ decls (analyze m.roots), d'.sp = d.sp → d' = d := fun d' hd' hs =>
    Unified.nodup_map_inj (fun d : Decl => d.sp) hnd hd' hd hs
  constructor
  · rw [module_dollar_binding_iff]
    rintro ⟨d', hd', hm, hs, _⟩
    rw [uniq d' hd' hs] at hm; exact hm.2.1 he
  · rw [module_dollar_prefix_iff]
    rintro ⟨d', hd', hm, hs, _⟩
    rw [uniq d' hd' hs] at hm; exact hm.2.1 he

/-! ## References and class expressions in a module -/

/-- The error `code` of a reference named `n` in the context `cx` of a module (its scope chain):
    the name does not resolve and `RefError` gives the code. -/
def ReferenceError (A : List Item) (code : ECode) (n : String) (cx : Es.Ctx) : Prop :=
  resolveIn (decls A) cx.chain n = none ∧ RefError (TopDeclared (decls A)) code n

/-- **The names of class expressions in a module follow the rules of references**
    (scope.dollar.class-expression: "In a module, it is an early error only if such a reference is an
    error, with the same code"), in both directions: for the codes that a reference with a name that
    starts with `$` can have in a module, the error is reported at `s` exactly when a reference, or
    the name of a class expression, is at `s` in a context in which a reference with that name is an
    error with that code (`ReferenceError`, the same condition for both). For the rune names see
    `module_class_rune_iff`. -/
theorem module_reference_iff (m : ModuleInput) {code : ECode}
    (hc : code = .global_reference_invalid ∨ code = .store_invalid_subscription_module) (s : Span) :
    (⟨code, s⟩ : EDiag) ∈ moduleDiags m ↔ ∃ n cx, ReferenceError (analyze m.roots) code n cx ∧
      ((∃ r ∈ refs (analyze m.roots), r.name = n ∧ r.sp = s ∧ r.ctx = cx) ∨
        Item.classExpr n s cx ∈ analyze m.roots) := by
  have hw : watchedE code = true := by rcases hc with rfl | rfl <;> rfl
  rw [mem_moduleDiags_iff m (d := ⟨code, s⟩) hw]
  constructor
  · rintro (⟨r, hr, hres, h⟩ | ⟨n, sp, cx, hit, hres, h⟩ | ⟨d, hd, h⟩)
    · obtain ⟨he, hs⟩ := (nameError_iff _ _ _ _ _).mp h
      exact ⟨r.name, r.ctx, ⟨hres, he⟩, .inl ⟨r, hr, rfl, hs, rfl⟩⟩
    · obtain ⟨he, rfl⟩ := (nameError_iff _ _ _ _ _).mp h
      exact ⟨n, cx, ⟨hres, he⟩, .inr hit⟩
    · obtain ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ := (checkDeclaredName_iff hd _ _).mp h
      · rcases hc with rfl | rfl <;> cases h
      · rcases hc with rfl | rfl <;> cases h
  · rintro ⟨n, cx, ⟨hres, he⟩, ⟨r, hr, rfl, rfl, rfl⟩ | hit⟩
    · exact .inl ⟨r, hr, hres, (nameError_iff _ _ _ _ _).mpr ⟨he, rfl⟩⟩
    · exact .inr (.inl ⟨n, s, cx, hit, hres, (nameError_iff _ _ _ _ _).mpr ⟨he, rfl⟩⟩)

/-- **scope.dollar.global-reference for a module**, in both directions: the references (and the
    names of class expressions) `$` and `$$name`, other than `$$props`, `$$restProps` and `$$slots`,
    that do not resolve to a binding of the module. -/
theorem module_global_reference_iff (m : ModuleInput) (s : Span) :
    (⟨.global_reference_invalid, s⟩ : EDiag) ∈ moduleDiags m ↔ ∃ n cx, GlobalName n ∧
      resolveIn (decls (analyze m.roots)) cx.chain n = none ∧
      ((∃ r ∈ refs (analyze m.roots), r.name = n ∧ r.sp = s ∧ r.ctx = cx) ∨
        Item.classExpr n s cx ∈ analyze m.roots) := by
  rw [module_reference_iff m (.inl rfl)]
  constructor
  · rintro ⟨n, cx, ⟨hres, ⟨_, hg⟩ | ⟨h, _⟩⟩, h'⟩
    · exact ⟨n, cx, hg, hres, h'⟩
    · cases h
  · rintro ⟨n, cx, hg, hres, h⟩; exact ⟨n, cx, ⟨hres, .inl ⟨rfl, hg⟩⟩, h⟩

theorem modRuneDiags_bare (n : String) (sp : Span) (cx : Es.Ctx) :
    modRuneDiags ⟨n, sp, cx, [], .other⟩ = [diag .rune_missing_parentheses sp] := by
  simp only [modRuneDiags, modKeypath, modKeypathCodes, List.map_cons, List.map_nil]

/-- **A class expression with a rune name in a module** (scope.dollar.class-expression, sec-runes),
    in both directions: `moduleScopeDiags` reports `rune_missing_parentheses` at `s` exactly when a
    class expression has at `s` a base rune name that does not resolve to a binding of the module. -/
theorem module_class_rune_iff (m : ModuleInput) (s : Span) :
    diag .rune_missing_parentheses s ∈ moduleScopeDiags m ↔ ∃ n cx,
      Item.classExpr n s cx ∈ analyze m.roots ∧ Rune.baseNames.contains n = true ∧
        resolveIn (decls (analyze m.roots)) cx.chain n = none := by
  unfold moduleScopeDiags
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · unfold moduleDuplicates at h
      obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h
    · unfold moduleClassRunes at h
      obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i n sp cx
        dsimp only at h
        split at h
        · rename_i hr
          rw [modRuneDiags_bare, List.mem_singleton] at h; cases h
          simp only [isModRuneRef, Bool.and_eq_true, Option.isNone_iff_eq_none] at hr
          exact ⟨n, cx, hit, hr.1, hr.2⟩
        · cases h
      · cases h
  · rintro ⟨n, cx, hit, hb, hres⟩
    refine .inr (List.mem_flatMap.mpr ⟨_, hit, ?_⟩)
    dsimp only
    rw [ite_eq_left (by simp only [isModRuneRef, hb, hres, Option.isNone_none, Bool.and_self]),
      modRuneDiags_bare]
    exact List.mem_cons_self

/-- The same code as a reference: a rune reference of the module that is not called and has no
    member access around it, at the position of the class expression, gives the same error by
    `moduleRuneDiags` (sec-runes-early-errors, state.rune.missing-parentheses). -/
theorem module_bare_rune_reference (m : ModuleInput) {r : SiteRef} (hr : r ∈ siteRefs m.roots)
    (hs : r.steps = []) (hb : Rune.baseNames.contains r.name = true)
    (hres : resolveIn (decls (analyze m.roots)) r.ctx.chain r.name = none) :
    diag .rune_missing_parentheses r.sp ∈ moduleRuneDiags m.roots := by
  unfold moduleRuneDiags
  refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
  rw [ite_eq_left (by simp only [isModRuneRef, hb, hres, Option.isNone_none, Bool.and_self])]
  simp only [modRuneDiags, modKeypath, hs, modKeypathCodes, List.map_cons, List.map_nil,
    List.mem_singleton]

/-! ## scope.duplicate in a module -/

/-- **scope.duplicate for a module**, in both directions: `declaration_duplicate` is reported at `s`
    exactly when a declaration at `s` repeats the name of an earlier declaration of the same scope
    (`Decl.scope`, sec-scope-tree item 4) and neither is declared by `var` (or is a type-only
    import). The parameters and the body of a function are different scopes (`es_params_body`), and
    two function declarations of one body are in one scope (`es_two_functions`). -/
theorem module_duplicate_iff (m : ModuleInput) (s : Span) :
    diag .declaration_duplicate s ∈ moduleScopeDiags m ↔
      ∃ l₁ d₁ l₂ d₂ l₃, decls (analyze m.roots) = l₁ ++ d₁ :: l₂ ++ d₂ :: l₃ ∧ d₂.sp = s ∧
        d₁.name = d₂.name ∧ d₁.scope = d₂.scope ∧ d₁.form ≠ .var_ ∧ d₂.form ≠ .var_ ∧
        d₁.form ≠ .typeImport ∧ d₂.form ≠ .typeImport := by
  unfold moduleScopeDiags
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · unfold moduleDuplicates at h
      obtain ⟨d, hd, h⟩ := List.mem_map.mp h
      cases h
      obtain ⟨m₁, m₂, hl', a, ha, hp⟩ := (mem_laterDups _ _ _ _).mp hd
      obtain ⟨p, q, hl, rfl, hpd⟩ := split_filter _ _ _ _ _ hl'
      obtain ⟨ha, hpa⟩ := List.mem_filter.mp ha
      obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem ha
      simp only [Bool.and_eq_true, declForm_ne, beq_iff_eq, decide_eq_true_eq] at hpa hpd hp
      exact ⟨p₁, a, p₂, d, q, hl, rfl, hp.1, hp.2, hpa.1, hpd.1, hpa.2, hpd.2⟩
    · unfold moduleClassRunes at h
      obtain ⟨it, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · dsimp only at h
        split at h
        · rw [modRuneDiags_bare, List.mem_singleton] at h; cases h
        · cases h
      · cases h
  · rintro ⟨l₁, d₁, l₂, d₂, l₃, hl, rfl, hn, hs, h1, h2, h3, h4⟩
    refine .inl (List.mem_map.mpr ⟨d₂, ?_, rfl⟩)
    refine (mem_laterDups _ _ _ _).mpr
      ⟨(l₁ ++ d₁ :: l₂).filter (fun d => d.form != .var_ && d.form != .typeImport),
        l₃.filter (fun d => d.form != .var_ && d.form != .typeImport), ?_, d₁, ?_, ?_⟩
    · unfold lexicalDecls
      rw [hl, List.filter_append (l₁ := l₁ ++ d₁ :: l₂), List.filter_cons_of_pos (a := d₂) (by
        rw [Bool.and_eq_true, declForm_ne, declForm_ne]; exact ⟨h2, h4⟩)]
    · exact List.mem_filter.mpr ⟨by simp, by
        rw [Bool.and_eq_true, declForm_ne, declForm_ne]; exact ⟨h1, h3⟩⟩
    · simp [hn, hs]

end SvelteStatic.Pkg03Scoping02
