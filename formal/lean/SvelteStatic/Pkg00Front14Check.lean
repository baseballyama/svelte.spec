/-
  Annex D.5 (SvelteStatic), package 00-front-14: the relation `EarlyError` and the compilation of a
  Svelte module up to its acceptance (conformance.compiler.module, conformance.compiler.reject).

  * `earlyError_iff`: for every module, every accepted options object and every filter, the errors of
    `moduleFullLate` are those of `EarlyError`;
  * `accepted_iff`: a source text is accepted if and only if the options have no fault, the text is a
    well-formed ECMAScript *Module*, and no rule of `EarlyError` applies to it.
-/
import SvelteStatic.Pkg00Front14
import SvelteStatic.Pkg04State04Reqs
import SvelteStatic.Pkg01SourceText11

namespace SvelteStatic.Pkg00Front14

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open Pkg04State01 (RuneErr runeCode)
open Pkg01SourceText04 (ModuleSyntax ModuleStatement ModuleParser TopBinding StateCall DerivedCall
  Assigned Exports WellFormed exportsDeclared exportsDeclared_iff)
open Pkg03Scoping02 (ReferenceError RefError ModuleChecked InFunction refItem GlobalName)
open Pkg04State04 (Twice EarlyAssign EarlyField Conflict CtorConflict)

/-! ## The rules -/

/-- The program of the class rules (sec-state-fields-early-errors): the statements of the module. -/
def classProg (s : ModuleSyntax) : Pkg05DerivedEffects01.Prog :=
  (Pkg05DerivedEffects01.moduleProg s.roots).erase

/-- The module has a class, a declaration or an expression at any depth, with the elements `ms` and
    the span `sp`. -/
def ClassIn (s : ModuleSyntax) (ms : List Es) (sp : Span) : Prop :=
  ∃ d nm sup, .cls d nm sup ms sp ∈ (classProg s).nodes

/-- The two names that a reference and the name of a class expression give (scope.dollar.class-expression):
    the module has the name `n` at `sp` in the context `cx`. -/
def NameAt (s : ModuleSyntax) (n : String) (sp : Span) (cx : Es.Ctx) : Prop :=
  (∃ r ∈ refs (analyze s.roots), r.name = n ∧ r.sp = sp ∧ r.ctx = cx) ∨
    Item.classExpr n sp cx ∈ analyze s.roots

/-- **The rules that reject a Svelte module** (conformance.compiler.reject for a module that is a
    well-formed ECMAScript *Module*): `EarlyError s async c sp` holds when one of the rules gives the
    code `c` at the span `sp`. `async` is the option `experimental.async`. One constructor per rule:

* `reference`: source.module.dollar-dollar, source.module.store-subscription;
* `arguments`: scope.arguments; `dollarBinding`, `dollarPrefix`: CheckDeclaredName (sec-dollar-prefix);
* `stateExport`, `derivedExport`: source.module.state-invalid-export,
  source.module.derived-invalid-export;
* `internal`, `hooks`: source.import.internal-forbidden, source.import.before-after-update;
* `rune`, `placement`, `className`: sec-runes-early-errors, the placement rules of the runes
  (`Misplaced`), and scope.dollar.class-expression;
* `duplicate`: scope.duplicate; `constant`: scope.assign.const, scope.assign.import;
* `traceGenerator`: inspect.trace.early.generator; `derivedAwait`: async.enable.required-derived;
* `fieldTwice`, `memberConflict`, `earlyField`: sec-state-fields-early-errors. -/
inductive EarlyError (s : ModuleSyntax) (async : Bool) : UCode → Span → Prop
  | reference {c : ECode} {n : String} {cx : Es.Ctx} {sp : Span} (h : ReferenceError (analyze s.roots) c n cx)
      (hn : NameAt s n sp cx) : EarlyError s async (.es c) sp
  | arguments {r : Es.Ref} (hr : r ∈ refs (analyze s.roots)) (hn : r.name = "arguments")
      (hd : r.resolved (decls (analyze s.roots)) = none) (hf : ¬ InFunction s.roots (refItem r)) :
      EarlyError s async (.es .invalid_arguments_usage) r.sp
  | dollarBinding {d : Decl} (hd : d ∈ decls (analyze s.roots)) (hc : ModuleChecked d)
      (hn : d.name = "$") : EarlyError s async (.es .dollar_binding_invalid) d.sp
  | dollarPrefix {d : Decl} (hd : d ∈ decls (analyze s.roots)) (hc : ModuleChecked d)
      (hn : d.name ≠ "$") (hp : d.name.startsWith "$" = true) :
      EarlyError s async (.es .dollar_prefix_invalid) d.sp
  | stateExport {st : ModuleStatement} {n : String} {sp : Span} {d : Decl} (hs : st ∈ s.statements)
      (he : Exports st n sp) (hb : TopBinding s n d) (hc : StateCall d.init) (ha : Assigned s d) :
      EarlyError s async (.es .state_invalid_export) sp
  | derivedExport {st : ModuleStatement} {n : String} {sp : Span} {d : Decl} (hs : st ∈ s.statements)
      (he : Exports st n sp) (hb : TopBinding s n d) (hc : DerivedCall d.init) :
      EarlyError s async (.es .derived_invalid_export) sp
  | internal {rest : String} {specs : List (Ident × Bool)} {imported : List String} {sp : Span}
      (h : .importDecl ("svelte/internal" ++ rest) specs imported sp ∈ s.roots) :
      EarlyError s async (.es .import_svelte_internal_forbidden) sp
  | hooks {specs : List (Ident × Bool)} {imported : List String} {sp : Span}
      (h : .importDecl "svelte" specs imported sp ∈ s.roots)
      (hi : "beforeUpdate" ∈ imported ∨ "afterUpdate" ∈ imported) :
      EarlyError s async (.es .runes_mode_invalid_import) sp
  | rune {k : Code} {r : SiteRef} (hk : runeCode k = true) (hr : RuneRef s.roots r)
      (h : RuneErr k r.name r.steps) : EarlyError s async (.base k) r.sp
  | placement {k : Code} {r : SiteRef} (hr : RuneRef s.roots r)
      (h : PlaceErr k r.parent r.name r.steps) : EarlyError s async (.base k) r.sp
  | className {n : String} {sp : Span} {cx : Es.Ctx} (h : Item.classExpr n sp cx ∈ analyze s.roots)
      (hb : Rune.baseNames.contains n = true)
      (hd : resolveIn (decls (analyze s.roots)) cx.chain n = none) :
      EarlyError s async (.base .rune_missing_parentheses) sp
  | duplicate {l₁ l₂ l₃ : List Decl} {d₁ d₂ : Decl}
      (h : decls (analyze s.roots) = l₁ ++ d₁ :: l₂ ++ d₂ :: l₃) (hn : d₁.name = d₂.name)
      (hs : d₁.scope = d₂.scope) (h1 : d₁.form ≠ .var_) (h2 : d₂.form ≠ .var_)
      (h3 : d₁.form ≠ .typeImport) (h4 : d₂.form ≠ .typeImport) :
      EarlyError s async (.base .declaration_duplicate) d₂.sp
  | constant {r : Es.Ref} {d : Decl} (hr : r ∈ refs (analyze s.roots))
      (ha : r.role = .update ∨ (r.role = .assign ∧ r.head = false))
      (hx : r.sp ∉ restOrDefaultIdents s.roots)
      (hd : r.resolved (decls (analyze s.roots)) = some d) (hf : d.form = .const_ ∨ d.form = .import_) :
      EarlyError s async (.base .constant_assignment) r.sp
  | traceGenerator {r st : Es} {k : FnKind} {nm : List Ident} {ps rest : List Es} {fsp sp : Span}
      (hr : r ∈ s.roots) (hf : Unified.Sub (.func k nm ps (st :: rest) false fsp) r)
      (hg : fsp ∈ s.side.generators) (ht : traceCall st = some sp) :
      EarlyError s async (.new .inspect_trace_generator) sp
  | derivedAwait {r x : Es} {isp sp w : Span} {args : List Es} {o : Bool} (ha : async = false)
      (hr : r ∈ s.roots) (hc : Unified.Sub (.call (.ident "$derived" isp) args o sp) r)
      (hf : derivedFree (analyze s.roots) isp = true) (hx : x ∈ args) (hw : AwaitIn x w) :
      EarlyError s async (.new .experimental_async) sp
  | fieldTwice {ms : List Es} {csp sp : Span} (hc : ClassIn s ms csp) (h : Twice (classProg s) ms sp) :
      EarlyError s async (.es .state_field_duplicate) sp
  | memberConflict {ms : List Es} {csp : Span} (hc : ClassIn s ms csp)
      (h : Conflict (classProg s) ms ∨ CtorConflict (classProg s) ms) :
      EarlyError s async (.es .duplicate_class_field) csp
  | earlyField {ms : List Es} {csp sp : Span} (hc : ClassIn s ms csp)
      (hn : ∀ d, ¬ Twice (classProg s) ms d)
      (h : EarlyAssign (classProg s) ms sp ∨ EarlyField (classProg s) ms sp) :
      EarlyError s async (.es .state_field_invalid_assignment) sp

/-! ## The errors of the check -/

/-- The option `experimental.async` (sec-experimental-async). -/
def asyncOn (co : OptValue) : Bool := (co.get "experimental").get "async" == .bool true

section
variable {s : ModuleSyntax} {co : OptValue} {f : List String} {ws : List AnyCode}

theorem mem_full (hv : validateModule co = .ok ws) {d : UDiag} (hs : d.severity = .error) :
    d ∈ checkModuleFull s.input s.side co f ↔
      d ∈ checkModuleU s.input (asyncOn co) s.side ∨
        ∃ sp ∈ moduleConstSpans s.roots, d = ⟨.base .constant_assignment, sp⟩ := by
  have hw : d ∉ ws.map (ofAny s.input.span) := by
    intro h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    have h := Pkg01SourceText11.validateModule_spec co
    rw [hv] at h
    rw [h.2 a ha] at hs
    cases hs
  have hs' : (d.code.severity == Severity.error) = true := by
    rw [show d.code.severity = .error from hs]; rfl
  simp only [checkModuleFull, hv, List.mem_filter, List.mem_append, hw, false_or, hs', Bool.true_or,
    and_true]
  refine or_congr Iff.rfl ?_
  rw [List.mem_map]
  exact exists_congr fun sp => and_congr_right fun _ => eq_comm

/-- The class errors that `moduleFullLate` reports. -/
theorem mem_classLate {c : ECode} (hc : ClassCode c = true) {sp : Span} :
    ⟨c, sp⟩ ∈ classLate s.input ↔ ∃ ms csp, ClassIn s ms csp ∧
      ⟨.es c, sp⟩ ∈ Pkg04State04.classErrors (classProg s) ms csp := by
  unfold classLate
  rw [List.mem_filter, List.mem_filterMap]
  simp only [hc, and_true]
  constructor
  · rintro ⟨⟨k, s'⟩, hd, he⟩
    cases k <;> cases he
    unfold Pkg04State04.classDiags at hd
    obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp hd
    split at h
    · exact ⟨_, _, ⟨_, _, _, hx⟩, h⟩
    · cases h
  · rintro ⟨ms, csp, ⟨d, nm, sup, hm⟩, h⟩
    exact ⟨⟨.es c, sp⟩, List.mem_flatMap.mpr ⟨_, hm, h⟩, rfl⟩

theorem classCode_iff {c : ECode} : ClassCode c = true ↔ Pkg04State04.ClassCode c := by
  cases c <;> simp (config := { decide := true }) [Pkg04State04.ClassCode]

/-- A class error is one of the last three rules. -/
theorem classLate_iff {c : ECode} (hc : ClassCode c = true) {sp : Span} (a : Bool) :
    ⟨c, sp⟩ ∈ classLate s.input ↔ EarlyError s a (.es c) sp := by
  rw [mem_classLate hc]
  constructor
  · rintro ⟨ms, csp, hm, h⟩
    rcases classCode_iff.mp hc with rfl | rfl | rfl
    · obtain ⟨rfl, h'⟩ := Pkg04State04.dup_class_iff.mp h
      exact .memberConflict hm (Pkg04State04.duplicated_iff'.mp h')
    · exact .fieldTwice hm (Pkg04State04.state_dup_iff.mp h)
    · obtain ⟨h1, h2⟩ := Pkg04State04.invalid_iff.mp h
      exact .earlyField hm h1 h2
  · intro h
    cases h with
    | reference h _ => rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases hc
    | fieldTwice hm h => exact ⟨_, _, hm, Pkg04State04.state_dup_iff.mpr h⟩
    | memberConflict hm h =>
      exact ⟨_, _, hm, Pkg04State04.dup_class_iff.mpr ⟨rfl, Pkg04State04.duplicated_iff'.mpr h⟩⟩
    | earlyField hm h1 h2 => exact ⟨_, _, hm, Pkg04State04.invalid_iff.mpr ⟨h1, h2⟩⟩
    | _ => cases hc

/-- An error of the tree rules (`moduleDiags`), other than the class errors. -/
theorem moduleDiags_iff {c : ECode} (hc : ClassCode c = false) (hs : c.severity = .error)
    {sp : Span} (a : Bool) : ⟨c, sp⟩ ∈ moduleDiags s.input ↔ EarlyError s a (.es c) sp := by
  have exp : ∀ {c}, Pkg01SourceText04.exportCode c = true →
      (⟨c, sp⟩ ∈ moduleDiags s.input ↔ ∃ st ∈ s.statements, ∃ n, Exports st n sp ∧
        Pkg01SourceText04.exportDiag s.roots ⟨n, sp⟩ = some ⟨c, sp⟩) := by
    intro c hc
    rw [Pkg01SourceText04.mem_moduleDiags_export _ hc]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨st, hs, he⟩ := Pkg01SourceText04.mem_input_exports.mp hi
      have hsp : i.span = sp := by
        cases c <;> first | cases hc | skip
        · exact ((Pkg01SourceText04.exportDiag_state s i sp).mp h).1
        · exact ((Pkg01SourceText04.exportDiag_derived s i sp).mp h).1
      subst hsp
      exact ⟨st, hs, i.name, he, h⟩
    · rintro ⟨st, hs, n, he, h⟩
      exact ⟨⟨n, sp⟩, Pkg01SourceText04.mem_input_exports.mpr ⟨st, hs, he⟩, h⟩
  have ref : ∀ {c}, c = .global_reference_invalid ∨ c = .store_invalid_subscription_module →
      (⟨c, sp⟩ ∈ moduleDiags s.input ↔ EarlyError s a (.es c) sp) := by
    intro c hc
    rw [Pkg03Scoping02.module_reference_iff _ hc]
    constructor
    · rintro ⟨n, cx, h, hn⟩; exact .reference h hn
    · intro h
      cases h with
      | reference h hn => exact ⟨_, _, h, hn⟩
      | _ => rcases hc with hc | hc <;> cases hc
  have norf : ∀ {c n cx}, ReferenceError (analyze s.roots) c n cx →
      c = .global_reference_invalid ∨ c = .store_invalid_subscription_module := by
    rintro c n cx ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩
    · exact .inl h
    · exact .inr h
  cases c with
  | state_referenced_locally | perf_avoid_inline_class | perf_avoid_nested_class => cases hs
  | duplicate_class_field | state_field_duplicate | state_field_invalid_assignment => cases hc
  | store_invalid_subscription_module => exact ref (.inr rfl)
  | global_reference_invalid => exact ref (.inl rfl)
  | state_invalid_export =>
    rw [exp rfl]
    constructor
    · rintro ⟨st, hs, n, he, h⟩
      obtain ⟨_, d, h1, h2, h3⟩ := (Pkg01SourceText04.exportDiag_state s _ sp).mp h
      exact .stateExport hs he h1 h2 h3
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | stateExport hs he h1 h2 h3 =>
        exact ⟨_, hs, _, he, (Pkg01SourceText04.exportDiag_state s _ sp).mpr ⟨rfl, _, h1, h2, h3⟩⟩
  | derived_invalid_export =>
    rw [exp rfl]
    constructor
    · rintro ⟨st, hs, n, he, h⟩
      obtain ⟨_, d, h1, h2⟩ := (Pkg01SourceText04.exportDiag_derived s _ sp).mp h
      exact .derivedExport hs he h1 h2
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | derivedExport hs he h1 h2 =>
        exact ⟨_, hs, _, he, (Pkg01SourceText04.exportDiag_derived s _ sp).mpr ⟨rfl, _, h1, h2⟩⟩
  | invalid_arguments_usage =>
    rw [Pkg03Scoping02.module_arguments_tree_iff]
    constructor
    · rintro ⟨r, hr, rfl, h1, h2, h3⟩; exact .arguments hr h1 h2 h3
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | arguments hr h1 h2 h3 => exact ⟨_, hr, rfl, h1, h2, h3⟩
  | import_svelte_internal_forbidden =>
    obtain ⟨ws, hv⟩ : ∃ ws, validateModule (.object []) = .ok ws := ⟨_, rfl⟩
    have h := (Pkg01SourceText03.checkModuleFull_ofE s.input s.side (.object []) [] hv ⟨.import_svelte_internal_forbidden, sp⟩ rfl).symm.trans
      (Pkg01SourceText03.module_internal_iff s.input s.side (.object []) [] hv sp)
    rw [h]
    constructor
    · rintro ⟨rest, specs, imported, h⟩; exact .internal h
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | internal h => exact ⟨_, _, _, h⟩
  | runes_mode_invalid_import =>
    obtain ⟨ws, hv⟩ : ∃ ws, validateModule (.object []) = .ok ws := ⟨_, rfl⟩
    have h := (Pkg01SourceText03.checkModuleFull_ofE s.input s.side (.object []) [] hv ⟨.runes_mode_invalid_import, sp⟩ rfl).symm.trans
      (Pkg01SourceText03.module_hooks_iff s.input s.side (.object []) [] hv sp)
    rw [h]
    constructor
    · rintro ⟨specs, imported, h, hi⟩; exact .hooks h hi
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | hooks h hi => exact ⟨_, _, h, hi⟩
  | dollar_binding_invalid =>
    rw [Pkg03Scoping02.module_dollar_binding_iff]
    constructor
    · rintro ⟨d, hd, h1, rfl, h2⟩; exact .dollarBinding hd h1 h2
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | dollarBinding hd h1 h2 => exact ⟨_, hd, h1, rfl, h2⟩
  | dollar_prefix_invalid =>
    rw [Pkg03Scoping02.module_dollar_prefix_iff]
    constructor
    · rintro ⟨d, hd, h1, rfl, h2, h3⟩; exact .dollarPrefix hd h1 h2 h3
    · intro h
      cases h with
      | reference h _ => rcases norf h with h | h <;> cases h
      | dollarPrefix hd h1 h2 h3 => exact ⟨_, hd, h1, rfl, h2, h3⟩

theorem scopeDiags_code {d : Diagnostic} (h : d ∈ Pkg03Scoping02.moduleScopeDiags s.input) :
    d.code = .declaration_duplicate ∨ d.code = .rune_missing_parentheses := by
  unfold Pkg03Scoping02.moduleScopeDiags at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; exact .inl rfl
  · obtain ⟨it, _, h⟩ := List.mem_flatMap.mp h
    split at h
    · dsimp only at h
      split at h
      · rw [Pkg03Scoping02.modRuneDiags_bare] at h
        rw [List.mem_singleton.mp h]; exact .inr rfl
      · cases h
    · cases h

theorem placeCode_of {k : Code} {par : SParent} {n : String} {st : List RefStep}
    (h : PlaceErr k par n st) : placeCode k = true := by
  obtain ⟨r, _, _, _, h, _⟩ := h
  cases h <;> rfl

/-- The codes of the rules of the runes are errors. -/
theorem runeCode_error {k : Code} (h : runeCode k = true ∨ placeCode k = true) :
    (UCode.base k).severity = .error := by
  cases k <;> first | rfl | (rcases h with h | h <;> cases h)

/-- An error of the runes or of the scopes, or an assignment to a constant. -/
theorem base_iff {k : Code} {sp : Span} (a : Bool) :
    (diag k sp ∈ moduleRuneDiags s.roots ∨ diag k sp ∈ Pkg03Scoping02.moduleScopeDiags s.input ∨
      (k = .constant_assignment ∧ sp ∈ moduleConstSpans s.roots)) ↔ EarlyError s a (.base k) sp := by
  constructor
  · rintro (h | h | ⟨rfl, h⟩)
    · rcases runeDiags_code h with hk | hk
      · obtain ⟨r, hr, rfl, h⟩ := (runeErr_iff hk).mp h
        exact .rune hk hr h
      · obtain ⟨r, hr, rfl, h⟩ := (placement_iff hk).mp h
        exact .placement hr h
    · rcases scopeDiags_code h with hk | hk
      · obtain rfl : k = .declaration_duplicate := hk
        obtain ⟨l₁, d₁, l₂, d₂, l₃, h', rfl, h1, h2, h3, h4, h5, h6⟩ :=
          (Pkg03Scoping02.module_duplicate_iff _ _).mp h
        exact .duplicate h' h1 h2 h3 h4 h5 h6
      · obtain rfl : k = .rune_missing_parentheses := hk
        obtain ⟨n, cx, h, h1, h2⟩ := (Pkg03Scoping02.module_class_rune_iff _ _).mp h
        exact .className h h1 h2
    · obtain ⟨r, hr, rfl, h1, h2, d, h3, h4⟩ := (moduleConst_iff _ _).mp h
      exact .constant hr h1 h2 h3 h4
  · intro h
    cases h with
    | rune hk hr h => exact .inl ((runeErr_iff hk).mpr ⟨_, hr, rfl, h⟩)
    | placement hr h => exact .inl ((placement_iff (placeCode_of h)).mpr ⟨_, hr, rfl, h⟩)
    | className h h1 h2 =>
      exact .inr (.inl ((Pkg03Scoping02.module_class_rune_iff _ _).mpr ⟨_, _, h, h1, h2⟩))
    | duplicate h h1 h2 h3 h4 h5 h6 =>
      exact .inr (.inl ((Pkg03Scoping02.module_duplicate_iff _ _).mpr
        ⟨_, _, _, _, _, h, rfl, h1, h2, h3, h4, h5, h6⟩))
    | constant hr h1 h2 h3 h4 =>
      exact .inr (.inr ⟨rfl, (moduleConst_iff _ _).mpr ⟨_, hr, rfl, h1, h2, _, h3, h4⟩⟩)

/-- **The errors that the check of a Svelte module reports are the rules of `EarlyError`**
    (conformance.compiler.module, conformance.compiler.reject), for every module, every accepted
    options object and every filter of the warnings: no rule is missed, and nothing else is an
    error. `moduleFullLate` is the function that `check-module-unified` runs. -/
theorem earlyError_iff (hv : validateModule co = .ok ws) (c : UCode) (sp : Span) :
    (⟨c, sp⟩ ∈ moduleFullLate s.input s.side co f ∧ c.severity = .error) ↔
      EarlyError s (asyncOn co) c sp := by
  by_cases hcl : uClassCode c = true
  · cases c with
    | es k =>
      have hk : ClassCode k = true := hcl
      rw [← classLate_iff hk]
      unfold moduleFullLate
      rw [List.mem_append, List.mem_filter, hv]
      simp only [hcl, Bool.not_true, Bool.false_eq_true, and_false, false_or, List.mem_map,
        UDiag.mk.injEq, UCode.es.injEq]
      constructor
      · rintro ⟨⟨⟨k', s'⟩, h, rfl, rfl⟩, _⟩; exact h
      · intro h
        refine ⟨⟨_, h, rfl, rfl⟩, ?_⟩
        rcases classCode_iff.mp hk with rfl | rfl | rfl <;> rfl
    | _ => cases hcl
  · have hcl : uClassCode c = false := by simpa using hcl
    have hsev : EarlyError s (asyncOn co) c sp → c.severity = .error := by
      intro h
      cases h with
      | reference h _ => rcases h.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      | rune hk _ _ => exact runeCode_error (.inl hk)
      | placement _ h => exact runeCode_error (.inr (placeCode_of h))
      | _ => rfl
    have key : c.severity = .error →
        (⟨c, sp⟩ ∈ moduleFullLate s.input s.side co f ↔ EarlyError s (asyncOn co) c sp) := by
      intro hs
      rw [moduleFullLate_other hcl, mem_full (d := ⟨c, sp⟩) hv hs]
      cases c with
      | es k =>
        rw [show (⟨.es k, sp⟩ : UDiag) = UDiag.ofE ⟨k, sp⟩ from rfl, Pkg03Scoping02.checkModuleU_ofE,
          moduleDiags_iff hcl hs (asyncOn co)]
        simp [UDiag.ofE]
      | base k =>
        rw [show (⟨.base k, sp⟩ : UDiag) = UDiag.ofBase (diag k sp) from rfl,
          Pkg03Scoping02.checkModuleU_ofBase, ← base_iff]
        simp only [UDiag.ofBase, diag, UDiag.mk.injEq, UCode.base.injEq, or_assoc]
        refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
        constructor
        · rintro ⟨s', h, rfl, rfl⟩; exact ⟨rfl, h⟩
        · rintro ⟨rfl, h⟩; exact ⟨_, h, rfl, rfl⟩
      | new k =>
        have hno : ¬ ∃ s' ∈ moduleConstSpans s.roots,
            (⟨.new k, sp⟩ : UDiag) = ⟨.base .constant_assignment, s'⟩ := by simp
        rw [or_iff_left hno]
        cases k with
        | legacy_component_creation => cases hs
        | inspect_trace_generator =>
          rw [checkModuleU_traceGen]
          constructor
          · rintro ⟨r, hr, _, _, _, _, _, _, h, hg, ht⟩; exact .traceGenerator hr h hg ht
          · intro h
            cases h with
            | traceGenerator hr h hg ht => exact ⟨_, hr, _, _, _, _, _, _, h, hg, ht⟩
        | experimental_async =>
          rw [checkModuleU_derivedAwait]
          constructor
          · rintro ⟨ha, r, hr, _, _, _, h, hf, x, hx, w, hw⟩; exact .derivedAwait ha hr h hf hx hw
          · intro h
            cases h with
            | derivedAwait ha hr h hf hx hw => exact ⟨ha, _, hr, _, _, _, h, hf, _, hx, _, hw⟩
        | const_tag_invalid_reference | tag_invalid_name =>
          constructor
          · intro h
            unfold checkModuleU at h
            simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
              UCode.new.injEq, reduceCtorEq, false_and, and_false, exists_const, false_or,
              or_false] at h
            split at h <;> simp at h
          · intro h; cases h
      | ext k | a11y k =>
        constructor
        · intro h
          exfalso
          rcases h with h | ⟨_, _, h⟩
          · unfold checkModuleU at h
            simp only [List.mem_append, List.mem_map, UDiag.ofE, UDiag.ofBase, UDiag.mk.injEq,
              reduceCtorEq, false_and, and_false, exists_const, or_false] at h
            split at h <;> simp at h
          · cases h
        · intro h; cases h
    exact ⟨fun h => (key h.2).mp h.1, fun h => ⟨(key (hsev h)).mpr h, hsev h⟩⟩

end

/-! ## The compilation up to acceptance -/

/-- The outcome of the compilation of a Svelte module: rejected, with the codes of its errors, or
    accepted, with its syntax and its warnings (sec-svelte-modules, sec-diagnostic-codes). -/
inductive Outcome where
  | rejected (codes : List (String × Option Span))
  | accepted (s : ModuleSyntax) (warnings : List UDiag)
deriving Inhabited

/-- **The compilation of a Svelte module up to its acceptance** (conformance.compiler.module): the
    options are validated for a module compilation; a leading U+FEFF is removed and the text is
    parsed as an ECMAScript *Module*; the module is checked, always in runes mode, and is accepted
    when the check reports no error. This is what the commands of this package run. -/
def compile (parse : ModuleParser) (input : List Nat) (co : OptValue) (f : List String) : Outcome :=
  match validateModule co with
  | .error e => .rejected [((UCode.ext e).name, none)]
  | .ok _ =>
    match parse false (SvelteSyntax.preprocess input).text with
    | none => .rejected [("js_parse_error", none)]
    | some s =>
      if exportsDeclared s then
        let ds := moduleFullLate s.input s.side co f
        match ds.filter (·.severity == .error) with
        | [] => .accepted s ds
        | es => .rejected (es.map fun d => (d.code.name, some d.span))
      else .rejected [("js_parse_error", none)]

/-- `Rejects parse input co`: the module is one that conformance.compiler.reject requires to
    reject: its options have a fault, or its text is no well-formed ECMAScript *Module*, or a rule of
    `EarlyError` applies to it. -/
inductive Rejects (parse : ModuleParser) (input : List Nat) (co : OptValue) : Prop
  | options {k : XCode} (h : Pkg01SourceText11.Fault Pkg01SourceText11.module co k)
  | text (h : ¬ ∃ s, WellFormed parse input s)
  | early {s : ModuleSyntax} {c : UCode} {sp : Span} (hw : WellFormed parse input s)
      (h : EarlyError s (asyncOn co) c sp)

theorem no_errors {s : ModuleSyntax} {co : OptValue} {f : List String} {ws : List AnyCode}
    (hv : validateModule co = .ok ws) :
    (moduleFullLate s.input s.side co f).filter (·.severity == .error) = [] ↔
      ∀ c sp, ¬ EarlyError s (asyncOn co) c sp := by
  rw [List.filter_eq_nil_iff]
  constructor
  · intro h c sp he
    obtain ⟨h1, h2⟩ := (earlyError_iff (f := f) hv c sp).mpr he
    exact h _ h1 (by simp [UDiag.severity, h2])
  · intro h d hd hs
    refine h d.code d.span ((earlyError_iff (f := f) hv _ _).mp ⟨hd, ?_⟩)
    simpa [UDiag.severity] using hs

theorem wellFormed_iff {parse : ModuleParser} {input : List Nat} {s : ModuleSyntax} :
    WellFormed parse input s ↔
      parse false (SvelteSyntax.preprocess input).text = some s ∧ exportsDeclared s = true := by
  unfold WellFormed
  rw [SvelteSyntax.preprocess_text, exportsDeclared_iff]

theorem options_ok {co : OptValue} : (∃ ws, validateModule co = .ok ws) ↔
    ∀ k, ¬ Pkg01SourceText11.Fault Pkg01SourceText11.module co k :=
  Pkg01SourceText11.validateModule_ok_iff co

/-- **[conformance.compiler.module], acceptance**: for every parser, source text, options object and
    filter, the compilation accepts the module, with the syntax that the parser gives, if and only if
    the module is not one that it is required to reject. -/
theorem accepted_iff (parse : ModuleParser) (input : List Nat) (co : OptValue) (f : List String) :
    (∃ s ds, compile parse input co f = .accepted s ds) ↔ ¬ Rejects parse input co := by
  constructor
  · rintro ⟨s, ds, h⟩ hr
    unfold compile at h
    split at h
    · cases h
    · rename_i ws hv
      split at h
      · cases h
      · rename_i s' hp
        split at h
        · rename_i hd
          dsimp only at h
          split at h
          · rename_i hn
            cases h
            cases hr with
            | options hf => exact options_ok.mp ⟨ws, hv⟩ _ hf
            | text hs => exact hs ⟨s, wellFormed_iff.mpr ⟨hp, hd⟩⟩
            | early hw he =>
              obtain ⟨h1, _⟩ := wellFormed_iff.mp hw
              rw [hp] at h1; cases h1
              exact (no_errors hv).mp hn _ _ he
          · cases h
        · cases h
  · intro hr
    obtain ⟨ws, hv⟩ := options_ok.mpr fun k hk => hr (.options hk)
    obtain ⟨s, hs⟩ := Classical.byContradiction fun h => hr (.text h)
    have hn := (no_errors (f := f) hv).mpr fun c sp h => hr (.early hs h)
    obtain ⟨hp, hd⟩ := wellFormed_iff.mp hs
    refine ⟨s, moduleFullLate s.input s.side co f, ?_⟩
    unfold compile
    simp only [hv, hp, hd, ↓reduceIte, hn]

/-- The syntax and the warnings of an accepted module are those of the source text. -/
theorem accepted_syntax {parse : ModuleParser} {input : List Nat} {co : OptValue} {f : List String}
    {s : ModuleSyntax} {ds : List UDiag} (h : compile parse input co f = .accepted s ds) :
    WellFormed parse input s ∧ ds = moduleFullLate s.input s.side co f ∧
      ∀ d ∈ ds, d.severity = .warning := by
  unfold compile at h
  repeat' split at h
  all_goals try (cases h; done)
  rename_i hp hd
  dsimp only at h
  split at h
  · rename_i hn
    cases h
    refine ⟨wellFormed_iff.mpr ⟨hp, hd⟩, rfl, fun d hm => ?_⟩
    have := List.filter_eq_nil_iff.mp hn d hm
    cases hs : d.severity
    · simp [hs] at this
    · rfl
  · cases h

/-- **[conformance.compiler.reject] for a module**: a module that is not accepted is rejected with at
    least one code, and every code with a span is that of a rule that applies there. -/
theorem rejected_codes {parse : ModuleParser} {input : List Nat} {co : OptValue} {f : List String}
    {cs : List (String × Option Span)} (h : compile parse input co f = .rejected cs) :
    cs ≠ [] ∧ ∀ n sp, (n, some sp) ∈ cs → ∃ s c, WellFormed parse input s ∧ n = c.name ∧
      EarlyError s (asyncOn co) c sp := by
  unfold compile at h
  split at h
  · cases h; simp
  · rename_i ws hv
    split at h
    · cases h; simp
    · rename_i s hp
      split at h
      · rename_i hd
        dsimp only at h
        split at h
        · cases h
        · rename_i hn
          cases h
          refine ⟨by simpa using hn, fun n sp hm => ?_⟩
          obtain ⟨d, hd', he⟩ := List.mem_map.mp hm
          cases he
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hd'
          exact ⟨s, d.code, wellFormed_iff.mpr ⟨hp, hd⟩, rfl,
            (earlyError_iff (f := f) hv _ _).mp ⟨h1, by simpa [UDiag.severity] using h2⟩⟩
      · cases h; simp

end SvelteStatic.Pkg00Front14
