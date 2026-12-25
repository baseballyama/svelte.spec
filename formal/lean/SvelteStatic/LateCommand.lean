/-
  Annex D.5 (SvelteStatic): the subcommands `check`, `check-codes`, `check-es`, `check-ext` and
  `check-module` of `svelte-model` (sec-annex-d-core-executable, sec-annex-d-static-executable).

  They run `checkScoped` and `checkAllScoped` (ScopedCommand.lean; `check-es` and `check-ext` with the
  oracle of the scope analysis), and take the codes `LateCode` from the functions of the packages that
  state their clauses exactly:

  * the errors and warnings of store subscriptions with the references in the scopes of
    sec-let-directive-scoping (`slotRefs`, package 03-scoping-04): store.sub.scoped, store.sub.global,
    store.sub.rune-conflict, store.sub.module-script;
  * legacy.props.unused and legacy.reactive.module-dependency (`unusedProps` and `moduleDependencies`,
    package 91-annex-b-legacy-03);
  * legacy.slot-attr.early.default-duplicate and legacy.slot-attr.early.placement (`defaultDuplicates` and
    `placements`, package 91-annex-b-legacy-02);
  * for the warnings among them and for legacy.reactive.invalid-placement, the `svelte-ignore`
    comments of the template (markup.ignore.suppress, `templateIgnores`), and one warning for each
    place.

  `check-module` takes the class errors of a module from `Pkg04State04.classDiags`, which reads
  `$state` and `$derived` as references (state.field.duplicate, state.field.invalid-assignment).

  `checkLate_other`, `checkAllLate_other` and `moduleLate_other`: every other code is reported exactly
  when `checkScoped`, `checkAllScoped` and `moduleDiags` report it. `mem_checkLate` and
  `mem_moduleLate` say what decides the codes that are replaced.
-/
import SvelteStatic.ScopedCommand
import SvelteStatic.Pkg03Scoping04Trees
import SvelteStatic.Pkg91AnnexBLegacy02Slots
import SvelteStatic.Pkg91AnnexBLegacy03
import SvelteStatic.Pkg04State04

namespace SvelteStatic

open SvelteCore
open Es (EDiag ECode ModuleInput PlacedGroup moduleDiags)
open Pkg91AnnexBLegacy01 (ScopeCode)
open Pkg91AnnexBLegacy03 (moduleDependencies unusedProps templateIgnores headSpans)
open Pkg91AnnexBLegacy02 (defaultDuplicates placements)
open Pkg03Scoping04 (slotRefs checkCtx)

/-- The codes of ClassifyDollarReferences (sec-classifydollarreferences). -/
def StoreCode (k : Code) : Bool :=
  k == .store_invalid_scoped_subscription || k == .store_invalid_subscription ||
  k == .store_rune_conflict || k == .global_reference_invalid

/-- The codes of `slot` attributes that `lateDiags` computes (sec-slot-attribute-early-errors). -/
def SlotCode (k : Code) : Bool :=
  k == .slot_default_duplicate || k == .slot_attribute_invalid_placement

/-- The codes that `lateDiags` computes: those of store subscriptions and of `slot` attributes, and
    the warnings of reactive statements and of props that no one uses (sec-legacy-reactive-warnings,
    sec-legacy-props-warnings). -/
def LateCode (k : Code) : Bool :=
  StoreCode k || SlotCode k || k == .export_let_unused || k == .reactive_declaration_module_script_dependency ||
  k == .reactive_declaration_invalid_placement

/-- The context of a component with the references of the template in the scopes of
    sec-let-directive-scoping (`slotRefs`). -/
def slotCtx (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Ctx :=
  { mkCtx syn st o c with refs := slotRefs syn st c }

/-- The diagnostics with the codes `LateCode`. `heads` are the places of the identifiers in the heads
    of the `for`-`in` and `for`-`of` statements (`headSpans`), which are no assignment expressions
    (legacy.reactive.module-dependency). -/
def lateDiags (heads : List Span) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : List Diagnostic :=
  let x := slotCtx syn st o c
  ((checkCtx x).filter (fun d =>
    (StoreCode d.code || d.code == .reactive_declaration_invalid_placement) &&
      !(d.severity == .warning && (templateIgnores x d.span).contains d.code.name))).eraseDups ++
  ((moduleDependencies x heads ++ unusedProps x).filter (fun d => LateCode d.code && !x.suppressed d) ++
  ((fragVisits st c).flatMap (fun v => v.nodes.flatMap (fun
    | .element e => defaultDuplicates v.ancestors e ++ placements v e
    | _ => []))).filter (fun d => SlotCode d.code))

/-- `checkScoped` with `lateDiags` for the codes `LateCode`. -/
def checkLate (heads : List Span) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) : List Diagnostic :=
  (checkScoped syn st o c).filter (fun d => !LateCode d.code) ++ lateDiags heads syn st o c

/-- `LateCode` for the codes of the extended model. -/
def xLateCode : AnyCode → Bool
  | .base k => LateCode k
  | .ext _ => false

/-- `checkAllScoped` with `lateDiags` for the codes `LateCode`; the warnings that the `warningFilter`
    option filters out are left out (options.compile.warning-filter). A custom renderer component is
    not exempt from any of them. -/
def checkAllLate (heads : List Span) (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) : List XDiagnostic :=
  (checkAllScoped syn st jc co filtered c).filter (fun d => !xLateCode d.code) ++
    ((lateDiags heads syn st (CheckOptions.ofCompile co) c).filter (fun d =>
      !(d.severity == .warning && filtered.contains d.code.name))).map XDiagnostic.ofBase

theorem late_of_mem {heads : List Span} {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {D : Diagnostic} (h : D ∈ lateDiags heads syn st o c) : LateCode D.code = true := by
  unfold lateDiags at h
  rcases List.mem_append.mp h with h | h
  · have h := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    rw [Bool.and_eq_true, Bool.or_eq_true] at h
    unfold LateCode
    rcases h.1 with h | h <;> simp [h]
  · rcases List.mem_append.mp h with h | h
    · have h := (List.mem_filter.mp h).2
      rw [Bool.and_eq_true] at h
      exact h.1
    · have h := (List.mem_filter.mp h).2
      unfold LateCode
      simp [h]

section
variable (heads : List Span) (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)

/-- **The codes `LateCode` of `checkLate` are those of `lateDiags`.** -/
theorem mem_checkLate {D : Diagnostic} (hs : LateCode D.code = true) :
    D ∈ checkLate heads syn st o c ↔ D ∈ lateDiags heads syn st o c := by
  simp [checkLate, hs]

/-- **Every other code is reported by `checkLate` exactly when `checkScoped` reports it.** -/
theorem checkLate_other {D : Diagnostic} (hs : LateCode D.code = false) :
    D ∈ checkLate heads syn st o c ↔ D ∈ checkScoped syn st o c := by
  simp only [checkLate, List.mem_append, List.mem_filter, hs, Bool.not_false, and_true,
    or_iff_left_iff_imp]
  intro h
  rw [late_of_mem h] at hs; cases hs

/-- **Every other code is reported by `checkAllLate` exactly when `checkAllScoped` reports it.** -/
theorem checkAllLate_other (jc : JsCodes) (co : OptValue) (filtered : List String)
    {D : XDiagnostic} (hs : xLateCode D.code = false) :
    D ∈ checkAllLate heads syn st jc co filtered c ↔
      D ∈ checkAllScoped syn st jc co filtered c := by
  simp only [checkAllLate, List.mem_append, List.mem_filter, hs, Bool.not_false, and_true,
    or_iff_left_iff_imp]
  intro h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  have := late_of_mem (List.mem_filter.mp hd).1
  simp only [XDiagnostic.ofBase, xLateCode] at hs
  rw [hs] at this; cases this

end

/-! ## Svelte modules -/

/-- The class errors (sec-state-fields-early-errors, sec-state-fields-duplicate-members). -/
def ClassCode (k : ECode) : Bool :=
  k == .duplicate_class_field || k == .state_field_duplicate || k == .state_field_invalid_assignment

/-- A diagnostic of the syntax trees among those of the full check. -/
def esDiag : Unified.UDiag → Option EDiag
  | ⟨.es k, s⟩ => some ⟨k, s⟩
  | _ => none

/-- The class errors of a Svelte module (`Pkg04State04.classDiags`). -/
def classLate (m : ModuleInput) : List EDiag :=
  ((Pkg04State04.classDiags (Pkg05DerivedEffects01.moduleProg m.roots).erase).filterMap esDiag).filter
    (ClassCode ·.code)

/-- `moduleDiags` with the class errors of `classLate`. -/
def moduleLate (m : ModuleInput) : List EDiag :=
  (moduleDiags m).filter (fun d => !ClassCode d.code) ++ classLate m

/-- **The class errors of `moduleLate` are those of `classLate`.** -/
theorem mem_moduleLate {m : ModuleInput} {D : EDiag} (hs : ClassCode D.code = true) :
    D ∈ moduleLate m ↔ D ∈ classLate m := by
  simp [moduleLate, hs]

/-- **Every other code is reported by `moduleLate` exactly when `moduleDiags` reports it.** -/
theorem moduleLate_other {m : ModuleInput} {D : EDiag} (hs : ClassCode D.code = false) :
    D ∈ moduleLate m ↔ D ∈ moduleDiags m := by
  simp [moduleLate, classLate, hs]

/-! ## The full check (sec-annex-d-static-unified) -/

/-- The codes that `unifiedLate` computes itself: `LateCode` and `ScopeCode` (sec-assignments). -/
def uLateCode : Unified.UCode → Bool
  | .base k => LateCode k || ScopeCode k
  | _ => false

/-- `checkUnifiedFull` with `lateDiags` for the codes `LateCode`, and `scopeDiags` (ScopedCommand.lean)
    and the assignments to constants of nested scopes (`localConstSpans`) for `ScopeCode`; the warnings that the
    `warningFilter` option filters out are left out (options.compile.warning-filter). The subcommand
    `check-unified` runs it. -/
def unifiedLate (u : Unified.UInput) (c : Component) : List Unified.UDiag :=
  (Unified.checkUnifiedFull u c).filter (fun d => !uLateCode d.code) ++
    ((lateDiags (headSpans u.groups) (Unified.uSyn u.groups u.syntax)
        (Unified.uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c ++
      (scopeDiags (Unified.uSyn u.groups u.syntax) (Unified.uSt u.groups u.syntax u.static)
        (CheckOptions.ofCompile u.compileOptions) c ++
      localConstDiags (u.groups.flatMap (fun g => Es.localConstSpans (Es.analyze g.roots))))).filter
      (fun d => !(d.severity == .warning && u.filtered.contains d.code.name))).map
      (fun d => ⟨.base d.code, d.span⟩)

/-- **Every other code is reported by `unifiedLate` exactly when `checkUnifiedFull` reports it.** -/
theorem unifiedLate_other {u : Unified.UInput} {c : Component} {D : Unified.UDiag}
    (hs : uLateCode D.code = false) : D ∈ unifiedLate u c ↔ D ∈ Unified.checkUnifiedFull u c := by
  simp only [unifiedLate, List.mem_append, List.mem_filter, hs, Bool.not_false, and_true,
    or_iff_left_iff_imp]
  intro h
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
  simp only [uLateCode, Bool.or_eq_false_iff] at hs
  rcases List.mem_append.mp (List.mem_filter.mp hd).1 with h | h
  · rw [late_of_mem h] at hs; cases hs.1
  · rcases List.mem_append.mp h with h | h
    · rw [(List.mem_filter.mp h).2] at hs; cases hs.2
    · unfold localConstDiags at h
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      cases hs.2

/-- Whether a code of the full check is a class error. -/
def uClassCode : Unified.UCode → Bool
  | .es k => ClassCode k
  | _ => false

/-- `checkModuleFull` with the class errors of `classLate`, unless the compile options are invalid,
    which is the only error then (sec-compile-options-errors). The subcommand `check-module-unified`
    runs it. -/
def moduleFullLate (m : ModuleInput) (side : Unified.SideTable) (co : OptValue)
    (filtered : List String) : List Unified.UDiag :=
  (Unified.checkModuleFull m side co filtered).filter (fun d => !uClassCode d.code) ++
    match Unified.validateModule co with
    | .error _ => []
    | .ok _ => (classLate m).map (fun d => ⟨.es d.code, d.sp⟩)

/-- **Every other code is reported by `moduleFullLate` exactly when `checkModuleFull` reports it.** -/
theorem moduleFullLate_other {m : ModuleInput} {side : Unified.SideTable} {co : OptValue}
    {filtered : List String} {D : Unified.UDiag} (hs : uClassCode D.code = false) :
    D ∈ moduleFullLate m side co filtered ↔ D ∈ Unified.checkModuleFull m side co filtered := by
  simp only [moduleFullLate, List.mem_append, List.mem_filter, hs, Bool.not_false, and_true,
    or_iff_left_iff_imp]
  split
  · intro h; cases h
  · intro h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h
    have := (List.mem_filter.mp hd).2
    simp only [uClassCode] at hs
    rw [hs] at this; cases this

/-! ## The subcommands -/

/-- The field `forHeads` of an input: the places of the identifiers in the heads of the `for`-`in` and
    `for`-`of` statements; for an input with syntax trees (`es`), those of the trees. -/
def headsOf (j : Lean.Json) : Except String (List Span) := do
  match j.getObjVal? "es" with
  | .ok (.arr gs) =>
    let gs : List Es.Group ← Lean.fromJson? (.arr gs)
    return headSpans (gs.map (fun g => ⟨g.roots, g.span, .template⟩))
  | _ => match j.getObjVal? "forHeads" with
    | .ok Lean.Json.null | .error _ => return []
    | .ok v => Lean.fromJson? v

/-- The subcommand `check` (sec-annex-d-core-executable). -/
def checkCommand : Command where
  name := "check"
  summary := "static semantics: the mode and the early errors and warnings of a component " ++
    "(input: {component, syntax, static, options} or an array of them)"
  run := Es.runEach (fun j => do runOne (checkLate (← headsOf j)) j)

/-- The subcommand `check-codes` (sec-annex-d-core-executable). -/
def checkCodesCommand : Command where
  name := "check-codes"
  summary := "static semantics with every decided compile code: check and the rules of the " ++
    "compile options, svelte:options, HTML structure, bindings, template tags, TypeScript and " ++
    "style sheets (input: {component, syntax, static, options, codes, compileOptions, filtered} " ++
    "or an array of them)"
  run := Es.runEach (fun j => do runCodesOne (checkAllLate (← headsOf j)) j)

/-- The subcommand `check-es` (sec-annex-d-core-executable, sec-annex-d-static-es). -/
def Es.checkEsCommand : Command where
  name := "check-es"
  summary := "static semantics with the scope analysis of JavaScript fragments computed from " ++
    "their ECMAScript syntax trees (input: {component, syntax, static, options, es} or an " ++
    "array of them)"
  run := Es.runEach (fun j => do Es.runEsOne (checkLate (← headsOf j)) j)

/-- The subcommand `check-ext` (sec-annex-d-static-es). -/
def Es.checkExtCommand : Command where
  name := "check-ext"
  summary := "check-es with the codes decided over ECMAScript syntax trees: " ++
    "state_referenced_locally, perf_avoid_*, class fields (input: the input of check-es " ++
    "whose groups have a place)"
  run := Es.runEach (fun j => do Es.runExtOne (checkLate (← headsOf j)) j)

/-- The output of `check-module` for one input: `{"roots": [Es],
    "span": Span, "exports": [Ident]}` is a Svelte module. (sec-svelte-modules-early-errors) -/
def Es.runModuleOne (j : Lean.Json) : Except String Lean.Json := do
  let m : ModuleInput ← Lean.fromJson? j
  return Lean.Json.mkObj
    [("diagnostics", Lean.Json.arr ((moduleLate m).map EDiag.toJson).toArray)]

/-- The subcommand `check-module` (sec-annex-d-static-es, sec-svelte-modules-early-errors). -/
def Es.checkModuleCommand : Command where
  name := "check-module"
  summary := "the early errors and warnings of a Svelte module from its ECMAScript syntax tree " ++
    "(input: {roots, span, exports} or an array of them)"
  run := Es.runEach Es.runModuleOne

end SvelteStatic
