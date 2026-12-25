/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: the rules of the imports and the exports in a
  Svelte module (source.import.internal-forbidden, source.import.before-after-update,
  source.export.reexport-not-local), as statements about the check of modules that the executable
  runs (`checkModuleFull`).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified

/-! ## Imports -/

/-- A diagnostic of `moduleDiags` that is an error is in the full check of a module whose compile
    options are valid (sec-diagnostic-codes), and conversely. -/
theorem checkModuleFull_ofE (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (d : EDiag)
    (hs : (UDiag.ofE d).code.severity = .error) :
    UDiag.ofE d ∈ checkModuleFull m side co filtered ↔ d ∈ moduleDiags m := by
  simp only [checkModuleFull, hv]
  rw [List.mem_filter, List.mem_append, List.mem_append, Pkg03Scoping02.checkModuleU_ofE]
  constructor
  · rintro ⟨(h | h) | h, _⟩
    · obtain ⟨a, _, h⟩ := List.mem_map.mp h
      cases a <;> cases h
    · exact h
    · obtain ⟨a, _, h⟩ := List.mem_map.mp h
      cases h
  · exact fun h => ⟨.inl (.inr h), by rw [hs]; rfl⟩

/-- The two codes of sec-script-imports-early-errors in a module. -/
def importCode : ECode → Bool
  | .import_svelte_internal_forbidden | .runes_mode_invalid_import => true
  | _ => false

theorem no_classRules {A : List Item} {d : EDiag} (hw : importCode d.code = true) :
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

theorem no_perfDiags {p : Es.Place} {A : List Item} {d : EDiag} (hw : importCode d.code = true) :
    d ∉ perfDiags p A := by
  intro h
  simp only [perfDiags, List.mem_filterMap] at h
  obtain ⟨it, _, h⟩ := h
  repeat' split at h
  all_goals first | (cases h; cases hw) | cases h

theorem mem_moduleDiags_import (m : ModuleInput) {d : EDiag} (hw : importCode d.code = true) :
    d ∈ moduleDiags m ↔ d ∈ importDiags m.roots := by
  unfold moduleDiags
  simp only [List.mem_append]
  constructor
  · rintro (((((((h | h) | h) | h) | h) | h) | h) | h)
    · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hw) | cases h
    · obtain ⟨it, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hw) | cases h
    · obtain ⟨i, _, h⟩ := List.mem_filterMap.mp h
      repeat' split at h
      all_goals first | (cases h; cases hw) | cases h
    · exact h
    · obtain ⟨b, _, h⟩ := List.mem_filterMap.mp h
      rw [Pkg03Scoping02.checkDeclaredName_eq] at h
      repeat' split at h
      all_goals first | (cases h; cases hw) | cases h
    · exact absurd h (no_classRules hw)
    · exact absurd h (no_perfDiags hw)
    · obtain ⟨_, _, _, rfl⟩ := (referencedLocally_mem _ _ _).mp h
      cases hw
  · exact fun h => .inl (.inl (.inl (.inl (.inr h))))

/-- **Imports from `svelte/internal` in a Svelte module** (source.import.internal-forbidden: "The
    same rule applies to Svelte modules"): `import_svelte_internal_forbidden` is reported exactly
    at an `import` declaration whose module specifier begins with `svelte/internal`. -/
theorem module_internal_iff (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (sp : Span) :
    (⟨.es .import_svelte_internal_forbidden, sp⟩ : UDiag) ∈ checkModuleFull m side co filtered ↔
      ∃ rest specs imported, .importDecl ("svelte/internal" ++ rest) specs imported sp ∈ m.roots := by
  have h := checkModuleFull_ofE m side co filtered hv ⟨.import_svelte_internal_forbidden, sp⟩ rfl
  refine h.trans ?_
  rw [mem_moduleDiags_import m rfl]
  unfold importDiags
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i src specs imported sp'
      rcases List.mem_append.mp h with h2 | h2
      · split at h2
        · rename_i hp
          obtain ⟨rest, rfl⟩ := (prefix_iff _ _).mp hp
          cases List.mem_singleton.mp h2
          exact ⟨rest, specs, imported, he⟩
        · cases h2
      · split at h2
        · cases List.mem_singleton.mp h2
        · cases h2
    · cases h
  · rintro ⟨rest, specs, imported, he⟩
    refine ⟨_, he, ?_⟩
    have hp := (prefix_iff "svelte/internal" _).mpr ⟨rest, rfl⟩
    simp only [hp, ite_true]
    exact List.mem_append_left _ (List.mem_singleton.mpr rfl)

/-- **Imports of `beforeUpdate` and `afterUpdate` in a Svelte module**
    (source.import.before-after-update): `runes_mode_invalid_import` is reported exactly at an
    `import` declaration from `svelte` one of whose imported names written as an identifier
    (`imported`: string literals are not in it) is `beforeUpdate` or `afterUpdate`. -/
theorem module_hooks_iff (m : ModuleInput) (side : SideTable) (co : OptValue)
    (filtered : List String) {ws : List AnyCode} (hv : validateModule co = .ok ws) (sp : Span) :
    (⟨.es .runes_mode_invalid_import, sp⟩ : UDiag) ∈ checkModuleFull m side co filtered ↔
      ∃ specs imported, .importDecl "svelte" specs imported sp ∈ m.roots ∧
        ("beforeUpdate" ∈ imported ∨ "afterUpdate" ∈ imported) := by
  have h := checkModuleFull_ofE m side co filtered hv ⟨.runes_mode_invalid_import, sp⟩ rfl
  refine h.trans ?_
  rw [mem_moduleDiags_import m rfl]
  unfold importDiags
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    split at h
    · rename_i src specs imported sp'
      rcases List.mem_append.mp h with h2 | h2
      · split at h2
        · cases List.mem_singleton.mp h2
        · cases h2
      · split at h2
        · rename_i hp
          rw [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.contains_iff_mem,
            List.contains_iff_mem] at hp
          obtain ⟨rfl, hp⟩ := hp
          cases List.mem_singleton.mp h2
          exact ⟨specs, imported, he, hp⟩
        · cases h2
    · cases h
  · rintro ⟨specs, imported, he, hp⟩
    refine ⟨_, he, List.mem_append_right _ ?_⟩
    rw [ite_eq_left (by
      rw [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, List.contains_iff_mem]
      exact ⟨beq_iff_eq.mpr rfl, hp⟩)]
    exact List.mem_singleton.mpr rfl

/-! ## Re-exports -/

/-- The exported bindings of a module by their local names (sec-svelte-modules-early-errors, the
    `exports` of `ModuleInput`): the names of an exported declaration, the local name of an export
    specifier without a `from` clause, and the identifier of `export default`. A specifier with a
    `from` clause names an export of another module and is not one of them
    (source.export.reexport-not-local). -/
def moduleExports (syn : JsSyntax) (items : List TopLevelItem) : List Ident :=
  items.flatMap fun
    | .variableDecl _ ds true _ => ds.flatMap (·.names)
    | .functionDecl n _ _ true _ => [n]
    | .classDecl n true _ => [n]
    | .exportNamed specs none _ => specs.map (fun s => ⟨s.localName, s.span⟩)
    | .exportDefault value _ => match syn.shape value with
      | .identifier n => [⟨n, value.span⟩]
      | _ => []
    | _ => []

/-- An export declaration with a `from` clause: `export { ... } from`, `export * from` or
    `export * as n from` (source.export.reexport-not-local). -/
inductive Reexport : TopLevelItem → Prop
  | named (specs : List ExportSpecifier) (source : String) (code : Js) :
      Reexport (.exportNamed specs (some source) code)
  | all (source : String) (exported : Option String) (code : Js) :
      Reexport (.exportAll source exported code)

theorem walkList_append (md : Es.Mode) (cx : Es.Ctx) (a b : List Es) :
    walkList md cx (a ++ b) = walkList md cx a ++ walkList md cx b := by
  induction a with
  | nil => simp [walkList]
  | cons e es ih => simp [walkList, ih, List.append_assoc]

theorem analyze_leaf (a b : List Es) (t : String) (sp : Span) :
    analyze (a ++ .leaf t sp :: b) = analyze (a ++ b) := by
  unfold analyze
  rw [walkList_append, walkList_append]
  simp [walkList, walk]

theorem siteRefs_leaf (a b : List Es) (t : String) (sp : Span) :
    siteRefs (a ++ .leaf t sp :: b) = siteRefs (a ++ b) := by
  induction a with
  | nil => simp [siteRefs, sw]
  | cons e es ih => simp [siteRefs, ih]

theorem nodes_leaf {α : Type} (f : Es → Option α) (a b : List Es) (t : String) (sp : Span)
    (h : f (.leaf t sp) = none) :
    (nodesL (a ++ .leaf t sp :: b)).filterMap f = (nodesL (a ++ b)).filterMap f := by
  rw [nodesL_append, nodesL_append, List.filterMap_append, List.filterMap_append]
  simp [nodesL, nodes, h]

/-- **A re-export in a Svelte module is not checked against the bindings of the module**
    (source.export.reexport-not-local): the check of a module, with the exported bindings that
    `moduleExports` finds, gives the same diagnostics with a re-export and without it, whatever
    names the re-export has and whatever the module declares. In the syntax tree a re-export is a
    leaf. -/
theorem module_reexport (syn : JsSyntax) (a b : List Es) (t : String) (sp span : Span)
    (i j : List TopLevelItem) (it : TopLevelItem) (hr : Reexport it) (side : SideTable)
    (co : OptValue) (filtered : List String) :
    checkModuleFull ⟨a ++ .leaf t sp :: b, span, moduleExports syn (i ++ it :: j)⟩ side co filtered =
      checkModuleFull ⟨a ++ b, span, moduleExports syn (i ++ j)⟩ side co filtered := by
  have he : moduleExports syn (i ++ it :: j) = moduleExports syn (i ++ j) := by
    unfold moduleExports
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    cases hr <;> rfl
  have himp : importDiags (a ++ .leaf t sp :: b) = importDiags (a ++ b) := by
    unfold importDiags
    rw [List.flatMap_append, List.flatMap_append, List.flatMap_cons]
    rfl
  have hsrc : ∀ s, importSource (a ++ .leaf t sp :: b) s = importSource (a ++ b) s := by
    intro s
    unfold importSource
    simp [List.findSome?_append]
  have hc : ∀ A, creationOf side (a ++ .leaf t sp :: b) A = creationOf side (a ++ b) A := by
    intro A
    have hi : isDefaultSvelteImport side (a ++ .leaf t sp :: b) =
        isDefaultSvelteImport side (a ++ b) := by
      funext d; unfold isDefaultSvelteImport; rw [hsrc]
    funext e
    unfold creationOf creationOk
    rw [hi]
  have h1 : moduleConstSpans (a ++ .leaf t sp :: b) = moduleConstSpans (a ++ b) := by
    have hn : restOrDefaultIdents (a ++ .leaf t sp :: b) = restOrDefaultIdents (a ++ b) := by
      unfold restOrDefaultIdents
      rw [nodesL_append, nodesL_append, List.flatMap_append, List.flatMap_append]
      simp [nodesL, nodes]
    unfold moduleConstSpans
    rw [analyze_leaf, hn]
  have h2 : ∀ e asyncOpt, checkModuleU ⟨a ++ .leaf t sp :: b, span, e⟩ asyncOpt side =
      checkModuleU ⟨a ++ b, span, e⟩ asyncOpt side := by
    intro e asyncOpt
    unfold checkModuleU moduleDiags moduleRuneDiags Pkg03Scoping02.moduleScopeDiags
      traceGenSpans derivedAwaitSpans moduleCreationSpans
    dsimp only
    rw [analyze_leaf, siteRefs_leaf, himp, nodes_leaf _ a b t sp rfl, nodes_leaf _ a b t sp rfl,
      nodes_leaf _ a b t sp rfl, hc]
  rw [he]
  unfold checkModuleFull
  dsimp only
  rw [h1]
  simp only [h2]

end SvelteStatic.Pkg01SourceText03
