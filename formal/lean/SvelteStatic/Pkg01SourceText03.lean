/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: the early errors of the exports and the
  imports of a component script (sec-script-exports-early-errors, sec-script-imports-early-errors),
  as statements about the full check that the executable runs (`checkUnifiedFull`).

  * `Violation` states every rule of the two clauses on the statements of the scripts, and
    `mem_checkImportsExports` proves that the group `checkImportsExports` reports exactly them.
  * `default_export_iff` (source.export.default-declaration, source.export.default-specifier,
    source.export.star-as-default), `derived_iff` (source.export.derived,
    source.export.derived-module-specifier), `state_iff` (source.export.state-reassigned,
    source.export.state-module-specifier, source.export.state-not-reassigned), `undefined_iff`
    (source.export.undefined), `let_runes_iff` (source.export.let-runes), `internal_iff`,
    `internal_legacy` (source.import.internal-forbidden, source.import.internal-legacy) and
    `hooks_iff` (source.import.before-after-update) say exactly when the check of a component
    reports each code; `module_internal_iff` and `module_hooks_iff` do so for a Svelte module.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03Clean
import SvelteStatic.Pkg01SourceText03Accept
import SvelteStatic.Pkg03Scoping01Declared
import SvelteStatic.Pkg03Scoping02Module

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Pkg01SourceText01
open SvelteStatic.Pkg03Scoping01 (ItemDeclares itemDeclares_iff)

/-! ## The rules on the statements of the scripts -/

/-- A top-level statement of the module script or of the instance script
    (sec-script-imports-early-errors, sec-script-exports-early-errors). -/
def Statement (c : Component) (it : TopLevelItem) : Prop :=
  it ∈ itemsOf (moduleScript c) ∨ it ∈ itemsOf (instanceScript c)

/-- The three ways in which a statement exports the name `default`, with the span of the statement:
    an `export default` declaration (source.export.default-declaration), an export specifier with
    the exported name `default`, with or without a `from` clause
    (source.export.default-specifier), and `export * as default` (source.export.star-as-default). -/
inductive DefaultExport : TopLevelItem → Span → Prop
  | declaration (value code : Js) : DefaultExport (.exportDefault value code) code.span
  | specifier (specs : List ExportSpecifier) (source : Option String) (code : Js)
      (s : ExportSpecifier) : s ∈ specs → s.exported = "default" → s.typeOnly = false →
      DefaultExport (.exportNamed specs source code) code.span
  | star (source : String) (code : Js) :
      DefaultExport (.exportAll source (some "default") code) code.span

/-- An exported variable declaration (`export const`, `export let` or `export var`) of the module
    script or of the instance script declares the binding `b` (source.export.derived,
    source.export.state-reassigned). -/
def ExportedVariable (c : Component) (b : Binding) : Prop :=
  ∃ k ds code,
    (.variableDecl k ds true code ∈ itemsOf (moduleScript c) ∧
      ItemDeclares .module (.variableDecl k ds true code) b) ∨
    (.variableDecl k ds true code ∈ itemsOf (instanceScript c) ∧
      ItemDeclares .instance (.variableDecl k ds true code) b)

/-- `s` is an export specifier of the module script without a `from` clause
    (source.export.derived-module-specifier, source.export.state-module-specifier,
    source.export.undefined, source.export.snippet), not a type-only one (ts.erase.imports). -/
def ModuleSpecifier (c : Component) (s : ExportSpecifier) : Prop :=
  ∃ specs code, .exportNamed specs none code ∈ itemsOf (moduleScript c) ∧ s ∈ specs ∧
    s.typeOnly = false

/-- A fragment of the template holds a snippet block with the name `n` (source.export.undefined:
    "a snippet declared in the template"). -/
def TemplateSnippet (x : Ctx) (n : String) : Prop :=
  ∃ v ∈ x.visits, ∃ s : SnippetBlock, Node.snippetBlock s ∈ v.nodes ∧ s.name.name = n

/-- The snippet named `n` is a binding of the module scope (source.export.snippet,
    snippet.export.module-visible). -/
def ModuleSnippet (x : Ctx) (n : String) : Prop :=
  ∃ b ∈ (moduleSnippetFrame x.syn x.st x.c).bindings, b.name = n

/-- An import specifier with the imported name `beforeUpdate` or `afterUpdate` written as an
    identifier, not marked `type` (source.import.before-after-update). The abstract syntax holds
    an imported name that is a string literal with its quotes. -/
def ImportsHook (specs : List ImportSpecifier) : Prop :=
  ∃ n i, .named n i false ∈ specs ∧ (n = "beforeUpdate" ∨ n = "afterUpdate")

/-- The rules of sec-script-exports-early-errors and sec-script-imports-early-errors other than
    source.export.let-runes, each with its code and the span of the diagnostic. -/
inductive Violation (x : Ctx) : Code → Span → Prop
  | default (it : TopLevelItem) (sp : Span) : Statement x.c it → DefaultExport it sp →
      Violation x .module_illegal_default_export sp
  | derived (b : Binding) : ExportedVariable x.c b → IsDerived x b = true →
      Violation x .derived_invalid_export b.span
  | state (b : Binding) : ExportedVariable x.c b → IsState x b = true → x.reassigned b = true →
      Violation x .state_invalid_export b.span
  | derivedSpecifier (s : ExportSpecifier) (b : Binding) : ModuleSpecifier x.c s →
      (moduleFrame x.c).lookup s.localName = some b → IsDerived x b = true →
      Violation x .derived_invalid_export s.span
  | stateSpecifier (s : ExportSpecifier) (b : Binding) : ModuleSpecifier x.c s →
      (moduleFrame x.c).lookup s.localName = some b → IsState x b = true →
      x.reassigned b = true → Violation x .state_invalid_export s.span
  | undefined (s : ExportSpecifier) : ModuleSpecifier x.c s →
      (moduleFrame x.c).lookup s.localName = none → ¬ TemplateSnippet x s.localName →
      ¬ ModuleSnippet x s.localName → Violation x .export_undefined s.span
  | snippet (s : ExportSpecifier) : ModuleSpecifier x.c s →
      (moduleFrame x.c).lookup s.localName = none → TemplateSnippet x s.localName →
      ¬ ModuleSnippet x s.localName → Violation x .snippet_invalid_export s.span
  | internal (rest : String) (specs : List ImportSpecifier) (ty : Bool) (code : Js) :
      x.runes = true → Statement x.c (.importDecl ("svelte/internal" ++ rest) specs ty code) →
      Ctx.isErasedImport ty specs = false →
      Violation x .import_svelte_internal_forbidden code.span
  | hook (specs : List ImportSpecifier) (ty : Bool) (code : Js) : x.runes = true →
      Statement x.c (.importDecl "svelte" specs ty code) → Ctx.isErasedImport ty specs = false →
      ImportsHook specs → Violation x .runes_mode_invalid_import code.span

theorem prefix_iff (p s : String) : s.startsWith p = true ↔ ∃ rest, s = p ++ rest := by
  rw [String.startsWith_string_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨String.ofList t, ?_⟩
    apply String.toList_injective
    rw [String.toList_append, String.toList_ofList, ht]
  · rintro ⟨rest, rfl⟩
    exact ⟨rest.toList, by rw [String.toList_append]⟩

theorem mem_exportedDecls {x : Ctx} {b : Binding} (hr : bindingRune x.syn x.c b ≠ none) :
    b ∈ exportedDecls x ↔ ExportedVariable x.c b := by
  have key : ∀ (s : ScopeKind) (l : List TopLevelItem),
      (b ∈ l.flatMap (itemBindings s) ∧ b.exported = true) ↔
        ∃ k ds code, .variableDecl k ds true code ∈ l ∧
          ItemDeclares s (.variableDecl k ds true code) b := by
    intro s l
    constructor
    · rintro ⟨h, he⟩
      obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
      have h := (itemDeclares_iff s it b).mp h
      cases h with
      | «variable» v ds e js d i hd hi =>
        have he : e = true := he
        subst he
        exact ⟨v, ds, js, hit, .«variable» v ds true js d i hd hi⟩
      | function n a g e js => exact absurd rfl hr
      | «class» n e js => exact absurd rfl hr
      | «import» src specs t js s hs => cases he
    · rintro ⟨k, ds, code, hit, h⟩
      refine ⟨List.mem_flatMap.mpr ⟨_, hit, (itemDeclares_iff _ _ _).mpr h⟩, ?_⟩
      cases h; rfl
  unfold exportedDecls ExportedVariable
  rw [List.mem_filter, List.mem_append, or_and_right, key, key]
  constructor
  · rintro (⟨k, ds, code, h⟩ | ⟨k, ds, code, h⟩)
    · exact ⟨k, ds, code, .inl h⟩
    · exact ⟨k, ds, code, .inr h⟩
  · rintro ⟨k, ds, code, h | h⟩
    · exact .inl ⟨k, ds, code, h⟩
    · exact .inr ⟨k, ds, code, h⟩

theorem rune_beq (o : Option Rune) (r : Rune) : (o == some r) = true ↔ o = some r := by
  cases o with
  | none => simp
  | some a => cases a <;> cases r <;> decide

theorem derived_rune {x : Ctx} {b : Binding} (h : IsDerived x b = true) :
    bindingRune x.syn x.c b ≠ none ∧ IsState x b = false := by
  unfold IsDerived at h
  unfold IsState
  rw [Bool.and_eq_true, Bool.or_eq_true, rune_beq, rune_beq] at h
  rcases h with ⟨_, h | h⟩ <;> (rw [h]; exact ⟨(fun h => by cases h), by cases x.runes <;> rfl⟩)

theorem state_rune {x : Ctx} {b : Binding} (h : IsState x b = true) :
    bindingRune x.syn x.c b ≠ none ∧ IsDerived x b = false := by
  unfold IsState at h
  unfold IsDerived
  rw [Bool.and_eq_true, Bool.or_eq_true, rune_beq, rune_beq] at h
  rcases h with ⟨_, h | h⟩ <;> (rw [h]; exact ⟨(fun h => by cases h), by cases x.runes <;> rfl⟩)

theorem importsHook_iff (specs : List ImportSpecifier) :
    (specs.any (fun
      | .named imp _ t => !t && (imp == "beforeUpdate" || imp == "afterUpdate")
      | _ => false)) = true ↔ ImportsHook specs := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    cases s with
    | named n i t =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact ⟨n, i, hs, h⟩
    | _ => cases h
  · rintro ⟨n, i, hs, h⟩
    exact ⟨_, hs, by simpa using h⟩

theorem moduleSnippet_iff (x : Ctx) (n : String) :
    ((moduleSnippetFrame x.syn x.st x.c).bindings.any (·.name == n)) = true ↔ ModuleSnippet x n := by
  rw [List.any_eq_true]
  simp only [beq_iff_eq]
  rfl

theorem templateSnippet_iff (x : Ctx) (n : String) :
    ((x.visits.flatMap (fun v => v.nodes.filterMap (fun
      | .snippetBlock b => some b.name | _ => none))).any (·.name == n)) = true ↔
        TemplateSnippet x n := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i, hi, hn⟩
    obtain ⟨v, hv, hi⟩ := List.mem_flatMap.mp hi
    obtain ⟨nd, hnd, h⟩ := List.mem_filterMap.mp hi
    cases nd with
    | snippetBlock s => cases h; exact ⟨v, hv, s, hnd, beq_iff_eq.mp hn⟩
    | _ => cases h
  · rintro ⟨v, hv, s, hs, hn⟩
    exact ⟨s.name, List.mem_flatMap.mpr ⟨v, hv, List.mem_filterMap.mpr ⟨_, hs, rfl⟩⟩,
      beq_iff_eq.mpr hn⟩

theorem mem_defaults (l : List TopLevelItem) (d : Diagnostic) :
    d ∈ l.filterMap (fun
      | .exportDefault _ code => some (diag .module_illegal_default_export code.span)
      | .exportNamed specs _ code =>
        if specs.any (fun s => s.exported == "default" && !s.typeOnly) then
          some (diag .module_illegal_default_export code.span)
        else none
      | .exportAll _ (some "default") code => some (diag .module_illegal_default_export code.span)
      | _ => none) ↔
      ∃ it ∈ l, ∃ sp, DefaultExport it sp ∧ d = diag .module_illegal_default_export sp := by
  rw [List.mem_filterMap]
  refine exists_congr fun it => and_congr_right fun _ => ?_
  constructor
  · intro h
    split at h
    · cases h; exact ⟨_, .declaration _ _, rfl⟩
    · split at h
      · rename_i ha
        obtain ⟨s, hs, ha⟩ := List.any_eq_true.mp ha
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at ha
        cases h
        exact ⟨_, .specifier _ _ _ s hs ha.1 ha.2, rfl⟩
      · cases h
    · cases h; exact ⟨_, .star _ _, rfl⟩
    · cases h
  · rintro ⟨sp, h, rfl⟩
    cases h with
    | declaration v code => rfl
    | specifier specs src code s hs he ht =>
      have : specs.any (fun s => s.exported == "default" && !s.typeOnly) = true :=
        List.any_eq_true.mpr ⟨s, hs, by simp [he, ht]⟩
      simp only [this, ite_true]
    | star => rfl

/-- **The rules of the exports and the imports** (sec-script-exports-early-errors,
    sec-script-imports-early-errors): the group of rules `checkImportsExports` reports a code at a
    span exactly when one of the rules of `Violation` gives it. -/
theorem mem_checkImportsExports (x : Ctx) (k : Code) (sp : Span) :
    diag k sp ∈ x.checkImportsExports ↔ Violation x k sp := by
  have hst : ∀ it, it ∈ x.modItems ++ x.instItems ↔ Statement x.c it := fun it => List.mem_append
  have hspec : ∀ s, (∃ it ∈ x.modItems, ∃ specs code, it = .exportNamed specs none code ∧
      s ∈ specs.filter (!·.typeOnly)) ↔ ModuleSpecifier x.c s := by
    intro s
    constructor
    · rintro ⟨_, h, specs, code, rfl, hs⟩
      have := List.mem_filter.mp hs
      exact ⟨specs, code, h, this.1, by simpa using this.2⟩
    · rintro ⟨specs, code, h, hs, ht⟩
      exact ⟨_, h, specs, code, rfl, List.mem_filter.mpr ⟨hs, by simp [ht]⟩⟩
  unfold Ctx.checkImportsExports
  dsimp only
  simp only [List.mem_append]
  constructor
  · rintro (((h | h) | h) | h)
    · obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
      have hb : b ∈ exportedDecls x := hb
      split at h
      · rename_i hd
        cases h
        exact .derived b ((mem_exportedDecls (derived_rune hd).1).mp hb) hd
      · split at h
        · rename_i hs
          rw [Bool.and_eq_true] at hs
          cases h
          exact .state b ((mem_exportedDecls (state_rune hs.1).1).mp hb) hs.1 hs.2
        · cases h
    · obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
      split at h
      · rename_i specs code
        obtain ⟨s, hs, h⟩ := List.mem_filterMap.mp h
        have hm := (hspec s).mp ⟨_, hit, specs, code, rfl, hs⟩
        split at h
        · rename_i b hb
          split at h
          · rename_i hd
            cases h
            exact .derivedSpecifier s b hm hb hd
          · split at h
            · rename_i hs
              rw [Bool.and_eq_true] at hs
              cases h
              exact .stateSpecifier s b hm hb hs.1 hs.2
            · cases h
        · rename_i hb
          split at h
          · cases h
          · rename_i hms
            rw [moduleSnippet_iff] at hms
            split at h
            · rename_i hts
              cases h
              exact .snippet s hm hb ((templateSnippet_iff _ _).mp hts) hms
            · rename_i hts
              cases h
              exact .undefined s hm hb (fun h => hts ((templateSnippet_iff _ _).mpr h)) hms
      · cases h
    · obtain ⟨it, hit, sp', hd, he⟩ := (mem_defaults _ _).mp h
      cases he
      exact .default it _ ((hst it).mp hit) hd
    · split at h
      · rename_i hr
        obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
        split at h
        · rename_i src specs ty code
          split at h
          · cases h
          · rename_i her
            rw [Bool.not_eq_true] at her
            rcases List.mem_append.mp h with h2 | h2
            · split at h2
              · rename_i hp
                obtain ⟨rest, rfl⟩ := (prefix_iff _ _).mp hp
                cases List.mem_singleton.mp h2
                exact .internal rest specs ty code hr ((hst _).mp hit) her
              · cases h2
            · split at h2
              · rename_i hp
                rw [Bool.and_eq_true, beq_iff_eq] at hp
                obtain ⟨rfl, hp⟩ := hp
                have hp := (importsHook_iff _).mp hp
                cases List.mem_singleton.mp h2
                exact .hook specs ty code hr ((hst _).mp hit) her hp
              · cases h2
        · cases h
      · cases h
  · have hdecl : ∀ b d, ExportedVariable x.c b → bindingRune x.syn x.c b ≠ none →
        (if IsDerived x b = true then some (diag .derived_invalid_export b.span)
          else if (IsState x b && x.reassigned b) = true then
            some (diag .state_invalid_export b.span) else none) = some d →
        d ∈ (exportedDecls x).filterMap (fun b =>
          if IsDerived x b = true then some (diag .derived_invalid_export b.span)
          else if (IsState x b && x.reassigned b) = true then
            some (diag .state_invalid_export b.span) else none) := by
      intro b d hb hr he
      exact List.mem_filterMap.mpr ⟨b, (mem_exportedDecls hr).mpr hb, he⟩
    intro h
    cases h with
    | default it sp hs hd =>
      refine .inl (.inr ?_)
      exact (mem_defaults _ _).mpr ⟨it, (hst it).mpr hs, sp, hd, rfl⟩
    | derived b hb hd =>
      refine .inl (.inl (.inl ?_))
      exact hdecl b _ hb (derived_rune hd).1 (by rw [ite_eq_left hd])
    | state b hb hs hre =>
      refine .inl (.inl (.inl ?_))
      refine hdecl b _ hb (state_rune hs).1 ?_
      rw [(state_rune hs).2, hs, hre]; rfl
    | derivedSpecifier s b hm hl hd =>
      refine .inl (.inl (.inr ?_))
      obtain ⟨_, hit, specs, code, rfl, hs⟩ := (hspec s).mpr hm
      refine List.mem_flatMap.mpr ⟨_, hit, List.mem_filterMap.mpr ⟨s, hs, ?_⟩⟩
      have hl : (moduleFrame x.c).bindings.find? (·.name == s.localName) = some b := hl
      rw [hl]
      exact ite_eq_left hd
    | stateSpecifier s b hm hl hst hre =>
      refine .inl (.inl (.inr ?_))
      obtain ⟨_, hit, specs, code, rfl, hs⟩ := (hspec s).mpr hm
      refine List.mem_flatMap.mpr ⟨_, hit, List.mem_filterMap.mpr ⟨s, hs, ?_⟩⟩
      have hl : (moduleFrame x.c).bindings.find? (·.name == s.localName) = some b := hl
      rw [hl]
      have h1 := (state_rune hst).2
      unfold IsDerived at h1
      unfold IsState at hst
      simp only [h1, hst, hre]
      rfl
    | undefined s hm hl ht hms =>
      refine .inl (.inl (.inr ?_))
      obtain ⟨_, hit, specs, code, rfl, hs⟩ := (hspec s).mpr hm
      refine List.mem_flatMap.mpr ⟨_, hit, List.mem_filterMap.mpr ⟨s, hs, ?_⟩⟩
      have hl : (moduleFrame x.c).bindings.find? (·.name == s.localName) = none := hl
      rw [hl]
      refine (ite_eq_right (fun h => hms ((moduleSnippet_iff _ _).mp h))).trans ?_
      exact ite_eq_right (fun h => ht ((templateSnippet_iff _ _).mp h))
    | snippet s hm hl ht hms =>
      refine .inl (.inl (.inr ?_))
      obtain ⟨_, hit, specs, code, rfl, hs⟩ := (hspec s).mpr hm
      refine List.mem_flatMap.mpr ⟨_, hit, List.mem_filterMap.mpr ⟨s, hs, ?_⟩⟩
      have hl : (moduleFrame x.c).bindings.find? (·.name == s.localName) = none := hl
      rw [hl]
      refine (ite_eq_right (fun h => hms ((moduleSnippet_iff _ _).mp h))).trans ?_
      exact ite_eq_left ((templateSnippet_iff _ _).mpr ht)
    | internal rest specs ty code hr hs he =>
      refine .inr ?_
      rw [ite_eq_left hr]
      refine List.mem_flatMap.mpr ⟨_, (hst _).mpr hs, ?_⟩
      have hp := (prefix_iff "svelte/internal" _).mpr ⟨rest, rfl⟩
      simp only [he, hp, Bool.false_eq_true, ite_false, ite_true]
      exact List.mem_append_left _ (List.mem_singleton.mpr rfl)
    | hook specs ty code hr hs he hh =>
      refine .inr ?_
      rw [ite_eq_left hr]
      refine List.mem_flatMap.mpr ⟨_, (hst _).mpr hs, ?_⟩
      have hh := (importsHook_iff _).mpr hh
      simp only [he, Bool.false_eq_true, ite_false]
      refine List.mem_append_right _ ?_
      rw [ite_eq_left (by rw [Bool.and_eq_true]; exact ⟨beq_iff_eq.mpr rfl, hh⟩)]
      exact List.mem_singleton.mpr rfl

/-! ## The check that the executable runs -/

/-- The full check reports the code `k` at the span `sp` for the component (sec-diagnostic-codes). -/
def ReportedAt (u : UInput) (c : Component) (k : Code) (sp : Span) : Prop :=
  (⟨.base k, sp⟩ : UDiag) ∈ checkUnifiedFull u c

/-- The mode in which the rules of the check see the component (sec-determinecomponentmode). It is
    the mode of the component (`Pkg01SourceText01.componentMode`), except when only the name of a
    class expression is a free rune reference, and then the component is rejected for that name
    (`Pkg01SourceText01.componentMode_eq`, `Pkg01SourceText01.mode_differs_rejected`). -/
def modeOf (u : UInput) (c : Component) : SvelteStatic.Mode := (u.ctx c).mode

/-- The codes of this package that do not depend on the mode
    (sec-script-exports-early-errors). -/
def modeFree : Code → Bool
  | .module_illegal_default_export | .export_undefined | .snippet_invalid_export => true
  | _ => false

theorem violation_mono {x x' : Ctx} {k : Code} {sp : Span} (hc : x'.c = x.c)
    (hv : x'.visits = x.visits) (hsyn : x'.syn = x.syn) (hst : x'.st = x.st)
    (hr : modeFree k = true ∨ x'.runes = x.runes) (hre : ∀ b, x'.reassigned b = x.reassigned b)
    (h : Violation x k sp) : Violation x' k sp := by
  have hms : ∀ n, ModuleSnippet x' n → ModuleSnippet x n := by
    intro n; unfold ModuleSnippet; rw [hc, hsyn, hst]; exact id
  have hts : ∀ n, TemplateSnippet x' n ↔ TemplateSnippet x n := by
    intro n; unfold TemplateSnippet; rw [hv]
  have hd : x'.runes = x.runes → ∀ b, IsDerived x' b = IsDerived x b := by
    intro hr b; unfold IsDerived; rw [hr, hc, hsyn]
  have hs : x'.runes = x.runes → ∀ b, IsState x' b = IsState x b := by
    intro hr b; unfold IsState; rw [hr, hc, hsyn]
  cases h with
  | default it sp h1 h2 => exact .default it sp (hc ▸ h1) h2
  | derived b h1 h2 =>
    rcases hr with hr | hr
    · cases hr
    · exact .derived b (hc ▸ h1) ((hd hr b).trans h2)
  | state b h1 h2 h3 =>
    rcases hr with hr | hr
    · cases hr
    · exact .state b (hc ▸ h1) ((hs hr b).trans h2) ((hre b).trans h3)
  | derivedSpecifier s b h1 h2 h3 =>
    rcases hr with hr | hr
    · cases hr
    · exact .derivedSpecifier s b (hc ▸ h1) (hc ▸ h2) ((hd hr b).trans h3)
  | stateSpecifier s b h1 h2 h3 h4 =>
    rcases hr with hr | hr
    · cases hr
    · exact .stateSpecifier s b (hc ▸ h1) (hc ▸ h2) ((hs hr b).trans h3) ((hre b).trans h4)
  | undefined s h1 h2 h3 h4 =>
    exact .undefined s (hc ▸ h1) (hc ▸ h2) (fun h => h3 ((hts _).mp h)) (fun h => h4 (hms _ h))
  | snippet s h1 h2 h3 h4 =>
    exact .snippet s (hc ▸ h1) (hc ▸ h2) ((hts _).mpr h3) (fun h => h4 (hms _ h))
  | internal rest specs ty code h1 h2 h3 =>
    rcases hr with hr | hr
    · cases hr
    · exact .internal rest specs ty code (hr.trans h1) (hc ▸ h2) h3
  | hook specs ty code h1 h2 h3 h4 =>
    rcases hr with hr | hr
    · cases hr
    · exact .hook specs ty code (hr.trans h1) (hc ▸ h2) h3 h4

/-- An exported `let` declaration of the instance script (source.export.let-runes), at `sp`. -/
def ExportLet (c : Component) (sp : Span) : Prop :=
  ∃ ds code, .variableDecl .let_ ds true code ∈ itemsOf (instanceScript c) ∧ code.span = sp

theorem mem_checkMode (x : Ctx) (k : Code) (sp : Span) (hw : watched k = true) :
    diag k sp ∈ x.checkMode ↔ k = .legacy_export_invalid ∧ x.runes = true ∧ ExportLet x.c sp := by
  unfold Ctx.checkMode
  constructor
  · intro h
    split at h
    · rename_i hr
      rcases List.mem_append.mp h with h | h
      · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
        split at h
        · cases h; cases hw
        · split at h
          · cases h; cases hw
          · cases h
      · obtain ⟨it, hit, h⟩ := List.mem_filterMap.mp h
        split at h
        · cases h; cases hw
        · cases h; exact ⟨rfl, hr, _, _, hit, rfl⟩
        · cases h
    · split at h
      · cases h
      · obtain ⟨f, _, h⟩ := List.mem_filterMap.mp h
        split at h
        · cases h; cases hw
        · cases h
  · rintro ⟨rfl, hr, ds, code, hit, rfl⟩
    rw [ite_eq_left hr]
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_, hit, rfl⟩)

theorem reportedAt_mem (u : UInput) (c : Component) {k : Code} (sp : Span)
    (hw : watched k = true) :
    ReportedAt u c k sp ↔ diag k sp ∈ (u.ctx c).base ∨
      ∃ r ∈ (u.ctx c).classRefs, diag k sp ∈ ((u.ctx c).withRef r).base ∧ sp = r.ref.span := by
  unfold ReportedAt
  rw [mem_unified_iff u c k sp hw, mem_check_iff _ _ _ _ _ hw]
  rfl

theorem withRef_same (u : UInput) (c : Component) (hm : modeOf u c = .runes) (r : RefOcc) :
    ((u.ctx c).withRef r).runes = (u.ctx c).runes := by
  have h1 : ((u.ctx c).withRef r).runes = true := Pkg01SourceText02.withRef_runes hm r
  have h2 : (u.ctx c).runes = true := by
    unfold Ctx.runes; rw [show (u.ctx c).mode = .runes from hm]; rfl
  rw [h1, h2]

/-- **The codes of the exports and the imports in the check that the executable runs**: such a code
    is reported at a span exactly when a rule of `Violation` gives it there. It holds in runes mode
    for every code, and in both modes for the codes that do not depend on the mode. -/
theorem reportedAt_iff (u : UInput) (c : Component) {k : Code} (sp : Span) (hw : watched k = true)
    (hk : k ≠ .legacy_export_invalid) (hm : modeFree k = true ∨ modeOf u c = .runes) :
    ReportedAt u c k sp ↔ Violation (u.ctx c) k sp := by
  have hbase : ∀ x : Ctx, diag k sp ∈ x.base ↔ Violation x k sp := by
    intro x
    rw [mem_base_iff x _ hw, mem_checkImportsExports, mem_checkMode x k sp hw]
    exact ⟨fun h => h.elim id (fun h => absurd h.1 hk), .inl⟩
  rw [reportedAt_mem u c sp hw, hbase]
  constructor
  · rintro (h | ⟨r, hr, h, _⟩)
    · exact h
    · have hrole : r.ref.role = .read := classRefs_read hr
      refine violation_mono (x := (u.ctx c).withRef r) (x' := u.ctx c) rfl rfl rfl rfl
        (hm.imp id (fun hm => (withRef_same u c hm r).symm))
        (fun b => (withRef_reassigned _ hrole b).symm) ((hbase _).mp h)
  · exact .inl

/-- **Default exports** (source.export.default-declaration, source.export.default-specifier,
    source.export.star-as-default): `module_illegal_default_export` is reported exactly for a
    statement of the instance script or of the module script that is an `export default`
    declaration, an `export { ... }` declaration, with or without a `from` clause, with a
    specifier whose exported name is `default`, or an `export * as default` declaration. -/
theorem default_export_iff (u : UInput) (c : Component) (sp : Span) :
    ReportedAt u c .module_illegal_default_export sp ↔
      ∃ it, Statement c it ∧ DefaultExport it sp := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inl rfl)]
  constructor
  · intro h; cases h with | default it _ h1 h2 => exact ⟨it, h1, h2⟩
  · rintro ⟨it, h1, h2⟩; exact .default it sp h1 h2

/-- source.export.default-declaration: every `export default` declaration of a script is an
    error, in both modes. -/
theorem default_declaration (u : UInput) (c : Component) (value code : Js)
    (h : Statement c (.exportDefault value code)) :
    ReportedAt u c .module_illegal_default_export code.span :=
  (default_export_iff u c _).mpr ⟨_, h, .declaration value code⟩

/-- source.export.default-specifier: every `export { ... }` declaration of a script with a
    specifier exported as `default` is an error, in both modes, with or without a `from` clause. -/
theorem default_specifier (u : UInput) (c : Component) (specs : List ExportSpecifier)
    (source : Option String) (code : Js) (h : Statement c (.exportNamed specs source code))
    (s : ExportSpecifier) (hs : s ∈ specs) (hd : s.exported = "default")
    (ht : s.typeOnly = false) : ReportedAt u c .module_illegal_default_export code.span :=
  (default_export_iff u c _).mpr ⟨_, h, .specifier specs source code s hs hd ht⟩

/-- source.export.star-as-default: every `export * as default from ...` declaration of a script is
    an error, in both modes. -/
theorem star_as_default (u : UInput) (c : Component) (source : String) (code : Js)
    (h : Statement c (.exportAll source (some "default") code)) :
    ReportedAt u c .module_illegal_default_export code.span :=
  (default_export_iff u c _).mpr ⟨_, h, .star source code⟩

/-- **Exported deriveds** (source.export.derived, source.export.derived-module-specifier): in runes
    mode, `derived_invalid_export` is reported exactly at a binding that an exported variable
    declaration of a script declares and that is a derived, and at an export specifier of the module
    script without a `from` clause that names a derived of the module scope. In legacy mode there
    are no deriveds (`legacy_not_reported`). -/
theorem derived_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes) :
    ReportedAt u c .derived_invalid_export sp ↔
      (∃ b, ExportedVariable c b ∧ IsDerived (u.ctx c) b = true ∧ b.span = sp) ∨
      (∃ s b, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b ∧
        IsDerived (u.ctx c) b = true ∧ s.span = sp) := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inr hm)]
  constructor
  · intro h
    cases h with
    | derived b h1 h2 => exact .inl ⟨b, h1, h2, rfl⟩
    | derivedSpecifier s b h1 h2 h3 => exact .inr ⟨s, b, h1, h2, h3, rfl⟩
  · rintro (⟨b, h1, h2, rfl⟩ | ⟨s, b, h1, h2, h3, rfl⟩)
    · exact .derived b h1 h2
    · exact .derivedSpecifier s b h1 h2 h3

/-- **Exported state variables** (source.export.state-reassigned,
    source.export.state-module-specifier): in runes mode, `state_invalid_export` is reported exactly
    at a binding that an exported variable declaration of a script declares and that is a state
    variable reassigned anywhere in the component, and at an export specifier of the module script
    without a `from` clause that names such a binding of the module scope. -/
theorem state_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes) :
    ReportedAt u c .state_invalid_export sp ↔
      (∃ b, ExportedVariable c b ∧ IsState (u.ctx c) b = true ∧
        (u.ctx c).reassigned b = true ∧ b.span = sp) ∨
      (∃ s b, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b ∧
        IsState (u.ctx c) b = true ∧ (u.ctx c).reassigned b = true ∧ s.span = sp) := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inr hm)]
  constructor
  · intro h
    cases h with
    | state b h1 h2 h3 => exact .inl ⟨b, h1, h2, h3, rfl⟩
    | stateSpecifier s b h1 h2 h3 h4 => exact .inr ⟨s, b, h1, h2, h3, h4, rfl⟩
  · rintro (⟨b, h1, h2, h3, rfl⟩ | ⟨s, b, h1, h2, h3, h4, rfl⟩)
    · exact .state b h1 h2 h3
    · exact .stateSpecifier s b h1 h2 h3 h4

/-- What "created by" means in `IsDerived` and `IsState` (source.export.derived,
    source.export.state-reassigned): the component is in runes mode and GetRuneName
    (sec-getrunename) of the initializer of the declaration, in the scope of the script that
    declares it, is `$derived` or `$derived.by`, or `$state` or `$state.raw`. -/
theorem created_iff (x : Ctx) (b : Binding) :
    (IsDerived x b = true ↔ x.runes = true ∧ ∃ e r, b.init = some e ∧
      getRuneName x.syn (if b.scope == .module then moduleEnv x.c else declaredScopeEnv x.c) e =
        some r ∧ (r = .derived ∨ r = .derivedBy)) ∧
    (IsState x b = true ↔ x.runes = true ∧ ∃ e r, b.init = some e ∧
      getRuneName x.syn (if b.scope == .module then moduleEnv x.c else declaredScopeEnv x.c) e =
        some r ∧ (r = .state ∨ r = .stateRaw)) := by
  unfold IsDerived IsState
  simp only [Bool.and_eq_true, Bool.or_eq_true, rune_beq]
  unfold bindingRune
  constructor <;> refine and_congr_right fun _ => ?_
  all_goals
    cases b.init with
    | none =>
      constructor
      · rintro (h | h) <;> cases h
      · rintro ⟨_, _, h, _⟩; cases h
    | some e =>
      constructor
      · rintro (h | h)
        · exact ⟨e, _, rfl, h, .inl rfl⟩
        · exact ⟨e, _, rfl, h, .inr rfl⟩
      · rintro ⟨_, r, h, h2, h3⟩
        cases h
        rcases h3 with rfl | rfl
        · exact .inl h2
        · exact .inr h2

/-- What "reassigned anywhere in the component" means (source.export.state-reassigned): a reference
    that is the target of an assignment or the operand of an update expression resolves to the
    binding, or the expression of a `bind:` directive is an identifier that does. A write to a
    property is neither: the reference to the object only reads the binding. -/
theorem reassigned_iff (x : Ctx) (b : Binding) :
    x.reassigned b = true ↔
      (∃ r ∈ x.refs, (r.ref.role = .assign ∨ r.ref.role = .update) ∧
        ∃ b', r.binding = some b' ∧ sameBinding b b' = true) ∨
      (∃ d ∈ x.binds, ∃ n sp b', x.bindTarget d.d = .ident n sp ∧ resolve d.env n = some b' ∧
        sameBinding b b' = true) := by
  have hrole : ∀ a : RefRole, (a == .assign || a == .update) = true ↔ (a = .assign ∨ a = .update) := by
    intro a; cases a <;> decide
  unfold Ctx.reassigned
  rw [Bool.or_eq_true, List.any_eq_true, List.any_eq_true]
  refine or_congr (exists_congr fun r => and_congr_right fun _ => ?_)
    (exists_congr fun d => and_congr_right fun _ => ?_)
  · rw [Bool.and_eq_true, hrole, Option.any_eq_true]
  · constructor
    · intro h
      split at h
      · rename_i n sp ht
        obtain ⟨b', h1, h2⟩ := (Option.any_eq_true _ _).mp h
        exact ⟨n, sp, b', ht, h1, h2⟩
      · cases h
    · rintro ⟨n, sp, b', ht, h1, h2⟩
      rw [ht]
      exact (Option.any_eq_true _ _).mpr ⟨b', h1, h2⟩

/-- **A state variable that is only mutated can be exported** (source.export.state-not-reassigned):
    if no exported state variable is the target of an assignment, the operand of an update
    expression or the identifier expression of a `bind:` directive, whatever else the component does
    with them (a write to a property of a state variable only reads the variable), then
    `state_invalid_export` is not reported at all, neither for the declarations nor for the export
    specifiers. -/
theorem state_not_reassigned (u : UInput) (c : Component) (hm : modeOf u c = .runes)
    (h : ∀ b, (ExportedVariable c b ∨
        ∃ s, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b) →
      IsState (u.ctx c) b = true →
      (∀ r ∈ (u.ctx c).refs, ∀ b', r.binding = some b' → sameBinding b b' = true →
        r.ref.role ≠ .assign ∧ r.ref.role ≠ .update) ∧
      (∀ d ∈ (u.ctx c).binds, ∀ n sp b', (u.ctx c).bindTarget d.d = .ident n sp →
        resolve d.env n = some b' → sameBinding b b' = false)) (sp : Span) :
    ¬ ReportedAt u c .state_invalid_export sp := by
  have key : ∀ b, (ExportedVariable c b ∨
      ∃ s, ModuleSpecifier c s ∧ (moduleFrame c).lookup s.localName = some b) →
      IsState (u.ctx c) b = true → (u.ctx c).reassigned b = true → False := by
    intro b hb hs hr
    obtain ⟨h1, h2⟩ := h b hb hs
    rcases (reassigned_iff _ _).mp hr with ⟨r, h3, h4, b', h5, h6⟩ | ⟨d, h3, n, sp', b', h4, h5, h6⟩
    · exact h4.elim (h1 r h3 b' h5 h6).1 (h1 r h3 b' h5 h6).2
    · rw [h2 d h3 n sp' b' h4 h5] at h6; cases h6
  intro hr
  rcases (state_iff u c sp hm).mp hr with ⟨b, h1, h2, h3, _⟩ | ⟨s, b, h1, h4, h2, h3, _⟩
  · exact key b (.inl h1) h2 h3
  · exact key b (.inr ⟨s, h1, h4⟩) h2 h3

/-- **Export specifiers that name nothing** (source.export.undefined): `export_undefined` is
    reported exactly at an export specifier of the module script without a `from` clause whose
    local name is that of no declaration of the module script, of no import declaration of either
    script (scope.import-hoisting) and of no snippet of the template. -/
theorem undefined_iff (u : UInput) (c : Component) (sp : Span) :
    ReportedAt u c .export_undefined sp ↔ ∃ s, ModuleSpecifier c s ∧ s.span = sp ∧
      (∀ it b, it ∈ itemsOf (moduleScript c) → ItemDeclares .module it b → b.form ≠ .typeImport →
        b.name ≠ s.localName) ∧
      (∀ it b, it ∈ itemsOf (instanceScript c) → ItemDeclares .module it b → b.form = .import_ →
        b.name ≠ s.localName) ∧
      ¬ TemplateSnippet (u.ctx c) s.localName := by
  have hl : ∀ n, (moduleFrame c).lookup n = none ↔
      (∀ it b, it ∈ itemsOf (moduleScript c) → ItemDeclares .module it b → b.form ≠ .typeImport →
        b.name ≠ n) ∧
      (∀ it b, it ∈ itemsOf (instanceScript c) → ItemDeclares .module it b → b.form = .import_ →
        b.name ≠ n) := by
    intro n
    unfold Frame.lookup
    rw [List.find?_eq_none]
    constructor
    · intro h
      refine ⟨fun it b h1 h2 h3 hn => h b ?_ (beq_iff_eq.mpr hn),
        fun it b h1 h2 h3 hn => h b ?_ (beq_iff_eq.mpr hn)⟩
      · exact (Pkg03Scoping01.module_scope_declares b).mpr (.inl ⟨it, h1, h2, h3⟩)
      · exact (Pkg03Scoping01.module_scope_declares b).mpr (.inr ⟨it, h1, h2, h3⟩)
    · rintro ⟨h1, h2⟩ b hb hn
      rcases (Pkg03Scoping01.module_scope_declares b).mp hb with ⟨it, h3, h4, h5⟩ | ⟨it, h3, h4, h5⟩
      · exact h1 it b h3 h4 h5 (beq_iff_eq.mp hn)
      · exact h2 it b h3 h4 h5 (beq_iff_eq.mp hn)
  rw [reportedAt_iff u c sp rfl (by decide) (.inl rfl)]
  constructor
  · intro h
    cases h with
    | undefined s h1 h2 h3 h4 => exact ⟨s, h1, rfl, ((hl _).mp h2).1, ((hl _).mp h2).2, h3⟩
  · rintro ⟨s, h1, rfl, h2, h3, h4⟩
    refine .undefined s h1 ((hl _).mpr ⟨h2, h3⟩) h4 ?_
    rintro ⟨b, hb, hn⟩
    unfold moduleSnippetFrame at hb
    obtain ⟨sn, hsn, hb⟩ := List.mem_filterMap.mp hb
    have hname : sn.name.name = s.localName := by
      split at hb
      · cases hb
      · split at hb
        · cases hb; exact hn
        · cases hb
    refine h4 ⟨_, List.mem_cons_self, sn, ?_, hname⟩
    unfold rootSnippets at hsn
    obtain ⟨n, hn1, hn2⟩ := List.mem_filterMap.mp hsn
    cases n with
    | snippetBlock b => cases hn2; exact hn1
    | _ => cases hn2

/-- **`export let` in runes mode** (source.export.let-runes): in runes mode,
    `legacy_export_invalid` is reported exactly at an exported `let` declaration of the instance
    script. -/
theorem let_runes_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes) :
    ReportedAt u c .legacy_export_invalid sp ↔ ExportLet c sp := by
  have hbase : ∀ x : Ctx, diag .legacy_export_invalid sp ∈ x.base ↔
      x.runes = true ∧ ExportLet x.c sp := by
    intro x
    rw [mem_base_iff x _ rfl, mem_checkImportsExports, mem_checkMode x _ sp rfl]
    exact ⟨fun h => h.elim (fun h => by cases h) (·.2), fun h => .inr ⟨rfl, h⟩⟩
  have hr : (u.ctx c).runes = true := by
    unfold Ctx.runes; rw [show (u.ctx c).mode = .runes from hm]; rfl
  rw [reportedAt_mem u c sp rfl, hbase]
  constructor
  · rintro (h | ⟨r, _, h, _⟩)
    · exact h.2
    · exact ((hbase _).mp h).2
  · exact fun h => .inl ⟨hr, h⟩

/-- **Imports from `svelte/internal`** (source.import.internal-forbidden): in runes mode,
    `import_svelte_internal_forbidden` is reported exactly at an `import` declaration of either
    script whose module specifier begins with `svelte/internal`, unless ts.erase.imports removes it
    (a type-only import). -/
theorem internal_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes) :
    ReportedAt u c .import_svelte_internal_forbidden sp ↔ ∃ rest specs ty code,
      Statement c (.importDecl ("svelte/internal" ++ rest) specs ty code) ∧
        Ctx.isErasedImport ty specs = false ∧ code.span = sp := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inr hm)]
  constructor
  · intro h
    cases h with | internal rest specs ty code _ h1 h2 => exact ⟨rest, specs, ty, code, h1, h2, rfl⟩
  · rintro ⟨rest, specs, ty, code, h1, h2, rfl⟩
    refine .internal rest specs ty code ?_ h1 h2
    unfold Ctx.runes; rw [show (u.ctx c).mode = .runes from hm]; rfl

/-- **Imports of `beforeUpdate` and `afterUpdate`** (source.import.before-after-update): in runes
    mode, `runes_mode_invalid_import` is reported exactly at an `import` declaration of either
    script whose module specifier is `svelte` and that has a specifier whose imported name is
    `beforeUpdate` or `afterUpdate` written as an identifier, whatever its local name. -/
theorem hooks_iff (u : UInput) (c : Component) (sp : Span) (hm : modeOf u c = .runes) :
    ReportedAt u c .runes_mode_invalid_import sp ↔ ∃ specs code,
      Statement c (.importDecl "svelte" specs false code) ∧ ImportsHook specs ∧
        code.span = sp := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inr hm)]
  constructor
  · intro h
    cases h with
    | hook specs ty code _ h1 h2 h3 =>
      cases ty with
      | true => cases h2
      | false => exact ⟨specs, code, h1, h3, rfl⟩
  · rintro ⟨specs, code, h1, h3, rfl⟩
    refine .hook specs false code ?_ h1 ?_ h3
    · unfold Ctx.runes; rw [show (u.ctx c).mode = .runes from hm]; rfl
    · obtain ⟨n, i, hs, _⟩ := h3
      unfold Ctx.isErasedImport
      have : specs.all Ctx.isTypeSpecifier = false := by
        rw [← Bool.not_eq_true, List.all_eq_true]
        intro h; exact absurd (h _ hs) (by simp [Ctx.isTypeSpecifier])
      rw [this]; simp

/-- source.import.before-after-update, for an imported name written as a string literal, which the
    abstract syntax holds with its quotes: such specifiers are no reason for
    `runes_mode_invalid_import`, whatever the string. -/
theorem string_import_allowed (specs : List ImportSpecifier)
    (h : ∀ n i t, .named n i t ∈ specs → ∃ name, n = "\"" ++ name ++ "\"") : ¬ ImportsHook specs := by
  rintro ⟨n, i, hs, hn⟩
  obtain ⟨name, rfl⟩ := h n i false hs
  have hq : ("\"" ++ name ++ "\"").toList.head? = some '"' := by simp
  rcases hn with hn | hn <;> (rw [hn] at hq; revert hq; decide)

/-- **Legacy mode** (source.import.internal-legacy, and the runes-mode condition of
    source.import.before-after-update, source.export.let-runes, source.export.derived and
    source.export.state-reassigned): in a component in legacy mode, none of the codes that depend
    on the mode is reported, whatever the scripts import and export. `componentMode` is the mode of
    the component (sec-determinecomponentmode), class expressions included. -/
theorem legacy_not_reported (u : UInput) (c : Component) {k : Code} (sp : Span)
    (hw : watched k = true) (hk : modeFree k = false)
    (hm : componentMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .legacy) : ¬ ReportedAt u c k sp := by
  have hrd : ∀ x : Ctx, x.runes = false → ∀ b, IsDerived x b = false := by
    intro x hx b; unfold IsDerived; rw [hx]; rfl
  have hrs : ∀ x : Ctx, x.runes = false → ∀ b, IsState x b = false := by
    intro x hx b; unfold IsState; rw [hx]; rfl
  have hbase : ∀ x : Ctx, x.runes = false → diag k sp ∉ x.base := by
    intro x hx h
    rw [mem_base_iff x _ hw, mem_checkImportsExports, mem_checkMode x k sp hw] at h
    rcases h with h | h
    · cases h with
      | default => cases hk
      | derived b _ h => rw [hrd x hx b] at h; cases h
      | state b _ h _ => rw [hrs x hx b] at h; cases h
      | derivedSpecifier s b _ _ h => rw [hrd x hx b] at h; cases h
      | stateSpecifier s b _ _ h _ => rw [hrs x hx b] at h; cases h
      | undefined => cases hk
      | snippet => cases hk
      | internal _ _ _ _ h => rw [hx] at h; cases h
      | hook _ _ _ h => rw [hx] at h; cases h
    · rw [hx] at h; exact Bool.false_ne_true h.2.1
  have hmodes : (u.ctx c).mode = .legacy ∧ ∀ r ∈ (u.ctx c).classRefs,
      (u.ctx c).modeWith r = .legacy := by
    have hd : (u.ctx c).mode = determineMode (uSyn u.groups u.syntax)
      (uSt u.groups u.syntax u.static) (CheckOptions.ofCompile u.compileOptions) c := rfl
    unfold componentMode modeFrom at hm
    unfold determineMode at hd
    unfold Ctx.modeWith
    rw [show effectiveRunes (u.ctx c).syn (u.ctx c).opts (u.ctx c).c = effectiveRunes
      (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c from rfl]
    cases he : effectiveRunes (uSyn u.groups u.syntax) (CheckOptions.ofCompile u.compileOptions) c with
    | some b =>
      cases b with
      | true => rw [he] at hm; cases hm
      | false => rw [he] at hd; exact ⟨hd, fun _ _ => rfl⟩
    | none =>
      rw [he] at hm hd
      dsimp only at hm hd ⊢
      split at hm
      · cases hm
      · rename_i hn
        simp only [modeRefs, List.any_append, Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
        obtain ⟨h1, h2, h3⟩ := hn
        have hmo : (u.ctx c).mode = .legacy := by
          rw [hd, h1, h2]; rfl
        refine ⟨hmo, fun r hr => ?_⟩
        have := List.any_eq_false.mp h3 r hr
        rw [Bool.not_eq_true] at this
        have h4 : r.isFreeRune (u.ctx c).syn (u.ctx c).st (u.ctx c).c = false := this
        rw [hmo, h4]; rfl
  rw [reportedAt_mem u c sp hw]
  rintro (h | ⟨r, hr, h, _⟩)
  · exact hbase _ (by unfold Ctx.runes; rw [hmodes.1]; rfl) h
  · refine hbase _ ?_ h
    unfold Ctx.runes Ctx.withRef
    rw [show ({ (u.ctx c) with refs := (u.ctx c).refs ++ [r], mode := (u.ctx c).modeWith r } :
      Ctx).mode = (u.ctx c).modeWith r from rfl, hmodes.2 r hr]
    rfl

/-- **Imports from `svelte/internal` in legacy mode** (source.import.internal-legacy): no `import`
    declaration is an error for its module specifier in a component in legacy mode. -/
theorem internal_legacy (u : UInput) (c : Component)
    (hm : componentMode (uSyn u.groups u.syntax) (uSt u.groups u.syntax u.static)
      (CheckOptions.ofCompile u.compileOptions) c = .legacy) (sp : Span) :
    ¬ ReportedAt u c .import_svelte_internal_forbidden sp :=
  legacy_not_reported u c sp rfl rfl hm

end SvelteStatic.Pkg01SourceText03
