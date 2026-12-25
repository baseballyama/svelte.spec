/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: the exports that are accepted, in the check that
  the executable runs (source.export.reexport-not-local, source.export.instance-reexport,
  source.export.instance-var), and the visibility of the bindings of the two scripts
  (source.module-script.scope).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03Snippet
import SvelteStatic.Pkg01SourceText03Module

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Unified

/-! ## Re-exports and `export var` -/

/-- **Re-exports are accepted and refer to the other module** (source.export.reexport-not-local,
    source.export.instance-reexport): the full check of a component gives the same diagnostics as
    that of the component in which every export declaration with a `from` clause that does not
    export the name `default` (`export { x } from`, `export * from`, `export * as n from`), in either
    script, is an ordinary statement. So no name in such a declaration is looked up among the
    bindings of the scripts, whatever they are, and the declaration is no reason for an error or a
    warning, in both modes. -/
theorem reexport_accepted (u : UInput) (c : Component) :
    checkUnifiedFull u (strip false c) = checkUnifiedFull u c :=
  full_strip false u c (fun h => by cases h) (.inl rfl)

/-- source.export.reexport-not-local, stated on one specifier: an export specifier with a `from`
    clause gets none of the codes that the export specifiers of the module script without a `from`
    clause get, whatever its local name names. The hypothesis says that its span is that of no
    other declaration or specifier (one token is one occurrence, sec-annex-d-core). -/
theorem reexport_not_local (u : UInput) (c : Component) (hm : modeOf u c = .runes)
    (s : ExportSpecifier) (h1 : ∀ s', ModuleSpecifier c s' → s'.span ≠ s.span)
    (h2 : ∀ b, ExportedVariable c b → b.span ≠ s.span) :
    ¬ ReportedAt u c .derived_invalid_export s.span ∧
      ¬ ReportedAt u c .state_invalid_export s.span ∧
      ¬ ReportedAt u c .export_undefined s.span ∧
      ¬ ReportedAt u c .snippet_invalid_export s.span := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases (derived_iff u c _ hm).mp h with ⟨b, h3, _, h4⟩ | ⟨s', _, h3, _, _, h4⟩
    · exact h2 b h3 h4
    · exact h1 s' h3 h4
  · rcases (state_iff u c _ hm).mp h with ⟨b, h3, _, _, h4⟩ | ⟨s', _, h3, _, _, _, h4⟩
    · exact h2 b h3 h4
    · exact h1 s' h3 h4
  · obtain ⟨s', h3, h4, _⟩ := (undefined_iff u c _).mp h
    exact h1 s' h3 h4
  · obtain ⟨s', h3, h4, _⟩ := (snippet_iff u c _).mp h
    exact h1 s' h3 h4

/-- **`export var` in runes mode is accepted** (source.export.instance-var): in runes mode, the full
    check of a component gives the same diagnostics as that of the component in which every
    `export var` declaration is a `var` declaration (and every re-export an ordinary statement), if
    no exported `var` binding is a derived or a reassigned state variable (those are errors for
    every exported variable declaration, source.export.derived and
    source.export.state-reassigned). -/
theorem export_var_accepted (u : UInput) (c : Component) (hm : modeOf u c = .runes)
    (h : ∀ b, ExportedVariable c b → b.form = .var_ → IsDerived (u.ctx c) b = false ∧
      (IsState (u.ctx c) b = true → (u.ctx c).reassigned b = false)) :
    checkUnifiedFull u (strip true c) = checkUnifiedFull u c := by
  refine full_strip true u c (fun _ b hb hf => ?_) (.inr hm)
  unfold Barred
  by_cases hr : bindingRune (u.ctx c).syn (u.ctx c).c b = none
  · have hd : IsDerived (u.ctx c) b = false := by
      rw [← Bool.not_eq_true]; exact fun h => (derived_rune h).1 hr
    have hs : IsState (u.ctx c) b = false := by
      rw [← Bool.not_eq_true]; exact fun h => (state_rune h).1 hr
    rw [hd, hs]; rfl
  · obtain ⟨h1, h2⟩ := h b ((mem_exportedDecls hr).mp hb) hf
    rw [h1]
    cases hs : IsState (u.ctx c) b with
    | false => rfl
    | true => rw [h2 hs]; rfl

/-! ## The scopes of the scripts -/

section Scope
open SvelteStatic.Pkg03Scoping01
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- **The scope of the module script** (source.module-script.scope). (1) A top-level declaration `b`
    of the module script is in the module scope, and a reference to its name resolves to a binding
    `b'` of the module scope with this name, which is `b` itself if the module scope declares the name
    once (ECMA-262 allows a second declaration only with `var` and for functions): in the module
    script; in the instance script, if neither the instance script nor a snippet at the top level of
    the template declares the name; and in the template, wherever no scope between the reference and
    the module scope declares the name. (2) A reference in the module script resolves
    to no binding of the instance scope: what it can resolve to is a declaration of the module
    script, an import declaration of the instance script, or a module-visible snippet. (3) The
    name of an import declaration of the instance script resolves in the same way in the module
    script. -/
theorem module_script_scope :
    (∀ b, (∃ it ∈ itemsOf (moduleScript c), ItemDeclares .module it b ∧ b.form ≠ .typeImport) →
      ∃ b' ∈ (moduleFrame c).bindings, b'.name = b.name ∧
        ((∀ x ∈ (moduleFrame c).bindings, x.name = b.name → x = b) → b' = b) ∧
        (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = b.name →
          r.binding = some b') ∧
        ((topSnippetFrame c).lookup b.name = none → (instanceFrame st c).lookup b.name = none →
          ∀ r ∈ refOccs syn st c, r.occ.place = .instanceScript → r.name = b.name →
            r.binding = some b') ∧
        ((instanceFrame st c).lookup b.name = none → ∀ G, InTemplate st c G → ∀ env sp,
          RefAt syn st G env b.name sp →
          (∀ pre, env = pre ++ instanceScopeEnv st c → ∀ f ∈ pre, f.lookup b.name = none) →
          Reported syn st o c b.name sp (some b'))) ∧
    (∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript →
      (∀ b ∈ (instanceFrame st c).bindings, r.binding ≠ some b) ∧
      ∀ b, r.binding = some b →
        (∃ it ∈ itemsOf (moduleScript c), b ∈ itemBindings .module it ∧ b.form ≠ .typeImport) ∨
        (∃ it ∈ itemsOf (instanceScript c), b ∈ itemBindings .module it ∧ b.form = .import_) ∨
        (∃ s, Node.snippetBlock s ∈ c.fragment ∧ SnippetOk syn st c s ∧
          (moduleFrame c).lookup s.name.name = none ∧ s.name.name.startsWith "$" = false ∧
          b = binds .snippet .module s.name)) ∧
    (∀ b, (∃ it ∈ itemsOf (instanceScript c), ItemDeclares .module it b ∧ b.form = .import_) →
      ∃ b' ∈ (moduleFrame c).bindings, b'.name = b.name ∧
        ((∀ x ∈ (moduleFrame c).bindings, x.name = b.name → x = b) → b' = b) ∧
        ∀ r ∈ refOccs syn st c, r.occ.place = .moduleScript → r.name = b.name →
          r.binding = some b') := by
  refine ⟨fun b hb => ?_, fun r hr hp => ?_, fun b hb => ?_⟩
  · exact module_declaration_visible (syn := syn) (st := st) (o := o) (c := c) (.inl hb)
  · obtain ⟨h1, h2, _⟩ := instance_binding_not_in_module (syn := syn) (st := st) hr hp
    refine ⟨h2, fun b hb => ?_⟩
    rcases (h1 b hb).2 with h | h | ⟨s, h3, h4, h5⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨s, h3, (snippetExportable_iff _ _ _ _).mp h4, h5⟩)
  · obtain ⟨b', h0, h1, h2, h3, _⟩ :=
      module_declaration_visible (syn := syn) (st := st) (o := o) (c := c) (.inr hb)
    exact ⟨b', h0, h1, h2, h3⟩

end Scope

end SvelteStatic.Pkg01SourceText03
