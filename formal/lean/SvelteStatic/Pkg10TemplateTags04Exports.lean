/-
  Annex D.3 (SvelteStatic), package 10-template-tags-04: exported snippets (snippet.export.valid,
  snippet.export.invalid, snippet.export.module-visible), on `snippetExportable`
  (IsExportableSnippet, sec-isexportablesnippet) and on the full check `checkUnifiedFull`
  (`ReportedAt`), which the subcommand `template-names` evaluates.

  `Pkg01SourceText03.snippetExportable_iff` proves that IsExportableSnippet, which walks the
  snippets with a list of visited names, is a statement about reachability: every reference in the
  snippet, and in every snippet that it uses directly or through others, is to a binding of the
  module scope, to a global, to something declared inside the snippet, or to another snippet of the
  root fragment. `not_exportable` gives the conditions of snippet.export.invalid from it.

  The value of the export at run time is in SvelteRender/Pkg10TemplateTags04.lean.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03Snippet
import SvelteStatic.Pkg10TemplateTags04

namespace SvelteStatic.Pkg10TemplateTags04

open SvelteCore SvelteStatic.Unified SvelteStatic.Pkg01SourceText03
open SvelteStatic.Pkg03Scoping01 (Accepted binds moduleScope script_references module_snippet_visible)

/-- In a component without `declaration_duplicate`, a snippet block at the top level of the root
    fragment is the only one with its name (scope.duplicate). -/
theorem unique_snippet {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hacc : Accepted syn st o c) {s t : SnippetBlock} (hs : Node.snippetBlock s ∈ c.fragment)
    (ht : Node.snippetBlock t ∈ c.fragment) (hn : t.name.name = s.name.name) : t = s := by
  obtain ⟨p, q, hl⟩ := List.append_of_mem hs
  have hroot := Pkg03Scoping01.inTemplate_root st c
  rw [hl] at ht
  rcases List.mem_append.mp ht with h | h
  · obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem h
    exact (hacc _ (same_name_duplicate hroot (l₁ := p₁) (l₂ := p₂) (l₃ := q)
      (by simpa [Pkg03Scoping01.rootScoped] using hl) hn)).elim
  · rcases List.mem_cons.mp h with h | h
    · exact Node.snippetBlock.inj h
    · obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem h
      exact (hacc _ (same_name_duplicate hroot (l₁ := p) (l₂ := q₁) (l₃ := q₂)
        (by simpa [Pkg03Scoping01.rootScoped] using hl) hn.symm)).elim

/-! ## Early errors -/

section Errors
variable {syn : JsSyntax} {st : JsStatic} {c : Component}

/-- **[snippet.export.invalid]**, the conditions of the examples: IsExportableSnippet(`t`) is false
    if a reference in the parameters or the body of `t`

    1. resolves to a binding that is not of the module scope, is not declared inside `t` and is not a
       snippet: a declaration of the instance script, a declaration tag or a const tag of the
       root fragment;
    2. is a dollar reference (a store subscription), or `$$props` or `$$restProps`, that no scope of
       the component declares (sec-isexportablesnippet step 3.c); or
    3. resolves to a snippet block `t'` of the root fragment for which IsExportableSnippet is
       false. -/
theorem not_exportable {t : SnippetBlock}
    (h : (∃ r b, InSnippet (templateRefOccs syn st c) t r ∧ r.binding = some b ∧
        b.scope ≠ .module ∧ t.span.contains b.span = false ∧ b.form ≠ .snippet) ∨
      (∃ r, InSnippet (templateRefOccs syn st c) t r ∧ r.binding = none ∧ ¬ Global r) ∨
      (∃ t', Uses (templateRefOccs syn st c) (rootSnippets c) t t' ∧
        snippetExportable syn st c t' = false)) :
    snippetExportable syn st c t = false := by
  rw [← Bool.not_eq_true]
  intro hx
  have hok := (snippetExportable_iff syn st c t).mp hx
  rcases h with ⟨r, b, hr, hb, h1, h2, h3⟩ | ⟨r, hr, hb, hg⟩ | ⟨t', hu, ht'⟩
  · rcases hok t (.refl t) r hr with hg | ⟨b', hb', h4⟩
    · rw [hg.1] at hb; cases hb
    · rw [hb] at hb'; cases hb'
      rcases h4 with h4 | h4 | ⟨h4, _⟩
      · exact h1 h4
      · rw [h2] at h4; cases h4
      · exact h3 h4
  · rcases hok t (.refl t) r hr with hg' | ⟨b', hb', _⟩
    · exact hg hg'
    · rw [hb] at hb'; cases hb'
  · have : snippetExportable syn st c t' = true :=
      (snippetExportable_iff syn st c t').mpr (fun v hv => hok v (.step hu hv))
    rw [ht'] at this; cases this

/-- **[snippet.export.invalid]** `snippet_invalid_export` is reported at `sp` exactly when an export
    specifier of the module script without a `from` clause at `sp` names a snippet block of the
    template (its name is not declared by the module script or an import, and a fragment at any
    depth has a snippet block of this name) and no snippet block at the top level of the root
    fragment with this name, not starting with `$` (source.export.snippet), has
    IsExportableSnippet. So a snippet block that is not at the top level of the root fragment is
    rejected, and one for which `not_exportable` holds. -/
theorem export_invalid_iff (u : UInput) (c : Component) (sp : Span) :
    ReportedAt u c .snippet_invalid_export sp ↔ ∃ s, ModuleSpecifier c s ∧ s.span = sp ∧
      (moduleFrame c).lookup s.localName = none ∧ TemplateSnippet (u.ctx c) s.localName ∧
      ¬ ∃ t, Node.snippetBlock t ∈ c.fragment ∧ t.name.name = s.localName ∧
        s.localName.startsWith "$" = false ∧
        snippetExportable (u.ctx c).syn (u.ctx c).st c t = true := by
  rw [snippet_iff]
  refine exists_congr fun s => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro h ⟨t, h1, h2, h3, h4⟩
    rcases h with h | h
    · rw [h3] at h; cases h
    · exact h t h1 h2 ((snippetExportable_iff _ _ _ _).mp h4)
  · intro h
    by_cases hd : s.localName.startsWith "$" = true
    · exact .inl hd
    · exact .inr (fun t h1 h2 h3 => h ⟨t, h1, h2, by simpa using hd,
        (snippetExportable_iff _ _ _ _).mpr h3⟩)

/-- **[snippet.export.valid]** For an export specifier `s` of the module script (without a `from`
    clause) that names the snippet block `t` at the top level of the root fragment, when
    IsExportableSnippet(`t`) is true: neither `snippet_invalid_export` nor `export_undefined` is
    reported at the specifier; and among the named exports of the module of the component
    (`componentExports`, sec-component-module-exports) the exported name of the specifier has the
    binding of `t`, and nothing else has this name. (The hypotheses on the name are those of
    source.export.snippet and scope.top-level-snippet-shadows-module; that the component
    has no `declaration_duplicate` gives that one snippet block has the name; that no other specifier stands at the same place holds for a
    source text, and that the exported names are distinct is an early error of ECMA-262.) -/
theorem export_valid (u : UInput) (c : Component) {s : ExportSpecifier}
    (hs : ModuleSpecifier c s) {t : SnippetBlock} (ht : Node.snippetBlock t ∈ c.fragment)
    (hn : t.name.name = s.localName) (hd : s.localName.startsWith "$" = false)
    (hm : (moduleFrame c).lookup s.localName = none)
    (hx : snippetExportable (u.ctx c).syn (u.ctx c).st c t = true)
    {o : CheckOptions} (hacc : Accepted (u.ctx c).syn (u.ctx c).st o c)
    (h2 : ∀ s', ModuleSpecifier c s' → s'.span = s.span → s' = s)
    (h3 : ((componentExports (u.ctx c).syn (u.ctx c).st c).map (·.1)).Nodup) :
    ¬ ReportedAt u c .snippet_invalid_export s.span ∧ ¬ ReportedAt u c .export_undefined s.span ∧
      ∀ e, (s.exported, e) ∈ componentExports (u.ctx c).syn (u.ctx c).st c ↔
        e = .binding (binds .snippet .module t.name) := by
  obtain ⟨h4, h5, h6⟩ := snippet_named_export u c s hs t ht hn hd hm
    ((snippetExportable_iff _ _ _ _).mp hx)
    (fun _ ht' hn' => unique_snippet hacc ht ht' hn') h2
  refine ⟨h4, h5, fun e => ⟨fun he => ?_, fun he => he ▸ h6⟩⟩
  have key : ∀ (l : List (String × ExportTarget)), (l.map (·.1)).Nodup → ∀ a b b',
      (a, b) ∈ l → (a, b') ∈ l → b = b' := by
    intro l
    induction l with
    | nil => intro _ _ _ _ h; cases h
    | cons x l ih =>
      intro hnd a b b' h h'
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
      rcases List.mem_cons.mp h with rfl | g
      · rcases List.mem_cons.mp h' with g' | g'
        · exact (Prod.mk.inj g').2.symm
        · exact (hnd.1 _ g' rfl).elim
      · rcases List.mem_cons.mp h' with rfl | g'
        · exact (hnd.1 _ g rfl).elim
        · exact ih hnd.2 a b b' g g'
  exact key _ h3 _ _ _ he h6

end Errors

/-! ## The module scope (snippet.export.module-visible) -/

section Module
variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

/-- The component without the snippet blocks named `n` at the top level of the root fragment
    (snippet.export.module-visible: "as it would if the snippet block did not exist"). -/
def withoutSnippet (c : Component) (n : String) : Component :=
  { c with fragment := c.fragment.filter (fun
      | .snippetBlock t => t.name.name != n
      | _ => true) }

theorem moduleSnippet_lookup {n : String} {b : Binding}
    (h : (moduleSnippetFrame syn st c).lookup n = some b) :
    (moduleFrame c).lookup n = none ∧ ∃ t, Node.snippetBlock t ∈ c.fragment ∧ t.name.name = n ∧
      n.startsWith "$" = false ∧ snippetExportable syn st c t = true ∧
      b = binds .snippet .module t.name := by
  have hn := List.find?_some h
  have hb := List.mem_of_find?_eq_some h
  unfold moduleSnippetFrame at hb
  obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hb
  split at h
  · cases h
  · rename_i h1
    split at h
    · rename_i h2
      cases h
      rw [beq_iff_eq] at hn
      subst hn
      obtain ⟨h3, h4⟩ := (Pkg03Scoping01.visible_iff c _).mp h1
      exact ⟨h3, t, (mem_rootSnippets _ _).mp ht, rfl, h4, h2, rfl⟩
    · cases h

/-- **[snippet.export.module-visible]** What a reference `r` of the module script resolves to, in a
    component without `declaration_duplicate`:

    1. the declaration of the module script, or the import of either script, that has its name
       (sec-scope-tree item 1, scope.top-level-snippet-shadows-module);
    2. if there is none, the snippet block `s` at the top level of the root fragment with the name,
       when IsExportableSnippet(`s`) is true and the name does not start with `$`: not only in an
       export specifier, but in every statement of the module script;
    3. nothing (a global) when there is no such snippet block either, whatever other snippet blocks
       the template has.

    And for every snippet block `s` of the root fragment whose name starts with `$` or for which
    IsExportableSnippet is false, a reference of its name resolves as in the component without
    it. -/
theorem module_visible (hacc : Accepted syn st o c) {r : RefOcc} (hr : r ∈ refOccs syn st c)
    (hp : r.occ.place = .moduleScript) :
    (∀ b, (moduleFrame c).lookup r.name = some b → r.binding = some b) ∧
    ((moduleFrame c).lookup r.name = none → ∀ s, Node.snippetBlock s ∈ c.fragment →
      s.name.name = r.name → s.name.name.startsWith "$" = false →
      snippetExportable syn st c s = true → r.binding = some (binds .snippet .module s.name)) ∧
    ((moduleFrame c).lookup r.name = none → (∀ s, Node.snippetBlock s ∈ c.fragment →
      s.name.name = r.name → s.name.name.startsWith "$" = true ∨
        snippetExportable syn st c s = false) → r.binding = none) ∧
    (∀ s, Node.snippetBlock s ∈ c.fragment → s.name.name = r.name →
      (s.name.name.startsWith "$" = true ∨ snippetExportable syn st c s = false) →
      r.binding = resolve (moduleScope syn st (withoutSnippet c s.name.name)) r.name) := by
  obtain ⟨it, _, _, hocc⟩ := (script_references r).1.mp ⟨hr, hp⟩
  have henv : r.binding = resolve (moduleScope syn st c) r.name := by
    unfold RefOcc.binding; rw [hocc]; rfl
  have hnone : (moduleFrame c).lookup r.name = none → (∀ s, Node.snippetBlock s ∈ c.fragment →
      s.name.name = r.name → s.name.name.startsWith "$" = true ∨
        snippetExportable syn st c s = false) → r.binding = none := by
    intro h1 h2
    rw [henv]
    simp only [moduleScope, resolve, h1]
    cases hl : (moduleSnippetFrame syn st c).lookup r.name with
    | none => rfl
    | some b =>
      obtain ⟨_, t, ht, htn, hd, hx, _⟩ := moduleSnippet_lookup hl
      rcases h2 t ht htn with h | h
      · rw [htn, hd] at h; cases h
      · rw [hx] at h; cases h
  refine ⟨fun b hb => ?_, fun h1 s hs hn hd hx => ?_, hnone, fun s hs hn hx => ?_⟩
  · rw [henv]; simp only [moduleScope, resolve, hb]
  · exact (module_snippet_visible hacc hs hx (hn ▸ h1) hd).1 r hr hp hn.symm
  · have hm : moduleFrame (withoutSnippet c s.name.name) = moduleFrame c := rfl
    cases h1 : (moduleFrame c).lookup r.name with
    | some b =>
      rw [henv]; simp only [moduleScope, resolve, hm, h1]
    | none =>
      rw [hnone h1 (fun s' hs' hn' => ?_)]
      · simp only [moduleScope, resolve, hm, h1]
        cases hl : (moduleSnippetFrame syn st (withoutSnippet c s.name.name)).lookup r.name with
        | none => rfl
        | some b =>
          obtain ⟨_, t, ht, htn, _⟩ := moduleSnippet_lookup hl
          have := (List.mem_filter.mp ht).2
          simp only [htn, hn, bne_self_eq_false, Bool.false_eq_true] at this
      · -- one snippet block has the name (scope.duplicate)
        exact unique_snippet hacc hs hs' (hn'.trans hn.symm) ▸ hx

end Module

end SvelteStatic.Pkg10TemplateTags04
