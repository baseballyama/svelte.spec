/-
  Annex D.3 (SvelteStatic), package 01-source-text-03: exported snippets (source.export.snippet).

  `Exportable` states the condition of the requirement on the references of the snippets, with no
  recursion: every reference in the snippet, and in every snippet that it uses directly or through
  other snippets, names a binding of the module script, a global, something declared inside the
  snippet, or another snippet at the top level of the template. `snippetExportable_iff` proves
  that IsExportableSnippet (sec-isexportablesnippet, `isExportableSnippet`), which walks the snippets
  with a list of visited names, decides it. `snippet_iff` says exactly when
  `snippet_invalid_export` is reported, and `snippet_named_export` that an accepted export
  specifier makes the snippet a named export of the module of the component
  (`componentExports`).

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-imports-exports).
-/
import SvelteStatic.Pkg01SourceText03
import SvelteStatic.Pkg03Scoping01Scripts

namespace SvelteStatic.Pkg01SourceText03

open SvelteCore SvelteStatic SvelteStatic.Unified

/-! ## Exportable snippets -/

section Exportable
variable (refs : List RefOcc) (roots : List SnippetBlock)

/-- `r` is a reference inside the snippet block `s`: in its parameters or its body
    (sec-isexportablesnippet step 1). -/
def InSnippet (s : SnippetBlock) (r : RefOcc) : Prop := r ∈ refs ∧ s.span.contains r.ref.span = true

/-- A reference that names a global: it resolves to no binding, and it is neither a store
    subscription `$x` nor `$$props` or `$$restProps`, which belong to the component instance
    (source.export.snippet: "globals"). -/
def Global (r : RefOcc) : Prop :=
  r.binding = none ∧ (r.name.startsWith "$" && r.name != "$" && !r.name.startsWith "$$") = false ∧
    r.name ≠ "$$props" ∧ r.name ≠ "$$restProps"

/-- The snippet block `s` uses the snippet block `t` at the top level of the template: a reference
    inside `s` that is not to a binding of the module script nor to something declared inside `s`
    resolves to the name of `t`. -/
def Uses (s t : SnippetBlock) : Prop :=
  ∃ r b, InSnippet refs s r ∧ r.binding = some b ∧ b.scope ≠ .module ∧
    s.span.contains b.span = false ∧ b.form = .snippet ∧ b.scope = .template ∧
    roots.find? (·.name.name == b.name) = some t

/-- Every reference inside `s` is to a global, to a binding of the module script, to something
    declared inside `s`, or to a snippet at the top level of the template (source.export.snippet:
    "references only bindings of the module script and globals"). -/
def Allowed (s : SnippetBlock) : Prop :=
  ∀ r, InSnippet refs s r → Global r ∨ ∃ b, r.binding = some b ∧
    (b.scope = .module ∨ s.span.contains b.span = true ∨
      (b.form = .snippet ∧ b.scope = .template ∧
        (roots.find? (·.name.name == b.name)).isSome = true))

/-- `t` is `s` or a snippet that `s` uses, directly or through other snippets. -/
inductive Reaches : SnippetBlock → SnippetBlock → Prop
  | refl (s : SnippetBlock) : Reaches s s
  | step {s t v : SnippetBlock} : Uses refs roots s t → Reaches t v → Reaches s v

/-- **The condition of source.export.snippet**: `s` and every snippet that it uses, directly or
    through other snippets, reference only bindings of the module script, globals and what they
    declare themselves (and each other). -/
def Exportable (s : SnippetBlock) : Prop := ∀ t, Reaches refs roots s t → Allowed refs roots t

variable {refs roots}

/-- A path of uses through the snippets `l`. -/
inductive Path : SnippetBlock → List SnippetBlock → SnippetBlock → Prop
  | nil (s : SnippetBlock) : Path s [] s
  | cons {s t v : SnippetBlock} {l : List SnippetBlock} : Uses refs roots s t →
      Path t l v → Path s (t :: l) v

/-- The names on a path. -/
def names (l : List SnippetBlock) : List String := l.map (·.name.name)

theorem uses_find {s t : SnippetBlock} (h : Uses refs roots s t) :
    roots.find? (·.name.name == t.name.name) = some t := by
  obtain ⟨r, b, _, _, _, _, _, _, hf⟩ := h
  have := List.find?_some hf
  rw [beq_iff_eq] at this
  rw [this]; exact hf

theorem path_mem {s v : SnippetBlock} {l : List SnippetBlock}
    (h : Path (refs := refs) (roots := roots) s l v) :
    ∀ x ∈ l, roots.find? (·.name.name == x.name.name) = some x := by
  induction h with
  | nil => intro x hx; cases hx
  | cons hu _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact uses_find hu
    · exact ih x hx

/-- The part of a path after one of its snippets. -/
theorem path_suffix {s v : SnippetBlock} {l : List SnippetBlock}
    (h : Path (refs := refs) (roots := roots) s l v) :
    ∀ x ∈ l, ∃ l', Path (refs := refs) (roots := roots) x l' v ∧ (x :: l') <:+ l := by
  induction h with
  | nil => intro x hx; cases hx
  | @cons s t v l hu hp ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨l, hp, List.suffix_refl _⟩
    · obtain ⟨l', h1, h2⟩ := ih x hx
      exact ⟨l', h1, h2.trans (List.suffix_cons _ _)⟩

/-- A snippet that is reached is reached by a path without repeated names. -/
theorem reaches_simple {s v : SnippetBlock} (h : Reaches refs roots s v) :
    ∃ l, Path (refs := refs) (roots := roots) s l v ∧ (names l).Nodup := by
  induction h with
  | refl s => exact ⟨[], .nil s, List.nodup_nil⟩
  | @step s t v hu _ ih =>
    obtain ⟨l, hp, hn⟩ := ih
    by_cases hm : t.name.name ∈ names l
    · obtain ⟨x, hx, hxn⟩ := List.mem_map.mp hm
      have h1 := path_mem hp x hx
      rw [hxn, uses_find hu] at h1
      cases h1
      obtain ⟨l', h2, h3⟩ := path_suffix hp t hx
      exact ⟨t :: l', .cons hu h2, hn.sublist (h3.map _).sublist⟩
    · exact ⟨t :: l, .cons hu hp, List.nodup_cons.mpr ⟨hm, hn⟩⟩

theorem form_beq (a b : BindingForm) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

theorem scope_beq (a b : ScopeKind) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> decide

/-- One level of `isExportableSnippet`. -/
theorem exportable_succ (fuel : Nat) (V : List String) (s : SnippetBlock)
    (hV : ∀ n ∈ V, (roots.find? (·.name.name == n)).isSome = true) :
    isExportableSnippet refs roots (fuel + 1) V s = true ↔
      Allowed refs roots s ∧ ∀ t, Uses refs roots s t → t.name.name ∈ V ∨
        isExportableSnippet refs roots fuel (t.name.name :: V) t = true := by
  rw [isExportableSnippet, List.all_eq_true]
  have hin : ∀ r, r ∈ refs.filter (fun r => s.span.contains r.ref.span) ↔ InSnippet refs s r :=
    fun r => List.mem_filter
  constructor
  · intro h
    refine ⟨fun r hr => ?_, ?_⟩
    · have h := h r ((hin r).mpr hr)
      split at h
      · rename_i hb
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at h
        exact .inl ⟨hb, h.1.1, h.1.2, h.2⟩
      · rename_i b hb
        simp only [Bool.or_eq_true, Bool.and_eq_true, scope_beq, form_beq] at h
        refine .inr ⟨b, hb, ?_⟩
        rcases h with (h | h) | ⟨⟨h1, h2⟩, h⟩
        · exact .inl h
        · exact .inr (.inl h)
        · refine .inr (.inr ⟨h1, h2, ?_⟩)
          rcases h with h | h
          · exact hV _ (List.contains_iff_mem.mp h)
          · split at h
            · rename_i t ht; rw [ht]; rfl
            · cases h
    · rintro t ⟨r, b, hr, hb, h1, h2, h3, h4, h5⟩
      have h := h r ((hin r).mpr hr)
      have hn := List.find?_some h5
      rw [beq_iff_eq] at hn
      rw [hb] at h
      simp only [Bool.or_eq_true, Bool.and_eq_true, scope_beq, form_beq, h2, h3, h5,
        List.contains_iff_mem, true_and, Bool.false_eq_true, or_false] at h
      rw [hn]
      rcases h with h | h
      · exact absurd h h1
      · exact h.2
  · rintro ⟨h1, h2⟩ r hr
    have hr := (hin r).mp hr
    rcases h1 r hr with ⟨hb, h3, h4, h5⟩ | ⟨b, hb, h⟩
    · rw [hb]
      simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true']
      exact ⟨⟨h3, h4⟩, h5⟩
    · rw [hb]
      simp only [Bool.or_eq_true, Bool.and_eq_true, scope_beq, form_beq]
      by_cases h6 : b.scope = .module
      · exact .inl (.inl h6)
      by_cases h7 : s.span.contains b.span = true
      · exact .inl (.inr h7)
      rcases h with h | h | ⟨h8, h9, h10⟩
      · exact absurd h h6
      · exact absurd h h7
      · refine .inr ⟨⟨h8, h9⟩, ?_⟩
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h10
        have hn := List.find?_some ht
        rw [beq_iff_eq] at hn
        have := h2 t ⟨r, b, hr, hb, h6, by simpa using h7, h8, h9, ht⟩
        rw [hn] at this
        rw [ht, List.contains_iff_mem]
        exact this

theorem find_isSome {t : SnippetBlock} (h : roots.find? (·.name.name == t.name.name) = some t)
    {V : List String} (hV : ∀ n ∈ V, (roots.find? (·.name.name == n)).isSome = true) :
    ∀ n ∈ t.name.name :: V, (roots.find? (·.name.name == n)).isSome = true := by
  intro n hn
  rcases List.mem_cons.mp hn with rfl | hn
  · rw [h]; rfl
  · exact hV n hn

theorem exportable_path {s v : SnippetBlock} {l : List SnippetBlock}
    (h : Path (refs := refs) (roots := roots) s l v) :
    ∀ (fuel : Nat) (V : List String), (∀ n ∈ V, (roots.find? (·.name.name == n)).isSome = true) →
      (names l).Nodup → (∀ n ∈ names l, n ∉ V) →
      isExportableSnippet refs roots fuel V s = true → Allowed refs roots v := by
  induction h with
  | nil s =>
    intro fuel V hV _ _ he
    cases fuel with
    | zero => simp [isExportableSnippet] at he
    | succ fuel => exact ((exportable_succ fuel V s hV).mp he).1
  | @cons s t v l hu _ ih =>
    intro fuel V hV hn hd he
    cases fuel with
    | zero => simp [isExportableSnippet] at he
    | succ fuel =>
      have hn : t.name.name ∉ names l ∧ (names l).Nodup := List.nodup_cons.mp hn
      rcases ((exportable_succ fuel V s hV).mp he).2 t hu with h | h
      · exact absurd h (hd _ List.mem_cons_self)
      · refine ih fuel _ (find_isSome (uses_find hu) hV) hn.2 (fun n hm hc => ?_) h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hn.1 hm
        · exact hd n (List.mem_cons_of_mem _ hm) hc

theorem exportable_complete : ∀ (fuel : Nat) (V : List String) (s : SnippetBlock),
    (∀ n ∈ V, (roots.find? (·.name.name == n)).isSome = true) → V.Nodup →
      roots.length < fuel + V.length → Exportable refs roots s →
      isExportableSnippet refs roots fuel V s = true
  | 0, V, s, hV, hn, hl, _ => by
    have hs : ∀ n ∈ V, n ∈ names roots := by
      intro n hm
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hV n hm)
      have := List.find?_some ht
      rw [beq_iff_eq] at this
      exact List.mem_map.mpr ⟨t, List.mem_of_find?_eq_some ht, this⟩
    have := Graph.length_le_of_nodup hn hs
    unfold names at this
    rw [List.length_map] at this
    omega
  | fuel + 1, V, s, hV, hn, hl, he => by
    refine (exportable_succ fuel V s hV).mpr ⟨he s (.refl s), fun t hu => ?_⟩
    by_cases hm : t.name.name ∈ V
    · exact .inl hm
    · refine .inr (exportable_complete fuel _ t (find_isSome (uses_find hu) hV)
        (List.nodup_cons.mpr ⟨hm, hn⟩) (by simp only [List.length_cons]; omega) ?_)
      exact fun v hv => he v (.step hu hv)

/-- **IsExportableSnippet decides the condition of source.export.snippet** (sec-isexportablesnippet):
    the walk with a list of visited names, bounded by the number of top-level snippets, answers
    `true` exactly when the snippet is `Exportable`, for any references and any snippets, cyclic
    uses included. -/
theorem isExportable_iff (s : SnippetBlock) :
    isExportableSnippet refs roots (roots.length + 1) [] s = true ↔ Exportable refs roots s := by
  constructor
  · intro h t ht
    obtain ⟨l, hp, hn⟩ := reaches_simple ht
    exact exportable_path hp _ [] (fun _ h => by cases h) hn (fun _ _ h => by cases h) h
  · exact exportable_complete _ _ _ (fun _ h => by cases h) List.nodup_nil (by simp)

end Exportable

/-- The condition of source.export.snippet for a snippet block of the component: `Exportable` over
    the references of the template and the snippet blocks at the top level of the template. -/
def SnippetOk (syn : JsSyntax) (st : JsStatic) (c : Component) (t : SnippetBlock) : Prop :=
  Exportable (templateRefOccs syn st c) (rootSnippets c) t

theorem snippetExportable_iff (syn : JsSyntax) (st : JsStatic) (c : Component) (t : SnippetBlock) :
    snippetExportable syn st c t = true ↔ SnippetOk syn st c t := isExportable_iff t

theorem mem_rootSnippets (c : Component) (t : SnippetBlock) :
    t ∈ rootSnippets c ↔ Node.snippetBlock t ∈ c.fragment := by
  unfold rootSnippets
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨n, hn, h⟩
    cases n with
    | snippetBlock b => cases h; exact hn
    | _ => cases h
  · exact fun h => ⟨_, h, rfl⟩

/-- The names of the module-visible snippets (source.export.snippet): `n` is not the name of a
    declaration of the module scope, does not start with `$`, and is the name of a snippet at the
    top level of the template that is `Exportable`. -/
theorem moduleSnippet_names (x : Ctx) (n : String) :
    ModuleSnippet x n ↔ (moduleFrame x.c).lookup n = none ∧ n.startsWith "$" = false ∧
      ∃ t, Node.snippetBlock t ∈ x.c.fragment ∧ t.name.name = n ∧ SnippetOk x.syn x.st x.c t := by
  unfold ModuleSnippet moduleSnippetFrame
  constructor
  · rintro ⟨b, hb, hn⟩
    obtain ⟨t, ht, h⟩ := List.mem_filterMap.mp hb
    split at h
    · cases h
    · rename_i h1
      rw [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true] at h1
      split at h
      · rename_i h2
        cases h
        have hn : t.name.name = n := hn
        subst hn
        exact ⟨by simpa using h1.1, h1.2, t, (mem_rootSnippets _ _).mp ht, rfl,
          (snippetExportable_iff _ _ _ _).mp h2⟩
      · cases h
  · rintro ⟨h1, h2, t, ht, rfl, h3⟩
    refine ⟨{ name := t.name.name, span := t.name.span, form := .snippet, scope := .module },
      List.mem_filterMap.mpr ⟨t, (mem_rootSnippets _ _).mpr ht, ?_⟩, rfl⟩
    rw [h1, h2, (snippetExportable_iff _ _ _ _).mpr h3]
    rfl

/-- **Export specifiers that name a snippet** (source.export.snippet): `snippet_invalid_export` is
    reported exactly at an export specifier of the module script without a `from` clause whose
    local name is not declared in the module scope and is the name of a snippet of the template, if
    the name starts with `$` or no snippet with that name at the top level of the template is
    `Exportable` (references only bindings of the module script and globals, directly and through
    other snippets). -/
theorem snippet_iff (u : UInput) (c : Component) (sp : Span) :
    ReportedAt u c .snippet_invalid_export sp ↔ ∃ s, ModuleSpecifier c s ∧ s.span = sp ∧
      (moduleFrame c).lookup s.localName = none ∧ TemplateSnippet (u.ctx c) s.localName ∧
      (s.localName.startsWith "$" = true ∨
        ∀ t, Node.snippetBlock t ∈ c.fragment → t.name.name = s.localName →
          ¬ SnippetOk (u.ctx c).syn (u.ctx c).st c t) := by
  rw [reportedAt_iff u c sp rfl (by decide) (.inl rfl)]
  constructor
  · intro h
    cases h with
    | snippet s h1 h2 h3 h4 =>
      refine ⟨s, h1, rfl, h2, h3, ?_⟩
      rw [moduleSnippet_names] at h4
      by_cases hd : s.localName.startsWith "$" = true
      · exact .inl hd
      · rw [Bool.not_eq_true] at hd
        exact .inr (fun t ht hn hok => h4 ⟨h2, hd, t, ht, hn, hok⟩)
  · rintro ⟨s, h1, rfl, h2, h3, h4⟩
    refine .snippet s h1 h2 h3 ?_
    rw [moduleSnippet_names]
    rintro ⟨_, h5, t, h6, h7, h8⟩
    rcases h4 with h4 | h4
    · rw [h5] at h4; cases h4
    · exact h4 t h6 h7 h8

/-! ## The named exports of the module of a component -/

/-- What a named export of the module of a component is (sec-component-module-exports, ECMA-262
    ExportEntry Records): a binding of the module scope, a local name that names no binding, an
    export of another module, or the namespace of another module. -/
inductive ExportTarget where
  | binding (b : Binding)
  | unresolved (n : String)
  | reexport (source : String) (n : String)
  | «namespace» (source : String)

/-- The named exports of the module of a component, each with what it is
    (sec-component-module-exports): the exports of the export declarations of the module script, as
    in an ECMAScript module, where the local name of an export specifier is resolved in the module
    scope, which holds the module-visible snippets (source.export.snippet). `export * from` adds
    the names of the other module, which are not known here. -/
def componentExports (syn : JsSyntax) (st : JsStatic) (c : Component) :
    List (String × ExportTarget) :=
  (itemsOf (moduleScript c)).flatMap fun it => match it with
    | .variableDecl .. | .functionDecl .. | .classDecl .. =>
      ((itemBindings .module it).filter (·.exported)).map (fun b => (b.name, .binding b))
    | .exportNamed specs source _ => (specs.filter (!·.typeOnly)).map (fun s =>
        (s.exported, match source with
          | some src => .reexport src s.localName
          | none => match resolve (Pkg03Scoping01.moduleScope syn st c) s.localName with
            | some b => .binding b
            | none => .unresolved s.localName))
    | .exportAll src (some n) _ => [(n, .namespace src)]
    | _ => []

/-- **An exportable snippet is a named export of the module** (source.export.snippet: "MAY name a
    snippet ... the snippet is then a named export of the component's module"): for an export
    specifier of the module script without a `from` clause that names a snippet `t` at the top
    level of the template whose name does not start with `$` and that is `Exportable`, neither
    `snippet_invalid_export` nor `export_undefined` is reported at the specifier, and the module of
    the component has a named export with the exported name of the specifier, which is the binding
    of `t`. The two uniqueness hypotheses hold in a source text without duplicate declarations
    (scope.duplicate): one snippet has the name, and no other specifier stands at the same place. -/
theorem snippet_named_export (u : UInput) (c : Component) (s : ExportSpecifier)
    (hs : ModuleSpecifier c s) (t : SnippetBlock) (ht : Node.snippetBlock t ∈ c.fragment)
    (hn : t.name.name = s.localName) (hd : s.localName.startsWith "$" = false)
    (hm : (moduleFrame c).lookup s.localName = none)
    (hok : SnippetOk (u.ctx c).syn (u.ctx c).st c t)
    (h1 : ∀ t', Node.snippetBlock t' ∈ c.fragment → t'.name.name = t.name.name → t' = t)
    (h2 : ∀ s', ModuleSpecifier c s' → s'.span = s.span → s' = s) :
    ¬ ReportedAt u c .snippet_invalid_export s.span ∧ ¬ ReportedAt u c .export_undefined s.span ∧
      (s.exported, .binding (Pkg03Scoping01.binds .snippet .module t.name)) ∈
        componentExports (u.ctx c).syn (u.ctx c).st c := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨s', h3, h4, _, _, h5⟩ := (snippet_iff u c _).mp h
    cases h2 s' h3 h4
    rcases h5 with h5 | h5
    · rw [hd] at h5; cases h5
    · exact h5 t ht hn hok
  · intro h
    obtain ⟨s', h3, h4, _, _, h5⟩ := (undefined_iff u c _).mp h
    cases h2 s' h3 h4
    exact h5 ⟨_, List.mem_cons_self, t, ht, hn⟩
  · obtain ⟨specs, code, h3, h4, h5⟩ := hs
    refine List.mem_flatMap.mpr ⟨_, h3, List.mem_map.mpr
      ⟨s, List.mem_filter.mpr ⟨h4, by simp [h5]⟩, ?_⟩⟩
    have hl : (moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c).lookup s.localName =
        some (Pkg03Scoping01.binds .snippet .module t.name) := by
      cases hf : (moduleSnippetFrame (u.ctx c).syn (u.ctx c).st c).lookup s.localName with
      | none =>
        obtain ⟨b, hb, hbn⟩ := (moduleSnippet_names (u.ctx c) s.localName).mpr
          ⟨hm, hd, t, ht, hn, hok⟩
        have := List.find?_eq_none.mp hf b hb
        rw [hbn] at this
        simp at this
      | some b =>
        have hbn := List.find?_some hf
        have hb := List.mem_of_find?_eq_some hf
        unfold moduleSnippetFrame at hb
        obtain ⟨t', ht', h⟩ := List.mem_filterMap.mp hb
        split at h
        · cases h
        · split at h
          · cases h
            rw [beq_iff_eq] at hbn
            have : t' = t := h1 t' ((mem_rootSnippets _ _).mp ht') (by rw [hn]; exact hbn)
            rw [this]; rfl
          · cases h
    simp only [Pkg03Scoping01.moduleScope, resolve, hm, hl]

end SvelteStatic.Pkg01SourceText03
