/-
  Annex D.3 (SvelteStatic), package 03-scoping-01: `declaration_duplicate` in `check` for the
  scopes of the template (scope.snippet, scope.top-level-snippet-dollar,
  scope.top-level-snippet-shadows-module; scope.duplicate and scope.top-level-namespace are the
  rules that these requirements refer to).

  `Accepted syn st o c` says that `check` does not report `declaration_duplicate`. In an accepted
  component the bindings of one template scope have distinct names (`accepted_lookup`), so that a
  declared name is found by ResolveBinding whatever the order of the declarations is.
-/
import SvelteStatic.Pkg03Scoping01Tree
import SvelteStatic.RuleTheorems

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore

/-- `check` does not report `declaration_duplicate` (scope.duplicate): the hypothesis under which
    a scope declares a name at most once. -/
def Accepted (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Prop :=
  ∀ sp, diag .declaration_duplicate sp ∉ check syn st o c

theorem check_of_checkDuplicates {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {sp : Span}
    (h : diag .declaration_duplicate sp ∈ (mkCtx syn st o c).checkDuplicates) :
    diag .declaration_duplicate sp ∈ check syn st o c := by
  unfold check
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, by
    rw [suppressed_error _ _ rfl]; rfl⟩
  simp only [Ctx.base, List.mem_append, h, true_or]

theorem check_of_checkDollarSnippets {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {sp : Span}
    (h : diag .declaration_duplicate sp ∈ (mkCtx syn st o c).checkDollarSnippets) :
    diag .declaration_duplicate sp ∈ check syn st o c := by
  unfold check
  refine List.mem_filter.mpr ⟨List.mem_append_left _ ?_, by
    rw [suppressed_error _ _ rfl]; rfl⟩
  simp only [Ctx.base, List.mem_append, h, true_or, or_true]

/-- The relation of scope.duplicate: the same name in the same scope, and neither is declared by
    `var`. -/
def dupRel (a b : Binding) : Bool :=
  a.name == b.name && a.scope == b.scope && a.form != .var_ && b.form != .var_

theorem frameDuplicates_go (seen l : List Binding) :
    Ctx.frameDuplicates.go seen l = Ctx.laterDups dupRel seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons b bs ih => simp only [Ctx.frameDuplicates.go, Ctx.laterDups, ih, dupRel]; rfl

/-- The duplicates of one scope (scope.duplicate): a binding is reported exactly when an earlier
    binding of the scope has the same name and neither is declared by `var`. -/
theorem mem_frameDuplicates (fr : Frame) (b : Binding) :
    b ∈ Ctx.frameDuplicates fr ↔ ∃ l₁ l₂, fr.bindings = l₁ ++ b :: l₂ ∧ ∃ a ∈ l₁,
      a.name = b.name ∧ a.scope = b.scope ∧ a.form ≠ .var_ ∧ b.form ≠ .var_ := by
  unfold Ctx.frameDuplicates
  rw [frameDuplicates_go, mem_laterDups]
  simp [dupRel, and_assoc]

/-- The form of a binding of a template scope is not `var`, and the scope that it records is a
    template scope (sec-template-declarations). -/
def TemplateBinding (b : Binding) : Prop :=
  b.form ≠ .var_ ∧ b.scope ≠ .module ∧ b.scope ≠ .instance

theorem declares_template {st : JsStatic} {k : ScopeKind} (hk : k ≠ .module ∧ k ≠ .instance)
    {n : Node} {b : Binding} (h : Declares st k n b) : TemplateBinding b := by
  cases h with
  | snippet => exact ⟨by simp [binds], hk⟩
  | constTag => exact ⟨by simp [binds], hk⟩
  | declaration t => exact ⟨by simp only [binds]; split <;> simp, hk⟩

theorem letBindings_template {st : JsStatic} {k : ScopeKind} (hk : k ≠ .module ∧ k ≠ .instance)
    {items : List AttrItem} {b : Binding} (h : b ∈ letBindings st k items) : TemplateBinding b := by
  unfold letBindings at h
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
  cases a with
  | directive d =>
    simp only at h
    split at h
    · split at h
      · obtain ⟨i, _, rfl⟩ := mem_identBindings.mp h
        exact ⟨by simp [binds], hk⟩
      · simp only [List.mem_singleton] at h; subst h; exact ⟨by simp, hk⟩
    · cases h
  | _ => cases h

theorem opens_template {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) : ∀ b ∈ fr.bindings, TemplateBinding b := by
  intro b hb
  cases h
  all_goals first
    | (rcases (plain_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
       · cases hb
       · exact declares_template (by simp) hb)
    | (rcases (content_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
       · exact letBindings_template (by split <;> simp) hb
       · exact declares_template (by simp) hb)
    | (rcases (each_scope_contents ..).mp hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · simp [TemplateBinding, binds]
       · exact declares_template (by simp) hb)
    | (rcases (snippet_scope_contents ..).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · exact declares_template (by simp) hb)
    | (rcases (await_scope_contents ..).mp hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · exact declares_template (by simp) hb)

/-- The own scope of a fragment of the template holds template bindings only. -/
theorem inTemplate_template {st : JsStatic} {c : Component} {F : Scoped} (h : InTemplate st c F)
    {fr : Frame} {env : Env} (he : F.env = fr :: env) : ∀ b ∈ fr.bindings, TemplateBinding b := by
  revert fr env
  refine Below.snoc_ind (P := fun F => ∀ {fr env}, F.env = fr :: env →
    ∀ b ∈ fr.bindings, TemplateBinding b) ?_ ?_ h
  · intro fr env he b hb
    simp only [rootScoped, rootEnv, List.cons.injEq] at he
    rw [← he.1] at hb
    rcases (plain_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
    · cases hb
    · exact declares_template (by simp) hb
  · rintro G H _ _ ⟨n, _, fr', ns, ho, rfl⟩ fr env he
    simp only [List.cons.injEq] at he
    rw [← he.1]; exact opens_template ho

/-- **Two declarations of one name in one template scope are an early error** (scope.duplicate,
    scope.snippet, scope.each, scope.await): the later one is reported with
    `declaration_duplicate`. -/
theorem check_scope_duplicate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {env : Env} (he : F.env = fr :: env)
    {l₁ l₂ : List Binding} {a b : Binding} (hl : fr.bindings = l₁ ++ b :: l₂) (ha : a ∈ l₁)
    (hn : a.name = b.name) (hs : a.scope = b.scope) : diag .declaration_duplicate b.span ∈ check syn st o c := by
  have ht := inTemplate_template hF he
  have hd : b ∈ Ctx.frameDuplicates fr := (mem_frameDuplicates fr b).mpr
    ⟨l₁, l₂, hl, a, ha, hn, hs, (ht a (by rw [hl]; exact List.mem_append_left _ ha)).1,
      (ht b (by rw [hl]; simp)).1⟩
  obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
  refine check_of_checkDuplicates ?_
  unfold Ctx.checkDuplicates
  simp only [List.mem_append]
  refine .inl (.inl (.inl (.inl ?_)))
  have he' : v.env = fr :: env := he
  exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨b, by rw [he']; exact hd, rfl⟩⟩

theorem lookup_or_earlier {l : List Binding} {d : Binding} (hd : d ∈ l) :
    l.find? (fun b => b.name == d.name) = some d ∨
      ∃ l₁ l₂ a, l = l₁ ++ d :: l₂ ∧ a ∈ l₁ ∧ a.name = d.name := by
  induction l with
  | nil => cases hd
  | cons x l ih =>
    by_cases hx : x.name = d.name
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact .inl (by simp)
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem hd
        exact .inr ⟨x :: s, t, x, rfl, List.mem_cons_self, hx⟩
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd rfl hx
      · rcases ih hd with h | ⟨l₁, l₂, a, rfl, ha, hn⟩
        · exact .inl (by simp [hx, h])
        · exact .inr ⟨x :: l₁, l₂, a, rfl, List.mem_cons_of_mem _ ha, hn⟩

/-- The own scope of a fragment of the template (`TwoScopes`). -/
theorem inTemplate_scopes {st : JsStatic} {c : Component} {F : Scoped} (h : InTemplate st c F)
    {fr : Frame} {env : Env} (he : F.env = fr :: env) : TwoScopes fr := by
  revert fr env
  refine Below.snoc_ind (P := fun F => ∀ {fr env}, F.env = fr :: env → TwoScopes fr) ?_ ?_ h
  · intro fr env he
    simp only [rootScoped, rootEnv, List.cons.injEq] at he
    rw [← he.1]
    refine ⟨_, [], (List.append_nil _).symm, fun b hb => ?_, by simp, by simp [rootFrame, plainFrame]⟩
    rcases (plain_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
    · cases hb
    · exact declares_scope hb
  · rintro G H _ _ ⟨n, _, fr', ns, ho, rfl⟩ fr env he
    simp only [List.cons.injEq] at he
    rw [← he.1]; exact opens_scopes ho

/-- **In an accepted component, a scope of the template declares each name once**
    (scope.duplicate): the binding that the scope gives for the name of one of its declarations
    is that declaration. (The bindings of `let:` directives of an element that is not a component,
    `d.scope = .lets`, are in a scope around that of the content, which may shadow them.) -/
theorem accepted_lookup {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hacc : Accepted syn st o c) {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {env : Env}
    (he : F.env = fr :: env) {d : Binding} (hd : d ∈ fr.bindings) (hk : d.scope = fr.kind) :
    fr.lookup d.name = some d := by
  rcases lookup_or_earlier hd with h | ⟨l₁, l₂, a, hl, ha, hn⟩
  · exact h
  · exact absurd (check_scope_duplicate syn st o c hF he hl ha hn
      (((inTemplate_scopes hF he).before hl hk a ha).trans hk.symm)) (hacc _)

/-- **In an accepted component, a snippet block or declaration tag at the top level of the root
    fragment does not have the name of a declaration of the instance script**
    (scope.top-level-namespace). -/
theorem accepted_namespace {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hacc : Accepted syn st o c) {s : SnippetBlock} (hs : Node.snippetBlock s ∈ c.fragment) :
    (instanceFrame st c).lookup s.name.name = none := by
  cases h : (instanceFrame st c).lookup s.name.name with
  | none => rfl
  | some b =>
    refine absurd (check_of_checkDuplicates (syn := syn) (st := st) (o := o) (c := c)
      (sp := s.name.span) ?_) (hacc _)
    unfold Ctx.checkDuplicates
    simp only [List.mem_append]
    refine .inl (.inl (.inr ?_))
    refine List.mem_filterMap.mpr ⟨binds .snippet .template s.name, List.mem_filter.mpr
      ⟨(mem_fragDecls ..).mpr ⟨_, hs, .snippet s⟩, by simp [binds]⟩, ?_⟩
    have : (instanceFrame st c).bindings.any (fun x => x.name == s.name.name) = true :=
      List.any_eq_true.mpr ⟨b, List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
    simp only [mkCtx, binds, this, ↓reduceIte]

/-- **In an accepted component, an import of the instance script does not have the name of a
    declaration of the module script**, other than a type-only import
    (scope.duplicate, scope.import-hoisting). -/
theorem accepted_import {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    (hacc : Accepted syn st o c) {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript c))
    {d : Binding} (hd : d ∈ itemBindings .module it) (hi : d.form = .import_) :
    ∀ it' ∈ itemsOf (moduleScript c), ∀ b ∈ itemBindings .module it',
      b.form ≠ .typeImport → b.name ≠ d.name := by
  intro it' hit' b hb ht hn
  refine absurd (check_of_checkDuplicates (syn := syn) (st := st) (o := o) (c := c)
    (sp := d.span) ?_) (hacc _)
  unfold Ctx.checkDuplicates
  simp only [List.mem_append]
  refine .inl (.inl (.inl (.inr ?_)))
  refine List.mem_filterMap.mpr ⟨d, List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨it, hit, hd⟩, by rw [hi]; rfl⟩, ?_⟩
  have : ((itemsOf (moduleScript c)).flatMap (itemBindings .module)).any
      (fun x => x.name == d.name && x.form != .typeImport) = true := by
    refine List.any_eq_true.mpr ⟨b, List.mem_flatMap.mpr ⟨it', hit', hb⟩, ?_⟩
    rw [hn, beq_self_eq_true, Bool.true_and]
    revert ht
    cases b.form <;> intro ht <;> first | rfl | exact absurd rfl ht
  simp only [mkCtx, Ctx.modItems, this, ↓reduceIte]

end SvelteStatic.Pkg03Scoping01
