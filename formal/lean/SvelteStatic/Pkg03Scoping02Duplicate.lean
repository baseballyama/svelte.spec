/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: exactly which declarations `check` reports as
  duplicates (scope.duplicate, scope.top-level-namespace, scope.module-import-conflict), and that a
  declaration of the instance script may have the name of one of the module script
  (scope.instance-shadows-module).

  The conditions are stated on the structure of the component: the scopes of the template are those
  of `InTemplate` (Pkg03Scoping02Tree.lean: an inductive relation on the nodes, with the contents
  of each scope given by `each_scope_contents`, `snippet_scope_contents`, `await_scope_contents`,
  `plain_scope_contents`), the declarations of the scripts are those of their top-level statements,
  and the declarations inside function bodies are those of the syntax oracle (`checkEs_body_duplicate_iff`
  in Pkg03Scoping02Es.lean replaces the oracle by the scope analysis of the syntax trees).
-/
import SvelteStatic.Pkg03Scoping02Tree
import SvelteStatic.Pkg03Scoping02Clean

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore

/-! ## The conditions of the requirements -/

/-- Two declarations of one name in `l`, the later one at `sp` (scope.duplicate: "a scope receives
    two bindings with the same name"). The bindings of `let:` directives of an element that is not a
    component are in a scope of their own, around that of the content. -/
def Repeated (l : List Binding) (sp : Span) : Prop :=
  ∃ l₁ a l₂ b l₃, l = l₁ ++ a :: l₂ ++ b :: l₃ ∧ a.name = b.name ∧
    a.scope = b.scope ∧ b.span = sp

/-- A scope of the template declares a name twice, the second time at `sp` (scope.duplicate; the
    declarations of the template are never `var` declarations). -/
def TemplateDuplicate (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∃ F, InTemplate st c F ∧ ∃ fr env, F.env = fr :: env ∧ Repeated fr.bindings sp

/-- An import declaration of the instance script declares at `sp` a name that a top-level statement
    of the module script declares, other than by a type-only import (scope.duplicate,
    scope.import-hoisting: both are in the module scope; ts.erase.imports). -/
def ImportDuplicate (c : Component) (sp : Span) : Prop :=
  ∃ it ∈ itemsOf (instanceScript c), ∃ b ∈ itemBindings .module it, b.form = .import_ ∧
    b.span = sp ∧ ∃ it' ∈ itemsOf (moduleScript c), ∃ a ∈ itemBindings .module it',
      a.name = b.name ∧ a.form ≠ .typeImport

/-- The forms of the declarations of the root fragment that share the namespace of the instance
    script (scope.top-level-namespace): snippet blocks and declaration tags. -/
def SharesNamespace (f : BindingForm) : Prop := f = .snippet ∨ f = .declLet ∨ f = .declConst

/-- A snippet block or a declaration tag at the top level of the root fragment declares at `sp` a
    name that the instance scope declares (scope.top-level-namespace; `instance_scope_contents`
    gives the declarations of the instance scope: no import is one of them). -/
def NamespaceDuplicate (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∃ n ∈ c.fragment, ∃ d, Declares st .template n d ∧ SharesNamespace d.form ∧ d.span = sp ∧
    ∃ b ∈ (instanceFrame st c).bindings, b.name = d.name

/-- A scope inside a function body of a JavaScript fragment declares a name twice, neither time by
    `var`, the second time at `sp` (scope.duplicate: "two function declarations with the same name
    at the top level of one function body"). -/
def BodyDuplicate (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∃ f ∈ fragOccs st c, ∃ l₁ b l₂, syn.declarations f.js = l₁ ++ b :: l₂ ∧ b.span = sp ∧
    0 < b.depth ∧ b.form ≠ .var_ ∧ ∃ a ∈ l₁, a.name = b.name ∧ 0 < a.depth ∧ a.form ≠ .var_ ∧
      st.declScope a.span = st.declScope b.span

/-- A snippet block at the top level of the root fragment is named at `sp` like a store
    subscription of the scripts that ClassifyDollarReferences declares in the instance scope
    (scope.top-level-snippet-dollar, scope.top-level-namespace): the name is one of the store
    subscriptions, a reference in a script has it, and the classification reports no error. -/
def SubscriptionDuplicate (x : Ctx) (sp : Span) : Prop :=
  ∃ s, Node.snippetBlock s ∈ x.c.fragment ∧ s.name.span = sp ∧ s.name.name ∈ x.storeNames ∧
    (∃ r ∈ x.refs, r.name = s.name.name ∧ r.occ.place ≠ .template ∧
      r.isStoreSub x.syn x.st x.opts x.c = true) ∧
    ∀ d ∈ x.storeDiags s.name.name, d.severity ≠ .error

/-- A variable declaration at the top level of the instance script declares at `sp` a name that an
    import declaration of the module script declares (scope.module-import-conflict; not a type-only
    import, which ts.erase.imports removes). The name is in the text of the declaration, which it is
    not for the item of a `var` declaration hoisted out of a nested statement (sec-scope-tree
    item 4, sec-annex-d-static-javascript). -/
def ImportConflict (c : Component) (sp : Span) : Prop :=
  ∃ k ds exported js, TopLevelItem.variableDecl k ds exported js ∈ itemsOf (instanceScript c) ∧
    ∃ dc ∈ ds, ∃ i ∈ dc.names, i.span = sp ∧ js.span.contains i.span = true ∧
      ∃ it ∈ itemsOf (moduleScript c), ∃ a ∈ itemBindings .module it, a.form = .import_ ∧
        a.name = i.name

/-! ## The forms of template declarations -/

/-- The form of a binding of a template scope is not `var` (sec-template-declarations). -/
def TemplateBinding (b : Binding) : Prop := b.form ≠ .var_

theorem declares_template {st : JsStatic} {k : ScopeKind} {n : Node} {b : Binding}
    (h : Declares st k n b) : TemplateBinding b := by
  cases h with
  | snippet => simp [TemplateBinding, binds]
  | constTag => simp [TemplateBinding, binds]
  | declaration t => simp only [TemplateBinding, binds]; split <;> simp

theorem letBindings_template {st : JsStatic} {k : ScopeKind} {items : List AttrItem} {b : Binding}
    (h : b ∈ letBindings st k items) : TemplateBinding b := by
  unfold letBindings at h
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp h
  cases a with
  | directive d =>
    simp only at h
    split at h
    · split at h
      · obtain ⟨i, _, rfl⟩ := mem_identBindings.mp h
        simp [TemplateBinding, binds]
      · simp only [List.mem_singleton] at h; subst h; simp [TemplateBinding]
    · cases h
  | _ => cases h

theorem opens_template {st : JsStatic} {n : Node} {fr : Frame} {ns : List Node}
    (h : Opens st n fr ns) : ∀ b ∈ fr.bindings, TemplateBinding b := by
  intro b hb
  cases h
  all_goals first
    | (rcases (plain_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
       · cases hb
       · exact declares_template hb)
    | (rcases (content_scope_contents ..).mp hb with hb | ⟨_, _, hb⟩
       · exact letBindings_template hb
       · exact declares_template hb)
    | (rcases (each_scope_contents ..).mp hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · simp [TemplateBinding, binds]
       · exact declares_template hb)
    | (rcases (snippet_scope_contents ..).mp hb with ⟨_, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · exact declares_template hb)
    | (rcases (await_scope_contents ..).mp hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, hb⟩
       · simp [TemplateBinding, binds]
       · exact declares_template hb)

/-- The own scope of a fragment of the template holds no `var` declaration. -/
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
    · exact declares_template hb
  · rintro G H _ _ ⟨n, _, fr', ns, ho, rfl⟩ fr env he
    simp only [List.cons.injEq] at he
    rw [← he.1]; exact opens_template ho

/-! ## `checkDuplicates` is these conditions -/

theorem frameDuplicates_go (seen l : List Binding) :
    Ctx.frameDuplicates.go seen l = Ctx.laterDups (fun a b =>
      a.name == b.name && a.scope == b.scope && a.form != .var_ && b.form != .var_) seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons b bs ih => simp only [Ctx.frameDuplicates.go, Ctx.laterDups, ih]

/-- The duplicates of one scope (scope.duplicate): a binding is reported exactly when an earlier
    binding of the scope has the same name and neither is declared by `var`. -/
theorem mem_frameDuplicates (fr : Frame) (b : Binding) :
    b ∈ Ctx.frameDuplicates fr ↔ ∃ l₁ l₂, fr.bindings = l₁ ++ b :: l₂ ∧ ∃ a ∈ l₁,
      a.name = b.name ∧ a.scope = b.scope ∧ a.form ≠ .var_ ∧ b.form ≠ .var_ := by
  unfold Ctx.frameDuplicates
  rw [frameDuplicates_go, mem_laterDups]
  simp [and_assoc]

theorem template_part (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) :
    d ∈ (mkCtx syn st o c).visits.flatMap (fun v =>
        (v.env.head?.elim [] Ctx.frameDuplicates).map (fun b => diag .declaration_duplicate b.span)) ↔
      d.code = .declaration_duplicate ∧ TemplateDuplicate st c d.span := by
  constructor
  · intro h
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    refine ⟨rfl, scopedOf v, (fragVisits_iff st c _).mp ⟨v, hv, rfl⟩, ?_⟩
    cases hve : v.env with
    | nil => rw [hve] at hb; cases hb
    | cons fr env =>
      rw [hve] at hb
      obtain ⟨l₁, l₂, hl, a, ha, hn, hsc, _⟩ := (mem_frameDuplicates fr b).mp hb
      obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem ha
      exact ⟨fr, env, hve, m₁, a, m₂, b, l₂, hl, hn, hsc, rfl⟩
  · rintro ⟨hc, F, hF, fr, env, he, l₁, a, l₂, b, l₃, hl, hn, hsc, hs⟩
    have ht := inTemplate_template hF he
    obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
    have he' : v.env = fr :: env := he
    refine List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨b, ?_, ?_⟩⟩
    · rw [he']
      exact (mem_frameDuplicates fr b).mpr ⟨l₁ ++ a :: l₂, l₃, hl, a, by simp, hn, hsc,
        ht a (by rw [hl]; simp), ht b (by rw [hl]; simp)⟩
    · obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl

theorem import_part (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) :
    d ∈ ((((mkCtx syn st o c).instItems.flatMap (itemBindings .module)).filter
        (·.form == .import_)).filterMap (fun b =>
          if ((mkCtx syn st o c).modItems.flatMap (itemBindings .module)).any
              (fun a => a.name == b.name && a.form != .typeImport) then
            some (diag .declaration_duplicate b.span) else none)) ↔
      d.code = .declaration_duplicate ∧ ImportDuplicate c d.span := by
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
    obtain ⟨hb, hf⟩ := List.mem_filter.mp hb
    obtain ⟨it, hit, hb⟩ := List.mem_flatMap.mp hb
    split at h
    · rename_i ha
      cases h
      obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp ha
      obtain ⟨it', hit', ha⟩ := List.mem_flatMap.mp ha
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hp
      exact ⟨rfl, it, hit, b, hb, by simpa using hf, rfl, it', hit', a, ha, hp.1, hp.2⟩
    · cases h
  · rintro ⟨hc, it, hit, b, hb, hf, hs, it', hit', a, ha, hn, ht⟩
    refine List.mem_filterMap.mpr ⟨b, List.mem_filter.mpr
      ⟨List.mem_flatMap.mpr ⟨it, hit, hb⟩, by simp [hf]⟩, ?_⟩
    have : ((mkCtx syn st o c).modItems.flatMap (itemBindings .module)).any
        (fun a => a.name == b.name && a.form != .typeImport) = true :=
      List.any_eq_true.mpr ⟨a, List.mem_flatMap.mpr ⟨it', hit', ha⟩, by simp [hn, ht]⟩
    rw [ite_eq_left this]
    obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl

theorem namespace_part (st : JsStatic) (c : Component) (d : Diagnostic) :
    d ∈ (((fragDecls st .template c.fragment).filter
        (fun b => b.form == .snippet || b.form == .declLet || b.form == .declConst)).filterMap
        (fun b => if (instanceFrame st c).bindings.any (·.name == b.name) then
          some (diag .declaration_duplicate b.span) else none)) ↔
      d.code = .declaration_duplicate ∧ NamespaceDuplicate st c d.span := by
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
    obtain ⟨hb, hf⟩ := List.mem_filter.mp hb
    obtain ⟨n, hn, hb⟩ := (mem_fragDecls ..).mp hb
    split at h
    · rename_i ha
      cases h
      obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp ha
      refine ⟨rfl, n, hn, b, hb, ?_, rfl, a, ha, by simpa using hp⟩
      simp only [Bool.or_eq_true, beq_iff_eq] at hf
      rcases hf with (hf | hf) | hf
      · exact .inl hf
      · exact .inr (.inl hf)
      · exact .inr (.inr hf)
    · cases h
  · rintro ⟨hc, n, hn, b, hb, hf, hs, a, ha, hna⟩
    refine List.mem_filterMap.mpr ⟨b, List.mem_filter.mpr ⟨(mem_fragDecls ..).mpr ⟨n, hn, hb⟩, ?_⟩, ?_⟩
    · rcases hf with hf | hf | hf <;> rw [hf] <;> rfl
    · rw [ite_eq_left (List.any_eq_true.mpr ⟨a, ha, by simpa using hna⟩)]
      obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl

theorem conflict_part (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) :
    d ∈ ((mkCtx syn st o c).instItems.flatMap (fun
      | .variableDecl k ds _ code =>
        (itemBindings .instance (.variableDecl k ds false ⟨.statement, ⟨0, 0⟩, ""⟩)).filterMap
          (fun b => if code.span.contains b.span &&
              (((mkCtx syn st o c).modItems.flatMap (itemBindings .module)).filter
                (·.form == .import_)).any (·.name == b.name) then
            some (diag .declaration_duplicate_module_import b.span) else none)
      | _ => [])) ↔
      d.code = .declaration_duplicate_module_import ∧ ImportConflict c d.span := by
  constructor
  · intro h
    obtain ⟨it, hit, h⟩ := List.mem_flatMap.mp h
    cases it with
    | variableDecl k ds exp js =>
      obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp h
      obtain ⟨dc, hdc, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
      split at h
      · rename_i ha
        cases h
        obtain ⟨hw, ha⟩ := Bool.and_eq_true_iff.mp ha
        obtain ⟨a, ha, hp⟩ := List.any_eq_true.mp ha
        obtain ⟨ha, hf⟩ := List.mem_filter.mp ha
        obtain ⟨it', hit', ha⟩ := List.mem_flatMap.mp ha
        exact ⟨rfl, k, ds, exp, js, hit, dc, hdc, i, hi, rfl, hw, it', hit', a, ha, by simpa using hf,
          by simpa using hp⟩
      · cases h
    | _ => cases h
  · rintro ⟨hc, k, ds, exp, js, hit, dc, hdc, i, hi, hs, hw, it', hit', a, ha, hf, hn⟩
    refine List.mem_flatMap.mpr ⟨_, hit, List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr
      ⟨dc, hdc, List.mem_map.mpr ⟨i, hi, rfl⟩⟩, ?_⟩⟩
    have : (((mkCtx syn st o c).modItems.flatMap (itemBindings .module)).filter
        (·.form == .import_)).any (·.name == i.name) = true :=
      List.any_eq_true.mpr ⟨a, List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨it', hit', ha⟩, by simp [hf]⟩, by simp [hn]⟩
    dsimp only
    rw [ite_eq_left (Bool.and_eq_true_iff.mpr ⟨hw, this⟩)]
    obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl

/-- The derived `!=` of the declaration forms is inequality. -/
theorem declForm_ne {a b : DeclForm} : (a != b) = true ↔ a ≠ b := by
  cases a <;> cases b <;> decide

/-- The declarations of a filtered list and of the list have the same order. -/
theorem split_filter {α : Type} (p : α → Bool) :
    ∀ (l m₁ m₂ : List α) (b : α), l.filter p = m₁ ++ b :: m₂ →
      ∃ l₁ l₂, l = l₁ ++ b :: l₂ ∧ l₁.filter p = m₁ ∧ p b = true
  | [], m₁, m₂, b, h => by cases m₁ <;> cases h
  | x :: l, m₁, m₂, b, h => by
    by_cases hx : p x = true
    · rw [List.filter_cons_of_pos hx] at h
      cases m₁ with
      | nil => cases h; exact ⟨[], l, rfl, rfl, hx⟩
      | cons y m₁ =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨l₁, l₂, rfl, hf, hb⟩ := split_filter p l m₁ m₂ b h
        exact ⟨x :: l₁, l₂, rfl, by rw [List.filter_cons_of_pos hx, hf], hb⟩
    · rw [List.filter_cons_of_neg hx] at h
      obtain ⟨l₁, l₂, rfl, hf, hb⟩ := split_filter p l m₁ m₂ b h
      exact ⟨x :: l₁, l₂, rfl, by rw [List.filter_cons_of_neg hx, hf], hb⟩

theorem body_part (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) :
    d ∈ ((mkCtx syn st o c).frags.flatMap (fun f =>
      (Ctx.scopeDuplicates st.declScope ((syn.declarations f.js).filter
        (fun b => b.depth > 0 && b.form != .var_))).map
          (fun b => diag .declaration_duplicate b.span))) ↔
      d.code = .declaration_duplicate ∧ BodyDuplicate syn st c d.span := by
  constructor
  · intro h
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
    obtain ⟨m₁, m₂, hl', a, ha, hp⟩ := (mem_laterDups _ _ _ _).mp hb
    obtain ⟨l₁, l₂, hl, rfl, hpb⟩ := split_filter _ _ _ _ _ hl'
    obtain ⟨ha, hpa⟩ := List.mem_filter.mp ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, declForm_ne, beq_iff_eq] at hpa hpb hp
    exact ⟨rfl, f, hf, l₁, b, l₂, hl, rfl, hpb.1, hpb.2, a, ha, hp.1, hpa.1, hpa.2, hp.2⟩
  · rintro ⟨hc, f, hf, l₁, b, l₂, hl, hs, hdb, hvb, a, ha, hn, hda, hva, hsc⟩
    refine List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨b, ?_, ?_⟩⟩
    · refine (mem_laterDups _ _ _ _).mpr
        ⟨l₁.filter (fun b => b.depth > 0 && b.form != .var_),
          l₂.filter (fun b => b.depth > 0 && b.form != .var_), ?_, a, ?_, ?_⟩
      · rw [hl, List.filter_append, List.filter_cons_of_pos (by
          rw [Bool.and_eq_true]; exact ⟨decide_eq_true hdb, declForm_ne.mpr hvb⟩)]
      · exact List.mem_filter.mpr ⟨ha, by
          rw [Bool.and_eq_true]; exact ⟨decide_eq_true hda, declForm_ne.mpr hva⟩⟩
      · simp [hn, hsc]
    · obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl

/-- `checkDuplicates` reports exactly the conditions of scope.duplicate,
    scope.top-level-namespace and scope.module-import-conflict. -/
theorem mem_checkDuplicates (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (d : Diagnostic) :
    d ∈ (mkCtx syn st o c).checkDuplicates ↔
      (d.code = .declaration_duplicate ∧
        (TemplateDuplicate st c d.span ∨ ImportDuplicate c d.span ∨ NamespaceDuplicate st c d.span ∨
          BodyDuplicate syn st c d.span)) ∨
      (d.code = .declaration_duplicate_module_import ∧ ImportConflict c d.span) := by
  have h1 := template_part syn st o c d
  have h2 := import_part syn st o c d
  have h3 := namespace_part st c d
  have h4 := conflict_part syn st o c d
  have h5 := body_part syn st o c d
  have key := List.mem_append.trans (or_congr (List.mem_append.trans (or_congr
    (List.mem_append.trans (or_congr (List.mem_append.trans (or_congr h1 h2)) h3)) h4)) h5)
  refine Iff.trans key ?_
  constructor
  · rintro ((((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩) | ⟨h, h'⟩)
    · exact .inl ⟨h, .inl h'⟩
    · exact .inl ⟨h, .inr (.inl h')⟩
    · exact .inl ⟨h, .inr (.inr (.inl h'))⟩
    · exact .inr ⟨h, h'⟩
    · exact .inl ⟨h, .inr (.inr (.inr h'))⟩
  · rintro (⟨h, h' | h' | h' | h'⟩ | ⟨h, h'⟩)
    · exact .inl (.inl (.inl (.inl ⟨h, h'⟩)))
    · exact .inl (.inl (.inl (.inr ⟨h, h'⟩)))
    · exact .inl (.inl (.inr ⟨h, h'⟩))
    · exact .inr ⟨h, h'⟩
    · exact .inl (.inr ⟨h, h'⟩)

/-- `checkDollarSnippets` reports exactly scope.top-level-snippet-dollar. -/
theorem mem_checkDollarSnippets (x : Ctx) (d : Diagnostic) :
    d ∈ x.checkDollarSnippets ↔ d.code = .declaration_duplicate ∧ SubscriptionDuplicate x d.span := by
  unfold Ctx.checkDollarSnippets
  dsimp only
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨hb, hf⟩ := List.mem_filter.mp hb
    obtain ⟨n, hn, hb⟩ := (mem_fragDecls ..).mp hb
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hm, hp⟩ := List.mem_filter.mp (List.contains_iff_mem.mp hc.2)
      simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true] at hp
      obtain ⟨⟨r, hr, hrp⟩, hw⟩ := hp
      cases hb with
      | snippet s =>
        refine ⟨rfl, s, hn, rfl, hm, ⟨r, hr, by simpa [binds] using hrp.1.1, ?_, hrp.2⟩, ?_⟩
        · simpa using hrp.1.2
        · intro d hd hs; have := hw d hd; rw [hs] at this; exact absurd this (by decide)
      | constTag => simp [binds] at hf
      | declaration t i _ => simp only [binds] at hf; split at hf <;> simp at hf
    · cases h
  · rintro ⟨hc, s, hs, hsp, hm, ⟨r, hr, hn, hp, hsub⟩, hw⟩
    refine ⟨binds .snippet .template s.name, List.mem_filter.mpr
      ⟨(mem_fragDecls ..).mpr ⟨_, hs, .snippet s⟩, rfl⟩, ?_⟩
    rw [ite_eq_left]
    · obtain ⟨c', s'⟩ := d; simp only at hc hsp; subst hc; subst hsp; rfl
    · rw [Bool.and_eq_true]
      refine ⟨rfl, List.contains_iff_mem.mpr (List.mem_filter.mpr ⟨hm, ?_⟩)⟩
      rw [Bool.and_eq_true, List.any_eq_true, List.all_eq_true]
      refine ⟨⟨r, hr, by simp [hn, hp, hsub, binds]⟩, fun d hd => ?_⟩
      have := hw d hd
      revert this
      cases d.severity <;> simp <;> decide

/-! ## The codes of the other groups -/

theorem code_checkDollarNames {x : Ctx} {d : Diagnostic} (h : d ∈ x.checkDollarNames) :
    d.code = .dollar_binding_invalid ∨ d.code = .dollar_prefix_invalid := by
  unfold Ctx.checkDollarNames at h
  obtain ⟨f, _, h⟩ := List.mem_flatMap.mp h
  obtain ⟨b, _, h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · unfold Ctx.checkDeclaredName at h
    split at h
    · cases h
    · split at h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inr rfl
        · cases h
  · cases h

theorem code_checkGlobalRefs {x : Ctx} {d : Diagnostic} (h : d ∈ x.checkGlobalRefs) :
    d.code = .global_reference_invalid := by
  obtain ⟨r, _, _, _, rfl⟩ := (checkGlobalRefs_iff x d).mp h; rfl

theorem code_checkArguments {x : Ctx} {d : Diagnostic} (h : d ∈ x.checkArguments) :
    d.code = .invalid_arguments_usage := by
  obtain ⟨r, _, _, _, rfl⟩ := (checkArguments_iff x d).mp h; rfl

/-! ### ClassifyDollarReferences (sec-classifydollarreferences) -/

/-- The references of the component to the store subscription `n`, in order. -/
def storeRefs (x : Ctx) (n : String) : List RefOcc :=
  (x.refs.filter (·.isStoreSub x.syn x.st x.opts x.c)).filter (·.name == n)

/-- Step e: the references whose store name resolves to a declaration that is not in the module or
    instance scope (store.sub.scoped). -/
def storeScoped (x : Ctx) (n : String) : List Diagnostic :=
  (storeRefs x n).filterMap (fun r =>
    if (x.st.site r.ref.span).storeNameLocal then
      some (diag .store_invalid_scoped_subscription r.ref.span) else
    match resolve r.occ.env (dropChars n 1) with
    | some b => if b.scope != .module && b.scope != .instance then
        some (diag .store_invalid_scoped_subscription r.ref.span) else none
    | none => none)

/-- The condition of steps f and g.i for the store subscription `n` (store.sub.global): the store
    name is not an identifier, or the `runes` option is not false, the store name is not declared
    in the instance or module scope, and it starts with a lowercase ASCII letter. -/
def GlobalStoreName (x : Ctx) (n : String) : Prop :=
  isIdentifierName x.st (dropChars n 1) = false ∨
    (effectiveRunes x.syn x.opts x.c ≠ some false ∧
      resolve (instanceScopeEnv x.st x.c) (dropChars n 1) = none ∧
      (dropChars n 1).toList.head?.any isAsciiLower = true)

/-- `sp` is the position of the first reference to a store subscription for which
    ClassifyDollarReferences takes step f or g.i, step e not applying (store.sub.global). -/
def StoreGlobal (x : Ctx) (sp : Span) : Prop :=
  ∃ n ∈ x.storeNames, storeScoped x n = [] ∧ GlobalStoreName x n ∧
    ∃ r, (storeRefs x n).head? = some r ∧ r.ref.span = sp

/-- The first list of the four that is not empty; the last one when the three others are empty. -/
def firstOf (e f g h : List Diagnostic) : List Diagnostic :=
  if !e.isEmpty then e else if !f.isEmpty then f else if !g.isEmpty then g else h

theorem mem_firstOf {e f g h : List Diagnostic} {d : Diagnostic} (hd : d ∈ firstOf e f g h) :
    d ∈ e ∨ (e = [] ∧ d ∈ f) ∨ (e = [] ∧ d ∈ g) ∨ d ∈ h := by
  unfold firstOf at hd
  cases e with
  | cons a e => exact .inl hd
  | nil =>
    cases f with
    | cons a f => exact .inr (.inl ⟨rfl, hd⟩)
    | nil =>
      cases g with
      | cons a g => exact .inr (.inr (.inl ⟨rfl, hd⟩))
      | nil => exact .inr (.inr (.inr hd))

/-- The two lists of steps f and g.i. -/
def firstGlobal (x : Ctx) (n : String) (b : Bool) : List Diagnostic :=
  if b then (storeRefs x n).take 1 |>.map (fun r => diag .global_reference_invalid r.ref.span)
  else []

theorem mem_firstGlobal {x : Ctx} {n : String} {b : Bool} {d : Diagnostic} :
    d ∈ firstGlobal x n b ↔ b = true ∧ ∃ r, (storeRefs x n).head? = some r ∧
      d = diag .global_reference_invalid r.ref.span := by
  unfold firstGlobal
  cases b with
  | false => simp
  | true =>
    cases storeRefs x n with
    | nil => simp
    | cons r l => simp

theorem storeDiags_eq (x : Ctx) (n : String) : ∃ rest, x.storeDiags n =
    firstOf (storeScoped x n) (firstGlobal x n (!isIdentifierName x.st (dropChars n 1)))
      (firstGlobal x n (effectiveRunes x.syn x.opts x.c != some false &&
        (resolve (instanceScopeEnv x.st x.c) (dropChars n 1)).isNone &&
        ((dropChars n 1).toList.head?.any isAsciiLower))) rest ∧
      ∀ d ∈ rest, watched d.code = false := by
  refine ⟨_, rfl, ?_⟩
  intro d hd
  rcases List.mem_append.mp hd with hd | hd
  · split at hd
    · obtain ⟨r, _, hd⟩ := List.mem_filterMap.mp hd
      split at hd
      · cases hd; rfl
      · cases hd
    · cases hd
  · obtain ⟨r, _, hd⟩ := List.mem_filterMap.mp hd
    split at hd
    · cases hd; rfl
    · cases hd

theorem storeScoped_clean {x : Ctx} {n : String} {d : Diagnostic} (h : d ∈ storeScoped x n) :
    watched d.code = false := by
  unfold storeScoped at h
  obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

/-- ClassifyDollarReferences reports, of the codes of this package, only
    `global_reference_invalid`, exactly at the positions of `StoreGlobal`
    (sec-classifydollarreferences steps f and g.i, store.sub.global). -/
theorem mem_checkStores (x : Ctx) {d : Diagnostic} (hw : watched d.code = true) :
    d ∈ x.checkStores ↔ d.code = .global_reference_invalid ∧ StoreGlobal x d.span := by
  unfold Ctx.checkStores
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨n, hn, h⟩
    obtain ⟨rest, he, hrest⟩ := storeDiags_eq x n
    rw [he] at h
    rcases mem_firstOf h with h | ⟨h0, h⟩ | ⟨h0, h⟩ | h
    · rw [storeScoped_clean h] at hw; cases hw
    · obtain ⟨hb, r, hr, rfl⟩ := mem_firstGlobal.mp h
      exact ⟨rfl, n, hn, h0, .inl (by simpa using hb), r, hr, rfl⟩
    · obtain ⟨hb, r, hr, rfl⟩ := mem_firstGlobal.mp h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none] at hb
      exact ⟨rfl, n, hn, h0, .inr ⟨hb.1.1, hb.1.2, hb.2⟩, r, hr, rfl⟩
    · rw [hrest d h] at hw; cases hw
  · rintro ⟨hc, n, hn, h0, hg, r, hr, hs⟩
    obtain ⟨rest, he, _⟩ := storeDiags_eq x n
    refine ⟨n, hn, ?_⟩
    have hdr : d = diag .global_reference_invalid r.ref.span := by
      obtain ⟨c', s'⟩ := d; simp only at hc hs; subst hc; subst hs; rfl
    rw [he, h0]
    unfold firstOf
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hi : isIdentifierName x.st (dropChars n 1) = true
    · have hf : firstGlobal x n (!isIdentifierName x.st (dropChars n 1)) = [] := by
        rw [hi]; rfl
      rw [hf]
      rcases hg with hg | ⟨h1, h2, h3⟩
      · rw [hg] at hi; cases hi
      · have hm := mem_firstGlobal (x := x) (n := n) (b := effectiveRunes x.syn x.opts x.c != some false &&
          (resolve (instanceScopeEnv x.st x.c) (dropChars n 1)).isNone &&
          ((dropChars n 1).toList.head?.any isAsciiLower)) (d := d) |>.mpr
          ⟨by simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
              exact ⟨⟨h1, h2⟩, h3⟩, r, hr, hdr⟩
        simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [ite_eq_left]
        · exact hm
        · cases hl : firstGlobal x n _ with
          | nil => rw [hl] at hm; cases hm
          | cons => rfl
    · have hm := mem_firstGlobal (x := x) (n := n)
        (b := !isIdentifierName x.st (dropChars n 1)) (d := d) |>.mpr
        ⟨by simpa using hi, r, hr, hdr⟩
      rw [ite_eq_left]
      · exact hm
      · cases hl : firstGlobal x n _ with
        | nil => rw [hl] at hm; cases hm
        | cons => rfl

theorem code_checkStores {x : Ctx} {d : Diagnostic} (h : d ∈ x.checkStores)
    (hw : watched d.code = true) : d.code = .global_reference_invalid :=
  ((mem_checkStores x hw).mp h).1

/-- No name of a class expression that starts with `$` and does not resolve is at `sp`
    (sec-annex-d-core: one token is one occurrence, so this holds when `sp` is the position of a
    declaration or of a reference). The subcommand `scope-errors` evaluates it on every input. -/
def NoClassNameAt (syn : JsSyntax) (st : JsStatic) (c : Component) (sp : Span) : Prop :=
  ∀ r ∈ classRefOccs syn st c, r.ref.span ≠ sp

/-- `check` reports a code of this package at a position that is not the name of a class
    expression exactly when one of the six groups does. -/
theorem mem_check_groups {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {code : Code} {sp : Span} (hw : watched code = true) (hcls : NoClassNameAt syn st c sp) :
    diag code sp ∈ check syn st o c ↔ diag code sp ∈ scopeGroups (mkCtx syn st o c) := by
  rw [mem_check_iff syn st o c hw]
  constructor
  · rintro (h | ⟨r, hr, h, _⟩)
    · exact h
    · exact absurd h (hcls r hr)
  · exact .inl

/-! ## The requirements -/

/-- **Which declarations are duplicates** (scope.duplicate, scope.top-level-namespace,
    scope.top-level-snippet-dollar), for `check` as a whole and in both directions:
    `declaration_duplicate` is reported at `sp` exactly when a scope of the template declares the
    name at `sp` a second time, or an import of the instance script repeats a declaration of the
    module script, or a snippet block or declaration tag of the root fragment repeats a declaration
    of the instance scope, or a scope inside a function body declares it twice (neither by `var`),
    or a snippet block of the root fragment is named like a store subscription. -/
theorem duplicate_iff {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {sp : Span} (hcls : NoClassNameAt syn st c sp) :
    diag .declaration_duplicate sp ∈ check syn st o c ↔
      TemplateDuplicate st c sp ∨ ImportDuplicate c sp ∨ NamespaceDuplicate st c sp ∨
        BodyDuplicate syn st c sp ∨ SubscriptionDuplicate (mkCtx syn st o c) sp := by
  rw [mem_check_groups rfl hcls]
  simp only [scopeGroups, List.mem_append, mem_checkDuplicates, mem_checkDollarSnippets]
  constructor
  · rintro ((((((⟨_, h | h | h | h⟩ | ⟨h, _⟩) | h) | h) | h) | h) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · cases h
    · rcases code_checkDollarNames h with h | h <;> cases h
    · cases code_checkGlobalRefs h
    · cases code_checkArguments h
    · cases code_checkStores h rfl
    · exact .inr (.inr (.inr (.inr h.2)))
  · rintro (h | h | h | h | h)
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨rfl, .inl h⟩)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨rfl, .inr (.inl h)⟩)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨rfl, .inr (.inr (.inl h))⟩)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl ⟨rfl, .inr (.inr (.inr h))⟩)))))
    · exact .inr ⟨rfl, h⟩

/-- The error direction without a hypothesis: `check` reports every duplicate (scope.duplicate,
    scope.top-level-namespace). -/
theorem duplicate_reported {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}
    {sp : Span} (h : TemplateDuplicate st c sp ∨ ImportDuplicate c sp ∨ NamespaceDuplicate st c sp ∨
      BodyDuplicate syn st c sp) : diag .declaration_duplicate sp ∈ check syn st o c := by
  rw [mem_check_iff syn st o c rfl]
  refine .inl ?_
  simp only [scopeGroups, List.mem_append]
  exact .inl (.inl (.inl (.inl (.inl ((mem_checkDuplicates syn st o c _).mpr (.inl ⟨rfl, h⟩))))))

/-- **A variable declaration of the instance script with the name of an import of the module
    script** (scope.module-import-conflict): `declaration_duplicate_module_import` is reported at
    `sp` exactly for the identifiers of the variable declarations at the top level of the instance
    script whose name an import declaration of the module script declares; so never for a function
    or class declaration, nor for a declaration that is not at the top level. No hypothesis is
    needed. -/
theorem module_import_conflict_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (sp : Span) :
    diag .declaration_duplicate_module_import sp ∈ check syn st o c ↔ ImportConflict c sp := by
  have key : ∀ x : Ctx, x.checkDuplicates = (mkCtx syn st o c).checkDuplicates →
      diag .declaration_duplicate_module_import sp ∈ scopeGroups x → ImportConflict c sp := by
    intro x hx h
    simp only [scopeGroups, List.mem_append] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    · rw [hx, mem_checkDuplicates] at h
      rcases h with ⟨h, _⟩ | ⟨_, h⟩
      · cases h
      · exact h
    · rcases code_checkDollarNames h with h | h <;> cases h
    · cases code_checkGlobalRefs h
    · cases code_checkArguments h
    · cases code_checkStores h rfl
    · cases ((mem_checkDollarSnippets _ _).mp h).1
  rw [mem_check_iff syn st o c rfl]
  constructor
  · rintro (h | ⟨r, _, _, h | ⟨h, _⟩⟩)
    · exact key _ rfl h
    · exact key ((mkCtx syn st o c).withRef r) rfl h
    · cases h
  · intro h
    refine .inl ?_
    simp only [scopeGroups, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl
      ((mem_checkDuplicates syn st o c _).mpr (.inr ⟨rfl, h⟩))))))

end SvelteStatic.Pkg03Scoping02
