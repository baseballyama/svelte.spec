/-
  Annex D.3 (SvelteStatic), package 03-scoping-02: what the characterization of the duplicates
  (`duplicate_iff`) says for one declaration. `DistinctSpans` is the hypothesis that two
  declarations of the component are at two positions; it holds for the abstract syntax of a source
  text, and the subcommand `scope-errors` evaluates it on every input.

  * `template_duplicate_iff`: exactly when a declaration of the template is a duplicate;
  * `rows_reported`: the cases that scope.duplicate lists;
  * `top_level_namespace_iff` (scope.top-level-namespace);
  * `instance_not_duplicate` and `instance_shadows_module` (scope.instance-shadows-module): a declaration of the instance script that is not an import is
    never reported as a duplicate, `declaration_duplicate_module_import` is reported for it exactly
    in the case of scope.module-import-conflict, and its name resolves to it in the instance script
    and in the template.
-/
import SvelteStatic.Pkg03Scoping02Duplicate
import SvelteStatic.RowsEsAgree
import SvelteStatic.UnifiedWF

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore

/-! ## One position, one declaration -/

/-- The positions of the declarations in the scopes of a component: those of the scopes of the
    template and those of the top-level statements of the two scripts (sec-scope-tree,
    sec-template-declarations). -/
def scopeSpans (st : JsStatic) (c : Component) : List Span :=
  (fragVisits st c).flatMap (fun v => (v.env.headD ⟨.template, []⟩).bindings.map (·.span)) ++
  (itemsOf (moduleScript c)).flatMap (fun it => (itemBindings .module it).map (·.span)) ++
  (itemsOf (instanceScript c)).flatMap (fun it => (itemBindings .module it).map (·.span))

/-- The positions of the declarations of a component: `scopeSpans` and those inside the function
    bodies of the JavaScript fragments. -/
def declSpans (syn : JsSyntax) (st : JsStatic) (c : Component) : List Span :=
  scopeSpans st c ++
  (fragOccs st c).flatMap (fun f => ((syn.declarations f.js).filter (0 < ·.depth)).map (·.span))

/-- Two declarations of the component are at two positions, and none of a scope of the component is
    at the name of a class expression that starts with `$` (sec-annex-d-core: one token is one
    occurrence). -/
def DistinctSpans (syn : JsSyntax) (st : JsStatic) (c : Component) : Prop :=
  (declSpans syn st c).Nodup ∧ ∀ sp ∈ scopeSpans st c, NoClassNameAt syn st c sp

instance (syn : JsSyntax) (st : JsStatic) (c : Component) : Decidable (DistinctSpans syn st c) := by
  unfold DistinctSpans NoClassNameAt; infer_instance

/-- In a list without repetition that is a `flatMap`, one value comes from one element. -/
theorem nodup_flatMap_inj {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α} {y : β}, a ∈ l → b ∈ l → y ∈ f a → y ∈ f b →
      a = b
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, y, ha, hb, hya, hyb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd rfl (h3 y hya y (List.mem_flatMap.mpr ⟨b, hb', hyb⟩))
    · exact absurd rfl (h3 y hyb y (List.mem_flatMap.mpr ⟨a, ha', hya⟩))
    · exact nodup_flatMap_inj h2 ha' hb' hya hyb

theorem nodup_flatMap_part {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a : α}, a ∈ l → (f a).Nodup
  | x :: l, h, a, ha => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h.1
    · exact nodup_flatMap_part h.2.1 ha

/-- Two splits of a list without repeated values at elements with the same value are the same. -/
theorem split_unique {α β : Type} (g : α → β) :
    ∀ {l₁ l₂ m₁ m₂ : List α} {a b : α}, (l₁ ++ a :: l₂).map g = (m₁ ++ b :: m₂).map g →
      l₁ ++ a :: l₂ = m₁ ++ b :: m₂ → ((l₁ ++ a :: l₂).map g).Nodup → g a = g b →
      l₁ = m₁ ∧ a = b
  | [], l₂, [], m₂, a, b, _, h, _, _ => by cases h; exact ⟨rfl, rfl⟩
  | [], l₂, y :: m₁, m₂, a, b, _, h, hn, hg => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.nil_append, List.map_cons, List.nodup_cons, List.map_append, List.mem_append,
      List.mem_cons] at hn
    exact absurd (.inr (.inl hg)) hn.1
  | x :: l₁, l₂, [], m₂, a, b, _, h, hn, hg => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.map_append, List.mem_append,
      List.mem_cons] at hn
    exact absurd (.inr (.inl hg.symm)) hn.1
  | x :: l₁, l₂, y :: m₁, m₂, a, b, _, h, hn, hg => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only [List.cons_append, List.map_cons, List.nodup_cons] at hn
    obtain ⟨rfl, h2⟩ := split_unique g (congrArg _ h) h hn.2 hg
    exact ⟨rfl, h2⟩

variable {syn : JsSyntax} {st : JsStatic} {o : CheckOptions} {c : Component}

theorem mem_template_spans {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {env : Env}
    (he : F.env = fr :: env) : ∃ v ∈ fragVisits st c, scopedOf v = F ∧
      (v.env.headD ⟨.template, []⟩).bindings = fr.bindings := by
  obtain ⟨v, hv, rfl⟩ := (fragVisits_iff st c F).mpr hF
  have : v.env = fr :: env := he
  exact ⟨v, hv, rfl, by rw [this]; rfl⟩

theorem template_span_mem {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {env : Env}
    (he : F.env = fr :: env) {d : Binding} (hd : d ∈ fr.bindings) : d.span ∈
      (fragVisits st c).flatMap (fun v => (v.env.headD ⟨.template, []⟩).bindings.map (·.span)) := by
  obtain ⟨v, hv, _, hb⟩ := mem_template_spans hF he
  exact List.mem_flatMap.mpr ⟨v, hv, List.mem_map.mpr ⟨d, by rw [hb]; exact hd, rfl⟩⟩

theorem item_span_mem {s : List TopLevelItem} {it : TopLevelItem} (hit : it ∈ s) {k : ScopeKind}
    {d : Binding} (hd : d ∈ itemBindings k it) :
    d.span ∈ s.flatMap (fun it => (itemBindings .module it).map (·.span)) := by
  have : (itemBindings k it).map (·.span) = (itemBindings .module it).map (·.span) := by
    cases it <;> simp [itemBindings, List.map_flatMap, Function.comp_def]
  exact List.mem_flatMap.mpr ⟨it, hit, by rw [← this]; exact List.mem_map.mpr ⟨d, hd, rfl⟩⟩

theorem body_span_mem {f : FragOcc} (hf : f ∈ fragOccs st c) {b : JsBinding}
    (hb : b ∈ syn.declarations f.js) (hd : 0 < b.depth) : b.span ∈ (fragOccs st c).flatMap
      (fun f => ((syn.declarations f.js).filter (0 < ·.depth)).map (·.span)) :=
  List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simp [hd]⟩, rfl⟩⟩

/-- **Which declarations of the template are duplicates** (scope.duplicate,
    scope.top-level-namespace): a declaration `d` of the own scope of a fragment is reported
    exactly when a declaration before it in that scope has its name (the `let:` bindings of an
    element that is not a component are in a scope of their own, `a.scope`), or it is a snippet block or a
    declaration tag of the root fragment whose name the instance scope declares, or it is a
    snippet block named like a store subscription. In particular a declaration of an enclosing
    scope or of the module scope with the same name is never a reason (scope.shadowing). -/
theorem template_duplicate_iff (hds : DistinctSpans syn st c) {F : Scoped}
    (hF : InTemplate st c F) {fr : Frame} {env : Env} (he : F.env = fr :: env)
    {l₁ l₂ : List Binding} {d : Binding} (hl : fr.bindings = l₁ ++ d :: l₂) :
    diag .declaration_duplicate d.span ∈ check syn st o c ↔
      (∃ a ∈ l₁, a.name = d.name ∧ a.scope = d.scope) ∨
      (F = rootScoped st c ∧ SharesNamespace d.form ∧
        ∃ b ∈ (instanceFrame st c).bindings, b.name = d.name) ∨
      SubscriptionDuplicate (mkCtx syn st o c) d.span := by
  obtain ⟨hnd, hcls⟩ := hds
  have hd : d ∈ fr.bindings := by rw [hl]; simp
  have hT := template_span_mem hF he hd
  have hall : d.span ∈ scopeSpans st c := by
    unfold scopeSpans; simp only [List.mem_append]; exact .inl (.inl hT)
  rw [duplicate_iff (hcls _ hall)]
  unfold declSpans scopeSpans at hnd
  rw [List.nodup_append, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨⟨hn1, _, _⟩, _, hi⟩, _, hb⟩ := hnd
  -- the declaration at the position of `d` in the scopes of the template is `d` itself
  have uniq : ∀ {G : Scoped}, InTemplate st c G → ∀ {fr' env'}, G.env = fr' :: env' →
      ∀ {d' : Binding}, d' ∈ fr'.bindings → d'.span = d.span → G = F ∧ fr' = fr := by
    intro G hG fr' env' he' d' hd' hs
    obtain ⟨v, hv, hvF, hvb⟩ := mem_template_spans hF he
    obtain ⟨w, hw, hwG, hwb⟩ := mem_template_spans hG he'
    have : v = w := nodup_flatMap_inj hn1 hv hw (y := d.span)
      (List.mem_map.mpr ⟨d, by rw [hvb]; exact hd, rfl⟩)
      (List.mem_map.mpr ⟨d', by rw [hwb]; exact hd', hs⟩)
    subst this
    have hGF : G = F := hwG.symm.trans hvF
    subst hGF
    rw [he] at he'
    exact ⟨rfl, (List.cons.inj he').1.symm⟩
  constructor
  · rintro (⟨G, hG, fr', env', he', m₁, a, m₂, b, m₃, hm, hn, hsc, hs⟩ | ⟨it, hit, b, hbm, _, hs, _⟩ |
      ⟨n, hn, d', hd', hf, hs, b, hbm, hbn⟩ | ⟨f, hf, m₁, b, m₂, hm, hs, hdb, _⟩ | h)
    · obtain ⟨rfl, rfl⟩ := uniq hG he' (by rw [hm]; simp) hs
      obtain ⟨v, hv, _, hvb⟩ := mem_template_spans hF he
      have hno := nodup_flatMap_part hn1 hv
      rw [hvb] at hno
      have hsplit : l₁ ++ d :: l₂ = (m₁ ++ a :: m₂) ++ b :: m₃ := by rw [← hl, hm]
      rw [hl] at hno
      obtain ⟨rfl, rfl⟩ := split_unique (·.span) (congrArg _ hsplit) hsplit hno hs.symm
      exact .inl ⟨a, by simp, hn, hsc⟩
    · exact absurd hs.symm (hi _ (List.mem_append_left _ hT) _ (item_span_mem hit hbm))
    · have hmem : d' ∈ (rootFrame st c).bindings :=
        (plain_scope_contents ..).mpr (.inr ⟨n, hn, hd'⟩)
      obtain ⟨hu, hfr⟩ := uniq (inTemplate_root st c) rfl hmem hs
      have hdd : d' = d := by
        obtain ⟨v, hv, _, hvb⟩ := mem_template_spans hF he
        have hno := nodup_flatMap_part hn1 hv
        rw [hvb] at hno
        rw [hfr] at hmem
        exact Unified.nodup_map_inj _ hno hmem hd hs
      subst hdd
      exact .inr (.inl ⟨hu.symm, hf, b, hbm, hbn⟩)
    · exact absurd hs.symm (hb _ (List.mem_append_left _ (List.mem_append_left _ hT)) _
        (body_span_mem hf (by rw [hm]; simp) hdb))
    · exact .inr (.inr h)
  · rintro (⟨a, ha, hn, hsc⟩ | ⟨hu, hf, b, hbm, hbn⟩ | h)
    · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem ha
      exact .inl ⟨F, hF, fr, env, he, m₁, a, m₂, d, l₂, hl, hn, hsc, rfl⟩
    · subst hu
      have hfr : fr = rootFrame st c := (List.cons.inj he).1.symm
      rw [hfr] at hd
      rcases (plain_scope_contents ..).mp hd with hd | ⟨n, hn, hd⟩
      · cases hd
      · exact .inr (.inr (.inl ⟨n, hn, d, hd, hf, rfl, b, hbm, hbn⟩))
    · exact .inr (.inr (.inr (.inr h)))

/-- **Two declarations in one scope of the template** (scope.duplicate): if two different
    declarations of one scope have the same name, one of the two is reported. -/
theorem two_bindings_reported {F : Scoped} (hF : InTemplate st c F) {fr : Frame} {env : Env}
    (he : F.env = fr :: env) {a b : Binding} (ha : a ∈ fr.bindings) (hb : b ∈ fr.bindings)
    (hab : a ≠ b) (hn : a.name = b.name) (hs' : a.scope = b.scope) :
    diag .declaration_duplicate a.span ∈ check syn st o c ∨
      diag .declaration_duplicate b.span ∈ check syn st o c := by
  obtain ⟨s, t, hs⟩ := List.append_of_mem ha
  rw [hs] at hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb
    exact .inl (duplicate_reported (.inl ⟨F, hF, fr, env, he, m₁, b, m₂, a, t, hs, hn.symm, hs'.symm, rfl⟩))
  · rcases List.mem_cons.mp hb with hb | hb
    · exact absurd hb.symm hab
    · obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb
      exact .inr (duplicate_reported (.inl ⟨F, hF, fr, env, he, s, a, m₁, b, m₂,
        by rw [hs]; simp, hn, hs', rfl⟩))

/-- The bindings of `l` after a binding with the same name are duplicates of a scope that starts
    with them. -/
theorem repeated_append {l m : List Binding} {a b : Binding} (ha : a ∈ l) (hb : b ∈ m)
    (hn : a.name = b.name) (hs : a.scope = b.scope) : Repeated (l ++ m) b.span := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
  obtain ⟨m₁, m₂, rfl⟩ := List.append_of_mem hb
  exact ⟨l₁, a, l₂ ++ m₁, b, m₂, by simp, hn, hs, rfl⟩

theorem repeated_idents {form : BindingForm} {k : ScopeKind} {l l₁ l₂ l₃ : List Ident} {i j : Ident}
    (hl : l = l₁ ++ i :: l₂ ++ j :: l₃) (hn : i.name = j.name) (m : List Binding) :
    Repeated (identBindings form k l ++ m) j.span :=
  ⟨identBindings form k l₁, binds form k i, identBindings form k l₂, binds form k j,
    identBindings form k l₃ ++ m, by simp [hl, identBindings, binds], hn, rfl, rfl⟩

/-- **The cases that scope.duplicate lists for the template.** For every each block, snippet block
    and await block of the template: two names in one each context pattern; a context name equal to
    the index name; a context or index name declared at the top level of the body; two snippet
    parameters; a snippet parameter name declared at the top level of the body; two names in one
    `{:then}` or `{:catch}` pattern; such a name declared at the top level of the branch. Each is
    reported at the second declaration. (Two declarations in one fragment, for example two
    snippets, or `{@const}` and a snippet: `two_bindings_reported`.) -/
theorem rows_reported {F : Scoped} (hF : InTemplate st c F) :
    (∀ b, Node.eachBlock b ∈ F.nodes →
      (∀ p l₁ i l₂ j l₃, b.context = some p → st.boundNames p = l₁ ++ i :: l₂ ++ j :: l₃ →
        i.name = j.name → diag .declaration_duplicate j.span ∈ check syn st o c) ∧
      (∀ p, b.context = some p → ∀ i ∈ st.boundNames p, ∀ j, b.index = some j →
        i.name = j.name → diag .declaration_duplicate j.span ∈ check syn st o c) ∧
      (∀ p, b.context = some p → ∀ i ∈ st.boundNames p, ∀ n ∈ b.body, ∀ d, Declares st .each n d →
        i.name = d.name → diag .declaration_duplicate d.span ∈ check syn st o c) ∧
      (∀ j, b.index = some j → ∀ n ∈ b.body, ∀ d, Declares st .each n d →
        j.name = d.name → diag .declaration_duplicate d.span ∈ check syn st o c)) ∧
    (∀ s, Node.snippetBlock s ∈ F.nodes →
      (∀ l₁ i l₂ j l₃, st.boundNames s.parameters = l₁ ++ i :: l₂ ++ j :: l₃ →
        i.name = j.name → diag .declaration_duplicate j.span ∈ check syn st o c) ∧
      (∀ i ∈ st.boundNames s.parameters, ∀ n ∈ s.body, ∀ d, Declares st .snippet n d →
        i.name = d.name → diag .declaration_duplicate d.span ∈ check syn st o c)) ∧
    (∀ b, Node.awaitBlock b ∈ F.nodes → ∀ cl p,
      b.thenClause = some cl ∨ b.catchClause = some cl → cl.pattern = some p →
      (∀ l₁ i l₂ j l₃, st.boundNames p = l₁ ++ i :: l₂ ++ j :: l₃ →
        i.name = j.name → diag .declaration_duplicate j.span ∈ check syn st o c) ∧
      (∀ i ∈ st.boundNames p, ∀ n ∈ cl.body, ∀ d, Declares st .awaitBranch n d →
        i.name = d.name → diag .declaration_duplicate d.span ∈ check syn st o c)) := by
  have report : ∀ {n : Node} {fr : Frame} {ns : List Node} {sp : Span}, n ∈ F.nodes →
      Opens st n fr ns → Repeated fr.bindings sp →
      diag .declaration_duplicate sp ∈ check syn st o c := fun hn ho hr =>
    duplicate_reported (.inl ⟨_, hF.opens hn ho, _, _, rfl, hr⟩)
  refine ⟨fun b hb => ⟨?_, ?_, ?_, ?_⟩, fun s hs => ⟨?_, ?_⟩, fun b hb cl p hcl hp => ⟨?_, ?_⟩⟩
  · intro p l₁ i l₂ j l₃ hp hl hn
    refine report hb (.eachBody b) ?_
    simp only [eachFrame, hp, List.append_assoc]
    exact repeated_idents hl hn _
  · intro p hp i hi j hj hn
    refine report hb (.eachBody b) ?_
    simp only [eachFrame, hp, hj, List.append_assoc]
    exact repeated_append (a := binds .eachItem .each i) (b := binds .eachIndex .each j)
      (mem_identBindings.mpr ⟨i, hi, rfl⟩)
      (List.mem_append_left _ (mem_identBindings.mpr ⟨j, List.mem_singleton.mpr rfl, rfl⟩)) hn rfl
  · intro p hp i hi n hm d hd hn
    refine report hb (.eachBody b) ?_
    simp only [eachFrame, hp]
    exact repeated_append (a := binds .eachItem .each i)
      (List.mem_append_left _ (mem_identBindings.mpr ⟨i, hi, rfl⟩))
      ((mem_fragDecls ..).mpr ⟨n, hm, hd⟩) hn (declares_scope hd).symm
  · intro j hj n hm d hd hn
    refine report hb (.eachBody b) ?_
    simp only [eachFrame, hj]
    exact repeated_append (a := binds .eachIndex .each j)
      (List.mem_append_right _
        (mem_identBindings.mpr ⟨j, List.mem_singleton.mpr rfl, rfl⟩)) ((mem_fragDecls ..).mpr ⟨n, hm, hd⟩) hn (declares_scope hd).symm
  · intro l₁ i l₂ j l₃ hl hn
    refine report hs (.snippet s) ?_
    exact repeated_idents hl hn _
  · intro i hi n hm d hd hn
    refine report hs (.snippet s) ?_
    exact repeated_append (a := binds .snippetParam .snippet i)
      (mem_identBindings.mpr ⟨i, hi, rfl⟩) ((mem_fragDecls ..).mpr ⟨n, hm, hd⟩) hn (declares_scope hd).symm
  · intro l₁ i l₂ j l₃ hl hn
    rcases hcl with hcl | hcl
    · refine report hb (.awaitThen b cl hcl) ?_
      simp only [awaitFrame, hp]; exact repeated_idents hl hn _
    · refine report hb (.awaitCatch b cl hcl) ?_
      simp only [awaitFrame, hp]; exact repeated_idents hl hn _
  · intro i hi n hm d hd hn
    rcases hcl with hcl | hcl
    · refine report hb (.awaitThen b cl hcl) ?_
      simp only [awaitFrame, hp]
      exact repeated_append (a := binds .thenValue .awaitBranch i)
        (mem_identBindings.mpr ⟨i, hi, rfl⟩) ((mem_fragDecls ..).mpr ⟨n, hm, hd⟩) hn (declares_scope hd).symm
    · refine report hb (.awaitCatch b cl hcl) ?_
      simp only [awaitFrame, hp]
      exact repeated_append (a := binds .catchError .awaitBranch i)
        (mem_identBindings.mpr ⟨i, hi, rfl⟩) ((mem_fragDecls ..).mpr ⟨n, hm, hd⟩) hn (declares_scope hd).symm

/-! ## scope.top-level-namespace -/

theorem mem_implicit (st : JsStatic) (declared : List Binding) :
    ∀ (l : List Ident) (seen : List String), ∀ b ∈ implicitBindings.go declared l seen,
      b.form = .let_ ∧ b.scope = .instance ∧ ∀ a ∈ declared, a.name ≠ b.name
  | [], _, b, h => by simp [implicitBindings.go] at h
  | i :: l, seen, b, h => by
    simp only [implicitBindings.go] at h
    split at h
    · exact mem_implicit st declared l seen b h
    · rename_i hc
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨rfl, rfl, fun a ha hn => hc ?_⟩
        have : declared.any (fun a => a.name == i.name) = true :=
          List.any_eq_true.mpr ⟨a, ha, by simpa using hn⟩
        simp [this]
      · exact mem_implicit st declared l _ b h

/-- **The declarations of the instance scope** (sec-scope-tree item 2, scope.import-hoisting): the
    declarations of the top-level statements of the instance script that are not imports, and the
    implicit declarations of its reactive statements, whose names no script declares
    (sec-legacy-reactive-implicit). No import is one of them. -/
theorem instance_scope_contents (st : JsStatic) (c : Component) (b : Binding) :
    b ∈ (instanceFrame st c).bindings ↔
      (∃ it ∈ itemsOf (instanceScript c), b ∈ itemBindings .instance it ∧ b.isImport = false) ∨
      b ∈ implicitBindings st c := by
  simp only [instanceFrame, List.mem_append, declaredInstanceBindings, List.mem_filter,
    List.mem_flatMap, Bool.not_eq_true']
  constructor
  · rintro (⟨⟨it, hit, hb⟩, hi⟩ | h)
    · exact .inl ⟨it, hit, hb, hi⟩
    · exact .inr h
  · rintro (⟨it, hit, hb, hi⟩ | h)
    · exact .inl ⟨⟨it, hit, hb⟩, hi⟩
    · exact .inr h

/-- No binding of the instance scope is an import (scope.import-hoisting). -/
theorem instance_scope_no_import {b : Binding} (h : b ∈ (instanceFrame st c).bindings) :
    b.isImport = false ∧ b.scope = .instance := by
  rcases (instance_scope_contents st c b).mp h with ⟨it, _, hb, hi⟩ | h
  · refine ⟨hi, ?_⟩
    cases it <;> simp only [itemBindings, List.mem_flatMap, List.mem_map, List.mem_singleton,
      List.not_mem_nil] at hb
    · obtain ⟨_, _, _, _, rfl⟩ := hb; rfl
    · subst hb; rfl
    · subst hb; rfl
    · obtain ⟨_, _, rfl⟩ := hb; rfl
  · obtain ⟨h1, h2, _⟩ := mem_implicit st _ _ _ b h
    exact ⟨by simp [Binding.isImport, h1], h2⟩

/-- **scope.top-level-namespace**, in both directions: a snippet block or a declaration tag at the
    top level of the root fragment declares `d` (`rootDecls = l₁ ++ d :: l₂` are the declarations of
    the root fragment in order). `declaration_duplicate` is reported at `d` exactly when a top-level
    statement of the instance script other than an import declares its name, or a reactive statement
    declares it implicitly; or for one of the two other reasons, a declaration before it in the root
    fragment (scope.duplicate) or a store subscription (scope.top-level-snippet-dollar). -/
theorem top_level_namespace_iff (hds : DistinctSpans syn st c) {l₁ l₂ : List Binding} {d : Binding}
    (hl : fragDecls st .template c.fragment = l₁ ++ d :: l₂) (hf : SharesNamespace d.form) :
    diag .declaration_duplicate d.span ∈ check syn st o c ↔
      (∃ it ∈ itemsOf (instanceScript c), ∃ b ∈ itemBindings .instance it,
        b.isImport = false ∧ b.name = d.name) ∨
      (∃ b ∈ implicitBindings st c, b.name = d.name) ∨
      (∃ a ∈ l₁, a.name = d.name) ∨ SubscriptionDuplicate (mkCtx syn st o c) d.span := by
  have hl' : (rootFrame st c).bindings = l₁ ++ d :: l₂ := by
    simp only [rootFrame, plainFrame, List.nil_append]; exact hl
  rw [template_duplicate_iff hds (inTemplate_root st c) rfl hl']
  have hsc : ∀ b ∈ fragDecls st .template c.fragment, b.scope = .template := fun b hb => by
    obtain ⟨_, _, hb⟩ := (mem_fragDecls ..).mp hb; exact declares_scope hb
  constructor
  · rintro (⟨a, ha, h, _⟩ | ⟨_, _, b, hb, hn⟩ | h)
    · exact .inr (.inr (.inl ⟨a, ha, h⟩))
    · rcases (instance_scope_contents st c b).mp hb with ⟨it, hit, hb, hi⟩ | hb
      · exact .inl ⟨it, hit, b, hb, hi, hn⟩
      · exact .inr (.inl ⟨b, hb, hn⟩)
    · exact .inr (.inr (.inr h))
  · rintro (⟨it, hit, b, hb, hi, hn⟩ | ⟨b, hb, hn⟩ | h | h)
    · exact .inr (.inl ⟨rfl, hf, b,
        (instance_scope_contents st c b).mpr (.inl ⟨it, hit, hb, hi⟩), hn⟩)
    · exact .inr (.inl ⟨rfl, hf, b, (instance_scope_contents st c b).mpr (.inr hb), hn⟩)
    · obtain ⟨a, ha, h⟩ := h
      exact .inl ⟨a, ha, h, by rw [hsc a (by rw [hl]; simp [ha]), hsc d (by rw [hl]; simp)]⟩
    · exact .inr (.inr h)

/-! ## scope.instance-shadows-module -/

/-- **A declaration of the instance script is not a duplicate of one of the module script**
    (scope.instance-shadows-module): for a declaration `b` of a top-level statement of the instance
    script that is not an import, `check` never reports `declaration_duplicate` at `b`, whatever
    the module script and the template declare; and it reports `declaration_duplicate_module_import`
    at `b` exactly when `b` is declared by a variable declaration at the top level (`b` is in the
    text of the declaration, unlike a hoisted `var`, sec-annex-d-static-javascript) and an import declaration of the
    module script declares the same name (the exception of scope.module-import-conflict). For an
    import declaration, the other exception, see `import_duplicate_reported`. -/
theorem instance_not_duplicate (hds : DistinctSpans syn st c) {it : TopLevelItem}
    (hit : it ∈ itemsOf (instanceScript c)) {b : Binding} (hb : b ∈ itemBindings .instance it)
    (hi : b.isImport = false) :
    diag .declaration_duplicate b.span ∉ check syn st o c ∧
    (diag .declaration_duplicate_module_import b.span ∈ check syn st o c ↔
      (∃ k ds exported js, it = .variableDecl k ds exported js ∧ js.span.contains b.span = true) ∧
        ∃ it' ∈ itemsOf (moduleScript c), ∃ a ∈ itemBindings .module it', a.form = .import_ ∧
          a.name = b.name) := by
  obtain ⟨hnd, hcls⟩ := hds
  have hI := item_span_mem hit hb
  have hall : b.span ∈ scopeSpans st c := by
    unfold scopeSpans; simp only [List.mem_append]; exact .inr hI
  unfold declSpans scopeSpans at hnd
  rw [List.nodup_append, List.nodup_append, List.nodup_append] at hnd
  obtain ⟨⟨⟨_, _, _⟩, hn3, hti⟩, _, hbo⟩ := hnd
  -- the declaration of the script at the position of `b` is `b`
  have uniq : ∀ {it' : TopLevelItem}, it' ∈ itemsOf (instanceScript c) → ∀ {k : ScopeKind}
      {b' : Binding}, b' ∈ itemBindings k it' → b'.span = b.span →
      it' = it ∧ b'.name = b.name ∧ b'.isImport = b.isImport := by
    intro it' hit' k b' hb' hs
    have hmap : ∀ (k' : ScopeKind) (it : TopLevelItem), (itemBindings k' it).map (·.span) =
        (itemBindings .module it).map (·.span) := by
      intro k' it; cases it <;> simp [itemBindings, List.map_flatMap, Function.comp_def]
    have heq : it' = it := nodup_flatMap_inj hn3 hit' hit (y := b.span)
      (by rw [← hmap k]; exact List.mem_map.mpr ⟨b', hb', hs⟩)
      (by rw [← hmap .instance]; exact List.mem_map.mpr ⟨b, hb, rfl⟩)
    subst heq
    refine ⟨rfl, ?_⟩
    have hno := nodup_flatMap_part hn3 hit'
    have hto : ∀ (k' : ScopeKind) {x : Binding}, x ∈ itemBindings k' it' →
        { x with scope := .module } ∈ itemBindings .module it' := by
      intro k' x hx
      cases it' <;> simp only [itemBindings, List.mem_flatMap, List.mem_map, List.mem_singleton,
        List.not_mem_nil] at hx ⊢
      · obtain ⟨dc, hdc, i, hi, rfl⟩ := hx; exact ⟨dc, hdc, i, hi, rfl⟩
      · subst hx; rfl
      · subst hx; rfl
      · obtain ⟨s, hs, rfl⟩ := hx; exact ⟨s, hs, rfl⟩
    have := Unified.nodup_map_inj _ hno (hto k hb') (hto .instance hb) hs
    have h1 := congrArg Binding.name this
    have h2 := congrArg Binding.isImport this
    exact ⟨h1, h2⟩
  constructor
  · intro h
    rw [duplicate_iff (hcls _ hall)] at h
    rcases h with ⟨G, hG, fr', env', he', m₁, a, m₂, b', m₃, hm, hn, _, hs⟩ | ⟨it', hit', b', hb', hf, hs, _⟩ |
      ⟨n, hn, d', hd', hf, hs, b', hbm, hbn⟩ | ⟨f, hf, m₁, b', m₂, hm, hs, hdb, _⟩ | ⟨s, hs, hsp, _⟩
    · exact hti _ (List.mem_append_left _ (template_span_mem hG he' (d := b') (by rw [hm]; simp)))
        _ hI hs
    · obtain ⟨_, _, h⟩ := uniq hit' hb' hs
      rw [hi] at h; simp [Binding.isImport, hf] at h
    · exact hti _ (List.mem_append_left _ (template_span_mem (inTemplate_root st c) rfl (d := d')
        ((plain_scope_contents ..).mpr (.inr ⟨n, hn, hd'⟩)))) _ hI hs
    · exact hbo _ (List.mem_append_right _ hI) _ (body_span_mem hf (by rw [hm]; simp) hdb) hs.symm
    · exact hti _ (List.mem_append_left _ (template_span_mem (inTemplate_root st c) rfl
        (d := binds .snippet .template s.name)
        ((plain_scope_contents ..).mpr (.inr ⟨_, hs, .snippet s⟩)))) _ hI hsp
  · rw [module_import_conflict_iff]
    constructor
    · rintro ⟨k, ds, exp, js, hit', dc, hdc, i, hii, hs, hw, it', hit'', a, ha, hf, hn⟩
      obtain ⟨rfl, hnm, _⟩ := uniq hit' (k := .instance) (b' :=
        { name := i.name, span := i.span, form := varForm k, scope := .instance, init := dc.init,
          exported := exp })
        (List.mem_flatMap.mpr ⟨dc, hdc, List.mem_map.mpr ⟨i, hii, rfl⟩⟩) hs
      exact ⟨⟨_, _, _, _, rfl, hs ▸ hw⟩, it', hit'', a, ha, hf, hn.trans hnm⟩
    · rintro ⟨⟨k, ds, exp, js, rfl, hw⟩, it', hit'', a, ha, hf, hn⟩
      obtain ⟨dc, hdc, hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨i, hii, rfl⟩ := List.mem_map.mp hb
      exact ⟨k, ds, exp, js, hit, dc, hdc, i, hii, rfl, hw, it', hit'', a, ha, hf, hn⟩

/-- An import declaration of the instance script (the second exception of
    scope.instance-shadows-module, scope.duplicate, scope.import-hoisting): it declares in the
    module scope, so the name of a declaration of the module script, other than by a type-only
    import, is reported. -/
theorem import_duplicate_reported {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript c))
    {b : Binding} (hb : b ∈ itemBindings .module it) (hf : b.form = .import_)
    {it' : TopLevelItem} (hit' : it' ∈ itemsOf (moduleScript c)) {a : Binding}
    (ha : a ∈ itemBindings .module it') (hn : a.name = b.name)
    (ht : a.form ≠ .typeImport) : diag .declaration_duplicate b.span ∈ check syn st o c :=
  duplicate_reported (.inr (.inl ⟨it, hit, b, hb, hf, rfl, it', hit', a, ha, hn, ht⟩))

theorem lookup_of_mem {fr : Frame} {b : Binding} (h : b ∈ fr.bindings) :
    ∃ b', fr.lookup b.name = some b' ∧ b' ∈ fr.bindings ∧ b'.name = b.name := by
  cases hl : fr.lookup b.name with
  | none =>
    have := List.find?_eq_none.mp hl b h
    simp at this
  | some b' =>
    exact ⟨b', rfl, List.mem_of_find?_eq_some hl, by simpa using List.find?_some hl⟩

/-- **Within the instance script and the template, the name resolves to the instance binding**
    (scope.instance-shadows-module): let `b` be a declaration of a top-level statement of the
    instance script that is not an import, in a component without duplicate declarations. Whatever
    the module script declares, a reference with the name of `b` in the instance script denotes a
    declaration of the instance scope with that name (`b` itself when `b` is the only one: only
    `var` may declare a name twice); and so does a reference in the template, when no scope of the
    template between the reference and the instance scope declares the name (scope.shadowing). -/
theorem instance_shadows_module (hacc : ∀ sp, diag .declaration_duplicate sp ∉ check syn st o c)
    {it : TopLevelItem} (hit : it ∈ itemsOf (instanceScript c)) {b : Binding}
    (hb : b ∈ itemBindings .instance it) (hi : b.isImport = false) :
    ∃ b', b' ∈ (instanceFrame st c).bindings ∧ b'.name = b.name ∧ b'.scope = .instance ∧
      ((∀ a ∈ (instanceFrame st c).bindings, a.name = b.name → a = b) → b' = b) ∧
      ∀ r ∈ refOccs syn st c, r.name = b.name →
        (r.occ.place = .instanceScript → r.binding = some b') ∧
        (r.occ.place = .template → ∃ pre, pre ≠ [] ∧ r.occ.env = pre ++ instanceScopeEnv st c ∧
          ((∀ fr ∈ pre, fr.lookup b.name = none) → r.binding = some b')) := by
  have hbm : b ∈ (instanceFrame st c).bindings :=
    (instance_scope_contents st c b).mpr (.inl ⟨it, hit, hb, hi⟩)
  obtain ⟨b', hl, hm, hn⟩ := lookup_of_mem hbm
  refine ⟨b', hm, hn, (instance_scope_no_import hm).2, fun hu => hu b' hm hn, ?_⟩
  -- no snippet of the root fragment has the name
  have htop : (topSnippetFrame c).lookup b.name = none := by
    cases ht : (topSnippetFrame c).lookup b.name with
    | none => rfl
    | some s =>
      have hmem := List.mem_of_find?_eq_some ht
      have hsn : s.name = b.name := by simpa using List.find?_some ht
      simp only [topSnippetFrame, List.mem_filterMap] at hmem
      obtain ⟨n, hnf, hsb⟩ := hmem
      cases n with
      | snippetBlock sb =>
        simp only at hsb
        split at hsb
        · cases hsb
        · cases hsb
          exact absurd (duplicate_reported (.inr (.inr (.inl ⟨_, hnf, _, .snippet sb, .inl rfl, rfl,
            b, hbm, hsn.symm⟩)))) (hacc _)
      | _ => cases hsb
  have henv : resolve (instanceScopeEnv st c) b.name = some b' := by
    simp only [instanceScopeEnv, resolve, hl]
  intro r hr hrn
  have hrn : r.ref.name = b.name := hrn
  unfold refOccs at hr
  rcases List.mem_append.mp hr with hr | hr
  · obtain ⟨f, hf, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨jr, _, rfl⟩ := List.mem_map.mp hr
    constructor
    · intro hp
      have hpl : f.place = .instanceScript := by dsimp only at hp; split at hp <;> exact hp
      rcases fragOccs_env st c f hf with ⟨h, _⟩ | ⟨h, he⟩ | ⟨h, _⟩
      · rw [h] at hpl; cases hpl
      · unfold RefOcc.binding
        dsimp only at hrn ⊢
        rw [h]; simp only [hrn]
        rw [ite_eq_right (by decide), he]
        simp only [instanceEnv, resolve, htop, hl]
      · rw [h] at hpl; cases hpl
    · intro hp
      have hpt : f.place = .template := by
        dsimp only at hp; split at hp <;> exact hp
      have hne : (if f.place == Place.moduleScript then
          { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f) = f := by
        rw [hpt]; rfl
      obtain ⟨pre, hne', he, hres⟩ := template_resolve st c f hf hpt
      refine ⟨pre, hne', ?_, fun h => ?_⟩
      · dsimp only; rw [hne, he]
      · unfold RefOcc.binding
        dsimp only at hrn ⊢
        rw [hne, hrn, hres _ h, henv]
  · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨hp, he⟩ : r.occ.place = .template ∧ r.occ.env = v.env := by
      unfold nameRefs at hr
      obtain ⟨n, _, hr⟩ := List.mem_flatMap.mp hr
      cases n with
      | element e =>
        dsimp only at hr
        rcases List.mem_append.mp hr with hr | hr
        · split at hr
          · rw [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩
          · cases hr
        · obtain ⟨a, _, hr⟩ := List.mem_flatMap.mp hr
          split at hr
          · split at hr
            all_goals first
              | (rw [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩)
              | (split at hr
                 · rw [List.mem_singleton] at hr; subst hr; exact ⟨rfl, rfl⟩
                 · cases hr)
              | cases hr
          · cases hr
      | _ => cases hr
    refine ⟨fun h => (by rw [hp] at h; cases h), fun _ => ?_⟩
    obtain ⟨pre, hpre⟩ := fragVisits_env st c v hv
    refine ⟨pre ++ [rootFrame st c], by simp, by rw [he, hpre]; simp [rootEnv, instanceScopeEnv],
      fun h => ?_⟩
    unfold RefOcc.binding
    rw [hrn, he, hpre]
    have : pre ++ rootEnv st c = (pre ++ [rootFrame st c]) ++ instanceScopeEnv st c := by
      simp [rootEnv, instanceScopeEnv]
    rw [this, resolve_append_of_none h, henv]

end SvelteStatic.Pkg03Scoping02
