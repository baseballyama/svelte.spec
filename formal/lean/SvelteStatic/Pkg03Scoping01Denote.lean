/-
  Annex D.5 (SvelteStatic), package 03-scoping-01: the theorems about class expressions
  (scope.class-expression) and about the references of a fragment (scope.expr.scope,
  sec-resolvebinding) on the structure of the syntax trees (Pkg03Scoping01Place.lean), and
  `componentTargets`, the output of `scopes`, against the references that `check` reads.
-/
import SvelteStatic.Pkg03Scoping01Class
import SvelteStatic.Pkg03Scoping01Place

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## scope.class-expression on the tree -/

theorem class_walk_sub {roots : List Es} {r : Es} (hr : r ∈ roots) {ns : List Ident}
    {sup ms : List Es} {s : Span} (hne : ns ≠ [])
    (hs : Stands false r false (.cls false ns sup ms s)) :
    ∃ c, (∀ it ∈ walkList .expr (classCtx c s) (sup ++ ms), it ∈ analyze roots) ∧
      ∀ i ∈ ns, Item.decl i.name i.span .className (c.push ⟨s, .classScope⟩) [] ∈
        analyze roots := by
  obtain ⟨m, c, hm, hsub⟩ := stands_walk hs .expr Es.Ctx.root rfl
  have hne' : ns.isEmpty = false := by cases ns <;> first | rfl | exact absurd rfl hne
  refine ⟨c, fun it hit => ?_, fun i hi => ?_⟩
  · refine mem_walkList.mpr ⟨r, hr, hsub it ((mem_walk m c _ it).1 ?_)⟩
    obtain ⟨e, he, hit⟩ := mem_walkList.mp hit
    refine ⟨(.expr, classCtx c s, e), ?_, hit⟩
    simp only [calls, hm, Bool.false_eq_true, ↓reduceIte, hne', Bool.not_false, Bool.and_self]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  · refine mem_walkList.mpr ⟨r, hr, hsub _ ?_⟩
    cases m <;> first
      | (simp [isDecl] at hm; done)
      | (simp only [walk]
         exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨i, hi, by simp⟩))))

/-- **The name of a class expression is visible in all of the class** (scope.class-expression):
    for every identifier reference with the name of the class expression that stands in its body or
    heritage `b`, at any depth (`Uses`: a method, a field, a static block, a nested function), the
    analysis has this reference, and it denotes the class name, whatever the scopes `env` of the
    component declare and whatever the scopes around the class declare, unless a scope inside the
    class expression declares the name. -/
theorem class_name_in_body {roots : List Es} (hu : DistinctClasses roots) {r : Es}
    (hr : r ∈ roots) {nm : Ident} {sup ms : List Es} {s : Span}
    (hs : Stands false r false (.cls false [nm] sup ms s)) {b : Es} (hb : b ∈ sup ++ ms)
    {sp : Span} (huse : Uses false b ⟨nm.name, sp⟩) :
    ∃ x ∈ refs (analyze roots), x.name = nm.name ∧ x.sp = sp ∧ InClass sup ms s x ∧
      ((∀ pre post, x.ctx.chain = pre ++ ⟨s, .classScope⟩ :: post →
        ∀ t ∈ pre, ∀ d ∈ decls (analyze roots), d.scope = t → d.name ≠ nm.name) →
      ∀ f env, within f s = true →
        denote (decls (analyze roots)) f env x = .inner nm.name nm.span .className) := by
  obtain ⟨c, hsub, _⟩ := class_walk_sub hr (by simp) hs
  obtain ⟨x, hx, hn, hsp⟩ := (walk_refs .expr (classCtx c s) b nm.name sp).mpr huse
  have hin : x ∈ refs (walkList .expr (classCtx c s) (sup ++ ms)) :=
    mem_refs.mpr (mem_walkList.mpr ⟨b, hb, mem_refs.mp hx⟩)
  have hx' : x ∈ refs (analyze roots) := mem_refs.mpr (hsub _ (mem_refs.mp hin))
  refine ⟨x, hx', hn, hsp, ⟨c, hin⟩, fun hinner f env hf => ?_⟩
  exact class_name_denoted hu ⟨r, hr, (stands_sub hs)⟩ hx' ⟨c, hin⟩ hn hinner hf env

/-- **A reference in the class denotes it when nothing else in the script or expression declares
    the name** (scope.class-expression), a case of `class_name_in_body` whose condition is on the
    syntax tree only: the scopes `env` of the component may declare the name. -/
theorem class_name_sole {roots : List Es} {r : Es} (hr : r ∈ roots) {nm : Ident}
    {sup ms : List Es} {s : Span} (hs : Stands false r false (.cls false [nm] sup ms s))
    (hsole : ∀ r' ∈ roots, ∀ b' e' i, Stands false r' b' e' → i ∈ declared b' e' →
      i.name = nm.name → e' = .cls false [nm] sup ms s)
    {b : Es} (hb : b ∈ sup ++ ms) {sp : Span} (huse : Uses false b ⟨nm.name, sp⟩) :
    ∃ x ∈ refs (analyze roots), x.name = nm.name ∧ x.sp = sp ∧ ∀ f env, within f s = true →
      denote (decls (analyze roots)) f env x = .inner nm.name nm.span .className := by
  obtain ⟨c, hsub, hdecl⟩ := class_walk_sub hr (by simp) hs
  obtain ⟨x, hx, hn, hsp⟩ := (walk_refs .expr (classCtx c s) b nm.name sp).mpr huse
  have hin : x ∈ refs (walkList .expr (classCtx c s) (sup ++ ms)) :=
    mem_refs.mpr (mem_walkList.mpr ⟨b, hb, mem_refs.mp hx⟩)
  refine ⟨x, mem_refs.mpr (hsub _ (mem_refs.mp hin)), hn, hsp, fun f env hf => ?_⟩
  obtain ⟨pre, post, hch⟩ := inClass_chain ⟨c, hin⟩
  have hd0 : (⟨nm.name, nm.span, .className, c.push ⟨s, .classScope⟩, []⟩ : Decl) ∈
      decls (analyze roots) := mem_decls.mpr (hdecl nm (by simp))
  have hs0 : (⟨nm.name, nm.span, .className, c.push ⟨s, .classScope⟩, []⟩ : Decl).scope =
      ⟨s, .classScope⟩ := by
    simp [Decl.scope, declScopeOf, headScope, Es.Ctx.push]
    intro h; cases h
  cases hres : x.resolved (decls (analyze roots)) with
  | none =>
    have := resolveIn_none _ _ _ hres ⟨s, .classScope⟩ (by rw [hch]; simp) _ hd0
    exact absurd hn.symm (by simpa [hs0] using this)
  | some d =>
    obtain ⟨_, _, _, hdm, hdn, _⟩ := resolveIn_innermost _ _ _ _ hres
    obtain ⟨r', hr', hit⟩ := mem_walkList.mp (mem_decls.mp hdm)
    obtain ⟨b', e', hst, ho⟩ := walk_stands r' _ _ _ hit
    obtain ⟨hi, hcl⟩ := ho.2 _ _ _ _ _ rfl
    have he := hsole r' hr' b' e' _ hst hi (hdn.trans hn)
    obtain ⟨hf', c0, hc0⟩ := hcl _ _ _ _ he
    have hsc : d.scope = ⟨s, .classScope⟩ := by
      simp [Decl.scope, declScopeOf, headScope, hf', hc0, Es.Ctx.push]
      intro h; cases h
    have hi' : (⟨d.name, d.sp⟩ : Ident) = nm := by
      rw [he] at hi
      cases b' with
      | true => simp [declared] at hi
      | false => simpa [declared] using hi
    have hin' : scopeIn f d.scope = true := by
      rw [hsc]; unfold scopeIn; simp only [hf, Bool.and_true]; rfl
    simp only [denote, hres, hin', ↓reduceIte, hf']
    rw [← hi']

/-- **Outside the class its name does not denote it** (scope.class-expression: "nowhere else"): a
    reference that denotes the name of a class expression is an identifier reference that stands
    in the body or heritage of a class expression with this name. -/
theorem class_name_nowhere_else {roots : List Es} (hu : DistinctClasses roots) {x : Ref}
    (hx : x ∈ refs (analyze roots)) {f : Span} {env : Env} {n : String} {sp : Span}
    (h : denote (decls (analyze roots)) f env x = .inner n sp .className) :
    ∃ ns sup ms s, Occurs roots (.cls false ns sup ms s) ∧ ⟨n, sp⟩ ∈ ns ∧ x.name = n ∧
      ∃ b ∈ sup ++ ms, Uses false b ⟨x.name, x.sp⟩ := by
  unfold denote at h
  split at h
  · rename_i d hd
    split at h
    · injection h with h1 h2 hf
      subst h1; subst h2
      obtain ⟨j, js, sup, ms, s, hO, hj, c, hin⟩ := class_name_only_inside hu hx hd hf
      obtain ⟨b, hb, hit⟩ := mem_walkList.mp (mem_refs.mp hin)
      obtain ⟨_, _, _, _, hdn, _⟩ := resolveIn_innermost _ _ _ _ hd
      exact ⟨_, sup, ms, s, hO, hj, hdn.symm, b, hb,
        (walk_refs .expr _ b _ _).mp ⟨x, mem_refs.mpr hit, rfl, rfl⟩⟩
    · cases hr : resolve env x.name <;> rw [hr] at h <;> cases h
  · cases hr : resolve env x.name <;> rw [hr] at h <;> cases h

/-! ## The references of a fragment and of a component -/

theorem groupFor_analysed {gs : List Group} {f : Span} {g : Group} {A : List Item}
    (h : groupFor (analysed gs) f = some (g, A)) : g ∈ gs ∧ A = analyze g.roots := by
  have := List.mem_of_find?_eq_some h
  obtain ⟨g', hg, he⟩ := List.mem_map.mp this
  cases he
  exact ⟨hg, rfl⟩

/-- **The references of a fragment are its identifier references** (scope.expr.scope,
    sec-resolvebinding): for a fragment that the analysis covers, `scopes` lists `n` at `sp`
    exactly when an identifier reference `n` stands at `sp` in the syntax trees of its group,
    inside the span of the fragment. None is left out, also inside functions and classes. -/
theorem fragTargets_complete {gs : List Group} {t : SyntaxTable} {f : FragOcc}
    {e : FragmentEntry} {g : Group} {A : List Item} (he : t.fragment? f.js = some e)
    (hg : groupFor (analysed gs) e.span = some (g, A)) (n : String) (sp : Span) :
    (∃ x ∈ fragTargets gs t f, x.name = n ∧ x.span = sp) ↔
      (∃ r ∈ g.roots, Uses false r ⟨n, sp⟩) ∧ within f.js.span sp = true := by
  rw [← analyze_refs, ← (groupFor_analysed hg).2]
  simp only [fragTargets, he, Option.bind, hg, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨_, ⟨x, ⟨hx, hw⟩, rfl⟩, rfl, rfl⟩; exact ⟨⟨x, hx, rfl, rfl⟩, hw⟩
  · rintro ⟨⟨x, hx, rfl, rfl⟩, hw⟩; exact ⟨_, ⟨x, ⟨hx, hw⟩, rfl⟩, rfl, rfl⟩

/-- **`scopes` prints what `check` resolves** (scope.expr.scope, scope.resolution): when every
    fragment is covered, the references of `componentTargets` that denote a binding of the
    component, or nothing, are the references that `check` reads, each with the binding that
    ResolveBinding gives there. The theorems about `Reported` and about `refOccs` are therefore
    about the output that the generated tests use. -/
theorem componentTargets_check {gs : List Group} {t : SyntaxTable} {st : JsStatic} {c : Component}
    (hcov : ∀ f ∈ fragOccs st c,
      (deriveSyntax (analysed gs) t).toJsSyntax.references f.js = [] ∧ fragTargets gs t f = [] ∨
      ∃ e g A, t.fragment? f.js = some e ∧ groupFor (analysed gs) e.span = some (g, A))
    (n : String) (sp : Span) (p : Place) (b : Option Binding) :
    (⟨n, sp, p, .ofBinding b⟩ : ScopeRef) ∈ componentTargets gs t st c ↔
      ∃ r ∈ refOccs (deriveSyntax (analysed gs) t).toJsSyntax st c,
        r.name = n ∧ r.ref.span = sp ∧ r.occ.place = p ∧ r.binding = b := by
  have hinj : ∀ o o' : Option Binding, Target.ofBinding o = .ofBinding o' → o = o' := by
    intro o o' h; cases o <;> cases o' <;> cases h <;> rfl
  have hempty : ∀ f f' : FragOcc, f'.js = f.js → fragTargets gs t f = [] →
      fragTargets gs t f' = [] := by
    intro f f' hj h
    unfold fragTargets at h ⊢
    rw [hj]
    split at h
    · rw [List.map_eq_nil_iff] at h ⊢; exact h
    · rfl
  simp only [componentTargets, refOccs, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨f, hf, h⟩ | ⟨v, hv, h⟩)
    · have hjs : (withModuleSnippets (deriveSyntax (analysed gs) t).toJsSyntax st c f).js = f.js := by
        unfold withModuleSnippets; split <;> rfl
      rcases hcov f hf with ⟨_, h0⟩ | ⟨e, g, A, he, hg⟩
      · rw [hempty f _ hjs h0] at h; cases h
      · have hp : p = (withModuleSnippets (deriveSyntax (analysed gs) t).toJsSyntax st c f).place := by
          unfold fragTargets at h
          split at h
          · obtain ⟨x, _, hx⟩ := List.mem_map.mp h
            injection hx with _ _ h3; exact h3.symm
          · cases h
        subst hp
        obtain ⟨r, hr, h1, h2, h3⟩ := (fragTargets_iff gs t _ (by rw [hjs]; exact he) hg n sp b).mp h
        refine ⟨⟨r, _⟩, .inl ⟨f, hf, ?_⟩, h1, h2, rfl, h3⟩
        exact List.mem_map.mpr ⟨r, hr, rfl⟩
    · obtain ⟨r, hr, he⟩ := List.mem_map.mp h
      injection he with h1 h2 h3 h4
      exact ⟨r, .inr ⟨v, hv, hr⟩, h1, h2, h3, hinj _ _ h4⟩
  · rintro ⟨r, ⟨f, hf, h⟩ | ⟨v, hv, h⟩, rfl, rfl, rfl, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have hjs : (withModuleSnippets (deriveSyntax (analysed gs) t).toJsSyntax st c f).js = f.js := by
        unfold withModuleSnippets; split <;> rfl
      have hx : x ∈ (deriveSyntax (analysed gs) t).toJsSyntax.references
          (withModuleSnippets (deriveSyntax (analysed gs) t).toJsSyntax st c f).js := hx
      rw [hjs] at hx
      rcases hcov f hf with ⟨h0, _⟩ | ⟨e, g, A, he, hg⟩
      · rw [h0] at hx; cases hx
      · refine .inl ⟨f, hf, ?_⟩
        exact (fragTargets_iff gs t (withModuleSnippets _ st c f) (by rw [hjs]; exact he) hg _ _ _).mpr
          ⟨x, by rw [hjs]; exact hx, rfl, rfl, rfl⟩
    · exact .inr ⟨v, hv, List.mem_map.mpr ⟨r, h, rfl⟩⟩

end SvelteStatic.Pkg03Scoping01
