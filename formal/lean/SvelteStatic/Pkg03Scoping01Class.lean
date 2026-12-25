/-
  Annex D.5 (SvelteStatic), package 03-scoping-01: the name of a class expression
  (scope.class-expression) in the scope analysis of the scripts and expressions, and what every
  reference of a component denotes, inside a script or expression or in the scopes of the
  component (`componentTargets`, the function that the subcommand `scopes` runs).
-/
import SvelteStatic.Pkg03Scoping01ClassWalk
import SvelteStatic.Pkg03Scoping01Scripts
import SvelteStatic.Unified

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows

/-! ## The class scope -/

/-- Whether a node is a class expression that has a name (sec-scope-tree item 6). -/
def isNamedClass : Es → Bool
  | .cls false (_ :: _) _ _ _ => true
  | _ => false

/-- The spans of the named class expressions of the syntax trees. -/
def classSpans (roots : List Es) : List Span := ((nodesL roots).filter isNamedClass).map Es.span

/-- Two named class expressions are at different positions (sec-annex-d-core: spans of code
    points), a property of every syntax tree that a parser gives; the subcommand `scopes`
    evaluates it on every input. -/
def DistinctClasses (roots : List Es) : Prop := (classSpans roots).Nodup

instance (roots : List Es) : Decidable (DistinctClasses roots) := by
  unfold DistinctClasses; infer_instance

/-- The node `e` occurs in one of the trees. -/
def Occurs (roots : List Es) (e : Es) : Prop := ∃ r ∈ roots, Sub e r

theorem class_unique {roots : List Es} (hu : DistinctClasses roots) {j j' : Ident}
    {js js' : List Ident} {sup sup' ms ms' : List Es} {s : Span}
    (h : Occurs roots (.cls false (j :: js) sup ms s))
    (h' : Occurs roots (.cls false (j' :: js') sup' ms' s)) :
    j :: js = j' :: js' ∧ sup = sup' ∧ ms = ms' := by
  have m := List.mem_filter.mpr ⟨(mem_nodesL_iff _ _).mpr h, (rfl : isNamedClass _ = true)⟩
  have m' := List.mem_filter.mpr ⟨(mem_nodesL_iff _ _).mpr h', (rfl : isNamedClass _ = true)⟩
  have he := nodup_map_inj Es.span hu m m' rfl
  injection he with _ h1 h2 h3
  exact ⟨h1, h2, h3⟩

theorem mem_refs {A : List Item} {x : Ref} :
    x ∈ refs A ↔ Item.ref x.name x.sp x.role x.ctx x.head x.updateRoot x.pat ∈ A := by
  unfold refs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨it, h, hx⟩
    cases it <;> cases hx
    exact h
  · intro h; exact ⟨_, h, rfl⟩

theorem mem_decls {A : List Item} {d : Decl} :
    d ∈ decls A ↔ Item.decl d.name d.sp d.form d.ctx d.init ∈ A := by
  unfold decls
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨it, h, hx⟩
    cases it <;> cases hx
    exact h
  · intro h; exact ⟨_, h, rfl⟩

/-- The reference `x` of the analysis stands in the heritage or in the body of the class
    expression with the heritage `sup`, the members `ms` and the span `s`: it comes from the
    analysis of these nodes. -/
def InClass (sup ms : List Es) (s : Span) (x : Ref) : Prop :=
  ∃ c, x ∈ refs (walkList .expr (classCtx c s) (sup ++ ms))

theorem step_chain {a b : Es.Ctx} (h : Step a b) : ∃ l, b.chain = l ++ a.chain := by
  cases h with
  | push s _ _ => exact ⟨[s], rfl⟩
  | enter s _ _ _ => exact ⟨[s], rfl⟩
  | fn _ _ => exact ⟨[], rfl⟩
  | flags _ h1 _ _ => exact ⟨[], h1⟩

theorem reach_chain {a b : Es.Ctx} (h : Reach a b) : ∃ l, b.chain = l ++ a.chain := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | head st _ ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨m, hm⟩ := step_chain st
    exact ⟨l ++ m, by rw [hl, hm, List.append_assoc]⟩

/-- The class scope is in the scope chain of every reference of the heritage and of the body of a
    class expression, around the scopes that the class creates (sec-scope-tree item 6). -/
theorem inClass_chain {sup ms : List Es} {s : Span} {x : Ref} (h : InClass sup ms s x) :
    ∃ pre post, x.ctx.chain = pre ++ ⟨s, .classScope⟩ :: post := by
  obtain ⟨c, h⟩ := h
  have hok := walkList_ok .expr (classCtx c s) (sup ++ ms)
    (headOk_tag _ s .classBody rfl) trivial _ (mem_refs.mp h)
  obtain ⟨l, hl⟩ := reach_chain (hok.1 _ rfl)
  exact ⟨l ++ [⟨s, .classBody⟩], c.chain, by simp [hl, classCtx, Es.Ctx.push]⟩

theorem root_no_class (s : Span) : (⟨s, .classScope⟩ : ScopeId) ∉ Es.Ctx.root.chain := by
  simp [Es.Ctx.root, outerScope]

/-- Every declaration of a class scope is the name of the class expression that creates it. -/
theorem classScope_decl {roots : List Es} {d : Decl} (hd : d ∈ decls (analyze roots)) {s : Span}
    (hs : d.scope = ⟨s, .classScope⟩ ∨ d.form = .className) :
    ∃ j js sup ms s', Occurs roots (.cls false (j :: js) sup ms s') ∧
      ⟨d.name, d.sp⟩ ∈ j :: js ∧ d.scope = ⟨s', .classScope⟩ ∧ d.form = .className := by
  have hf : d.form = .className := by
    rcases hs with hs | hs
    · exact (decl_scope_class_only (mem_decls.mp hd)).mp (by
        have : declScopeOf d.form d.ctx = ⟨s, .classScope⟩ := hs
        rw [this])
    · exact hs
  have hm := mem_decls.mp hd
  rw [hf] at hm
  obtain ⟨e, he, hcl⟩ := walkList_class .expr Es.Ctx.root roots trivial _ hm
  obtain ⟨j, js, sup, ms, s', c'', hsub, hj, hc⟩ := hcl.2 _ _ _ _ rfl
  refine ⟨j, js, sup, ms, s', ⟨e, he, hsub⟩, hj, ?_, hf⟩
  simp [Decl.scope, hf, declScopeOf, headScope, hc, Es.Ctx.push]
  intro h; cases h

/-- **The name of a class expression is visible inside the class body** (scope.class-expression):
    a reference of the name in the body of the class expression (or in its heritage, which
    ECMA-262 also evaluates in the class scope) resolves to the declaration of the name in the
    class scope, whatever the scopes around the class expression declare; unless a scope inside
    the class expression declares the name. -/
theorem class_name_visible {roots : List Es} (hu : DistinctClasses roots) {nm : Ident}
    {sup ms : List Es} {s : Span} (hN : Occurs roots (.cls false [nm] sup ms s)) {x : Ref}
    (hx : x ∈ refs (analyze roots)) (hin : InClass sup ms s x) (hn : x.name = nm.name)
    (hinner : ∀ pre post, x.ctx.chain = pre ++ ⟨s, .classScope⟩ :: post →
      ∀ t ∈ pre, ∀ d ∈ decls (analyze roots), d.scope = t → d.name ≠ nm.name) :
    ∃ d, x.resolved (decls (analyze roots)) = some d ∧ d.name = nm.name ∧ d.sp = nm.span ∧
      d.form = .className ∧ d.scope = ⟨s, .classScope⟩ := by
  obtain ⟨pre, post, hch⟩ := inClass_chain hin
  -- the declaration of the name is in the analysis
  obtain ⟨e, he, hcl⟩ := walkList_class .expr Es.Ctx.root roots trivial _ (mem_refs.mp hx)
  have hmem : ∃ d ∈ decls (analyze roots), d.name = nm.name ∧ d.scope = ⟨s, .classScope⟩ := by
    rcases hcl.1 s x.ctx rfl (by rw [hch]; simp) with h | ⟨i, is, sup', ms', hsub, hdl, _⟩
    · exact absurd h (root_no_class s)
    · obtain ⟨h1, _, _⟩ := class_unique hu hN ⟨e, he, hsub⟩
      obtain ⟨c'', hd⟩ := hdl nm (by rw [← h1]; simp)
      refine ⟨⟨nm.name, nm.span, .className, c''.push ⟨s, .classScope⟩, []⟩, mem_decls.mpr hd,
        rfl, ?_⟩
      simp [Decl.scope, declScopeOf, headScope, Es.Ctx.push]
      intro h; cases h
  have key : ∀ pre : List ScopeId,
      (∀ t ∈ pre, ∀ d ∈ decls (analyze roots), d.scope = t → d.name ≠ nm.name) →
      ∃ d, resolveIn (decls (analyze roots)) (pre ++ ⟨s, .classScope⟩ :: post) nm.name = some d ∧
        d ∈ decls (analyze roots) ∧ d.name = nm.name ∧ d.scope = ⟨s, .classScope⟩ := by
    intro pre
    induction pre with
    | nil =>
      intro _
      obtain ⟨d0, hd0, hn0, hs0⟩ := hmem
      cases hf : (frameOf (decls (analyze roots)) ⟨s, .classScope⟩).find?
          (fun d => d.name == nm.name) with
      | none =>
        have := List.find?_eq_none.mp hf d0
          (List.mem_filter.mpr ⟨hd0, by simp [hs0]⟩)
        simp [hn0] at this
      | some d =>
        refine ⟨d, by simp only [List.nil_append, resolveIn, hf], ?_, ?_, ?_⟩
        · exact (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
        · simpa using List.find?_some hf
        · simpa using (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
    | cons t pre ih =>
      intro h
      obtain ⟨d, hd, hrest⟩ := ih (fun t' ht => h t' (List.mem_cons_of_mem _ ht))
      refine ⟨d, ?_, hrest⟩
      have hf : (frameOf (decls (analyze roots)) t).find? (fun d => d.name == nm.name) = none := by
        rw [List.find?_eq_none]
        intro d' hd'
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hd'
        simpa using h t List.mem_cons_self d' h1 (by simpa using h2)
      simp only [List.cons_append, resolveIn, hf, hd]
  obtain ⟨d, hd, hdm, hdn, hds⟩ := key pre (hinner pre post hch)
  obtain ⟨j, js, sup', ms', s', hO, hj, hs', hf⟩ := classScope_decl hdm (.inl hds)
  rw [hds] at hs'
  cases hs'
  obtain ⟨h1, _, _⟩ := class_unique hu hN hO
  refine ⟨d, by unfold Ref.resolved; rw [hch, hn]; exact hd, hdn, ?_, hf, hds⟩
  rw [← h1, List.mem_singleton] at hj
  rw [← hj]

/-- **The name of a class expression is visible nowhere else** (scope.class-expression): when a
    reference resolves to the name of a class expression, it stands in the body or in the heritage
    of the class expression that has this name. -/
theorem class_name_only_inside {roots : List Es} (hu : DistinctClasses roots) {x : Ref}
    (hx : x ∈ refs (analyze roots)) {d : Decl}
    (hd : x.resolved (decls (analyze roots)) = some d) (hf : d.form = .className) :
    ∃ j js sup ms s, Occurs roots (.cls false (j :: js) sup ms s) ∧ ⟨d.name, d.sp⟩ ∈ j :: js ∧
      InClass sup ms s x := by
  obtain ⟨l, r, hch, hdm, _, _⟩ := resolveIn_innermost _ _ _ _ hd
  obtain ⟨j, js, sup, ms, s, hO, hj, hs, _⟩ := classScope_decl hdm (s := ⟨0, 0⟩) (.inr hf)
  obtain ⟨e, he, hcl⟩ := walkList_class .expr Es.Ctx.root roots trivial _ (mem_refs.mp hx)
  rcases hcl.1 s x.ctx rfl (by rw [hch, hs]; simp) with h | ⟨i, is, sup', ms', hsub, _, h⟩
  · exact absurd h (root_no_class s)
  · rcases h with ⟨c, h⟩ | ⟨_, _, _, h⟩
    · obtain ⟨_, h2, h3⟩ := class_unique hu hO ⟨e, he, hsub⟩
      exact ⟨j, js, sup, ms, s, hO, hj, c, mem_refs.mpr (by rw [h2, h3]; exact h)⟩
    · cases h

/-! ## What every reference of a component denotes -/

/-- What a reference denotes (scope.resolution): a declaration inside its script statement or
    template expression (sec-scope-tree items 4 and 6), a binding of the scopes of the component,
    or nothing (scope.global). -/
inductive Target where
  | inner (name : String) (span : Span) (form : DeclForm)
  | outer (b : Binding)
  | unresolved
deriving Repr

/-- The target of ResolveBinding in the scopes of the component. -/
def Target.ofBinding : Option Binding → Target
  | some b => .outer b
  | none => .unresolved

/-- What the reference `x` of the analysis with the declarations `ds` denotes, in the fragment at
    `f` that occurs in the scope chain `env`: ResolveBinding through the scopes inside the
    fragment and then through the scopes of the component (sec-resolvebinding). -/
def denote (ds : List Decl) (f : Span) (env : Env) (x : Ref) : Target :=
  match x.resolved ds with
  | some d => if scopeIn f d.scope then .inner d.name d.sp d.form
      else .ofBinding (resolve env x.name)
  | none => .ofBinding (resolve env x.name)

/-- A reference of a component and what it denotes. -/
structure ScopeRef where
  name : String
  span : Span
  place : Place
  target : Target
deriving Repr

/-- The references of one fragment, those inside nested functions and classes included. -/
def fragTargets (gs : List Group) (t : SyntaxTable) (f : FragOcc) : List ScopeRef :=
  match (t.fragment? f.js).bind (fun e => groupFor (analysed gs) e.span) with
  | some (_, A) => ((refs A).filter (fun x => within f.js.span x.sp)).map
      (fun x => ⟨x.name, x.sp, f.place, denote (decls A) f.js.span f.env x⟩)
  | none => []

/-- The scope chain of a fragment, with the snippet blocks of the module scope for the module
    script (`refOccs`). -/
def withModuleSnippets (syn : JsSyntax) (st : JsStatic) (c : Component) (f : FragOcc) : FragOcc :=
  if f.place == .moduleScript then { f with env := f.env ++ [moduleSnippetFrame syn st c] } else f

/-- Every reference of the component and what it denotes (scope.resolution): those of the scripts
    and of the expressions of the template, and the names of start tags. The subcommand `scopes`
    prints this list. -/
def componentTargets (gs : List Group) (t : SyntaxTable) (st : JsStatic) (c : Component) :
    List ScopeRef :=
  (fragOccs st c).flatMap (fun f => fragTargets gs t
    (withModuleSnippets (deriveSyntax (analysed gs) t).toJsSyntax st c f)) ++
  (fragVisits st c).flatMap (fun v => (nameRefs v).map
    (fun r => ⟨r.name, r.ref.span, r.occ.place, .ofBinding r.binding⟩))

/-- **The class denoted in a component** (scope.class-expression): when the class expression lies
    in the fragment `f`, a reference of its name in its body denotes the class name, whatever
    the scopes `f.env` of the component declare: an enclosing scope that declares the same name
    does not matter. -/
theorem class_name_denoted {roots : List Es} (hu : DistinctClasses roots) {nm : Ident}
    {sup ms : List Es} {s : Span} (hN : Occurs roots (.cls false [nm] sup ms s)) {x : Ref}
    (hx : x ∈ refs (analyze roots)) (hin : InClass sup ms s x) (hn : x.name = nm.name)
    (hinner : ∀ pre post, x.ctx.chain = pre ++ ⟨s, .classScope⟩ :: post →
      ∀ t ∈ pre, ∀ d ∈ decls (analyze roots), d.scope = t → d.name ≠ nm.name)
    {f : Span} (hf : within f s = true) (env : Env) :
    denote (decls (analyze roots)) f env x = .inner nm.name nm.span .className := by
  obtain ⟨d, hd, hdn, hds, hdf, hsc⟩ := class_name_visible hu hN hx hin hn hinner
  have : scopeIn f d.scope = true := by
    rw [hsc]; unfold scopeIn
    simp only [hf, Bool.and_true]
    rfl
  simp [denote, hd, this, hdn, hds, hdf]

/-- **Outside the class expression its name denotes what the scopes around it declare**
    (scope.class-expression): a reference that does not stand in a class expression with the name
    `n` never denotes a class name. -/
theorem class_name_not_denoted {roots : List Es} (hu : DistinctClasses roots) {x : Ref}
    (hx : x ∈ refs (analyze roots))
    (hout : ∀ j js sup ms s, Occurs roots (.cls false (j :: js) sup ms s) →
      (∃ i ∈ j :: js, i.name = x.name) → ¬InClass sup ms s x) (f : Span) (env : Env)
    (n : String) (sp : Span) :
    denote (decls (analyze roots)) f env x ≠ .inner n sp .className := by
  intro h
  unfold denote at h
  split at h
  · rename_i d hd
    split at h
    · injection h with _ _ hf
      obtain ⟨j, js, sup, ms, s, hO, hj, hin⟩ := class_name_only_inside hu hx hd hf
      have hdn : d.name = x.name := (resolveIn_innermost _ _ _ _ hd).choose_spec.choose_spec.2.2.1
      exact hout j js sup ms s hO ⟨_, hj, hdn⟩ hin
    · cases hr : resolve env x.name <;> rw [hr] at h <;> cases h
  · cases hr : resolve env x.name <;> rw [hr] at h <;> cases h

/-- **`componentTargets` and `check`** (scope.resolution): in a fragment that the analysis covers,
    the references that denote a binding of the component, or nothing, are the references that
    `check` reads (`refOccs` on the derived oracle), with the binding that `check` resolves them
    to; the others denote a declaration inside the fragment. -/
theorem fragTargets_iff (gs : List Group) (t : SyntaxTable) (f : FragOcc) {e : FragmentEntry}
    {g : Group} {A : List Item} (he : t.fragment? f.js = some e)
    (hg : groupFor (analysed gs) e.span = some (g, A)) (n : String) (sp : Span)
    (o : Option Binding) :
    (⟨n, sp, f.place, .ofBinding o⟩ : ScopeRef) ∈ fragTargets gs t f ↔
      ∃ r ∈ (deriveSyntax (analysed gs) t).toJsSyntax.references f.js,
        r.name = n ∧ r.span = sp ∧ RefOcc.binding ⟨r, f⟩ = o := by
  have hinj : ∀ o o' : Option Binding, Target.ofBinding o = .ofBinding o' → o = o' := by
    intro o o' h; cases o <;> cases o' <;> cases h <;> rfl
  have hinner : ∀ (o : Option Binding) n sp fm, Target.ofBinding o ≠ .inner n sp fm := by
    intro o n sp fm h; cases o <;> cases h
  rw [derived_references he hg]
  simp only [fragTargets, he, Option.bind, hg, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hw⟩, h⟩
    injection h with h1 h2 _ h4
    have hfree : isFreeIn (decls A) f.js.span x = true ∧ resolve f.env x.name = o := by
      unfold denote at h4
      unfold isFreeIn
      split at h4
      · rename_i d hd
        rw [hd]
        split at h4
        · exact absurd h4.symm (hinner _ _ _ _)
        · rename_i hs
          exact ⟨by simpa using hs, hinj _ _ h4⟩
      · rename_i hd
        rw [hd]; exact ⟨rfl, hinj _ _ h4⟩
    refine ⟨jsRefOf f.js.span x, ?_, h1, h2, hfree.2⟩
    unfold fragReferences
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp [hw, hfree.1]⟩, rfl⟩
  · rintro ⟨r, hr, rfl, rfl, rfl⟩
    unfold fragReferences at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨hx, hp⟩ := List.mem_filter.mp hx
    simp only [Bool.and_eq_true] at hp
    refine ⟨x, ⟨hx, hp.1⟩, ?_⟩
    have : denote (decls A) f.js.span f.env x = .ofBinding (resolve f.env x.name) := by
      unfold denote
      have hf := hp.2
      unfold isFreeIn at hf
      split
      · rename_i d hd
        rw [hd] at hf
        simp only [Bool.not_eq_true'] at hf
        rw [hf]; rfl
      · rfl
    rw [this]; rfl

end SvelteStatic.Pkg03Scoping01
