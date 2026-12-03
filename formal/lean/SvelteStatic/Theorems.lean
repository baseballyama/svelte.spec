/-
  Annex D.3 (SvelteStatic): properties of the static semantics.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-theorems). Every theorem is listed
  in SvelteStatic/Axioms.lean.
-/
import SvelteStatic.Checks

namespace SvelteStatic

open SvelteCore

/-! ## Identifier resolution (sec-resolvebinding) -/

/-- `resolve` only returns derivations of ResolveBinding (soundness). -/
theorem resolve_sound {env : Env} {n : String} {b : Binding} :
    resolve env n = some b → Resolves env n b := by
  induction env with
  | nil => intro h; simp [resolve] at h
  | cons fr env ih =>
    intro h
    simp only [resolve] at h
    cases hl : fr.lookup n with
    | some b' =>
      rw [hl] at h
      cases h
      exact Resolves.here hl
    | none =>
      rw [hl] at h
      exact Resolves.parent hl (ih h)

/-- Every derivation of ResolveBinding is computed by `resolve` (completeness). -/
theorem resolve_complete {env : Env} {n : String} {b : Binding} :
    Resolves env n b → resolve env n = some b := by
  intro h
  induction h with
  | here hl => simp [resolve, hl]
  | parent hl _ ih => simp [resolve, hl, ih]

/-- `resolve` computes exactly ResolveBinding (sec-resolvebinding, scope.resolution). -/
theorem resolve_iff {env : Env} {n : String} {b : Binding} :
    resolve env n = some b ↔ Resolves env n b :=
  ⟨resolve_sound, resolve_complete⟩

/-- Each reference resolves to at most one binding (scope.resolution). -/
theorem Resolves.unique {env : Env} {n : String} {b₁ b₂ : Binding} :
    Resolves env n b₁ → Resolves env n b₂ → b₁ = b₂ := by
  intro h₁ h₂
  have e₁ := resolve_complete h₁
  have e₂ := resolve_complete h₂
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- A reference is unresolved (ResolveBinding step 3, scope.global) exactly when no scope of the
    chain declares its name. -/
theorem resolve_eq_none_iff {env : Env} {n : String} :
    resolve env n = none ↔ ∀ fr ∈ env, fr.lookup n = none := by
  induction env with
  | nil => simp [resolve]
  | cons fr env ih =>
    simp only [resolve, List.mem_cons, forall_eq_or_imp]
    cases hl : fr.lookup n with
    | some b => simp
    | none => simpa using ih

/-- Resolution is total: a reference either resolves to a binding or no scope of its chain
    declares its name, and not both. -/
theorem resolve_total (env : Env) (n : String) :
    ((∃ b, Resolves env n b) ∨ ∀ fr ∈ env, fr.lookup n = none) ∧
    ¬((∃ b, Resolves env n b) ∧ ∀ fr ∈ env, fr.lookup n = none) := by
  constructor
  · cases h : resolve env n with
    | some b => exact Or.inl ⟨b, resolve_sound h⟩
    | none => exact Or.inr (resolve_eq_none_iff.mp h)
  · intro ⟨⟨b, hb⟩, hn⟩
    have := resolve_eq_none_iff.mpr hn
    rw [resolve_complete hb] at this
    cases this

/-- The innermost scope wins (scope.shadowing, scope.instance-shadows-module): a reference
    resolves to `b` exactly when some scope of the chain declares `b` for its name and no scope
    inside that one declares the name. -/
theorem resolve_innermost {env : Env} {n : String} {b : Binding} :
    resolve env n = some b ↔
      ∃ pre fr post, env = pre ++ fr :: post ∧ (∀ f ∈ pre, f.lookup n = none) ∧
        fr.lookup n = some b := by
  induction env with
  | nil =>
    simp only [resolve, reduceCtorEq, false_iff]
    rintro ⟨pre, fr, post, h, -⟩
    cases pre <;> simp at h
  | cons f env ih =>
    constructor
    · intro h
      simp only [resolve] at h
      cases hl : f.lookup n with
      | some b' =>
        rw [hl] at h
        exact ⟨[], f, env, rfl, by simp, by rw [hl]; exact h⟩
      | none =>
        rw [hl] at h
        obtain ⟨pre, fr, post, he, hpre, hfr⟩ := ih.mp h
        refine ⟨f :: pre, fr, post, by simp [he], ?_, hfr⟩
        intro g hg
        simp only [List.mem_cons] at hg
        rcases hg with rfl | hg
        · exact hl
        · exact hpre g hg
    · intro ⟨pre, fr, post, he, hpre, hfr⟩
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        simp [resolve, hfr]
      | cons g pre =>
        simp only [List.cons_append, List.cons.injEq] at he
        obtain ⟨hgf, he⟩ := he
        have hg : f.lookup n = none := by rw [hgf]; exact hpre g (by simp)
        simp only [resolve, hg]
        exact ih.mpr ⟨pre, fr, post, he, fun f' hf' => hpre f' (by simp [hf']), hfr⟩

/-- The binding a reference resolves to has the name of the reference. -/
theorem resolve_name {env : Env} {n : String} {b : Binding} :
    resolve env n = some b → b.name = n := by
  intro h
  obtain ⟨_, fr, _, _, _, hfr⟩ := resolve_innermost.mp h
  have := List.find?_some hfr
  simpa using this

/-- Whether a reference resolves is decidable. -/
instance (env : Env) (n : String) : Decidable (∃ b, Resolves env n b) :=
  match h : resolve env n with
  | some b => isTrue ⟨b, resolve_sound h⟩
  | none => isFalse (fun ⟨b, hb⟩ => by rw [resolve_complete hb] at h; cases h)

/-- `resolve` skips the frames that do not declare the name: when no frame of `pre` declares
    `n`, resolving in `pre ++ env` is resolving in `env` (ResolveBinding step 2,
    sec-resolvebinding). -/
theorem resolve_append_of_none {pre env : Env} {n : String} (h : ∀ fr ∈ pre, fr.lookup n = none) :
    resolve (pre ++ env) n = resolve env n := by
  induction pre with
  | nil => rfl
  | cons fr pre ih =>
    simp only [List.cons_append, resolve, h fr (by simp)]
    exact ih (fun f hf => h f (by simp [hf]))

/-! ## The scope tree of a component (sec-scope-tree, sec-template-declarations) -/

/-- The scope chain of a fragment visit extends `env` by at least one scope: the fragment's scope
    is a descendant of the scope whose chain is `env` (sec-scope-tree, scope.fragment). -/
def NestedIn (env : Env) (v : FragVisit) : Prop := ∃ pre, pre ≠ [] ∧ v.env = pre ++ env

/-- A scope nested in a child of `env` is nested in `env`. -/
theorem NestedIn.cons {env : Env} {fr : Frame} {v : FragVisit} (h : NestedIn (fr :: env) v) :
    NestedIn env v := by
  obtain ⟨pre, _, he⟩ := h
  exact ⟨pre ++ [fr], by simp, by simp [he]⟩

/-- A child scope of `env` is nested in `env`. -/
theorem NestedIn.here {env : Env} {fr : Frame} {v : FragVisit} (h : v.env = fr :: env) :
    NestedIn env v := ⟨[fr], by simp, by simp [h]⟩

/-- Every fragment nested in the nodes of a fragment whose scope chain is `env` has its own scope,
    a descendant of that fragment's scope (scope.fragment, scope.each, scope.snippet,
    scope.await): the scope tree of the template is a tree, and the chain of every fragment
    passes through the chains of all the fragments that enclose it. -/
theorem visitNodes_nested (st : JsStatic) (env : Env) (anc : List Anc) (ign pend : List String)
    (ns : List Node) : ∀ v ∈ visitNodes st env anc ign pend ns, NestedIn env v := by
  refine visitNodes.induct st
    (motive_1 := fun env anc ign n => ∀ v ∈ visitNode st env anc ign n, NestedIn env v)
    (motive_2 := fun env anc ign b => ∀ v ∈ visitSnippet st env anc ign b, NestedIn env v)
    (motive_3 := fun env anc ign pend ns => ∀ v ∈ visitNodes st env anc ign pend ns, NestedIn env v)
    (motive_4 := fun env anc ign b => ∀ v ∈ visitKey st env anc ign b, NestedIn env v)
    (motive_5 := fun env anc ign b => ∀ v ∈ visitAwait st env anc ign b, NestedIn env v)
    (motive_6 := fun env anc ign form kind cl => ∀ v ∈ visitClause st env anc ign form kind cl, NestedIn env v)
    (motive_7 := fun env anc ign p => ∀ v ∈ visitPending st env anc ign p, NestedIn env v)
    (motive_8 := fun env anc ign b => ∀ v ∈ visitEach st env anc ign b, NestedIn env v)
    (motive_9 := fun env anc ign keyed size p => ∀ v ∈ visitEachElse st env anc ign keyed size p, NestedIn env v)
    (motive_10 := fun env anc ign b => ∀ v ∈ visitIf st env anc ign b, NestedIn env v)
    (motive_11 := fun env anc ign p => ∀ v ∈ visitElse st env anc ign p, NestedIn env v)
    (motive_12 := fun env anc ign bs => ∀ v ∈ visitBranches st env anc ign bs, NestedIn env v)
    (motive_13 := fun env anc ign b => ∀ v ∈ visitBranch st env anc ign b, NestedIn env v)
    (motive_14 := fun env anc ign e => ∀ v ∈ visitElement st env anc ign e, NestedIn env v)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ env anc ign pend ns
  -- node: one case per constructor that has fragments
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intros; rename_i ih v hv; exact ih v hv
  · intro t env anc ign h1 h2 h3 h4 h5 h6 v hv
    cases t <;> simp_all [visitNode]
  · intros; rename_i ih v hv
    simp only [visitElement, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intros; rename_i ih v hv
    simp only [visitBranch, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intros; rename_i ih1 ih2 v hv
    simp only [visitIf, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ih1 v hv
    · exact ih2 v hv
  · intros; rename_i ih1 ih2 v hv
    simp only [visitEach, List.mem_append, List.mem_cons] at hv
    rcases hv with (rfl | hv) | hv
    · exact NestedIn.here rfl
    · exact (ih1 v hv).cons
    · exact ih2 v hv
  · intros; rename_i ih1 ih2 ih3 v hv
    simp only [visitAwait, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact ih1 v hv
    · exact ih2 v hv
    · exact ih3 v hv
  · intros; rename_i ih v hv
    simp only [visitKey, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intros; rename_i ih v hv
    simp only [visitSnippet, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intro env anc ign pend v hv; simp [visitNodes] at hv
  · intros; rename_i ih v hv
    simp only [visitNodes] at hv
    exact ih v hv
  · intros; rename_i ih v hv
    simp only [visitNodes] at hv
    exact ih v hv
  · intro env anc ign pend n ns h1 h2 ih1 ih2 v hv
    have hv' : v ∈ visitNode st env anc (ign ++ pend) n ++ visitNodes st env anc ign [] ns := by
      cases n with
      | comment cm => exact (h1 cm rfl).elim
      | text t => exact (h2 t rfl).elim
      | _ => simpa [visitNodes] using hv
    simp only [List.mem_append] at hv'
    rcases hv' with hv | hv
    · exact ih1 v hv
    · exact ih2 v hv
  · intro env anc ign v hv; simp [visitBranches] at hv
  · intros; rename_i ih1 ih2 v hv
    simp only [visitBranches, List.mem_append] at hv
    rcases hv with hv | hv
    · exact ih1 v hv
    · exact ih2 v hv
  · intro env anc ign v hv; simp [visitPending] at hv
  · intros; rename_i ih v hv
    simp only [visitPending, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intro env anc ign keyed size v hv; simp [visitEachElse] at hv
  · intros; rename_i ih v hv
    simp only [visitEachElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intro env anc ign v hv; simp [visitElse] at hv
  · intros; rename_i ih v hv
    simp only [visitElse, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons
  · intro env anc ign form kind v hv; simp [visitClause] at hv
  · intros; rename_i ih v hv
    simp only [visitClause, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact NestedIn.here rfl
    · exact (ih v hv).cons

/-- The scope of every fragment of the template is the template scope or one of its descendants,
    so its chain ends with the template, instance and module scopes (sec-scope-tree items 1-3). -/
theorem fragVisits_env (st : JsStatic) (c : Component) (v : FragVisit) (hv : v ∈ fragVisits st c) :
    ∃ pre, v.env = pre ++ rootEnv st c := by
  simp only [fragVisits, List.mem_cons] at hv
  rcases hv with rfl | hv
  · exact ⟨[], rfl⟩
  · obtain ⟨pre, _, he⟩ := visitNodes_nested st _ _ _ _ _ v hv
    exact ⟨pre, he⟩

/-- The fragments of a start tag are evaluated in the scope of the element's fragment
    (sec-attributes-syntax, sec-element-directives). -/
theorem attrFrags_env (env : Env) (anc : List Anc) (a : AttrItem) :
    ∀ f ∈ attrFrags env anc a, f.place = .template ∧ f.env = env := by
  cases a <;> simp [attrFrags]
  intro f _ x _ hf
  subst hf
  simp

/-- The fragments of the tags of a node are evaluated in the scope of its fragment or in a child
    of it (each.scope: the context and the key in the each scope; scope.snippet; scope.await). -/
theorem nodeFrags_env (st : JsStatic) (env : Env) (anc : List Anc) (n : Node) :
    ∀ f ∈ nodeFrags st env anc n,
      f.place = .template ∧ (f.env = env ∨ ∃ fr, f.env = fr :: env) := by
  cases n
  case element e =>
    intro f hf
    simp only [nodeFrags, List.mem_flatMap] at hf
    obtain ⟨a, _, hf⟩ := hf
    exact ⟨(attrFrags_env env anc a f hf).1, Or.inl (attrFrags_env env anc a f hf).2⟩
  case awaitBlock b =>
    simp only [nodeFrags]
    cases b.thenClause <;> cases b.catchClause <;> simp
    all_goals first
      | (intro f hf; rcases hf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp)
      | (intro f hf; obtain ⟨_, _, rfl⟩ := hf; simp)
  all_goals simp [nodeFrags]
  all_goals intro f hf; rcases hf with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp

/-- Every JavaScript fragment of the component is evaluated in the scope tree of
    sec-scope-tree: a statement of the module script in the module scope (scope.module-scope), a
    statement of the instance script in the instance scope, whose parent is the module scope
    (scope.instance-scope, with the top-level snippets, scope.top-level-snippet), and a fragment of
    the template in a scope that descends from the instance scope through at least the template
    scope. -/
theorem fragOccs_env (st : JsStatic) (c : Component) :
    ∀ f ∈ fragOccs st c,
      (f.place = .moduleScript ∧ f.env = moduleEnv c) ∨
      (f.place = .instanceScript ∧ f.env = instanceEnv st c) ∨
      (f.place = .template ∧ ∃ pre, pre ≠ [] ∧ f.env = pre ++ instanceScopeEnv st c) := by
  intro f hf
  simp only [fragOccs, List.mem_append, List.mem_map, List.mem_flatMap] at hf
  rcases hf with (⟨it, _, rfl⟩ | ⟨it, _, rfl⟩) | ⟨v, hv, n, _, hf⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · right; right
    obtain ⟨hp, he⟩ := nodeFrags_env st v.env v.ancestors n f hf
    obtain ⟨pre, hpre⟩ := fragVisits_env st c v hv
    refine ⟨hp, ?_⟩
    have hr : rootEnv st c = rootFrame st c :: instanceScopeEnv st c := rfl
    rcases he with he | ⟨fr, he⟩
    · exact ⟨pre ++ [rootFrame st c], by simp, by rw [he, hpre, hr]; simp⟩
    · exact ⟨fr :: pre ++ [rootFrame st c], by simp, by rw [he, hpre, hr]; simp⟩

/-- A reference in a template fragment that no template scope enclosing it declares resolves as
    in the instance scope (scope.resolution, scope.shadowing, scope.instance-shadows-module): the
    template sees the bindings of the instance script and of the module script unless a template
    declaration shadows them. -/
theorem template_resolve (st : JsStatic) (c : Component) (f : FragOcc) (hf : f ∈ fragOccs st c)
    (hp : f.place = .template) :
    ∃ pre, pre ≠ [] ∧ f.env = pre ++ instanceScopeEnv st c ∧
      ∀ n, (∀ fr ∈ pre, fr.lookup n = none) → resolve f.env n = resolve (instanceScopeEnv st c) n := by
  rcases fragOccs_env st c f hf with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, pre, hne, he⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
  · exact ⟨pre, hne, he, fun n hn => by rw [he]; exact resolve_append_of_none hn⟩

/-! ## Mode (sec-determinecomponentmode) -/

/-- mode.option-true. -/
theorem determineMode_option_true (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (h : effectiveRunes syn o c = some true) :
    determineMode syn st o c = .runes := by
  simp [determineMode, h]

/-- mode.option-false. -/
theorem determineMode_option_false (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) (h : effectiveRunes syn o c = some false) :
    determineMode syn st o c = .legacy := by
  simp [determineMode, h]

/-- DetermineComponentMode: runes mode exactly when the effective option is true, or it is absent
    and the instance script or the template contains a top-level `await`
    (mode.await-instance, mode.await-template) or the component contains a free rune reference
    (mode.rune-reference); legacy mode otherwise (mode.default-legacy). This unfolds the
    definition of `determineMode`. -/
theorem determineMode_runes_iff (syn : JsSyntax) (st : JsStatic) (o : CheckOptions)
    (c : Component) :
    determineMode syn st o c = .runes ↔
      effectiveRunes syn o c = some true ∨
      (effectiveRunes syn o c = none ∧
        (hasTopLevelAwait syn st c = true ∨ ∃ r ∈ refOccs syn st c, r.isFreeRune syn st c = true)) := by
  unfold determineMode
  cases h : effectiveRunes syn o c with
  | some v => cases v <;> simp
  | none =>
    simp only [reduceCtorEq, false_or, true_and]
    by_cases ha : hasTopLevelAwait syn st c = true
    · simp [ha]
    · simp only [Bool.not_eq_true] at ha
      simp [ha, List.any_eq_true]

/-! ## Reserved names (sec-checkdeclaredname) -/

/-- CheckDeclaredName steps 1 and 2: parameters and type-only imports are exempt
    (scope.dollar.params-exempt, scope.dollar.type-import-exempt). -/
theorem checkDeclaredName_exempt (f : DeclForm) (n : String)
    (h : (f == .parameter || f == .typeImport) = true) : Ctx.checkDeclaredName f n = none := by
  simp only [Ctx.checkDeclaredName, h, ↓reduceIte]

/-- CheckDeclaredName step 4 (scope.dollar.binding). -/
theorem checkDeclaredName_dollar (f : DeclForm)
    (h : (f == .parameter || f == .typeImport) = false) :
    Ctx.checkDeclaredName f "$" = some .dollar_binding_invalid := by
  simp only [Ctx.checkDeclaredName, h, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]

/-- CheckDeclaredName step 5 (scope.dollar.prefix): a name that starts with `$` and is not `$`. -/
theorem checkDeclaredName_prefix (f : DeclForm) (n : String)
    (h : (f == .parameter || f == .typeImport) = false) (hn : n ≠ "$")
    (hs : n.startsWith "$" = true) :
    Ctx.checkDeclaredName f n = some .dollar_prefix_invalid := by
  have hb : (n == "$") = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hn
  simp only [Ctx.checkDeclaredName, h, Bool.false_eq_true, ↓reduceIte, hb, hs]

/-- CheckDeclaredName step 6: a name that does not start with `$` is never rejected. -/
theorem checkDeclaredName_plain (f : DeclForm) (n : String) (hs : n.startsWith "$" = false) :
    Ctx.checkDeclaredName f n = none := by
  unfold Ctx.checkDeclaredName
  have hn : n ≠ "$" := by intro e; subst e; simp at hs
  have hb : (n == "$") = false := by simp only [beq_eq_false_iff_ne, ne_eq]; exact hn
  split
  · rfl
  · simp only [hb, ↓reduceIte, hs, Bool.false_eq_true]

/-! ## Store subscriptions (sec-isstoresubscription) -/

/-- store.sub.runes-false: with `runes: false`, every dollar reference is a store subscription. -/
theorem isStoreSubscription_runes_false (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) (h : effectiveRunes syn o c = some false) :
    isStoreSubscription syn st o c n = true := by
  simp [isStoreSubscription, h]

/-- IsStoreSubscription step 3: a dollar reference whose name is not a rune name is a store
    subscription (store.sub.declared-store, store.sub.global). -/
theorem isStoreSubscription_not_rune (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) (h : isBaseRuneName n = false) :
    isStoreSubscription syn st o c n = true := by
  simp [isStoreSubscription, h]

/-- store.sub.rune-name-undeclared: when the runes option is not false, a rune name whose store
    name is not declared at the top level is not a store subscription (it is a rune reference). -/
theorem isStoreSubscription_undeclared (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) (hr : effectiveRunes syn o c ≠ some false) (hn : isBaseRuneName n = true)
    (hd : resolve (instanceScopeEnv st c) (dropChars n 1) = none) :
    isStoreSubscription syn st o c n = false := by
  simp [isStoreSubscription, hr, hn, hd]

/-- The scope chain of the instance scope resolves in the instance frame, then in the module frame
    (sec-resolvebinding, scope.instance-scope). -/
theorem resolve_instanceScopeEnv (st : JsStatic) (c : Component) (s : String) :
    resolve (instanceScopeEnv st c) s =
      ((instanceFrame st c).lookup s <|> (moduleFrame c).lookup s) := by
  simp only [instanceScopeEnv, resolve]
  cases (instanceFrame st c).lookup s <;> cases (moduleFrame c).lookup s <;> rfl

/-- IsStoreSubscriptionCandidate (sec-isstoresubscriptioncandidate), which DetermineComponentMode
    uses before the mode is known, agrees with IsStoreSubscription (sec-isstoresubscription) for
    every rune name when the runes option is not false: the two algorithms of the specification
    classify a dollar reference with a rune name in the same way. -/
theorem isStoreSubscription_eq_candidate (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) (hr : effectiveRunes syn o c ≠ some false) (hn : isBaseRuneName n = true) :
    isStoreSubscription syn st o c n = isStoreCandidate syn st c n := by
  unfold isStoreSubscription isStoreCandidate
  have hr' : (effectiveRunes syn o c == some false) = false := by
    cases h : effectiveRunes syn o c with
    | none => rfl
    | some v => cases v <;> simp_all
  simp only [hr', hn, Bool.false_eq_true, ↓reduceIte, Bool.not_true, resolve_instanceScopeEnv]
  cases (instanceFrame st c).lookup (dropChars n 1) <|> (moduleFrame c).lookup (dropChars n 1) with
  | none => rfl
  | some d =>
    simp only
    cases hD : (n == "$derived" && d.form == .import_ && d.source == some "svelte/store") <;>
    cases hb : bindingRune syn c d with
    | none => simp
    | some ru =>
      cases ru <;> simp <;> first
        | (intro h; exact absurd h (by decide))
        | (have hp : (Rune.props == Rune.props) = true := by decide
           simp only [bne, hp]
           by_cases h : dropChars n 1 = "props" <;> simp [h])

/-- In legacy mode every dollar reference is a store subscription (sec-store-subscriptions,
    sec-runes-legacy-mode): with the runes option false by IsStoreSubscription step 2
    (store.sub.runes-false); with no runes option because a dollar reference that is not a store
    subscription is a free rune reference, which would make the component a runes component
    (mode.rune-reference). -/
theorem legacy_dollar_isStoreSub (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) (hm : determineMode syn st o c = .legacy) (hr : r ∈ refOccs syn st c)
    (hd : r.isDollar = true) : r.isStoreSub syn st o c = true := by
  unfold RefOcc.isStoreSub
  rw [hd, Bool.true_and]
  cases he : effectiveRunes syn o c with
  | some v =>
    cases v
    · simp [isStoreSubscription, he]
    · simp [determineMode, he] at hm
  | none =>
    have hfree : r.isFreeRune syn st c = false := by
      simp only [determineMode, he] at hm
      cases hf : r.isFreeRune syn st c
      · rfl
      · have : (refOccs syn st c).any (·.isFreeRune syn st c) = true :=
          List.any_eq_true.mpr ⟨r, hr, hf⟩
        simp [this] at hm
    cases hb : isBaseRuneName r.name
    · simp [isStoreSubscription, hb]
    · rw [isStoreSubscription_eq_candidate syn st o c r.name (by simp [he]) hb]
      have hnone : r.binding.isNone = true := by
        simp only [RefOcc.isDollar, Bool.and_eq_true] at hd
        exact hd.2
      simp only [RefOcc.isFreeRune, hb, hnone, Bool.true_and, Bool.not_eq_false'] at hfree
      exact hfree

/-! ## Runes (sec-runes-early-errors, sec-isvalidstateruneplacement) -/

/-- IsValidStateRunePlacement (sec-isvalidstateruneplacement): the valid parents of a `$state`,
    `$state.raw`, `$derived` or `$derived.by` call are the initializer of a variable declarator
    that is not the declarator of a `{@const}` tag (steps 2.a and 2.b), a class field that is
    neither static nor computed (step 3), and the right operand of `=` assigned to a member of
    `this` with a valid key in an expression statement of a constructor (step 4); nothing else
    (step 5). The facts about the parent are the syntax oracle's (`RefParent`). -/
theorem validStatePlacement_iff (ct : Bool) (p : RefParent) :
    Ctx.validStatePlacement ct p = true ↔
      (ct = false ∧ ∃ k t tl, p = .declaratorInit k t tl) ∨ p = .classField false false ∨
      p = .assignment "=" true true true := by
  cases p with
  | declaratorInit k t tl => cases ct <;> simp [Ctx.validStatePlacement]
  | classField s c => cases s <;> cases c <;> simp [Ctx.validStatePlacement]
  | assignment op tm vk cs =>
    cases tm <;> cases vk <;> cases cs <;> simp [Ctx.validStatePlacement]
  | _ => simp [Ctx.validStatePlacement]

/-- IsValidStateRunePlacement step 2.a (state.placement.const-tag): the same declarator is a valid
    parent outside a `{@const}` tag and not inside one. -/
theorem validStatePlacement_constTag (k : VarKind) (t : DeclTarget) (tl : Bool) :
    Ctx.validStatePlacement true (.declaratorInit k t tl) = false ∧
    Ctx.validStatePlacement false (.declaratorInit k t tl) = true := ⟨rfl, rfl⟩

/-- state.placement.const-tag, derived.placement.invalid: a call of a state or derived rune that
    is the whole initializer of a `{@const}` tag is not validly placed. -/
theorem placementCode_constTag (x : Ctx) (f : FragOcc) (ru : Rune) (hf : f.role = .constInit)
    (hr : ru = .state ∨ ru = .stateRaw ∨ ru = .derived ∨ ru = .derivedBy) :
    x.placementCode f ru .root = some .state_invalid_placement := by
  have he : Ctx.effectiveParent f .root = (true, .declaratorInit .const_ .identifier true) := by
    have h1 : (Role.constInit == Role.constInit) = true := rfl
    have h2 : (RefParent.root == RefParent.root) = true := rfl
    simp [Ctx.effectiveParent, hf, h1, h2]
  rcases hr with rfl | rfl | rfl | rfl <;> simp [Ctx.placementCode, he, Ctx.validStatePlacement]

/-- The placement rules of sec-runes-early-errors apply to every rune call: for a rune reference
    that is called directly (`$r(...)`), the code of the placement rule of its rune is among its
    diagnostics, unless the rune's spread check or argument check precedes it
    (props.early.spread-precedence, host.early.arguments). -/
theorem runeDiags_call (x : Ctx) (r : RefOcc) (ru : Rune) (spread : List Bool) (opt aw : Bool)
    (l l₁ : Bool) (p : RefParent) (c : Code)
    (hsite : x.st.site r.ref.span = ⟨[.callee spread opt aw], p, l, l₁⟩)
    (hname : Rune.ofName? r.name = some ru) (hsp : Ctx.spreadPrecedes ru = false)
    (hh : ru ≠ .host) (hc : x.placementCode r.occ ru p = some c) :
    diag c r.ref.span ∈ x.runeDiags r := by
  have hh' : (ru == Rune.host) = false := by revert hh; cases ru <;> decide
  simp [Ctx.runeDiags, hsite, Ctx.runeDiags.walk, Ctx.callDiags, hname, hsp, hh', hc]

/-- An error is never suppressed by a `svelte-ignore` comment (markup.ignore.suppress applies to
    warnings only). -/
theorem suppressed_error (x : Ctx) (d : Diagnostic) (h : d.severity = .error) :
    x.suppressed d = false := by
  simp [Ctx.suppressed, h]

/-- An error of the rune checks is a diagnostic of `check`. -/
theorem mem_check_of_checkRunes {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {d : Diagnostic} (h : d ∈ (mkCtx syn st o c).checkRunes)
    (he : d.severity = .error) : d ∈ check syn st o c := by
  simp [check, Ctx.base, h, suppressed_error _ d he]

/-- state.placement.const-tag, end to end: in runes mode, `check` rejects a component in which a
    `$state(...)` or `$derived(...)` call is the initializer of a `{@const}` tag
    (`{@const x = $state(0)}`) with `state_invalid_placement`. -/
theorem check_constTag_state (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) (spread : List Bool) (opt aw l l₁ : Bool)
    (hr : r ∈ refOccs syn st c) (hm : determineMode syn st o c = .runes)
    (hrune : r.isRune syn st o c = true) (hname : r.name = "$state" ∨ r.name = "$derived")
    (hrole : r.occ.role = .constInit)
    (hsite : st.site r.ref.span = ⟨[.callee spread opt aw], .root, l, l₁⟩) :
    diag .state_invalid_placement r.ref.span ∈ check syn st o c := by
  refine mem_check_of_checkRunes ?_ rfl
  have hrr : r ∈ (mkCtx syn st o c).runeRefs := by
    simp [Ctx.runeRefs, Ctx.runes, mkCtx, hm, hr, hrune]
  obtain ⟨ru, hru, hstate⟩ : ∃ ru, Rune.ofName? r.name = some ru ∧ (ru = .state ∨ ru = .derived) := by
    rcases hname with h | h <;> rw [h]
    · exact ⟨.state, by decide, Or.inl rfl⟩
    · exact ⟨.derived, by decide, Or.inr rfl⟩
  have hd := runeDiags_call (mkCtx syn st o c) r ru spread opt aw l l₁ .root .state_invalid_placement
    hsite hru (by rcases hstate with rfl | rfl <;> rfl) (by rcases hstate with rfl | rfl <;> decide)
    (placementCode_constTag _ r.occ ru hrole (by rcases hstate with rfl | rfl <;> simp))
  simp only [Ctx.checkRunes, List.mem_append, List.mem_flatMap]
  exact Or.inl (Or.inl (Or.inl ⟨r, hrr, hd⟩))

/-- The table of sec-runes-early-errors for `$state` and `$state.raw` (state.rune.arguments-state):
    zero or one argument. -/
theorem argsAllowed_state (n : Nat) : Ctx.argsAllowed .state n = true ↔ n ≤ 1 := by
  simp [Ctx.argsAllowed]

/-- derived.arguments, effect.arguments: exactly one argument. -/
theorem argsAllowed_derived (n : Nat) : Ctx.argsAllowed .derived n = true ↔ n = 1 := by
  simp [Ctx.argsAllowed]

/-- inspect.early.arguments: one or more arguments. -/
theorem argsAllowed_inspect (n : Nat) : Ctx.argsAllowed .inspect n = true ↔ 1 ≤ n := by
  simp [Ctx.argsAllowed]

/-! ## Assignments and the early errors stated by construction (sec-assignments-early-errors) -/

/-- The early errors of sec-assignments-early-errors, by construction: a diagnostic of
    `checkAssignments` is exactly the code of an assignment or update of a reference that
    resolves to a binding for which `assignCode` gives a code. This unfolds the definition of
    `checkAssignments`; it is the step from `assignCode` to `check` in `check_assign_constant` and
    `check_assign_eachItem`. -/
theorem checkAssignments_iff (x : Ctx) (d : Diagnostic) :
    d ∈ x.checkAssignments ↔
      ∃ r ∈ x.refs, (r.ref.role == .assign || r.ref.role == .update) = true ∧
        ∃ b c, r.binding = some b ∧ x.assignCode false b = some c ∧ d = diag c r.ref.span := by
  unfold Ctx.checkAssignments
  simp only [List.mem_filterMap]
  constructor
  · intro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    by_cases hrole : (r.ref.role == .assign || r.ref.role == .update) = true
    · simp only [hrole, ↓reduceIte] at h
      refine ⟨hrole, ?_⟩
      cases hb : r.binding with
      | none => rw [hb] at h; cases h
      | some b =>
        rw [hb] at h
        simp only [Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨c, hc, rfl⟩ := h
        exact ⟨b, c, rfl, hc, rfl⟩
    · simp only [hrole, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  · intro ⟨r, hr, hrole, b, c, hb, hc, hd⟩
    refine ⟨r, hr, ?_⟩
    simp only [hrole, ↓reduceIte, hb, Option.bind_some, hc, Option.map_some, hd]

/-- The `$props.id()` exception of scope.assign.props-id concerns `let` and `var` bindings only. -/
theorem isLetPropsId_eq_false (x : Ctx) (b : Binding) (h1 : b.form ≠ .let_) (h2 : b.form ≠ .var_) :
    x.isLetPropsId b = false := by
  simp [Ctx.isLetPropsId, h1, h2]

/-- The constant binding forms are neither `let` nor `var`. -/
theorem constantForm_ne (f : BindingForm) (h : Ctx.constantForm f = true) :
    f ≠ .let_ ∧ f ≠ .var_ := by
  cases f <;> simp_all [Ctx.constantForm]

/-- scope.assign.const, scope.assign.import: an assignment (not a `bind:`) to a constant binding
    is `constant_assignment`. -/
theorem assignCode_constant (x : Ctx) (b : Binding) (h : Ctx.constantForm b.form = true) :
    x.assignCode false b = some .constant_assignment := by
  have ⟨h1, h2⟩ := constantForm_ne b.form h
  simp [Ctx.assignCode, isLetPropsId_eq_false x b h1 h2, h]

/-- scope.assign.binding-const: a `bind:` directive whose expression resolves to a constant
    binding is `constant_binding`. -/
theorem assignCode_bind_constant (x : Ctx) (b : Binding) (h : Ctx.constantForm b.form = true) :
    x.assignCode true b = some .constant_binding := by
  have ⟨h1, h2⟩ := constantForm_ne b.form h
  simp [Ctx.assignCode, isLetPropsId_eq_false x b h1 h2, h]

/-- scope.assign.snippet-param: an assignment to a snippet parameter is
    `snippet_parameter_assignment`, in either mode. -/
theorem assignCode_snippetParam (x : Ctx) (bind : Bool) (b : Binding)
    (h : b.form = .snippetParam) :
    x.assignCode bind b = some .snippet_parameter_assignment := by
  simp [Ctx.assignCode, isLetPropsId_eq_false x b (by simp [h]) (by simp [h]), h, Ctx.constantForm]

/-- scope.assign.each-item: an assignment to an each item is an error in runes mode. -/
theorem assignCode_eachItem_runes (x : Ctx) (bind : Bool) (b : Binding)
    (h : b.form = .eachItem) (hm : x.runes = true) :
    x.assignCode bind b = some .each_item_invalid_assignment := by
  simp [Ctx.assignCode, isLetPropsId_eq_false x b (by simp [h]) (by simp [h]), hm, h,
    Ctx.constantForm]

/-- scope.assign.each-item: an assignment to an each item is not an error in legacy mode. -/
theorem assignCode_eachItem_legacy (x : Ctx) (bind : Bool) (b : Binding)
    (h : b.form = .eachItem) (hm : x.runes = false) :
    x.assignCode bind b = none := by
  simp [Ctx.assignCode, hm, h, Ctx.constantForm]

/-- An error of the assignment checks is a diagnostic of `check`. -/
theorem mem_check_of_checkAssignments {syn : JsSyntax} {st : JsStatic} {o : CheckOptions}
    {c : Component} {d : Diagnostic} (h : d ∈ (mkCtx syn st o c).checkAssignments)
    (he : d.severity = .error) : d ∈ check syn st o c := by
  simp [check, Ctx.base, h, suppressed_error _ d he]

/-- scope.assign.const and scope.assign.import, end to end: `check` rejects every assignment or
    update whose target resolves (in the scope of the reference) to a `const` binding, a
    `{@const}` or `const` declaration tag binding, an each index, the value of `{:then}`, the
    error of `{:catch}`, a `let:` directive or an import, with `constant_assignment`. -/
theorem check_assign_constant (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) (b : Binding) (hr : r ∈ refOccs syn st c)
    (hrole : r.ref.role = .assign ∨ r.ref.role = .update) (hb : r.binding = some b)
    (hf : Ctx.constantForm b.form = true) :
    diag .constant_assignment r.ref.span ∈ check syn st o c := by
  refine mem_check_of_checkAssignments ?_ rfl
  rw [checkAssignments_iff]
  exact ⟨r, hr, by rcases hrole with h | h <;> rw [h] <;> rfl, b, _, hb,
    assignCode_constant _ b hf, rfl⟩

/-- scope.assign.each-item, end to end: in runes mode, `check` rejects every assignment or update
    whose target resolves to an each item binding, with `each_item_invalid_assignment`. -/
theorem check_assign_eachItem (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (r : RefOcc) (b : Binding) (hr : r ∈ refOccs syn st c) (hm : determineMode syn st o c = .runes)
    (hrole : r.ref.role = .assign ∨ r.ref.role = .update) (hb : r.binding = some b)
    (hf : b.form = .eachItem) :
    diag .each_item_invalid_assignment r.ref.span ∈ check syn st o c := by
  refine mem_check_of_checkAssignments ?_ rfl
  rw [checkAssignments_iff]
  exact ⟨r, hr, by rcases hrole with h | h <;> rw [h] <;> rfl, b, _, hb,
    assignCode_eachItem_runes _ false b hf (by simp [Ctx.runes, mkCtx, hm]), rfl⟩

/-- scope.dollar.global-reference, by construction (this unfolds the definition of
    `checkGlobalRefs`). -/
theorem checkGlobalRefs_iff (x : Ctx) (d : Diagnostic) :
    d ∈ x.checkGlobalRefs ↔
      ∃ r ∈ x.refs, r.binding = none ∧
        (r.name = "$" ∨ (r.name.startsWith "$$" = true ∧ r.name ≠ "$$props" ∧
          r.name ≠ "$$restProps" ∧ r.name ≠ "$$slots")) ∧
        d = diag .global_reference_invalid r.ref.span := by
  unfold Ctx.checkGlobalRefs
  simp only [List.mem_filterMap]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  by_cases h : (r.binding.isNone && (r.name == "$" || (r.name.startsWith "$$" && r.name != "$$props" &&
        r.name != "$$restProps" && r.name != "$$slots"))) = true
  · simp only [h, ↓reduceIte, Option.some.injEq]
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, and_assoc] at h
    constructor
    · intro hd; exact ⟨h.1, h.2, hd.symm⟩
    · intro ⟨_, _, hd⟩; exact hd.symm
  · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro hb hn _
    apply h
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, Bool.or_eq_true, beq_iff_eq,
      bne_iff_ne, ne_eq, and_assoc]
    exact ⟨hb, hn⟩

/-- scope.arguments, by construction (this unfolds the definition of `checkArguments`). -/
theorem checkArguments_iff (x : Ctx) (d : Diagnostic) :
    d ∈ x.checkArguments ↔
      ∃ r ∈ x.refs, r.name = "arguments" ∧ r.binding = none ∧ r.ref.inNonArrowFunction = false ∧
        d = diag .invalid_arguments_usage r.ref.span := by
  unfold Ctx.checkArguments
  simp only [List.mem_filterMap]
  apply exists_congr
  intro r
  apply and_congr_right
  intro _
  by_cases h : (r.name == "arguments" && r.binding.isNone && !r.ref.inNonArrowFunction) = true
  · simp only [h, ↓reduceIte, Option.some.injEq]
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h
    exact ⟨fun hd => ⟨h.1.1, h.1.2, h.2, hd.symm⟩, fun ⟨_, _, _, hd⟩ => hd.symm⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    intro h1 h2 h3 _
    apply h
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, Bool.not_eq_true']
    exact ⟨⟨h1, h2⟩, h3⟩

/-! ## Decidability of `check` -/

/-- A component is rejected when `check` reports a compile error (sec-diagnostic-codes). -/
def Rejects (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) : Prop :=
  ∃ d ∈ check syn st o c, d.severity = .error

/-- Whether a component is rejected is decidable: `check` is a terminating function of the
    abstract syntax and the oracle answers. -/
instance (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    Decidable (Rejects syn st o c) := by
  unfold Rejects; infer_instance

/-- Whether `check` reports a given code is decidable. -/
instance (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (code : Code) :
    Decidable (∃ d ∈ check syn st o c, d.code = code) := by
  infer_instance

/-- A rejected component has an error, and the errors of `check` are its diagnostics of
    severity error. -/
theorem rejects_iff_errors (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) :
    Rejects syn st o c ↔ errors (check syn st o c) ≠ [] := by
  unfold Rejects errors
  simp [List.filter_eq_nil_iff]

end SvelteStatic
