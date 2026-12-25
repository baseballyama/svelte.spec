/-
  Annex D.5 (SvelteStatic), package 03-scoping-02: the enclosing functions that the scope analysis
  records are the function nodes of the syntax tree around the occurrence (scope.arguments: "not
  contained in a function declaration or function expression (including methods, getters and
  setters)"), and FunctionDepth (sec-functiondepth).

  * `InFunction roots it`: the occurrence `it` is one of the occurrences in the parameters or in the
    body of a function node of the trees that is not an arrow function;
  * `all_arrows_iff`: every enclosing function that the analysis records for a reference is an
    arrow function exactly when the reference is not `InFunction`;
  * `functionDepth`: the abstract operation of sec-functiondepth on a chain of scopes, and
    `functionDepthOf`, its value for the declaring scope of a declaration of the analysis;
    `functionDepthOf_eq` computes it by counting the block bodies around the declaration.
-/
import SvelteStatic.UnifiedTree
import SvelteStatic.EsFnTheorems

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-! ## Enclosing functions -/

/-- The occurrences of the parameters and of the body of a function node in context `c`. -/
def fnInner (c : Es.Ctx) (k : FnKind) (name : List Ident) (params body : List Es) (eb : Bool)
    (sp : Span) : List Item :=
  walkList (.decl .parameter []) (fnParamsCtx c k name sp) params ++
    walkList .expr (fnBodyCtx c k name sp eb) body

/-- The functions that the context of `it` adds to those of `c` are function nodes of `e` in whose
    parameters or body `it` occurs. -/
def Encl (c : Es.Ctx) (e : Es) (it : Item) : Prop :=
  ∀ c', it.ctx? = some c' → ∃ l, c'.encl = l ++ c.encl ∧ ∀ x ∈ l,
    ∃ k name params body eb c2, Sub (.func k name params body eb x.sp) e ∧
      x.arrow = (k == .arrow) ∧ it ∈ fnInner c2 k name params body eb x.sp

theorem encl_nil {c : Es.Ctx} {e : Es} : ∀ it ∈ ([] : List Item), Encl c e it :=
  fun _ h => absurd h List.not_mem_nil

theorem encl_append {c : Es.Ctx} {e : Es} {a b : List Item} (ha : ∀ it ∈ a, Encl c e it)
    (hb : ∀ it ∈ b, Encl c e it) : ∀ it ∈ a ++ b, Encl c e it := fun it h =>
  (List.mem_append.mp h).elim (ha it) (hb it)

theorem encl_here {c : Es.Ctx} {e : Es} {it : Item}
    (h : ∀ c', it.ctx? = some c' → c'.encl = c.encl) : Encl c e it :=
  fun c' hc => ⟨[], by simpa using h c' hc, fun _ hx => absurd hx List.not_mem_nil⟩

theorem encl_single {c : Es.Ctx} {e : Es} {it : Item}
    (h : ∀ c', it.ctx? = some c' → c'.encl = c.encl) : ∀ x ∈ [it], Encl c e x := by
  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact encl_here h

theorem encl_up {c c2 : Es.Ctx} {x e : Es} {it : Item} (hc : c2.encl = c.encl)
    (hx : x ∈ children e) (h : Encl c2 x it) : Encl c e it := by
  intro c' hc'
  obtain ⟨l, hl, hf⟩ := h c' hc'
  refine ⟨l, by rw [hl, hc], fun y hy => ?_⟩
  obtain ⟨k, n, p, b, eb, c3, hs, ha, hi⟩ := hf y hy
  exact ⟨k, n, p, b, eb, c3, .child hx hs, ha, hi⟩

theorem encl_lift {c c2 : Es.Ctx} {x e : Es} {L : List Item} (hc : c2.encl = c.encl)
    (hx : x ∈ children e) (h : ∀ it ∈ L, Encl c2 x it) : ∀ it ∈ L, Encl c e it :=
  fun it hit => encl_up hc hx (h it hit)

theorem encl_lifts {c c2 : Es.Ctx} {es : List Es} {e : Es} {L : List Item} (hc : c2.encl = c.encl)
    (hx : ∀ x ∈ es, x ∈ children e) (h : ∀ it ∈ L, ∃ x ∈ es, Encl c2 x it) :
    ∀ it ∈ L, Encl c e it := by
  intro it hit
  obtain ⟨x, hxs, hi⟩ := h it hit
  exact encl_up hc (hx x hxs) hi

/-- The occurrences inside a function node have that function around them. -/
theorem encl_fn {c c2 : Es.Ctx} {k : FnKind} {name : List Ident} {params body : List Es}
    {eb : Bool} {sp : Span} {es : List Es} {L : List Item}
    (hc : c2.encl = ⟨sp, k == .arrow, false⟩ :: c.encl)
    (hx : ∀ x ∈ es, x ∈ children (.func k name params body eb sp))
    (hin : ∀ it ∈ L, it ∈ fnInner c k name params body eb sp)
    (h : ∀ it ∈ L, ∃ x ∈ es, Encl c2 x it) :
    ∀ it ∈ L, Encl c (.func k name params body eb sp) it := by
  intro it hit c' hc'
  obtain ⟨x, hxs, hi⟩ := h it hit
  obtain ⟨l, hl, hf⟩ := hi c' hc'
  refine ⟨l ++ [⟨sp, k == .arrow, false⟩], by simp [hl, hc], fun y hy => ?_⟩
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨k', n, p, b, eb', c3, hs, ha, hi'⟩ := hf y hy
    exact ⟨k', n, p, b, eb', c3, .child (hx x hxs) hs, ha, hi'⟩
  · rw [List.mem_singleton] at hy; subst hy
    exact ⟨k, name, params, body, eb, c, .refl _, rfl, hin it hit⟩

theorem encl_await {c : Es.Ctx} {e : Es} {sp : Span} : ∀ it ∈ awaitItems sp c, Encl c e it := by
  intro it h
  simp only [awaitItems, List.mem_cons] at h
  rcases h with h | h
  · subst h; exact encl_here (by intro c' hc; cases hc; rfl)
  · split at h
    · split at h
      · rw [List.mem_singleton] at h; subst h
        exact encl_here (by intro c' hc; cases hc)
      · cases h
    · cases h

mutual

/-- Every occurrence of the analysis of a node satisfies `Encl` (scope.arguments). -/
theorem walk_encl : ∀ (m : Es.Mode) (c : Es.Ctx) (e : Es), ∀ it ∈ walk m c e, Encl c e it
  | m, c, .ident n sp => by
    cases m <;> simp only [walk] <;>
      exact encl_single (by intro c' hc; cases hc; rfl)
  | m, c, .leaf _ _ => by cases m <;> simp [walk]
  | m, c, .lit _ _ => by cases m <;> simp [walk]
  | m, c, .node _ ks _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_lifts rfl (by simp [children]) (walkList_encl .expr c ks)
  | m, c, .call callee args _ _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append (encl_lift rfl (by simp [children]) (walk_encl .expr c callee)) ?_
        split
        · exact encl_lifts (c2 := c.tracked callee) rfl
            (by intro x hx; simp [children, hx]) (walkList_encl .expr _ args)
        · exact encl_lifts rfl (by intro x hx; simp [children, hx]) (walkList_encl .expr c args)
  | m, c, .new callee args sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append (encl_append ?_ (encl_lift rfl (by simp [children])
          (walk_encl .expr c callee))) (encl_lifts rfl
          (by intro x hx; simp [children, hx]) (walkList_encl .expr c args))
        split
        · exact encl_single (by intro c' hc; cases hc; rfl)
        · exact encl_nil
  | m, c, .member obj p _ _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lift rfl (by simp [children]) (walk_encl _ c obj))
          (encl_lifts rfl (by intro x hx; simp [children, hx]) (walkList_encl .expr c p))
  | m, c, .assign op t v _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append ?_ (encl_lift rfl (by simp [children]) (walk_encl .expr c v))
        split
        · exact encl_lift rfl (by simp [children]) (walk_encl _ c t)
        · exact encl_lift rfl (by simp [children]) (walk_encl _ c t)
  | m, c, .update t _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_lift rfl (by simp [children]) (walk_encl _ c t)
  | m, c, .await a sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append encl_await (encl_lift rfl (by simp [children]) (walk_encl .expr c a))
  | m, c, .func k name params body exprBody sp => by
    by_cases hm : ∀ f i, m ≠ .decl f i
    · rw [walk_func hm]
      refine encl_append (encl_append ?_ ?_) ?_
      · intro it h
        simp only [fnNameItems, List.mem_flatMap] at h
        obtain ⟨i, _, h⟩ := h
        split at h
        · rw [List.mem_singleton] at h; subst h
          exact encl_here (by intro c' hc; cases hc; rfl)
        · split at h
          · rw [List.mem_singleton] at h; subst h
            exact encl_here (by intro c' hc; cases hc; rfl)
          · cases h
      · exact encl_fn (fnParamsCtx_encl c k name sp) (by intro x hx; simp [children, hx])
          (fun it h => List.mem_append_left _ h) (walkList_encl _ _ params)
      · exact encl_fn (fnBodyCtx_encl c k name sp exprBody)
          (by intro x hx; simp [children, hx])
          (fun it h => List.mem_append_right _ h) (walkList_encl .expr _ body)
    · cases m with
      | decl f i => simp only [walk]; exact encl_nil
      | _ => exact absurd (by intros; simp) hm
  | m, c, .cls decl name sup members sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append (encl_append (encl_append ?_ ?_) ?_) ?_
        · intro it h
          obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
          split at h
          · rw [List.mem_singleton] at h; subst h
            exact encl_here (by intro c' hc; cases hc; rfl)
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h <;> subst h <;>
              exact encl_here (by intro c' hc; cases hc; rfl)
        · exact encl_single (by intro c' hc; cases hc; rfl)
        · exact encl_lifts (by split <;> rfl) (by intro x hx; simp [children, hx])
            (walkList_encl .expr _ sup)
        · exact encl_lifts (by split <;> rfl) (by intro x hx; simp [children, hx])
            (walkList_encl .expr _ members)
  | m, c, .field _ _ ke v _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lifts rfl (by intro x hx; simp [children, hx])
          (walkList_encl .expr c ke)) (encl_lifts rfl
          (by intro x hx; simp [children, hx]) (walkList_encl .expr c v))
  | m, c, .method _ _ _ ke f _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lifts rfl (by intro x hx; simp [children, hx])
          (walkList_encl .expr c ke)) (encl_lift rfl
          (by simp [children]) (walk_encl .expr c f))
  | m, c, .staticBlock body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_lifts (c2 := c.enter ⟨sp, .staticBlock⟩ false) rfl (by simp [children])
          (walkList_encl .expr _ body)
  | m, c, .objectPat ps _ => by
    simp only [walk]
    split
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c ps)
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c ps)
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c ps)
  | m, c, .arrayPat es _ => by
    simp only [walk]
    split
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c es)
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c es)
    · exact encl_lifts rfl (by simp [children]) (walkList_encl _ c es)
  | m, c, .property ke v _ => by
    simp only [walk]
    exact encl_append (encl_lifts rfl (by intro x hx; simp [children, hx])
      (walkList_encl .expr c ke)) (encl_lift rfl (by simp [children]) (walk_encl _ c v))
  | m, c, .defaultVal t v _ => by
    cases m with
    | decl f i =>
      simp only [walk]
      refine encl_append ?_ ?_
      · exact encl_lift (c2 := { c with bindable := isBindableCall v }) rfl
          (by simp [children]) (walk_encl _ _ t)
      · exact encl_lift (c2 := { c with propsDefault := c.propsDefault || isPropsInit i })
          rfl (by simp [children]) (walk_encl .expr _ v)
    | _ =>
      simp only [walk]
      exact encl_append (encl_lift rfl (by simp [children]) (walk_encl _ c t))
        (encl_lift rfl (by simp [children]) (walk_encl .expr c v))
  | m, c, .rest a _ => by
    simp only [walk]
    exact encl_lift rfl (by simp [children]) (walk_encl _ c a)
  | m, c, .varDecl k ds _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_lifts rfl (by simp [children]) (walkDecls_encl k c ds)
  | m, c, .declarator t i _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lift rfl (by simp [children]) (walk_encl _ c t))
          (encl_lifts rfl (by intro x hx; simp [children, hx]) (walkList_encl .expr c i))
  | m, c, .block body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_lifts (c2 := c.push ⟨sp, .block⟩) rfl (by simp [children])
          (walkList_encl .expr _ body)
  | m, c, .forStmt head body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lifts (c2 := c.push ⟨sp, .forScope⟩) rfl
          (by intro x hx; simp [children, hx]) (walkList_encl .expr _ head))
          (encl_lift (c2 := c.push ⟨sp, .forScope⟩) rfl (by simp [children])
            (walk_encl .expr _ body))
  | m, c, .forInOf isAwait l r body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append (encl_append (encl_append ?_ ?_) ?_) ?_
        · split
          · exact encl_single (by intro c' hc; cases hc; rfl)
          · exact encl_nil
        · exact encl_lift (c2 := c.push ⟨sp, .forScope⟩) rfl (by simp [children]) (walk_encl _ _ l)
        · exact encl_lift (c2 := c.push ⟨sp, .forScope⟩) rfl (by simp [children]) (walk_encl .expr _ r)
        · exact encl_lift (c2 := c.push ⟨sp, .forScope⟩) rfl (by simp [children])
            (walk_encl .expr _ body)
  | m, c, .catchClause ps body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lifts (c2 := c.push ⟨sp, .catchScope⟩) rfl
          (by intro x hx; simp [children, hx]) (walkList_encl _ _ ps))
          (encl_lifts (c2 := c.push ⟨sp, .catchScope⟩) rfl (by intro x hx; simp [children, hx])
            (walkList_encl .expr _ body))
  | m, c, .switchStmt d cs sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | exact encl_append (encl_lift rfl (by simp [children]) (walk_encl .expr c d))
          (encl_lifts (c2 := c.push ⟨sp, .switchScope⟩) rfl (by intro x hx; simp [children, hx])
            (walkList_encl .expr _ cs))
  | m, c, .labeled dollar body sp => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | refine encl_append ?_ (encl_lift (c.label_encl dollar sp) (by simp [children])
          (walk_encl .expr _ body))
        split
        · exact encl_single (by intro c' hc; cases hc)
        · exact encl_nil
  | m, c, .importDecl _ specs _ _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | intro it h
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
        exact encl_here (by intro c' hc; cases hc; rfl)
  | m, c, .exportNamed ls _ => by
    cases m <;> simp only [walk] <;> first
      | exact encl_nil
      | intro it h
        obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
        split at h
        · rw [List.mem_singleton] at h; subst h
          exact encl_here (by intro c' hc; cases hc; rfl)
        · cases h

/-- `walk_encl` for a list of nodes. -/
theorem walkList_encl : ∀ (m : Es.Mode) (c : Es.Ctx) (es : List Es),
    ∀ it ∈ walkList m c es, ∃ x ∈ es, Encl c x it
  | _, _, [], _, h => by simp [walkList] at h
  | m, c, e :: es, it, h => by
    simp only [walkList, List.mem_append] at h
    rcases h with h | h
    · exact ⟨e, List.mem_cons_self, walk_encl m c e it h⟩
    · obtain ⟨x, hx, hi⟩ := walkList_encl m c es it h
      exact ⟨x, List.mem_cons_of_mem _ hx, hi⟩

/-- `walk_encl` for the declarators of a variable declaration. -/
theorem walkDecls_encl : ∀ (k : VarKind) (c : Es.Ctx) (ds : List Es),
    ∀ it ∈ walkDecls k c ds, ∃ x ∈ ds, Encl c x it
  | _, _, [], _, h => by simp [walkDecls] at h
  | k, c, e :: ds, it, h => by
    have rest : it ∈ walkDecls k c ds → ∃ x ∈ e :: ds, Encl c x it := by
      intro h
      obtain ⟨x, hx, hi⟩ := walkDecls_encl k c ds it h
      exact ⟨x, List.mem_cons_of_mem _ hx, hi⟩
    cases e with
    | declarator t i sp =>
      simp only [walkDecls, List.mem_append] at h
      rcases h with (h | h) | h
      · exact ⟨_, List.mem_cons_self, encl_up rfl (by simp [children]) (walk_encl _ c t it h)⟩
      · obtain ⟨x, hx, hi⟩ := walkList_encl .expr c i it h
        exact ⟨_, List.mem_cons_self, encl_up rfl (by simp [children, hx]) hi⟩
      · exact rest h
    | _ =>
      simp only [walkDecls, List.mem_append] at h
      rcases h with h | h
      · exact ⟨_, List.mem_cons_self, walk_encl .expr c _ it h⟩
      · exact rest h

end

/-- **Contained in a function declaration or function expression** (scope.arguments): `it` is an
    occurrence of the parameters or of the body of a function node of the trees that is not an
    arrow function (a method, a getter and a setter are function nodes, `Es.method`). -/
def InFunction (roots : List Es) (it : Item) : Prop :=
  ∃ r ∈ roots, ∃ k name params body eb sp c, Sub (.func k name params body eb sp) r ∧
    k ≠ .arrow ∧ it ∈ fnInner c k name params body eb sp

/-- **The enclosing functions of the analysis are the function nodes around the occurrence**
    (scope.arguments): the functions that contain an occurrence are all arrow functions exactly
    when no function declaration or function expression of the trees contains it. -/
theorem all_arrows_iff {roots : List Es} {it : Item} (h : it ∈ analyze roots) {c : Es.Ctx}
    (hc : it.ctx? = some c) : c.encl.all (·.arrow) = true ↔ ¬InFunction roots it := by
  constructor
  · rintro hall ⟨r, _, k, name, params, body, eb, sp, c2, _, hk, hin⟩
    have hka : (k == FnKind.arrow) = false := by cases k <;> first | exact absurd rfl hk | rfl
    have : ∃ l, c.encl = l ++ ⟨sp, k == .arrow, false⟩ :: c2.encl := by
      rcases List.mem_append.mp hin with hin | hin
      · obtain ⟨l, hl⟩ := (item_ctx_reach (fnParamsCtx_headOk c2 k name sp)
          (fnParamsCtx_modeOk c2 k name sp) hin hc).encl_suffix
        exact ⟨l, by rw [hl, fnParamsCtx_encl]⟩
      · obtain ⟨l, hl⟩ := (item_ctx_reach (m := .expr) (fnBodyCtx_headOk c2 k name sp eb) trivial
          hin hc).encl_suffix
        exact ⟨l, by rw [hl, fnBodyCtx_encl]⟩
    obtain ⟨l, hl⟩ := this
    rw [hl] at hall
    simp [List.all_append, hka] at hall
  · intro hno
    obtain ⟨x, hx, hi⟩ := walkList_encl .expr Es.Ctx.root roots it h
    obtain ⟨l, hl, hf⟩ := hi c hc
    rw [List.all_eq_true]
    intro y hy
    rw [hl] at hy
    have hy : y ∈ l := by simpa [Es.Ctx.root] using hy
    obtain ⟨k, n, p, b, eb, c2, hs, ha, hin⟩ := hf y hy
    rw [ha]
    cases hk : (k == FnKind.arrow) with
    | true => rfl
    | false =>
      exact absurd ⟨x, hx, k, n, p, b, eb, y.sp, c2, hs, by rintro rfl; exact absurd hk (by decide),
        hin⟩ hno

/-! ## FunctionDepth (sec-functiondepth) -/

/-- What FunctionDepth distinguishes of a scope (sec-functiondepth). -/
inductive ScopeSort where
  /-- The module scope of a component or of a module (step 1). -/
  | module
  /-- The instance scope (step 2). -/
  | instance
  /-- The template scope (step 3). -/
  | template
  /-- The scope of a function body that is a block statement, of a class static block or of a
      reactive statement (step 5), or a scope of an element, component or block of the template
      (step 6). -/
  | deeper
  /-- Any other scope (step 7). -/
  | other
deriving DecidableEq, Repr

/-- **FunctionDepth(scope)** (sec-functiondepth), for a scope given with its parents, innermost
    first. -/
def functionDepth : List ScopeSort → Nat
  | [] => 0
  | .module :: _ => 0
  | .instance :: _ => 1
  | .template :: _ => 2
  | .deeper :: parent => functionDepth parent + 1
  | .other :: parent => functionDepth parent

/-- The sorts of the scopes of a chain of the analysis, up to the scope in which the fragment
    occurs. `fns` are the function bodies around the innermost scope, innermost first; the body of
    an arrow function that is an expression is not a block statement (sec-functiondepth step 5). -/
def chainSorts : List ScopeId → List FnInfo → List ScopeSort
  | [], _ => []
  | s :: ch, fns =>
    if s.tag == .outer then []
    else if s.isBody then
      match fns with
      | f :: fns => (if f.exprBody then .other else .deeper) :: chainSorts ch fns
      | [] => .deeper :: chainSorts ch []
    else .other :: chainSorts ch fns

/-- The scope in which a declaration declares, with its parents (sec-scope-tree item 4: for `var`
    the nearest function body, static block or scope of the fragment). -/
def declaringChain (d : Decl) : List ScopeId := d.ctx.chain.dropWhile (fun s => !decide (s = d.scope))

/-- FunctionDepth of the scope in which the declaration `d` of a fragment declares; `outer` are the
    sorts of the scopes in which the fragment occurs. -/
def functionDepthOf (outer : List ScopeSort) (d : Decl) : Nat :=
  functionDepth (chainSorts (declaringChain d) d.ctx.fns ++ outer)

theorem functionDepth_sorts (outer : List ScopeSort) : ∀ (ch : List ScopeId) (fns : List FnInfo),
    (∀ s ∈ ch, s.tag ≠ .outer) → fns.length = (ch.filter ScopeId.isBody).length →
      functionDepth (chainSorts (ch ++ [outerScope]) fns ++ outer) =
        (fns.filter (fun x => !x.exprBody)).length + functionDepth outer
  | [], fns, _, h => by
    have : fns = [] := List.length_eq_zero_iff.mp (by simpa using h)
    subst this
    have h : (ScopeTag.outer == ScopeTag.outer) = true := rfl
    simp [chainSorts, outerScope, h]
  | s :: ch, fns, ho, h => by
    have hs : (s.tag == ScopeTag.outer) = false := by
      have := ho s List.mem_cons_self
      revert this; cases s.tag <;> simp <;> decide
    have ih := fun fns h => functionDepth_sorts outer ch fns
      (fun x hx => ho x (List.mem_cons_of_mem _ hx)) h
    simp only [List.cons_append, chainSorts, hs, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : s.isBody = true
    · rw [List.filter_cons_of_pos hb] at h
      cases fns with
      | nil => simp at h
      | cons f fns =>
        have := ih fns (by simpa using h)
        simp only [hb, ↓reduceIte]
        cases hf : f.exprBody
        · simp only [Bool.false_eq_true, ↓reduceIte, List.cons_append, functionDepth, this,
            List.filter_cons, hf, Bool.not_false, List.length_cons]
          omega
        · simp only [↓reduceIte, List.cons_append, functionDepth, this, List.filter_cons, hf,
            Bool.not_true, Bool.false_eq_true]
    · rw [List.filter_cons_of_neg hb] at h
      simp only [hb, Bool.false_eq_true, ↓reduceIte, List.cons_append, functionDepth, ih fns h]

theorem dropWhile_split {α : Type} [DecidableEq α] {s : α} : ∀ (l r : List α), (∀ x ∈ l, x ≠ s) →
    (l ++ s :: r).dropWhile (fun x => !decide (x = s)) = s :: r
  | [], r, _ => by simp
  | x :: l, r, h => by
    have hx : x ≠ s := h x List.mem_cons_self
    simp only [List.cons_append, List.dropWhile_cons, hx, decide_false, Bool.not_false,
      ↓reduceIte]
    exact dropWhile_split l r (fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- The declaring scope of a declaration is in the scope chain of the declaration, and no function
    body or static block lies between (ECMA-262 VarScopedDeclarations for `var`; the innermost
    scope otherwise). -/
theorem declaringChain_split {roots : List Es} {d : Decl} (h : d ∈ decls (analyze roots)) :
    ∃ l r, d.ctx.chain = l ++ d.scope :: r ∧ declaringChain d = d.scope :: r ∧
      ∀ s ∈ l, s.isBody = false := by
  obtain ⟨n, sp, f, c, i⟩ := d
  have hit : Item.decl n sp f c i ∈ analyze roots := by
    unfold decls at h
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp h
    cases it <;> cases he
    exact hit
  by_cases hf : f = .var_
  · subst hf
    obtain ⟨l, r, he, hv, hl⟩ := decl_scope_var hit
    refine ⟨l, r, he, ?_, fun s hs => (hl s hs).2⟩
    unfold declaringChain
    show c.chain.dropWhile _ = _
    rw [he]
    refine dropWhile_split l r (fun x hx heq => ?_)
    have := (hl x hx).1
    rw [heq] at this
    exact Bool.noConfusion (this.symm.trans hv)
  · have hd : declScopeOf f c = headScope c.chain := declScopeOf_lex c hf
    obtain ⟨l0, hl0, _⟩ := analyze_chain_outer roots _ hit c rfl
    cases hch : c.chain with
    | nil => rw [hch] at hl0; cases l0 <;> cases hl0
    | cons s r =>
      have hs : declScopeOf f c = s := by rw [hd, hch]; rfl
      refine ⟨[], r, ?_, ?_, fun _ h => absurd h List.not_mem_nil⟩
      · show s :: r = declScopeOf f c :: r
        rw [hs]
      · unfold declaringChain
        show c.chain.dropWhile (fun x => !decide (x = declScopeOf f c)) = declScopeOf f c :: r
        rw [hs, hch]; exact dropWhile_split [] r (fun _ h => absurd h List.not_mem_nil)

/-- **FunctionDepth of a declaration** (sec-functiondepth): FunctionDepth of its declaring scope is
    the FunctionDepth of the scope in which the fragment occurs plus the number of function bodies
    that are block statements, and class static blocks, around the declaration. Blocks, loops,
    `catch` clauses, class scopes and the scopes of parameters and of function names do not count,
    and neither do the scopes between a `var` declaration and its declaring scope. -/
theorem functionDepthOf_eq (outer : List ScopeSort) {roots : List Es} {d : Decl}
    (h : d ∈ decls (analyze roots)) : functionDepthOf outer d =
      (d.ctx.fns.filter (fun x => !x.exprBody)).length + functionDepth outer := by
  obtain ⟨l, r, he, hdc, hl⟩ := declaringChain_split h
  have hit : Item.decl d.name d.sp d.form d.ctx d.init ∈ analyze roots := by
    unfold decls at h
    obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp h
    cases it <;> cases he
    exact hit
  obtain ⟨l0, hl0, ho⟩ := analyze_chain_outer roots _ hit _ rfl
  have hlen := (analyze_functionDepth roots _ hit _ rfl).2
  unfold functionDepthOf
  rw [hdc]
  -- the chain from the declaring scope ends with the outer scope
  have hsuf : ∃ r0, d.scope :: r = r0 ++ [outerScope] ∧ ∀ s ∈ r0, s.tag ≠ .outer := by
    rcases List.eq_nil_or_concat (d.scope :: r) with h0 | ⟨r0, x, h0⟩
    · cases h0
    · rw [List.concat_eq_append] at h0
      rw [h0, ← List.append_assoc] at he
      rw [he] at hl0
      obtain ⟨h1, h2⟩ := List.append_inj' hl0 rfl
      refine ⟨r0, by rw [h0, List.cons.inj h2 |>.1], fun s hs => ho s ?_⟩
      rw [← h1]; exact List.mem_append_right _ hs
  obtain ⟨r0, hr0, hr0o⟩ := hsuf
  rw [hr0]
  apply functionDepth_sorts outer r0 _ hr0o
  rw [hlen, he, hr0]
  have hl' : l.filter ScopeId.isBody = [] :=
    List.filter_eq_nil_iff.mpr (fun s hs => by rw [hl s hs]; simp)
  have ho' : ([outerScope].filter ScopeId.isBody) = [] := rfl
  rw [List.filter_append, List.filter_append, hl', ho']
  simp

end SvelteStatic.Pkg03Scoping02
