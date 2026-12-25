/-
  Annex D.5 (SvelteStatic), package 03-scoping-02: the names of class expressions
  (scope.dollar.class-expression) for `check-es`, where they come from the ECMAScript syntax trees,
  and type-only imports (scope.dollar.type-import-exempt, scope.dollar.global-reference with
  ts.erase.static).

  * `walk_cls`: the analysis of a class expression records its name in the context that contains the
    class expression;
  * `es_classRefOccs_iff`: the names that the rule restricts are those of the class expressions of
    the trees that start with `$` and do not resolve, neither inside the fragment nor in the scopes
    in which the fragment occurs;
  * `es_class_site`: the syntactic context that the additional reference has is the one of the name:
    no call or member access around it, and the store name resolves to a local binding exactly when
    the analysis finds one from the context of the class expression;
  * `es_class_scoped`, `es_class_rune_name`: the codes that depend on it;
  * `module_scope_contents`, `type_import_not_declared`, `type_import_reference`: a type-only import
    may be named with `$`, but declares nothing, so a reference with that name is unresolved.
-/
import SvelteStatic.Pkg03Scoping02Es

namespace SvelteStatic.Pkg03Scoping02

open SvelteCore SvelteStatic.Es SvelteStatic.Rows SvelteStatic.Unified

variable {gs : List Group} {t : SyntaxTable} {s : StaticTable} {o : CheckOptions} {c : Component}

/-! ## Class expressions in the trees -/

/-- The analysis of a class expression named `n` records the name at its position, in the context
    that contains the class expression (not in the class scope), whatever the class contains. -/
theorem walk_cls {m : Es.Mode} (hm : ∀ f i, m ≠ .decl f i) (cx : Es.Ctx) (n : String) (sp : Span)
    (sup members : List Es) (w : Span) :
    Item.classExpr n sp cx ∈ walk m cx (.cls false [⟨n, sp⟩] sup members w) := by
  cases m <;> first
    | exact absurd rfl (hm _ _)
    | simp [walk]

/-- The name `n` of a class expression in the context `cx` of the group `g` does not resolve to a
    declaration inside the fragment `f`. -/
def FreeClassName (g : Group) (f : Span) (n : String) (cx : Es.Ctx) : Prop :=
  ∀ d, resolveIn (decls (analyze g.roots)) cx.chain n = some d → scopeIn f d.scope = false

theorem mem_fragClassNames (g : Group) (f : Span) (i : Ident) :
    i ∈ fragClassNames (analyze g.roots) f ↔ ∃ cx, Item.classExpr i.name i.span cx ∈
      analyze g.roots ∧ within f i.span = true ∧ FreeClassName g f i.name cx := by
  unfold fragClassNames FreeClassName
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨it, hit, h⟩
    cases it with
    | classExpr n sp cx =>
      dsimp only at h
      cases hr : resolveIn (decls (analyze g.roots)) cx.chain n with
      | none =>
        simp only [hr, Bool.and_true, Option.ite_none_right_eq_some, Option.some.injEq] at h
        obtain ⟨hw, rfl⟩ := h
        exact ⟨cx, hit, hw, fun d hd => by rw [hr] at hd; cases hd⟩
      | some d =>
        simp only [hr, Bool.and_eq_true, Bool.not_eq_true', Option.ite_none_right_eq_some,
          Option.some.injEq] at h
        obtain ⟨⟨hw, hs⟩, rfl⟩ := h
        exact ⟨cx, hit, hw, fun d' hd => by rw [hr] at hd; cases hd; exact hs⟩
    | _ => cases h
  · rintro ⟨cx, hit, hw, hf⟩
    refine ⟨_, hit, ?_⟩
    dsimp only
    rw [ite_eq_left]
    rw [Bool.and_eq_true]
    refine ⟨hw, ?_⟩
    cases h : resolveIn (decls (analyze g.roots)) cx.chain i.name with
    | none => rfl
    | some d => simp [hf d h]

/-- The table of the input gives names of class expressions only for fragments that the syntax trees
    cover, so the names are those of the trees. The subcommand `scope-errors` evaluates it. -/
def ClassNamesCovered (gs : List Group) (s : StaticTable) : Prop :=
  ∀ e ∈ s.classNames, (groupFor (analysed gs) e.span).isSome = true

/-- The names of class expressions on the derived oracle are those of the analysis. -/
theorem mem_classNames (hs : ClassNamesCovered gs s) (f : Js) (i : Ident) :
    i ∈ (dSt gs t s).classNames f ↔
      ∃ g, Analysed gs t f g ∧ i ∈ fragClassNames (analyze g.roots) f.span := by
  have hold : s.classNames.filter (fun e => !(groupFor (analysed gs) e.span).isSome) = [] := by
    rw [List.filter_eq_nil_iff]; intro e he; simp [hs e he]
  show i ∈ ((List.find? _ (deriveStatic (analysed gs) t s).classNames).elim [] (·.names)) ↔ _
  simp only [deriveStatic, hold, List.nil_append]
  constructor
  · intro h
    cases hfd : List.find? (fun e : BoundEntry => e.kind == f.kind && e.span == f.span)
        (List.filterMap (fun x : FragmentEntry × List Ident => match x with
          | (e, ns) => if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩)
          (List.filterMap (fun e : FragmentEntry => Option.map
            (fun x : Group × List Item => match x with | (_, A) => (e, fragClassNames A e.span))
            (groupFor (analysed gs) e.span))
            (List.filter (fun e => (groupFor (analysed gs) e.span).isSome) t.fragments))) with
    | none => rw [hfd] at h; cases h
    | some b =>
      rw [hfd] at h
      have hb := List.find?_some hfd
      rw [Bool.and_eq_true] at hb
      have hbk := kind_eq_of_beq hb.1
      have hbs := span_eq_of_beq hb.2
      obtain ⟨⟨e, ns⟩, hm, he⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hfd)
      obtain ⟨e', he', hm⟩ := List.mem_filterMap.mp hm
      obtain ⟨⟨g, A⟩, hg, hm⟩ := Option.map_eq_some_iff.mp hm
      cases hm
      dsimp only at he
      split at he
      · cases he
      cases he
      have hA := group_of_some hg
      dsimp only at hA; subst hA
      -- the table lists a fragment with the kind and the span of `f`
      have hin : (t.fragment? f).isSome = true := by
        unfold SyntaxTable.fragment?
        rw [List.find?_isSome]
        exact ⟨e, (List.mem_filter.mp he').1, by rw [Bool.and_eq_true]; exact hb⟩
      obtain ⟨e₀, he₀⟩ := Option.isSome_iff_exists.mp hin
      have hs₀ : e₀.span = f.span := (fragment?_some he₀).2.2
      refine ⟨g, ⟨e₀, he₀, by rw [hs₀, ← hbs]; exact hg⟩, ?_⟩
      rw [← hbs]; exact h
  · rintro ⟨g, ⟨e₀, he₀, hg⟩, h⟩
    obtain ⟨hm₀, hk₀, hs₀⟩ := fragment?_some he₀
    have hmem : (⟨e₀.kind, e₀.span, fragClassNames (analyze g.roots) e₀.span⟩ : BoundEntry) ∈
        (List.filterMap (fun x : FragmentEntry × List Ident => match x with
          | (e, ns) => if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩)
          (List.filterMap (fun e : FragmentEntry => Option.map
            (fun x : Group × List Item => match x with | (_, A) => (e, fragClassNames A e.span))
            (groupFor (analysed gs) e.span))
            (List.filter (fun e => (groupFor (analysed gs) e.span).isSome) t.fragments))) := by
      refine List.mem_filterMap.mpr ⟨(e₀, fragClassNames (analyze g.roots) e₀.span), ?_, ?_⟩
      · exact List.mem_filterMap.mpr ⟨e₀, List.mem_filter.mpr ⟨hm₀, by rw [hg]; rfl⟩, by rw [hg]; rfl⟩
      · dsimp only
        rw [hs₀]
        cases hl : fragClassNames (analyze g.roots) f.span with
        | nil => rw [hl] at h; cases h
        | cons _ _ => rfl
    cases hfd : List.find? (fun e : BoundEntry => e.kind == f.kind && e.span == f.span)
        (List.filterMap (fun x : FragmentEntry × List Ident => match x with
          | (e, ns) => if ns.isEmpty then none else some ⟨e.kind, e.span, ns⟩)
          (List.filterMap (fun e : FragmentEntry => Option.map
            (fun x : Group × List Item => match x with | (_, A) => (e, fragClassNames A e.span))
            (groupFor (analysed gs) e.span))
            (List.filter (fun e => (groupFor (analysed gs) e.span).isSome) t.fragments))) with
    | none =>
      have := List.find?_eq_none.mp hfd _ hmem
      exfalso; apply this
      rw [hk₀, hs₀, kind_beq_self, span_beq_self]; rfl
    | some b =>
      have hb := List.find?_some hfd
      rw [Bool.and_eq_true] at hb
      have hbs := span_eq_of_beq hb.2
      obtain ⟨⟨e, ns⟩, hm, he⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some hfd)
      obtain ⟨e', _, hm⟩ := List.mem_filterMap.mp hm
      obtain ⟨⟨g', A⟩, hg', hm⟩ := Option.map_eq_some_iff.mp hm
      cases hm
      dsimp only at he
      split at he
      · cases he
      cases he
      dsimp only at hbs
      rw [hbs, ← hs₀, hg] at hg'
      cases hg'
      show i ∈ fragClassNames _ e.span
      rw [hbs]; exact h

/-- **The names that scope.dollar.class-expression restricts, from the syntax trees** and in both
    directions: the name `n` of a class expression, at `sp` in the context `cx`, of the trees of a
    fragment `f` of the component, that starts with `$` and resolves from `cx` neither to a
    declaration inside the fragment nor to a binding of the scopes in which the fragment occurs. -/
theorem es_classRefOccs_iff (hs : ClassNamesCovered gs s) (r : RefOcc) :
    r ∈ classRefOccs (dSyn gs t) (dSt gs t s) c ↔
      ∃ f ∈ fragOccs (dSt gs t s) c, ∃ g, Analysed gs t f.js g ∧ ∃ n sp cx,
        Item.classExpr n sp cx ∈ analyze g.roots ∧ within f.js.span sp = true ∧
        FreeClassName g f.js.span n cx ∧ n.startsWith "$" = true ∧
        resolve (nameEnv (dSyn gs t) (dSt gs t s) c f) n = none ∧
        r = ⟨⟨n, sp, .read, 0, false⟩, { f with env := nameEnv (dSyn gs t) (dSt gs t s) c f }⟩ := by
  rw [mem_classRefOccs_iff]
  constructor
  · rintro ⟨f, hf, i, hi, hd, hn, rfl⟩
    obtain ⟨g, hg, hi⟩ := (mem_classNames hs f.js i).mp hi
    obtain ⟨cx, hit, hw, hfr⟩ := (mem_fragClassNames g _ i).mp hi
    exact ⟨f, hf, g, hg, i.name, i.span, cx, hit, hw, hfr, hd, hn, rfl⟩
  · rintro ⟨f, hf, g, hg, n, sp, cx, hit, hw, hfr, hd, hn, rfl⟩
    exact ⟨f, hf, ⟨n, sp⟩, (mem_classNames hs f.js ⟨n, sp⟩).mpr
      ⟨g, hg, (mem_fragClassNames g _ _).mpr ⟨cx, hit, hw, hfr⟩⟩, hd, hn, rfl⟩

/-! ## The position of the additional reference -/

/-- The names of the class expressions of the trees are at distinct positions. The subcommand
    `scope-errors` evaluates it. -/
def ClassSpans (gs : List Group) : Prop :=
  ((gs.flatMap (fun g => classSites (analyze g.roots))).map (·.span)).Nodup

theorem find?_unique {α β : Type} [BEq β] [LawfulBEq β] (k : α → β) :
    ∀ (l r : List α), (l.map k).Nodup → ∀ a ∈ l, (l ++ r).find? (fun x => k x == k a) = some a
  | [], _, _, _, h => absurd h List.not_mem_nil
  | x :: l, r, hnd, a, ha => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.cons_append, List.find?_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · simp
    · have : (k x == k a) = false := by
        rw [beq_eq_false_iff_ne]
        intro he; exact hnd.1 (List.mem_map.mpr ⟨a, ha, he.symm⟩)
      rw [this]; exact find?_unique k l r hnd.2 a ha

/-- **The syntactic context of the additional reference** (scope.dollar.class-expression: "a
    reference with that name at that position"): the name of a class expression in the context `cx`
    has no member access or call around it, and its store name is a local binding exactly when it
    resolves from `cx` to a declaration of the trees that is not in the outermost scope. -/
theorem es_class_site (hsp : ClassSpans gs) {g : Group} (hg : g ∈ gs) {n : String} {sp : Span}
    {cx : Es.Ctx} (hit : Item.classExpr n sp cx ∈ analyze g.roots) :
    ((dSt gs t s).site sp).steps = [] ∧
      (((dSt gs t s).site sp).storeNameLocal = true ↔
        ∃ d, resolveIn (decls (analyze g.roots)) cx.chain (dropChars n 1) = some d ∧
          d.scope.tag ≠ .outer) := by
  have hmem : (⟨sp, ⟨[], .other, storeLocal (analyze g.roots) n cx, false⟩⟩ : SiteEntry) ∈
      gs.flatMap (fun g => classSites (analyze g.roots)) :=
    List.mem_flatMap.mpr ⟨g, hg, List.mem_filterMap.mpr ⟨_, hit, rfl⟩⟩
  have hsites : (deriveStatic (analysed gs) t s).sites =
      gs.flatMap (fun g => classSites (analyze g.roots)) ++ s.sites := by
    simp only [deriveStatic, analysed, List.flatMap_map]
  have hsite : (dSt gs t s).site sp = ⟨[], .other, storeLocal (analyze g.roots) n cx, false⟩ := by
    show ((deriveStatic (analysed gs) t s).sites.find? (fun e => e.span == sp)).elim _ _ = _
    rw [hsites, find?_unique (fun e : SiteEntry => e.span) _ s.sites hsp _ hmem]
    rfl
  rw [hsite]
  refine ⟨rfl, ?_⟩
  show storeLocal _ _ _ = true ↔ _
  unfold storeLocal
  cases resolveIn (decls (analyze g.roots)) cx.chain (dropChars n 1) with
  | none => simp
  | some d => cases h : d.scope.tag <;> simp [h] <;> rfl

/-- The store name of the reference `r` resolves to a binding that is declared neither in the module
    scope nor in the instance scope (ClassifyDollarReferences step e): a declaration inside the
    fragment of `r`, or a binding of a scope of the template. -/
def ScopedStoreName (st : JsStatic) (r : RefOcc) : Prop :=
  (st.site r.ref.span).storeNameLocal = true ∨
    ∃ b, resolve r.occ.env (dropChars r.name 1) = some b ∧ b.scope ≠ .module ∧ b.scope ≠ .instance

/-- **`store_invalid_scoped_subscription` at the name of a class expression**
    (scope.dollar.class-expression with store.sub.scoped): when a reference with the name would be a
    store subscription and its store name is a local binding, the code is that of step e of
    ClassifyDollarReferences, and not `dollar_prefix_invalid`. -/
theorem class_scoped {syn : JsSyntax} {st : JsStatic} {r : RefOcc} (hr : r ∈ classRefOccs syn st c)
    (hsub : r.isStoreSub syn st o c = true) (hl : ScopedStoreName st r) :
    diag .store_invalid_scoped_subscription r.ref.span ∈ check syn st o c := by
  refine class_expression_reported hr rfl rfl ?_
  have hin : r ∈ (((mkCtx syn st o c).withRef r).refs.filter
      (·.isStoreSub ((mkCtx syn st o c).withRef r).syn ((mkCtx syn st o c).withRef r).st
        ((mkCtx syn st o c).withRef r).opts ((mkCtx syn st o c).withRef r).c)) :=
    List.mem_filter.mpr ⟨List.mem_append_right _ List.mem_cons_self, hsub⟩
  have hcs : diag .store_invalid_scoped_subscription r.ref.span ∈
      ((mkCtx syn st o c).withRef r).checkStores := by
    unfold Ctx.checkStores
    refine List.mem_flatMap.mpr ⟨r.name, ?_, ?_⟩
    · unfold Ctx.storeNames
      exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hin, rfl⟩)
    · have hsc : diag .store_invalid_scoped_subscription r.ref.span ∈
          storeScoped ((mkCtx syn st o c).withRef r) r.name := by
        unfold storeScoped
        refine List.mem_filterMap.mpr ⟨r, List.mem_filter.mpr ⟨hin, by simp⟩, ?_⟩
        rcases hl with hl | ⟨b, hb, h1, h2⟩
        · rw [ite_eq_left (show (((mkCtx syn st o c).withRef r).st.site r.ref.span).storeNameLocal =
            true from hl)]
        · split
          · rfl
          · rw [hb]
            dsimp only
            rw [ite_eq_left]
            revert h1 h2
            cases b.scope <;> intro h1 h2 <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2
      unfold Ctx.storeDiags
      dsimp only
      rw [ite_eq_left]
      · exact hsc
      · show (!(storeScoped ((mkCtx syn st o c).withRef r) r.name).isEmpty) = true
        cases h : storeScoped ((mkCtx syn st o c).withRef r) r.name with
        | nil => rw [h] at hsc; cases hsc
        | cons _ _ => rfl
  simp only [Ctx.base, List.mem_append, hcs, true_or, or_true]

/-- `class_scoped` from the syntax trees: the store name of the class expression resolves, from the
    context that contains the class expression, to a declaration inside the trees that is not at the
    top level of the script or of the template expression (for example `C` in
    `function f(C) { return class $C {}; }`). -/
theorem es_class_scoped (hs : ClassNamesCovered gs s) (hsp : ClassSpans gs) {f : FragOcc}
    (hf : f ∈ fragOccs (dSt gs t s) c) {g : Group} (hg : Analysed gs t f.js g) {n : String}
    {sp : Span} {cx : Es.Ctx} (hit : Item.classExpr n sp cx ∈ analyze g.roots)
    (hw : within f.js.span sp = true) (hfr : FreeClassName g f.js.span n cx)
    (hd : n.startsWith "$" = true) (h1 : n ≠ "$") (h2 : n.startsWith "$$" = false)
    (hn : resolve (nameEnv (dSyn gs t) (dSt gs t s) c f) n = none)
    (hsub : isStoreSubscription (dSyn gs t) (dSt gs t s) o c n = true) {d : Decl}
    (hl : resolveIn (decls (analyze g.roots)) cx.chain (dropChars n 1) = some d)
    (hloc : d.scope.tag ≠ .outer) :
    diag .store_invalid_scoped_subscription sp ∈ checkEs gs t s o c := by
  rw [checkEs_eq]
  refine class_scoped ((es_classRefOccs_iff hs _).mpr
    ⟨f, hf, g, hg, n, sp, cx, hit, hw, hfr, hd, hn, rfl⟩) ?_
    (.inl ((es_class_site hsp (analysed_group hg) hit).2.mpr ⟨d, hl, hloc⟩))
  unfold RefOcc.isStoreSub RefOcc.isDollar
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', Option.isNone_iff_eq_none]
  exact ⟨⟨⟨⟨hd, h1⟩, h2⟩, hn⟩, hsub⟩

/-- `class_rune_name` from the syntax trees, without its hypothesis about the parser: a class
    expression with a rune name that is not a store subscription candidate puts the component in
    runes mode and is rejected with `rune_missing_parentheses`, unless the `runes` option is
    false. -/
theorem es_class_rune_name (hs : ClassNamesCovered gs s) (hsp : ClassSpans gs) {r : RefOcc}
    (hr : r ∈ classRefOccs (dSyn gs t) (dSt gs t s) c)
    (hf : r.isFreeRune (dSyn gs t) (dSt gs t s) c = true)
    (he : effectiveRunes (dSyn gs t) o c ≠ some false) :
    ((mkCtx (dSyn gs t) (dSt gs t s) o c).withRef r).mode = .runes ∧
      diag .rune_missing_parentheses r.ref.span ∈ checkEs gs t s o c := by
  obtain ⟨f, _, g, hg, n, sp, cx, hit, _, _, _, _, rfl⟩ := (es_classRefOccs_iff hs r).mp hr
  rw [checkEs_eq]
  exact class_rune_name hr hf he (es_class_site hsp (analysed_group hg) hit).1

/-! ## Type-only imports declare nothing -/

/-- **The contents of the module scope** (sec-scope-tree item 1, scope.import-hoisting,
    ts.erase.static): the declarations at the top level of the module script and the imports of the
    instance script, without the type-only imports of either. -/
theorem module_scope_contents (c : Component) (b : Binding) :
    b ∈ (moduleFrame c).bindings ↔
      (∃ it ∈ itemsOf (moduleScript c), b ∈ itemBindings .module it ∧ b.form ≠ .typeImport) ∨
      (∃ it ∈ itemsOf (instanceScript c), b ∈ itemBindings .module it ∧ b.form = .import_) := by
  have h1 : (b.form != .typeImport) = true ↔ b.form ≠ .typeImport := by cases b.form <;> decide
  have h2 : (b.form == .import_) = true ↔ b.form = .import_ := by cases b.form <;> decide
  simp only [moduleFrame, List.mem_append, List.mem_filter, List.mem_flatMap, h1, h2]
  constructor
  · rintro (⟨⟨it, hit, hb⟩, hf⟩ | ⟨⟨it, hit, hb⟩, hf⟩)
    · exact .inl ⟨it, hit, hb, hf⟩
    · exact .inr ⟨it, hit, hb, hf⟩
  · rintro (⟨it, hit, hb, hf⟩ | ⟨it, hit, hb, hf⟩)
    · exact .inl ⟨⟨it, hit, hb⟩, hf⟩
    · exact .inr ⟨⟨it, hit, hb⟩, hf⟩

/-- **A type-only import declares nothing** (scope.dollar.type-import-exempt with ts.erase.static):
    no binding of the module scope or of the instance scope is declared by a type-only import. -/
theorem type_import_not_declared (st : JsStatic) (c : Component) :
    (∀ b ∈ (moduleFrame c).bindings, b.form ≠ .typeImport) ∧
      ∀ b ∈ (instanceFrame st c).bindings, b.form ≠ .typeImport := by
  constructor
  · intro b hb
    rcases (module_scope_contents c b).mp hb with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
    · exact h
    · rw [h]; decide
  · intro b hb h
    have := (instance_scope_no_import hb).1
    unfold Binding.isImport at this
    rw [h] at this; cases this

theorem resolve_none_of {n : String} : ∀ {env : Env},
    (∀ fr ∈ env, ∀ b ∈ fr.bindings, b.name ≠ n) → resolve env n = none
  | [], _ => rfl
  | fr :: env, h => by
    have h1 : fr.lookup n = none := by
      unfold Frame.lookup
      rw [List.find?_eq_none]
      intro b hb; simpa using h fr List.mem_cons_self b hb
    simp only [resolve, h1]
    exact resolve_none_of fun fr' hf => h fr' (List.mem_cons_of_mem _ hf)

/-- **A reference with the name of a type-only import** (scope.dollar.global-reference with
    ts.erase.static): let the scope chain of the reference `r` end with the module scope, and let
    every declaration with its name be a type-only import: none in the scopes `pre` inside the
    module scope, none in the module script and no import of the instance script other than those.
    Then `r` does not resolve, so with a name `$` or `$$name` it is rejected with
    `global_reference_invalid`, although the import itself is accepted (`es_exempt_accepted`). -/
theorem type_import_reference {syn : JsSyntax} {st : JsStatic} {r : RefOcc}
    (hr : r ∈ refOccs syn st c) (hn : GlobalName r.name) {pre : Env}
    (he : r.occ.env = pre ++ [moduleFrame c])
    (hpre : ∀ fr ∈ pre, ∀ b ∈ fr.bindings, b.name ≠ r.name)
    (hm : ∀ it ∈ itemsOf (moduleScript c), ∀ b ∈ itemBindings .module it, b.name = r.name →
      b.form = .typeImport)
    (hi : ∀ it ∈ itemsOf (instanceScript c), ∀ b ∈ itemBindings .module it, b.form = .import_ →
      b.name ≠ r.name) :
    diag .global_reference_invalid r.ref.span ∈ check syn st o c := by
  refine global_reference_reported hr ?_ hn
  unfold RefOcc.binding
  rw [he]
  refine resolve_none_of fun fr hf b hb hbn => ?_
  rcases List.mem_append.mp hf with hf | hf
  · exact hpre fr hf b hb hbn
  · rw [List.mem_singleton] at hf; subst hf
    rcases (module_scope_contents c b).mp hb with ⟨it, hit, hb, h⟩ | ⟨it, hit, hb, h⟩
    · exact h (hm it hit b hb hbn)
    · exact hi it hit b hb h hbn

end SvelteStatic.Pkg03Scoping02
