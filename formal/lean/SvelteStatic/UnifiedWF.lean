/-
  Annex D.5 (SvelteStatic), row 03: the hypothesis `SpansNameScopes` of UnifiedScopes.lean
  discharged from a well-formedness property of the syntax trees of the oracle
  (sec-annex-d-static-unified, scope.duplicate, sec-scope-tree item 4).

  `TreesWF` says two things about the ECMAScript syntax trees of the groups, which every parse
  of one source text has: distinct name occurrences (identifiers, the names of functions and
  classes, the local names of import specifiers) occupy distinct spans, and the name occurrences of
  a group lie inside the span of the group. It speaks only of the trees, not of scopes, bindings or
  the oracle tables. `walk_declSpans` proves, by structural induction over the walk of the scope
  analysis, that the spans of the declarations of the analysis are a sublist of the name
  occurrences; `spansNameScopes_of_wf` then proves `SpansNameScopes` for every static table, and
  `checkUnified_duplicate_of_analysis` gives `declaration_duplicate` from facts of the analysis
  alone (two lexical declarations of one name in one scope of a fragment, in source order).
  `check-unified` evaluates `treesWF` on every input, so the differential test checks the
  hypothesis on the conformance suite.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-unified).
-/
import SvelteStatic.UnifiedScopes

namespace SvelteStatic.Unified

open SvelteCore SvelteStatic.Es SvelteStatic.Rows
open scoped List

/-! ## Name occurrences of a tree -/

mutual

/-- The spans of the name occurrences of a tree, in the order of the walk of the analysis
    (sec-scope-tree item 4): identifiers, the names of functions and classes and the local names
    of import specifiers (ECMA-262 BindingIdentifier, IdentifierReference). -/
def nameSpans : Es → List Span
  | .ident _ sp => [sp]
  | .leaf _ _ => []
  | .lit _ _ => []
  | .node _ ks _ => nameSpansL ks
  | .call f args _ _ => nameSpans f ++ nameSpansL args
  | .new f args _ => nameSpans f ++ nameSpansL args
  | .member o p _ _ => nameSpans o ++ nameSpansL p
  | .assign _ t v _ => nameSpans t ++ nameSpans v
  | .update t _ => nameSpans t
  | .await a _ => nameSpans a
  | .func _ name params body _ _ => name.map (·.span) ++ nameSpansL params ++ nameSpansL body
  | .cls _ name sup members _ => name.map (·.span) ++ nameSpansL sup ++ nameSpansL members
  | .field _ _ ke v _ => nameSpansL ke ++ nameSpansL v
  | .method _ _ _ ke f _ => nameSpansL ke ++ nameSpans f
  | .staticBlock body _ => nameSpansL body
  | .objectPat ps _ => nameSpansL ps
  | .arrayPat es _ => nameSpansL es
  | .property ke v _ => nameSpansL ke ++ nameSpans v
  | .defaultVal t v _ => nameSpans t ++ nameSpans v
  | .rest a _ => nameSpans a
  | .varDecl _ ds _ => nameSpansL ds
  | .declarator t i _ => nameSpans t ++ nameSpansL i
  | .block body _ => nameSpansL body
  | .forStmt head body _ => nameSpansL head ++ nameSpans body
  | .forInOf _ l r body _ => nameSpans l ++ nameSpans r ++ nameSpans body
  | .catchClause ps body _ => nameSpansL ps ++ nameSpansL body
  | .switchStmt d cs _ => nameSpans d ++ nameSpansL cs
  | .labeled _ body _ => nameSpans body
  | .importDecl _ specs _ _ => specs.map (·.1.span)
  | .exportNamed ls _ => nameSpansL ls

/-- The name occurrences of a list of trees, in order (sec-scope-tree item 4). -/
def nameSpansL : List Es → List Span
  | [] => []
  | e :: es => nameSpans e ++ nameSpansL es

end

/-- The spans of the declarations of a list of items (sec-scope-tree item 4). -/
def declSpans (A : List Item) : List Span := (decls A).map (·.sp)

theorem declSpans_append (A B : List Item) : declSpans (A ++ B) = declSpans A ++ declSpans B := by
  simp [declSpans, decls, List.filterMap_append]

theorem declSpans_nil : declSpans [] = [] := rfl

theorem declSpans_awaitItems (sp : Span) (c : Es.Ctx) : declSpans (awaitItems sp c) = [] := by
  unfold awaitItems
  split
  · split <;> simp [declSpans, decls]
  · simp [declSpans, decls]

theorem declSpans_names {α : Type} (ns : List α) (sp : α → Span) (f : α → List Item)
    (h : ∀ i, declSpans (f i) <+ [sp i]) : declSpans (ns.flatMap f) <+ ns.map sp := by
  induction ns with
  | nil => simp [declSpans, decls]
  | cons i is ih =>
    rw [List.flatMap_cons, declSpans_append, List.map_cons]
    exact (h i).append ih

theorem declSpans_flatMap_nil {α : Type} (l : List α) (f : α → List Item)
    (h : ∀ x, declSpans (f x) = []) (r : List Span) : declSpans (l.flatMap f) <+ r := by
  have : declSpans (l.flatMap f) = [] := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons, declSpans_append, ih, h x]; rfl
  rw [this]; exact List.nil_sublist r

theorem nil_sub (l : List Span) : declSpans [] <+ l := List.nil_sublist l

mutual

/-- **The declarations of the analysis are name occurrences of the tree**
    (sec-scope-tree item 4): the spans of the declarations that the walk records, in order, are a
    sublist of the name occurrences of the tree, for every mode and context. -/
theorem walk_declSpans : ∀ (m : Es.Mode) (c : Es.Ctx) (e : Es), declSpans (walk m c e) <+ nameSpans e
  | m, c, .ident n sp => by
    cases m <;> simp [walk, nameSpans, declSpans, decls]
  | m, c, .leaf _ _ => by cases m <;> simp [walk, nameSpans, declSpans, decls]
  | m, c, .lit _ _ => by cases m <;> simp [walk, nameSpans, declSpans, decls]
  | m, c, .node _ ks _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact walkList_declSpans _ _ ks
  | m, c, .call callee args _ _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walk_declSpans _ _ callee).append (walkList_declSpans _ _ args)
  | m, c, .new callee args sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append, declSpans_append]
        have h0 : declSpans (if isClassExpr callee = true then [Item.newClass sp c] else []) = [] := by
          split <;> simp [declSpans, decls]
        rw [h0, List.nil_append]
        exact (walk_declSpans _ _ callee).append (walkList_declSpans _ _ args)
  | m, c, .member o p _ _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walk_declSpans _ _ o).append (walkList_declSpans _ _ p)
  | m, c, .assign op t v _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        refine List.Sublist.append ?_ (walk_declSpans _ _ v)
        split
        · exact walk_declSpans _ _ t
        · exact walk_declSpans _ _ t
  | m, c, .update t _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact walk_declSpans _ _ t
  | m, c, .await a sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append, declSpans_awaitItems, List.nil_append]
        exact walk_declSpans _ _ a
  | m, c, .func k name params body exprBody sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append, declSpans_append]
        refine List.Sublist.append (List.Sublist.append ?_ (walkList_declSpans _ _ params))
          (walkList_declSpans _ _ body)
        apply declSpans_names
        intro i
        split
        · simp [declSpans, decls]
        · split <;> simp [declSpans, decls]
  | m, c, .cls decl name sup members sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append, declSpans_append, declSpans_append]
        have h0 : declSpans [Item.classNode decl members sp c] = [] := by simp [declSpans, decls]
        rw [h0, List.append_nil]
        refine List.Sublist.append (List.Sublist.append ?_ (walkList_declSpans _ _ sup))
          (walkList_declSpans _ _ members)
        apply declSpans_names
        intro i
        split <;> simp [declSpans, decls]
  | m, c, .field _ _ ke v _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walkList_declSpans _ _ ke).append (walkList_declSpans _ _ v)
  | m, c, .method _ _ _ ke f _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walkList_declSpans _ _ ke).append (walk_declSpans _ _ f)
  | m, c, .staticBlock body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact walkList_declSpans _ _ body
  | m, c, .objectPat ps _ => by
    simp only [walk, nameSpans]
    split <;> exact walkList_declSpans _ _ ps
  | m, c, .arrayPat es _ => by
    simp only [walk, nameSpans]
    split <;> exact walkList_declSpans _ _ es
  | m, c, .property ke v _ => by
    simp only [walk, nameSpans]
    rw [declSpans_append]
    exact (walkList_declSpans _ _ ke).append (walk_declSpans _ _ v)
  | m, c, .defaultVal t v _ => by
    cases m with
    | decl f i =>
      simp only [walk, nameSpans]
      rw [declSpans_append]
      exact (walk_declSpans _ _ t).append (walk_declSpans _ _ v)
    | _ =>
      simp only [walk, nameSpans]
      rw [declSpans_append]
      exact (walk_declSpans _ _ t).append (walk_declSpans _ _ v)
  | m, c, .rest a _ => by
    simp only [walk, nameSpans]
    exact walk_declSpans _ _ a
  | m, c, .varDecl k ds _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact walkDecls_declSpans k c ds
  | m, c, .declarator t i _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walk_declSpans _ _ t).append (walkList_declSpans _ _ i)
  | m, c, .block body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact walkList_declSpans _ _ body
  | m, c, .forStmt head body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walkList_declSpans _ _ head).append (walk_declSpans _ _ body)
  | m, c, .forInOf isAwait l r body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append, declSpans_append, declSpans_append]
        have h0 : declSpans (if isAwait = true then [Item.await sp c true] else []) = [] := by
          split <;> simp [declSpans, decls]
        rw [h0, List.nil_append]
        exact ((walk_declSpans _ _ l).append (walk_declSpans _ _ r)).append
          (walk_declSpans _ _ body)
  | m, c, .catchClause ps body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walkList_declSpans _ _ ps).append (walkList_declSpans _ _ body)
  | m, c, .switchStmt d cs sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        exact (walk_declSpans _ _ d).append (walkList_declSpans _ _ cs)
  | m, c, .labeled dollar body sp => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | rw [declSpans_append]
        have h0 : declSpans (if dollar = true then [Item.label sp] else []) = [] := by
          split <;> simp [declSpans, decls]
        rw [h0, List.nil_append]
        exact walk_declSpans _ _ body
  | m, c, .importDecl _ specs _ _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | have h0 : declSpans (specs.map (fun (i, t) =>
            Item.decl i.name i.span (if t then .typeImport else .import_) c [])) =
            specs.map (·.1.span) := by
          induction specs with
          | nil => rfl
          | cons x xs ih =>
            simp only [declSpans, decls, List.map_cons, List.filterMap_cons] at ih ⊢
            rw [ih]
        rw [h0]
        exact List.Sublist.refl _
  | m, c, .exportNamed ls _ => by
    cases m <;> simp only [walk, nameSpans] <;> first
      | exact nil_sub _
      | exact declSpans_flatMap_nil _ _ (fun x => by split <;> simp [declSpans, decls]) _

/-- `walk_declSpans` for a list of trees. -/
theorem walkList_declSpans : ∀ (m : Es.Mode) (c : Es.Ctx) (es : List Es),
    declSpans (walkList m c es) <+ nameSpansL es
  | _, _, [] => by simp [walkList, nameSpansL, declSpans, decls]
  | m, c, e :: es => by
    simp only [walkList, nameSpansL]
    rw [declSpans_append]
    exact (walk_declSpans m c e).append (walkList_declSpans m c es)

/-- `walk_declSpans` for the declarators of a variable declaration. -/
theorem walkDecls_declSpans : ∀ (k : VarKind) (c : Es.Ctx) (ds : List Es),
    declSpans (walkDecls k c ds) <+ nameSpansL ds
  | _, _, [] => by simp [walkDecls, nameSpansL, declSpans, decls]
  | k, c, e :: ds => by
    cases e with
    | declarator t i _ =>
      simp only [walkDecls, nameSpansL, nameSpans]
      rw [declSpans_append, declSpans_append]
      exact ((walk_declSpans _ c t).append (walkList_declSpans .expr c i)).append
        (walkDecls_declSpans k c ds)
    | _ =>
      simp only [walkDecls, nameSpansL]
      rw [declSpans_append]
      exact (walk_declSpans .expr c _).append (walkDecls_declSpans k c ds)

end

/-- The declarations of the analysis of a group are name occurrences of its trees. -/
theorem analyze_declSpans (roots : List Es) : declSpans (analyze roots) <+ nameSpansL roots :=
  walkList_declSpans .expr Es.Ctx.root roots

/-! ## The well-formedness of the trees -/

/-- **The well-formedness of the syntax trees of the groups** (sec-annex-d-static-unified): the
    name occurrences of all the trees have pairwise distinct spans (a token of the source text is
    one occurrence), and the name occurrences of a group lie inside the span of the group. A
    property of the trees that the ECMAScript parser gives, not of scopes or oracle tables. -/
def TreesWF (gs : List Group) : Prop :=
  (gs.flatMap (fun g => nameSpansL g.roots)).Nodup ∧
    ∀ g ∈ gs, ∀ sp ∈ nameSpansL g.roots, within g.span sp = true

instance (gs : List Group) : Decidable (TreesWF gs) := by
  unfold TreesWF; infer_instance

/-- `TreesWF` as evaluated by `check-unified` (sec-annex-d-static-unified). -/
def treesWF (gs : List Group) : Bool := decide (TreesWF gs)

-- the same identifier occurrence in two groups is not well-formed; distinct ones inside their
-- groups are (sec-annex-d-static-unified)
#guard treesWF [⟨[.ident "a" ⟨0, 1⟩], ⟨0, 1⟩⟩, ⟨[.ident "a" ⟨0, 1⟩], ⟨0, 1⟩⟩] = false
#guard treesWF [⟨[.ident "a" ⟨0, 1⟩], ⟨0, 1⟩⟩, ⟨[.ident "a" ⟨2, 3⟩], ⟨2, 3⟩⟩] = true
#guard treesWF [⟨[.ident "a" ⟨5, 6⟩], ⟨0, 1⟩⟩] = false

theorem nodup_map_inj {α β : Type} (f : α → β) :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, ha, hb, hab => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · subst ha'
      exact absurd (List.mem_map.mpr ⟨b, hb', hab.symm⟩) h.1
    · subst hb'
      exact absurd (List.mem_map.mpr ⟨a, ha', hab⟩) h.1
    · exact nodup_map_inj f h.2 ha' hb' hab

theorem nodup_flatMap_part {α β : Type} (F : α → List β) :
    ∀ (l : List α) (i : Nat) (hi : i < l.length), (l.flatMap F).Nodup → (F l[i]).Nodup
  | [], _, hi, _ => absurd hi (by simp)
  | x :: l, i, hi, h => by
    rw [List.flatMap_cons, List.nodup_append] at h
    cases i with
    | zero => exact h.1
    | succ i => exact nodup_flatMap_part F l i (by simpa using hi) h.2.1

theorem nodup_flatMap_disj {α β : Type} (F : α → List β) :
    ∀ (l : List α) (i j : Nat) (hi : i < l.length) (hj : j < l.length), i ≠ j →
      (l.flatMap F).Nodup → ∀ x, x ∈ F l[i] → x ∈ F l[j] → False
  | [], _, _, hi, _, _, _, _, _, _ => absurd hi (by simp)
  | y :: l, i, j, hi, hj, hij, h, x, hxi, hxj => by
    rw [List.flatMap_cons, List.nodup_append] at h
    cases i with
    | zero =>
      cases j with
      | zero => exact hij rfl
      | succ j =>
        have hm : x ∈ l.flatMap F := List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hxj⟩
        exact h.2.2 x hxi x hm rfl
    | succ i =>
      cases j with
      | zero =>
        have hm : x ∈ l.flatMap F := List.mem_flatMap.mpr ⟨_, List.getElem_mem _, hxi⟩
        exact h.2.2 x hxj x hm rfl
      | succ j =>
        exact nodup_flatMap_disj F l i j (by simpa using hi) (by simpa using hj)
          (fun e => hij (by rw [e])) h.2.1 x hxi hxj

theorem decl_mem_nameSpans {roots : List Es} {d : Decl} (h : d ∈ decls (analyze roots)) :
    d.sp ∈ nameSpansL roots :=
  (analyze_declSpans roots).subset (List.mem_map_of_mem h)

/-- **`SpansNameScopes` holds for well-formed trees** (scope.duplicate, sec-scope-tree item 4):
    for the analysis of groups whose trees are well-formed, two declarations with the same span
    are in the same group and the same scope (they are one declaration), and no entry of any
    static table that is outside the groups has the span of a declaration. -/
theorem spansNameScopes_of_wf (gs : List Group) (s : StaticTable) (h : TreesWF gs) :
    SpansNameScopes (analysed gs) s := by
  have hlen : (analysed gs).length = gs.length := by simp [analysed]
  have hget : ∀ k (hk : k < (analysed gs).length),
      (analysed gs)[k] = (gs[k]'(hlen ▸ hk), analyze (gs[k]'(hlen ▸ hk)).roots) := by
    intro k hk; simp [analysed]
  constructor
  · intro k k' hk hk' d d' hd hd' hs
    rw [hget k hk] at hd
    rw [hget k' hk'] at hd'
    have m1 := decl_mem_nameSpans hd
    have m2 := decl_mem_nameSpans hd'
    by_cases hkk : k = k'
    · subst hkk
      refine ⟨rfl, ?_⟩
      have hnd := nodup_flatMap_part (fun g => nameSpansL g.roots) gs k (hlen ▸ hk) h.1
      have hnd' : (declSpans (analyze (gs[k]'(hlen ▸ hk)).roots)).Nodup :=
        (analyze_declSpans _).nodup hnd
      rw [nodup_map_inj (fun d : Decl => d.sp) (by simpa [declSpans] using hnd') hd hd' hs]
    · exfalso
      rw [hs] at m1
      exact nodup_flatMap_disj (fun g => nameSpansL g.roots) gs k k' (hlen ▸ hk) (hlen ▸ hk')
        hkk h.1 d'.sp m1 m2
  · intro e _ hno k hk d hd hs
    rw [hget k hk] at hd
    have hw := h.2 _ (List.getElem_mem _) d.sp (decl_mem_nameSpans hd)
    have hsome : (groupFor (analysed gs) e.span).isSome = true := by
      unfold groupFor
      rw [List.find?_isSome]
      refine ⟨(analysed gs)[k], List.getElem_mem _, ?_⟩
      rw [hget k hk, hs]
      simp [covers, hw]
    rw [hsome] at hno
    cases hno

/-! ## `declaration_duplicate` from the analysis -/

/-- **`declaration_duplicate` in the unified check, under the well-formedness of the trees**
    (scope.duplicate): `checkUnified_duplicate` with `SpansNameScopes` discharged by
    `spansNameScopes_of_wf`. -/
theorem checkUnified_duplicate_wf (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
    (hwf : TreesWF (toGroups u.groups))
    {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hr : (f.role == .pattern) = false) {l₁ l₂ : List JsBinding} {a b : JsBinding}
    (hl : ((uSyn u.groups u.syntax).declarations f.js).filter
      (fun b => b.depth > 0 && b.form != .var_) = l₁ ++ b :: l₂)
    (ha : a ∈ l₁) (hn : a.name = b.name) {k : Nat} (hk : k < (analysed (toGroups u.groups)).length)
    {d₁ d₂ : Decl} (h₁ : d₁ ∈ decls (analysed (toGroups u.groups))[k].2)
    (h₂ : d₂ ∈ decls (analysed (toGroups u.groups))[k].2) (hs₁ : d₁.sp = a.span)
    (hs₂ : d₂.sp = b.span) (hsc : d₁.scope = d₂.scope) :
    UDiag.ofBase (diag .declaration_duplicate b.span) ∈ checkUnified u c :=
  checkUnified_duplicate u c hcr (spansNameScopes_of_wf _ u.static hwf) hf hr hl ha hn hk h₁ h₂
    hs₁ hs₂ hsc

/-- The binding of the oracle that `fragDeclarations` gives for a declaration of the analysis in
    the fragment `f` (sec-scope-tree item 4, sec-functiondepth). -/
def jsBindingOf (f : Span) (d : Decl) : JsBinding := ⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩

/-- **`declaration_duplicate` from facts of the scope analysis** (scope.duplicate): in a fragment
    `f` of the component (not a pattern) that a group of well-formed trees covers, two
    declarations `d₁` before `d₂` (in the source order of the analysis), both inside `f`, of the
    same name, in the same scope of the analysis, neither by `var`, both inside a function body of
    `f` (FunctionDepth relative to `f` above 0), give `declaration_duplicate` at `d₂`. No hypothesis
    is an answer of the oracle tables about declarations or scopes. -/
theorem checkUnified_duplicate_of_analysis (u : UInput) (c : Component)
    (hcr : (XCtx.mk (u.ctx c) u.codes u.compileOptions).isCustomRenderer = false)
    (hwf : TreesWF (toGroups u.groups))
    {f : FragOcc} (hf : f ∈ fragOccs (uSt u.groups u.syntax u.static) c)
    (hr : (f.role == .pattern) = false) {e : FragmentEntry} {g : Group} {A : List Item}
    (he : u.syntax.fragment? f.js = some e)
    (hg : groupFor (analysed (toGroups u.groups)) e.span = some (g, A))
    {L₁ L₂ : List Decl} {d₁ d₂ : Decl} (hA : decls A = L₁ ++ d₂ :: L₂) (h₁ : d₁ ∈ L₁)
    (hin₁ : within f.js.span d₁.sp = true) (hin₂ : within f.js.span d₂.sp = true)
    (hn : d₁.name = d₂.name) (hsc : d₁.scope = d₂.scope)
    (hv₁ : d₁.form ≠ .var_) (hv₂ : d₂.form ≠ .var_)
    (hp₁ : 0 < declDepthIn f.js.span d₁.ctx) (hp₂ : 0 < declDepthIn f.js.span d₂.ctx) :
    UDiag.ofBase (diag .declaration_duplicate d₂.sp) ∈ checkUnified u c := by
  have hdecl : (uSyn u.groups u.syntax).declarations f.js = fragDeclarations A f.js.span :=
    derived_declarations he hg
  have hP : ∀ d : Decl, d.form ≠ .var_ → 0 < declDepthIn f.js.span d.ctx →
      (fun b : JsBinding => b.depth > 0 && b.form != .var_) (jsBindingOf f.js.span d) = true := by
    intro d hv hp
    have hv' : (d.form != .var_) = true := by revert hv; cases d.form <;> decide
    simp only [jsBindingOf, Bool.and_eq_true]
    exact ⟨decide_eq_true hp, hv'⟩
  have hfd : fragDeclarations A f.js.span =
      ((decls A).filter (fun d => within f.js.span d.sp)).map (jsBindingOf f.js.span) := rfl
  have hsplit : (fragDeclarations A f.js.span).filter (fun b => b.depth > 0 && b.form != .var_) =
      ((L₁.filter (fun d => within f.js.span d.sp)).map (jsBindingOf f.js.span)).filter
          (fun b => b.depth > 0 && b.form != .var_) ++
        jsBindingOf f.js.span d₂ :: ((L₂.filter (fun d => within f.js.span d.sp)).map
          (jsBindingOf f.js.span)).filter (fun b => b.depth > 0 && b.form != .var_) := by
    rw [hfd, hA, List.filter_append, List.filter_cons_of_pos (p := fun d : Decl => within f.js.span d.sp) (a := d₂) hin₂, List.map_append, List.map_cons,
      List.filter_append, List.filter_cons_of_pos (a := jsBindingOf f.js.span d₂) (hP d₂ hv₂ hp₂)]
  have ha : jsBindingOf f.js.span d₁ ∈ ((L₁.filter (fun d => within f.js.span d.sp)).map
      (jsBindingOf f.js.span)).filter (fun b => b.depth > 0 && b.form != .var_) :=
    List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d₁, List.mem_filter.mpr ⟨h₁, hin₁⟩, rfl⟩,
      hP d₁ hv₁ hp₁⟩
  obtain ⟨k, hk, hkA⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hg)
  have hm : ∀ d ∈ decls A, d ∈ decls (analysed (toGroups u.groups))[k].2 := by
    intro d hd; rw [hkA]; exact hd
  have hd₁ : d₁ ∈ decls A := by rw [hA]; exact List.mem_append_left _ h₁
  have hd₂ : d₂ ∈ decls A := by rw [hA]; exact List.mem_append_right _ (List.mem_cons_self ..)
  exact checkUnified_duplicate_wf u c hcr hwf hf hr (l₂ := _) (b := jsBindingOf f.js.span d₂)
    (by rw [hdecl]; exact hsplit) ha hn hk
    (hm _ hd₁) (hm _ hd₂) rfl rfl hsc

end SvelteStatic.Unified
