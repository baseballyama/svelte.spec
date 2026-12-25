/-
  Annex D.5 (SvelteStatic), package 03-scoping-01: which occurrences of the scope analysis of
  the scripts and expressions (`Es.walk`) are inside the class scope of a named class expression
  (sec-scope-tree item 6, scope.class-expression).

  `walk_class` is proved by induction on the analysis: when the class scope of a class expression
  is in the scope chain of an occurrence, the occurrence comes from the heritage or the body of
  that class expression (or is the declaration of its name), and the name of a class expression
  is declared only in its own class scope.
-/
import SvelteStatic.EsTheorems
import SvelteStatic.UnifiedTree

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The context of the heritage and of the body of a named class expression with the span `s` that
    is in the context `c` (sec-scope-tree item 6: the class scope, whose child is the scope of the
    class body). -/
def classCtx (c : Es.Ctx) (s : Span) : Es.Ctx := (c.push ⟨s, .classScope⟩).push ⟨s, .classBody⟩

/-- The occurrence `it` comes from the heritage or the body of the class expression with the
    heritage `sup`, the members `ms` and the span `s`, in some context. -/
def FromClass (sup ms : List Es) (s : Span) (it : Item) : Prop :=
  ∃ c, it ∈ walkList .expr (classCtx c s) (sup ++ ms)

/-- What `walk_class` states of an occurrence `it` of the walk `L` of the node `e` from the context
    `c` (scope.class-expression): a class scope of its chain that is not one of `c` is that of a
    class expression of `e` to whose heritage or body `it` belongs, and whose names `L` declares in
    that scope; and the name of a class expression is declared only in its own class scope. -/
def Cl (L : List Item) (c : Es.Ctx) (e : Es) (it : Item) : Prop :=
  (∀ s c', it.ctx? = some c' → ⟨s, .classScope⟩ ∈ c'.chain → ⟨s, .classScope⟩ ∈ c.chain ∨
    ∃ i is sup ms, Sub (.cls false (i :: is) sup ms s) e ∧
      (∀ j ∈ i :: is, ∃ c'' : Es.Ctx,
        Item.decl j.name j.span .className (c''.push ⟨s, .classScope⟩) [] ∈ L) ∧
      (FromClass sup ms s it ∨
        ∃ j ∈ i :: is, ∃ c'' : Es.Ctx, it = .decl j.name j.span .className c'' [])) ∧
  (∀ n sp c' i, it = .decl n sp .className c' i →
    ∃ j js sup ms s, ∃ c'' : Es.Ctx, Sub (.cls false (j :: js) sup ms s) e ∧ ⟨n, sp⟩ ∈ j :: js ∧
      c' = c''.push ⟨s, .classScope⟩)

/-- The modes in which patterns are walked: never as the name of a class expression. -/
def NotName : Es.Mode → Prop
  | .decl .className _ => False
  | _ => True

theorem notName_base {m : Es.Mode} (h : NotName m) : NotName m.base := by
  cases m <;> first | trivial | exact h

/-- The class scopes of `c2` are class scopes of `c`. -/
def SameClasses (c c2 : Es.Ctx) : Prop :=
  ∀ s, (⟨s, .classScope⟩ : ScopeId) ∈ c2.chain → (⟨s, .classScope⟩ : ScopeId) ∈ c.chain

theorem same_refl (c : Es.Ctx) : SameClasses c c := fun _ h => h

theorem same_push {c c2 : Es.Ctx} (h : SameClasses c c2) (s : ScopeId) (ht : s.tag ≠ .classScope) :
    SameClasses c (c2.push s) := by
  intro x hx
  rcases List.mem_cons.mp hx with hx | hx
  · rw [← hx] at ht; exact absurd rfl ht
  · exact h x hx

theorem same_label (c : Es.Ctx) (d : Bool) (sp : Span) : SameClasses c (c.label d sp) := by
  unfold Es.Ctx.label
  split
  · exact same_push (same_refl c) _ (by simp)
  · exact same_refl c

theorem same_enter {c c2 : Es.Ctx} (h : SameClasses c c2) (s : ScopeId) (a e : Bool)
    (ht : s.tag ≠ .classScope) : SameClasses c (c2.enter s a e) := same_push h s ht

theorem cl_mono {L L' : List Item} (hL : ∀ x ∈ L, x ∈ L') {c : Es.Ctx} {e : Es} {it : Item}
    (h : Cl L c e it) : Cl L' c e it := by
  refine ⟨fun s c' hc hm => ?_, h.2⟩
  rcases h.1 s c' hc hm with h | ⟨i, is, sup, ms, hsub, hd, h⟩
  · exact .inl h
  · exact .inr ⟨i, is, sup, ms, hsub, fun j hj => (hd j hj).imp fun _ h => hL _ h, h⟩

theorem cl_lift1 {c c2 : Es.Ctx} {e e' : Es} {L : List Item} {it : Item} (hs : SameClasses c c2)
    (he : e' ∈ children e) (h : Cl L c2 e' it) : Cl L c e it := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun s c' hc hm => ?_, fun n sp c' i hi => ?_⟩
  · rcases h1 s c' hc hm with h | ⟨i, is, sup, ms, hsub, h⟩
    · exact .inl (hs s h)
    · exact .inr ⟨i, is, sup, ms, .child he hsub, h⟩
  · obtain ⟨j, js, sup, ms, s, c'', hsub, h⟩ := h2 n sp c' i hi
    exact ⟨j, js, sup, ms, s, c'', .child he hsub, h⟩


theorem cl_lift {c c2 : Es.Ctx} {e e' : Es} {l : List Item} (hs : SameClasses c c2)
    (he : e' ∈ children e) (h : ∀ it ∈ l, Cl l c2 e' it) : ∀ it ∈ l, Cl l c e it :=
  fun it hit => cl_lift1 hs he (h it hit)

theorem cl_lifts {c c2 : Es.Ctx} {e : Es} {es : List Es} {l : List Item} (hs : SameClasses c c2)
    (he : ∀ x ∈ es, x ∈ children e) (h : ∀ it ∈ l, ∃ x ∈ es, Cl l c2 x it) :
    ∀ it ∈ l, Cl l c e it := by
  intro it hit
  obtain ⟨x, hx, hc⟩ := h it hit
  exact cl_lift1 hs (he x hx) hc

theorem cl_append_in {L : List Item} {c : Es.Ctx} {e : Es} {l₁ l₂ : List Item}
    (h₁ : ∀ it ∈ l₁, Cl L c e it) (h₂ : ∀ it ∈ l₂, Cl L c e it) : ∀ it ∈ l₁ ++ l₂, Cl L c e it := by
  intro it h
  rcases List.mem_append.mp h with h | h
  · exact h₁ it h
  · exact h₂ it h

theorem cl_append {c : Es.Ctx} {e : Es} {l₁ l₂ : List Item} (h₁ : ∀ it ∈ l₁, Cl l₁ c e it)
    (h₂ : ∀ it ∈ l₂, Cl l₂ c e it) : ∀ it ∈ l₁ ++ l₂, Cl (l₁ ++ l₂) c e it :=
  cl_append_in (fun it h => cl_mono (fun _ hx => List.mem_append_left _ hx) (h₁ it h))
    (fun it h => cl_mono (fun _ hx => List.mem_append_right _ hx) (h₂ it h))

theorem cl_nil {c : Es.Ctx} {e : Es} : ∀ it ∈ ([] : List Item), Cl [] c e it := by simp

/-- An occurrence whose class scopes are those of `c` and that is not the name of a class
    expression. -/
theorem cl_here {L : List Item} {c : Es.Ctx} {e : Es} {it : Item}
    (h1 : ∀ c', it.ctx? = some c' → SameClasses c c')
    (h2 : ∀ n sp c' i, it ≠ .decl n sp .className c' i) : Cl L c e it :=
  ⟨fun s c' hc hm => .inl (h1 c' hc s hm), fun n sp c' i h => absurd h (h2 n sp c' i)⟩

theorem cl_single {L : List Item} {c : Es.Ctx} {e : Es} {it : Item} (h1 : it.ctx? = some c ∨ it.ctx? = none)
    (h2 : ∀ n sp c' i, it ≠ .decl n sp .className c' i) : ∀ x ∈ [it], Cl L c e x := by
  intro x hx
  rw [List.mem_singleton] at hx; subst hx
  refine cl_here (fun c' hc => ?_) h2
  rcases h1 with h1 | h1 <;> rw [h1] at hc <;> cases hc
  exact same_refl _

theorem walkList_append (m : Es.Mode) (c : Es.Ctx) (a b : List Es) :
    walkList m c (a ++ b) = walkList m c a ++ walkList m c b := by
  induction a with
  | nil => simp [walkList]
  | cons x a ih => simp [walkList, ih]

theorem cl_await {L : List Item} {c : Es.Ctx} {e : Es} {sp : Span} :
    ∀ it ∈ awaitItems sp c, Cl L c e it := by
  intro it h
  simp only [awaitItems, List.mem_cons] at h
  rcases h with h | h
  · subst h
    exact cl_single (.inl rfl) (by intros; simp) _ List.mem_cons_self
  · split at h
    · split at h
      · rw [List.mem_singleton] at h; subst h
        exact cl_single (.inr rfl) (by intros; simp) _ List.mem_cons_self
      · cases h
    · cases h

mutual

/-- Every occurrence of the analysis of a node satisfies `Cl` (scope.class-expression). -/
theorem walk_class : ∀ (m : Es.Mode) (c : Es.Ctx) (e : Es), NotName m →
    ∀ it ∈ walk m c e, Cl (walk m c e) c e it
  | m, c, .ident n sp, hm => by
    cases m with
    | decl f i =>
      simp only [walk]
      refine cl_single (.inl rfl) ?_
      intro n' sp' c' i' h
      cases h; exact hm
    | _ => simp only [walk]; exact cl_single (.inl rfl) (by intros; simp)
  | m, c, .leaf _ _, _ => by cases m <;> simp [walk]
  | m, c, .lit _ _, _ => by cases m <;> simp [walk]
  | m, c, .node _ ks _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_lifts (same_refl _) (by simp [children]) (walkList_class .expr c ks trivial)
  | m, c, .call callee args _ _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | refine cl_append (cl_lift (same_refl _) (by simp [children])
          (walk_class .expr c callee trivial)) ?_
        split
        · exact cl_lifts (c2 := c.tracked callee) (same_refl _)
            (by intro x hx; simp [children, hx]) (walkList_class .expr _ args trivial)
        · exact cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
            (walkList_class .expr c args trivial)
  | m, c, .new callee args sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | refine cl_append (cl_append ?_ (cl_lift (same_refl _) (by simp [children])
          (walk_class .expr c callee trivial))) (cl_lifts (same_refl _)
          (by intro x hx; simp [children, hx]) (walkList_class .expr c args trivial))
        split
        · exact cl_single (.inl rfl) (by intros; simp)
        · exact cl_nil
  | m, c, .member obj p _ _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lift (same_refl _) (by simp [children]) (walk_class _ c obj trivial))
          (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
            (walkList_class .expr c p trivial))
  | m, c, .assign op t v _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | refine cl_append ?_ (cl_lift (same_refl _) (by simp [children])
          (walk_class .expr c v trivial))
        split
        · exact cl_lift (same_refl _) (by simp [children]) (walk_class _ c t trivial)
        · exact cl_lift (same_refl _) (by simp [children]) (walk_class _ c t trivial)
  | m, c, .update t _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_lift (same_refl _) (by simp [children]) (walk_class _ c t trivial)
  | m, c, .await a sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append cl_await
          (cl_lift (same_refl _) (by simp [children]) (walk_class .expr c a trivial))
  | m, c, .func k name params body exprBody sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | have hs1 : SameClasses c (if (k == .expression && !name.isEmpty) = true then
            c.push ⟨sp, .fnName⟩ else c) := by
          split
          · exact same_push (same_refl _) _ (by simp)
          · exact same_refl _
        have hs2 : SameClasses c (((if (k == .expression && !name.isEmpty) = true then
            c.push ⟨sp, .fnName⟩ else c).enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩) :=
          same_push hs1 _ (by simp)
        refine cl_append (cl_append ?_ ?_) ?_
        · intro it h
          obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
          split at h
          · rw [List.mem_singleton] at h; subst h
            exact cl_here (fun c' hc => by cases hc; exact same_refl _) (by intros; simp)
          · split at h
            · rw [List.mem_singleton] at h; subst h
              exact cl_here (fun c' hc => by cases hc; exact same_push (same_refl _) _ (by simp))
                (by intros; simp)
            · cases h
        · exact cl_lifts hs2 (by intro x hx; simp [children, hx])
            (walkList_class _ _ params trivial)
        · exact cl_lifts (same_enter hs2 _ _ _ (by simp)) (by intro x hx; simp [children, hx])
            (walkList_class .expr _ body trivial)
  | m, c, .cls decl name sup members sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | cases decl with
        | true =>
          simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hs2 : SameClasses c (c.push ⟨sp, .classBody⟩) :=
            same_push (same_refl _) _ (by simp)
          refine cl_append (cl_append (cl_append ?_ ?_) ?_) ?_
          · intro it h
            obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
            rw [List.mem_singleton] at h; subst h
            exact cl_here (fun c' hc => by cases hc; exact same_refl _) (by intros; simp)
          · exact cl_single (.inl rfl) (by intros; simp)
          · exact cl_lifts hs2 (by intro x hx; simp [children, hx])
              (walkList_class .expr _ sup trivial)
          · exact cl_lifts hs2 (by intro x hx; simp [children, hx])
              (walkList_class .expr _ members trivial)
        | false =>
          cases name with
          | nil =>
            simp only [List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, List.flatMap_nil, List.nil_append]
            have hs2 : SameClasses c (c.push ⟨sp, .classBody⟩) :=
              same_push (same_refl _) _ (by simp)
            refine cl_append (cl_append ?_ ?_) ?_
            · exact cl_single (.inl rfl) (by intros; simp)
            · exact cl_lifts hs2 (by intro x hx; simp [children, hx])
                (walkList_class .expr _ sup trivial)
            · exact cl_lifts hs2 (by intro x hx; simp [children, hx])
                (walkList_class .expr _ members trivial)
          | cons j js =>
            simp only [Bool.not_false, List.isEmpty_cons, Bool.true_and, ↓reduceIte,
              Bool.false_eq_true]
            generalize hL : List.flatMap (fun i => [Item.classExpr i.name i.span c,
              Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) (j :: js) ++
              [Item.classNode false members sp c] ++
              walkList .expr ((c.push ⟨sp, .classScope⟩).push ⟨sp, .classBody⟩) sup ++
              walkList .expr ((c.push ⟨sp, .classScope⟩).push ⟨sp, .classBody⟩) members = L
            have hdecl : ∀ i ∈ j :: js, ∃ c'' : Es.Ctx,
                Item.decl i.name i.span .className (c''.push ⟨sp, .classScope⟩) [] ∈ L := by
              intro i hi
              refine ⟨c, ?_⟩
              rw [← hL]
              refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_))
              exact List.mem_flatMap.mpr ⟨i, hi, by simp⟩
            have hin : ∀ (es : List Es), (∀ x ∈ es, x ∈ sup ++ members) →
                (∀ it ∈ walkList .expr (classCtx c sp) es,
                  it ∈ walkList .expr (classCtx c sp) (sup ++ members) ∧ it ∈ L) →
                (∀ it ∈ walkList .expr (classCtx c sp) es,
                  ∃ x ∈ es, Cl (walkList .expr (classCtx c sp) es) (classCtx c sp) x it) →
                ∀ it ∈ walkList .expr (classCtx c sp) es,
                  Cl L c (.cls false (j :: js) sup members sp) it := by
              intro es hes hsub hcl it hit
              obtain ⟨x, hx, h⟩ := hcl it hit
              obtain ⟨h1, h2⟩ := cl_mono (fun _ hx => (hsub _ hx).2) h
              refine ⟨fun s c' hc hm => ?_, fun n sp' c' i hi => ?_⟩
              · rcases h1 s c' hc hm with h | ⟨i, is, sup', ms', hs, hd, h⟩
                · simp only [classCtx, Es.Ctx.push, List.mem_cons] at h
                  rcases h with h | h | h
                  · cases h
                  · cases h
                    exact .inr ⟨j, js, sup, members, .refl _, hdecl, .inl ⟨c, (hsub it hit).1⟩⟩
                  · exact .inl h
                · exact .inr ⟨i, is, sup', ms',
                    .child (by simpa [children] using hes x hx) hs, hd, h⟩
              · obtain ⟨j', js', sup', ms', s, c'', hs, h⟩ := h2 n sp' c' i hi
                exact ⟨j', js', sup', ms', s, c'', .child (by simpa [children] using hes x hx) hs, h⟩
            have hgoal : ∀ it ∈ List.flatMap (fun i => [Item.classExpr i.name i.span c,
              Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) (j :: js) ++
              [Item.classNode false members sp c] ++
              walkList .expr ((c.push ⟨sp, .classScope⟩).push ⟨sp, .classBody⟩) sup ++
              walkList .expr ((c.push ⟨sp, .classScope⟩).push ⟨sp, .classBody⟩) members,
              Cl L c (.cls false (j :: js) sup members sp) it := by
              refine cl_append_in (cl_append_in (cl_append_in ?_ ?_) ?_) ?_
              · intro it h
                obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with h | h
                · subst h
                  exact cl_here (fun c' hc => by cases hc; exact same_refl _) (by intros; simp)
                · subst h
                  refine ⟨fun s c' hc hm => ?_, fun n sp' c' i' hi' => ?_⟩
                  · cases hc
                    rcases List.mem_cons.mp hm with hm | hm
                    · cases hm
                      exact .inr ⟨j, js, sup, members, .refl _, hdecl, .inr ⟨i, hi, _, rfl⟩⟩
                    · exact .inl hm
                  · cases hi'
                    exact ⟨j, js, sup, members, sp, c, .refl _, hi, rfl⟩
              · exact cl_single (.inl rfl) (by intros; simp)
              · exact hin sup (by intro x hx; simp [hx])
                  (by intro it h; rw [walkList_append]
                      exact ⟨List.mem_append_left _ h, by
                        rw [← hL]; exact List.mem_append_left _ (List.mem_append_right _ h)⟩)
                  (walkList_class .expr _ sup trivial)
              · exact hin members (by intro x hx; simp [hx])
                  (by intro it h; rw [walkList_append]
                      exact ⟨List.mem_append_right _ h, by
                        rw [← hL]; exact List.mem_append_right _ h⟩)
                  (walkList_class .expr _ members trivial)
            intro it hit
            exact hgoal it (by rw [hL]; exact hit)
  | m, c, .field _ _ ke v _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
          (walkList_class .expr c ke trivial)) (cl_lifts (same_refl _)
          (by intro x hx; simp [children, hx]) (walkList_class .expr c v trivial))
  | m, c, .method _ _ _ ke f _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
          (walkList_class .expr c ke trivial)) (cl_lift (same_refl _)
          (by simp [children]) (walk_class .expr c f trivial))
  | m, c, .staticBlock body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_lifts (same_enter (same_refl _) _ _ _ (by simp)) (by simp [children])
          (walkList_class .expr _ body trivial)
  | m, c, .objectPat ps _, hm => by
    simp only [walk]
    have hb := notName_base hm
    split
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c ps trivial)
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c ps trivial)
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c ps hb)
  | m, c, .arrayPat es _, hm => by
    simp only [walk]
    have hb := notName_base hm
    split
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c es trivial)
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c es trivial)
    · exact cl_lifts (same_refl _) (by simp [children]) (walkList_class _ c es hb)
  | m, c, .property ke v _, hm => by
    simp only [walk]
    exact cl_append (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
      (walkList_class .expr c ke trivial)) (cl_lift (same_refl _) (by simp [children])
      (walk_class _ c v (notName_base hm)))
  | m, c, .defaultVal t v _, hm => by
    cases m with
    | decl f i =>
      simp only [walk]
      refine cl_append ?_ ?_
      · exact cl_lift (c2 := { c with bindable := isBindableCall v }) (same_refl _)
          (by simp [children]) (walk_class _ _ t hm)
      · exact cl_lift (c2 := { c with propsDefault := c.propsDefault || isPropsInit i })
          (same_refl _) (by simp [children]) (walk_class .expr _ v trivial)
    | _ =>
      simp only [walk]
      exact cl_append (cl_lift (same_refl _) (by simp [children]) (walk_class _ c t trivial))
        (cl_lift (same_refl _) (by simp [children]) (walk_class .expr c v trivial))
  | m, c, .rest a _, hm => by
    simp only [walk]
    exact cl_lift (same_refl _) (by simp [children]) (walk_class _ c a (notName_base hm))
  | m, c, .varDecl k ds _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_lifts (same_refl _) (by simp [children]) (walkDecls_class k c ds)
  | m, c, .declarator t i _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lift (same_refl _) (by simp [children]) (walk_class _ c t trivial))
          (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
            (walkList_class .expr c i trivial))
  | m, c, .block body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_lifts (same_push (same_refl _) _ (by simp)) (by simp [children])
          (walkList_class .expr _ body trivial)
  | m, c, .forStmt head body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lifts (same_push (same_refl _) _ (by simp))
          (by intro x hx; simp [children, hx]) (walkList_class .expr _ head trivial))
          (cl_lift (same_push (same_refl _) _ (by simp)) (by simp [children])
            (walk_class .expr _ body trivial))
  | m, c, .forInOf isAwait l r body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | refine cl_append (cl_append (cl_append ?_ ?_) ?_) ?_
        · split
          · exact cl_single (.inl rfl) (by intros; simp)
          · exact cl_nil
        · exact cl_lift (same_push (same_refl _) _ (by simp)) (by simp [children])
            (walk_class _ _ l trivial)
        · exact cl_lift (same_push (same_refl _) _ (by simp)) (by simp [children])
            (walk_class .expr _ r trivial)
        · exact cl_lift (same_push (same_refl _) _ (by simp)) (by simp [children])
            (walk_class .expr _ body trivial)
  | m, c, .catchClause ps body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lifts (same_push (same_refl _) _ (by simp))
          (by intro x hx; simp [children, hx]) (walkList_class _ _ ps trivial))
          (cl_lifts (same_push (same_refl _) _ (by simp)) (by intro x hx; simp [children, hx])
            (walkList_class .expr _ body trivial))
  | m, c, .switchStmt d cs sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | exact cl_append (cl_lift (same_refl _) (by simp [children])
          (walk_class .expr c d trivial)) (cl_lifts (same_push (same_refl _) _ (by simp))
          (by intro x hx; simp [children, hx]) (walkList_class .expr _ cs trivial))
  | m, c, .labeled dollar body sp, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | refine cl_append ?_ (cl_lift (same_label c dollar sp) (by simp [children])
          (walk_class .expr _ body trivial))
        split
        · exact cl_single (.inr rfl) (by intros; simp)
        · exact cl_nil
  | m, c, .importDecl _ specs _ _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | intro it h
        obtain ⟨⟨i, t⟩, _, h⟩ := List.mem_map.mp h
        subst h
        exact cl_here (fun c' hc => by cases hc; exact same_refl _)
          (by intro n sp c' i' h; cases t <;> cases h)
  | m, c, .exportNamed ls _, _ => by
    cases m <;> simp only [walk] <;> first
      | exact cl_nil
      | intro it h
        obtain ⟨x, _, h⟩ := List.mem_flatMap.mp h
        split at h
        · exact cl_single (.inl rfl) (by intros; simp) it h
        · cases h

/-- `walk_class` for a list of nodes. -/
theorem walkList_class : ∀ (m : Es.Mode) (c : Es.Ctx) (es : List Es), NotName m →
    ∀ it ∈ walkList m c es, ∃ e ∈ es, Cl (walkList m c es) c e it
  | _, _, [], _ => by simp [walkList]
  | m, c, e :: es, hm => by
    intro it h
    simp only [walkList] at h ⊢
    rcases List.mem_append.mp h with h | h
    · exact ⟨e, List.mem_cons_self,
        cl_mono (fun _ hx => List.mem_append_left _ hx) (walk_class m c e hm it h)⟩
    · obtain ⟨x, hx, h⟩ := walkList_class m c es hm it h
      exact ⟨x, List.mem_cons_of_mem _ hx, cl_mono (fun _ hx => List.mem_append_right _ hx) h⟩

/-- `walk_class` for the declarators of a variable declaration. -/
theorem walkDecls_class : ∀ (k : VarKind) (c : Es.Ctx) (ds : List Es),
    ∀ it ∈ walkDecls k c ds, ∃ e ∈ ds, Cl (walkDecls k c ds) c e it
  | _, _, [] => by simp [walkDecls]
  | k, c, e :: ds => by
    intro it h
    cases e with
    | declarator t i sp =>
      simp only [walkDecls] at h ⊢
      rcases List.mem_append.mp h with h | h
      · exact ⟨_, List.mem_cons_self, cl_mono (fun _ hx => List.mem_append_left _ hx)
          (cl_append (cl_lift (same_refl _) (by simp [children])
          (walk_class _ c t (by cases k <;> trivial)))
          (cl_lifts (same_refl _) (by intro x hx; simp [children, hx])
            (walkList_class .expr c i trivial)) it h)⟩
      · obtain ⟨x, hx, h⟩ := walkDecls_class k c ds it h
        exact ⟨x, List.mem_cons_of_mem _ hx, cl_mono (fun _ hx => List.mem_append_right _ hx) h⟩
    | _ =>
      simp only [walkDecls] at h ⊢
      rcases List.mem_append.mp h with h | h
      · exact ⟨_, List.mem_cons_self,
          cl_mono (fun _ hx => List.mem_append_left _ hx) (walk_class .expr c _ trivial it h)⟩
      · obtain ⟨x, hx, h⟩ := walkDecls_class k c ds it h
        exact ⟨x, List.mem_cons_of_mem _ hx, cl_mono (fun _ hx => List.mem_append_right _ hx) h⟩

end

end SvelteStatic.Pkg03Scoping01
