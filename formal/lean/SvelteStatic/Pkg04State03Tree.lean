/-
  Annex D.5 (SvelteStatic), package 04-state-03: the nodes of a syntax tree with their ancestors
  (`occs`), the function depth of sec-state-fields-warnings read from the tree (`DepthAt`), and the
  proof that the performance warnings of the scope walk (`perfDiags` of `walk`, EsCodes.lean) are
  exactly those of the nodes of the tree (`walk_perf`).
-/
import SvelteStatic.Pkg05DerivedEffects01Component

namespace SvelteStatic.Pkg04State03

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg05DerivedEffects01

/-! ## Nodes with their ancestors -/

mutual

/-- The nodes of a tree in preorder, each with its ancestors, the parent first; `anc` are the
    ancestors of the root (sec-annex-d-static-es). -/
def occs (anc : List Es) : Es → List (Es × List Es)
  | e@(.ident _ _) => [(e, anc)]
  | e@(.leaf _ _) => [(e, anc)]
  | e@(.lit _ _) => [(e, anc)]
  | e@(.importDecl _ _ _ _) => [(e, anc)]
  | e@(.node _ ks _) => (e, anc) :: occsL (e :: anc) ks
  | e@(.call f args _ _) => (e, anc) :: (occs (e :: anc) f ++ occsL (e :: anc) args)
  | e@(.new f args _) => (e, anc) :: (occs (e :: anc) f ++ occsL (e :: anc) args)
  | e@(.member o p _ _) => (e, anc) :: (occs (e :: anc) o ++ occsL (e :: anc) p)
  | e@(.assign _ t v _) => (e, anc) :: (occs (e :: anc) t ++ occs (e :: anc) v)
  | e@(.update t _) => (e, anc) :: occs (e :: anc) t
  | e@(.await a _) => (e, anc) :: occs (e :: anc) a
  | e@(.func _ _ ps body _ _) => (e, anc) :: (occsL (e :: anc) ps ++ occsL (e :: anc) body)
  | e@(.cls _ _ sup ms _) => (e, anc) :: (occsL (e :: anc) sup ++ occsL (e :: anc) ms)
  | e@(.field _ _ ke v _) => (e, anc) :: (occsL (e :: anc) ke ++ occsL (e :: anc) v)
  | e@(.method _ _ _ ke f _) => (e, anc) :: (occsL (e :: anc) ke ++ occs (e :: anc) f)
  | e@(.staticBlock body _) => (e, anc) :: occsL (e :: anc) body
  | e@(.objectPat ps _) => (e, anc) :: occsL (e :: anc) ps
  | e@(.arrayPat es _) => (e, anc) :: occsL (e :: anc) es
  | e@(.property ke v _) => (e, anc) :: (occsL (e :: anc) ke ++ occs (e :: anc) v)
  | e@(.defaultVal t v _) => (e, anc) :: (occs (e :: anc) t ++ occs (e :: anc) v)
  | e@(.rest a _) => (e, anc) :: occs (e :: anc) a
  | e@(.varDecl _ ds _) => (e, anc) :: occsL (e :: anc) ds
  | e@(.declarator t i _) => (e, anc) :: (occs (e :: anc) t ++ occsL (e :: anc) i)
  | e@(.block body _) => (e, anc) :: occsL (e :: anc) body
  | e@(.forStmt h b _) => (e, anc) :: (occsL (e :: anc) h ++ occs (e :: anc) b)
  | e@(.forInOf _ l r b _) =>
    (e, anc) :: (occs (e :: anc) l ++ (occs (e :: anc) r ++ occs (e :: anc) b))
  | e@(.catchClause ps b _) => (e, anc) :: (occsL (e :: anc) ps ++ occsL (e :: anc) b)
  | e@(.switchStmt d cs _) => (e, anc) :: (occs (e :: anc) d ++ occsL (e :: anc) cs)
  | e@(.labeled _ b _) => (e, anc) :: occs (e :: anc) b
  | e@(.exportNamed ls _) => (e, anc) :: occsL (e :: anc) ls

/-- `occs` of the nodes of a list with the same ancestors. (sec-annex-d-static-es) -/
def occsL (anc : List Es) : List Es → List (Es × List Es)
  | [] => []
  | e :: es => occs anc e ++ occsL anc es

end

theorem occsL_append (anc a b : List Es) : occsL anc (a ++ b) = occsL anc a ++ occsL anc b := by
  induction a with
  | nil => rfl
  | cons e es ih => simp [occsL, ih, List.append_assoc]

theorem mem_occsL {anc : List Es} {q : Es × List Es} {l : List Es} :
    q ∈ occsL anc l ↔ ∃ y ∈ l, q ∈ occs anc y := by
  induction l with
  | nil => simp [occsL]
  | cons e es ih => simp [occsL, ih]

theorem occs_eq (anc : List Es) (e : Es) :
    occs anc e = (e, anc) :: occsL (e :: anc) (Es.children e) := by
  cases e <;> simp [occs, Es.children, occsL, occsL_append]

theorem lt_of_child {c e : Es} (h : c ∈ Es.children e) : sizeOf c < sizeOf e :=
  Unified.sizeOf_lt_of_mem_children (by rw [children_eq]; exact h)

/-- **`occs` lists exactly the occurrences of the nodes of the tree**, with their ancestors. -/
theorem mem_occs {x : Es} {anc' : List Es} : ∀ {e : Es} {anc : List Es},
    (x, anc') ∈ occs anc e ↔ Under e anc x anc' := by
  intro e
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro anc
    rw [occs_eq]
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · cases h; exact .refl _ _
      · obtain ⟨y, hy, h⟩ := mem_occsL.mp h
        exact .kid hy ((ih y (lt_of_child hy)).mp h)
    · intro h
      cases h with
      | refl => exact List.mem_cons_self
      | kid hy h =>
        exact List.mem_cons_of_mem _ (mem_occsL.mpr ⟨_, hy, (ih _ (lt_of_child hy)).mpr h⟩)

/-! ## The function depth of sec-state-fields-warnings -/

/-- The children of a node, each with the number of function bodies that it enters
    (sec-state-fields-warnings): 1 for a node of the body of a function that is a block statement
    and for a node of a class static block, 0 for any other child, in particular for a parameter and
    for the body of an arrow function that is an expression. -/
def kidsD : Es → List (Nat × Es)
  | .func _ _ ps body eb _ => ps.map (0, ·) ++ body.map (if eb then 0 else 1, ·)
  | .staticBlock body _ => body.map (1, ·)
  | e => (Es.children e).map (0, ·)

/-- `DepthAt e x d`: the node `x` occurs in the tree `e`, inside `d` function bodies and class static
    blocks of `e` (the **function depth** of sec-state-fields-warnings, without the addition for the
    place). -/
inductive DepthAt : Es → Es → Nat → Prop
  | refl (e : Es) : DepthAt e e 0
  | kid {e y x : Es} {k d : Nat} : (k, y) ∈ kidsD e → DepthAt y x d → DepthAt e x (k + d)

theorem kidsD_mem {e y : Es} {k : Nat} (h : (k, y) ∈ kidsD e) : y ∈ Es.children e := by
  cases e <;> simp only [kidsD, List.mem_append, List.mem_map, Prod.mk.injEq] at h <;>
    first
    | (obtain ⟨z, hz, _, rfl⟩ := h; exact hz)
    | (rcases h with ⟨z, hz, _, rfl⟩ | ⟨z, hz, _, rfl⟩
       · exact List.mem_append_left _ hz
       · exact List.mem_append_right _ hz)

/-- Every node of the tree has a function depth. (sec-state-fields-warnings) -/
theorem depthAt_of_under {e x : Es} {l m : List Es} (h : Under e l x m) : ∃ d, DepthAt e x d := by
  induction h with
  | refl => exact ⟨0, .refl _⟩
  | @kid e y x l m hy _ ih =>
    obtain ⟨d, hd⟩ := ih
    have : ∃ k, (k, y) ∈ kidsD e := by
      cases e <;> simp only [Es.children] at hy <;>
        first
        | (simp only [List.mem_append] at hy
           rcases hy with hy | hy
           · exact ⟨0, by simp [kidsD, Es.children, hy]⟩
           · exact ⟨_, by
               first
               | exact List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩)
               | exact List.mem_map.mpr ⟨y, List.mem_append_right _ hy, rfl⟩⟩)
        | exact ⟨_, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k + d, .kid hk hd⟩

/-- The greatest function depth at which a class declaration causes no warning
    (state.perf.nested-class): 1 in the instance script, in the template and in a Svelte module, 0
    in the module script of a component. -/
def nestedLimit : Es.Place → Nat
  | .moduleScript => 0
  | _ => 1

/-- The performance warning of the node `x` at the depth `n` (state.perf.inline-class,
    state.perf.nested-class). -/
def Hit (pl : Es.Place) (code : ECode) (s : Span) (n : Nat) : Es → Prop
  | .new f _ s' => isClassExpr f = true ∧ s' = s ∧ code = .perf_avoid_inline_class ∧ 0 < pl.base + n
  | .cls true _ _ _ s' => s' = s ∧ code = .perf_avoid_nested_class ∧ nestedLimit pl < pl.base + n
  | _ => False

/-- A node of the tree `e`, itself at the depth `n`, has the warning. -/
def Found (pl : Es.Place) (code : ECode) (s : Span) (n : Nat) (e : Es) : Prop :=
  ∃ x d, DepthAt e x d ∧ Hit pl code s (n + d) x

variable {pl : Es.Place} {code : ECode} {s : Span}

theorem found_iff {n : Nat} {e : Es} : Found pl code s n e ↔
    Hit pl code s n e ∨ ∃ q ∈ kidsD e, Found pl code s (n + q.1) q.2 := by
  constructor
  · rintro ⟨x, d, h, hh⟩
    cases h with
    | refl => exact .inl hh
    | @kid _ y _ k d hy h => exact .inr ⟨(k, y), hy, x, d, h, by rwa [Nat.add_assoc]⟩
  · rintro (h | ⟨⟨k, y⟩, hy, x, d, h, hh⟩)
    · exact ⟨e, 0, .refl _, h⟩
    · exact ⟨x, k + d, .kid hy h, by rwa [← Nat.add_assoc]⟩

theorem ex_map {k n : Nat} {l : List Es} :
    (∃ q ∈ l.map (k, ·), Found pl code s (n + q.1) q.2) ↔ ∃ y ∈ l, Found pl code s (n + k) y := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
    exact ⟨y, hy, h⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨(k, y), List.mem_map.mpr ⟨y, hy, rfl⟩, h⟩

theorem ex_append {n : Nat} {l l' : List (Nat × Es)} :
    (∃ q ∈ l ++ l', Found pl code s (n + q.1) q.2) ↔
      (∃ q ∈ l, Found pl code s (n + q.1) q.2) ∨ ∃ q ∈ l', Found pl code s (n + q.1) q.2 := by
  simp only [List.mem_append, or_and_right, exists_or]

/-- The warning is among those of the items. -/
def PF (pl : Es.Place) (code : ECode) (s : Span) (A : List Item) : Prop :=
  (⟨code, s⟩ : EDiag) ∈ perfDiags pl A

theorem pf_append {A B : List Item} : PF pl code s (A ++ B) ↔ PF pl code s A ∨ PF pl code s B := by
  simp [PF, perfDiags, List.filterMap_append]

theorem pf_nil : PF pl code s [] ↔ False := by simp [PF, perfDiags]

/-- Items that are neither classes nor `new` expressions have no performance warning. -/
theorem pf_plain {A : List Item} (h : ∀ i ∈ A, (∀ sp c, i ≠ .newClass sp c) ∧
    ∀ ms sp c, i ≠ .classNode true ms sp c) : PF pl code s A ↔ False := by
  simp only [PF, perfDiags, List.mem_filterMap, iff_false, not_exists, not_and]
  intro i hi
  obtain ⟨h1, h2⟩ := h i hi
  split
  · exact absurd rfl (h1 _ _)
  · exact absurd rfl (h2 _ _ _)
  · simp

theorem pf_newClass {sp : Span} {c : Es.Ctx} : PF pl code s [.newClass sp c] ↔
    sp = s ∧ code = .perf_avoid_inline_class ∧ 0 < pl.base + perfDepth c := by
  simp only [PF, perfDiags, List.mem_filterMap, List.mem_singleton, exists_eq_left]
  by_cases h : pl.base + perfDepth c > 0
  · rw [ite_eq_left h]
    simp only [Option.some.injEq, EDiag.mk.injEq]
    exact ⟨fun ⟨a, b⟩ => ⟨b, a.symm, h⟩, fun ⟨a, b, _⟩ => ⟨b.symm, a⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun h => (by cases h), fun ⟨_, _, h'⟩ => absurd h' h⟩

theorem limit_eq (pl : Es.Place) : (if pl == .moduleScript then 0 else 1) = nestedLimit pl := by
  cases pl <;> rfl

theorem pf_classNode {d : Bool} {ms : List Es} {sp : Span} {c : Es.Ctx} :
    PF pl code s [.classNode d ms sp c] ↔ d = true ∧
      sp = s ∧ code = .perf_avoid_nested_class ∧ nestedLimit pl < pl.base + perfDepth c := by
  cases d with
  | false => rw [pf_plain (by simp)]; simp
  | true =>
    simp only [PF, perfDiags, List.mem_filterMap, List.mem_singleton, exists_eq_left, limit_eq]
    by_cases h : pl.base + perfDepth c > nestedLimit pl
    · rw [ite_eq_left h]
      simp only [Option.some.injEq, EDiag.mk.injEq]
      exact ⟨fun ⟨a, b⟩ => ⟨trivial, b, a.symm, h⟩, fun ⟨_, a, b, _⟩ => ⟨b.symm, a⟩⟩
    · rw [ite_eq_right h]
      exact ⟨fun h => (by cases h), fun ⟨_, _, _, h'⟩ => absurd h' h⟩

theorem walkList_perf {m : Es.Mode} {c : Es.Ctx} {n : Nat} : ∀ {es : List Es},
    (∀ y ∈ es, (PF pl code s (walk m c y) ↔ Found pl code s n y)) →
    (PF pl code s (walkList m c es) ↔ ∃ y ∈ es, Found pl code s n y)
  | [], _ => by simp [walkList, pf_nil]
  | e :: es, h => by
    simp only [walkList, pf_append, h e List.mem_cons_self,
      walkList_perf (es := es) (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.mem_cons,
      exists_eq_or_imp]

theorem perfDepth_enter {c : Es.Ctx} {i : ScopeId} {a eb : Bool} :
    perfDepth (c.enter i a eb) = perfDepth c + if eb then 0 else 1 := by
  cases eb <;> simp [perfDepth, Ctx.enter]

theorem perfDepth_push {c : Es.Ctx} {i : ScopeId} : perfDepth (c.push i) = perfDepth c := rfl

theorem perfDepth_pushIf {b : Bool} {c : Es.Ctx} {i : ScopeId} :
    perfDepth (if b then c.push i else c) = perfDepth c := by cases b <;> rfl

theorem perfDepth_enterFn {c : Es.Ctx} {i : Span} {b : Bool} :
    perfDepth (c.enterFn i b) = perfDepth c := rfl

theorem perfDepth_tracked {b : Bool} {c : Es.Ctx} {f : Es} :
    perfDepth (if b then c.tracked f else c) = perfDepth c := by cases b <;> rfl

theorem perfDepth_label {c : Es.Ctx} {b : Bool} {i : Span} :
    perfDepth (c.label b i) = perfDepth c := by simp [perfDepth, Es.Ctx.label_fns]

/-- The declarators of a declaration. -/
theorem walkDecls_perf {k : VarKind} {c : Es.Ctx} : ∀ {ds : List Es},
    (∀ y ∈ ds, ∃ t i sp, y = .declarator t i sp) →
    (∀ y ∈ ds, ∀ z ∈ Es.children y, ∀ m c', perfDepth c' = perfDepth c → wf (isDeclMode m) z = true →
      (PF pl code s (walk m c' z) ↔ Found pl code s (perfDepth c) z)) → wfL false ds = true →
    (PF pl code s (walkDecls k c ds) ↔ ∃ y ∈ ds, Found pl code s (perfDepth c) y)
  | [], _, _, _ => by simp [walkDecls, pf_nil]
  | e :: ds, hd, h, hw => by
    obtain ⟨t, i, sp, rfl⟩ := hd e List.mem_cons_self
    simp only [wfL, wf, Bool.and_eq_true] at hw
    have ih := walkDecls_perf (k := k) (ds := ds) (fun y hy => hd y (List.mem_cons_of_mem _ hy))
      (fun y hy => h y (List.mem_cons_of_mem _ hy)) hw.2
    have hc := h _ List.mem_cons_self
    have h1 := hc t (by simp [Es.children]) (.decl (Es.varForm k) i) c rfl hw.1.1.2
    have h2 := walkList_perf (m := .expr) (c := c) (es := i) (fun y hy =>
      hc y (by simp [Es.children, hy]) .expr c rfl (mem_wfL hw.1.2 y hy))
    simp only [walkDecls, pf_append, ih, h1, h2, List.mem_cons, exists_eq_or_imp]
    rw [found_iff (e := .declarator t i sp)]
    simp only [Hit, false_or, kidsD, ex_map, Es.children, List.mem_cons, exists_eq_or_imp,
      Nat.add_zero]

theorem pf_await {sp : Span} {c : Es.Ctx} : PF pl code s (awaitItems sp c) ↔ False := by
  apply pf_plain
  intro i hi
  simp only [awaitItems, List.mem_cons] at hi
  rcases hi with rfl | hi
  · simp
  · split at hi
    · split at hi <;> simp at hi
      subst hi; simp
    · cases hi

/-- **The performance warnings of the walk are those of the tree** (state.perf.inline-class,
    state.perf.nested-class): the walk of a tree of the shape of parsed trees reports a warning at
    `s` exactly when some node of the tree has it at its function depth. -/
theorem walk_perf : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx), wf (isDeclMode m) e = true →
    (PF pl code s (walk m c e) ↔ Found pl code s (perfDepth c) e) := by
  intro e
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c hw
    have key : ∀ y ∈ Es.children e, ∀ m c', perfDepth c' = perfDepth c →
        wf (isDeclMode m) y = true →
        (PF pl code s (walk m c' y) ↔ Found pl code s (perfDepth c) y) :=
      fun y hy m c' hc hw => by rw [ih y (lt_of_child hy) m c' hw, hc]
    have keyL : ∀ (es : List Es), (∀ y ∈ es, y ∈ Es.children e) → ∀ m c',
        perfDepth c' = perfDepth c → wfL (isDeclMode m) es = true →
        (PF pl code s (walkList m c' es) ↔ ∃ y ∈ es, Found pl code s (perfDepth c) y) :=
      fun es hs m c' hc hw => walkList_perf (fun y hy => key y (hs y hy) m c' hc (mem_wfL hw y hy))
    rw [found_iff]
    cases e with
    | ident n sp => cases m <;> simp [walk, kidsD, Es.children, Hit, pf_plain]
    | leaf => simp [walk, kidsD, Es.children, Hit, pf_nil]
    | lit => simp [walk, kidsD, Es.children, Hit, pf_nil]
    | importDecl src specs im sp =>
      have : PF pl code s (walk m c (.importDecl src specs im sp)) ↔ False := by
        apply pf_plain
        intro i hi
        cases m <;> simp only [walk, List.mem_map, List.not_mem_nil] at hi <;>
          first | (obtain ⟨_, _, rfl⟩ := hi; simp) | cases hi
      rw [this]; simp [kidsD, Es.children, Hit]
    | exportNamed ls sp =>
      simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
      have : PF pl code s (walk m c (.exportNamed ls sp)) ↔ False := by
        apply pf_plain
        intro i hi
        cases m <;> simp only [walk, List.mem_flatMap, List.not_mem_nil] at hi <;>
          first
          | cases hi; done
          | (obtain ⟨y, _, hi⟩ := hi
             split at hi
             · simp only [List.mem_singleton] at hi; subst hi; simp
             · cases hi)
      rw [this]
      simp only [Hit, false_or, false_iff, not_exists, not_and, kidsD, Es.children, List.mem_map]
      rintro _ ⟨y, hy, rfl⟩ ⟨x, d, hd, hh⟩
      have := hw.2 y hy
      split at this
      · cases hd with
        | refl => exact hh
        | kid hz _ => simp [kidsD, Es.children] at hz
      · cases this
    | varDecl k ds sp =>
      simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
      have hd : ∀ y ∈ ds, ∃ t i sp, y = .declarator t i sp := by
        intro y hy
        have := hw.1.2 y hy
        cases y <;> simp at this
        exact ⟨_, _, _, rfl⟩
      have : PF pl code s (walk m c (.varDecl k ds sp)) ↔
          ∃ y ∈ ds, Found pl code s (perfDepth c) y := by
        cases m <;> first
          | (simp [isDeclMode] at hw; done)
          | (simp only [walk]
             refine walkDecls_perf hd (fun y hy z hz m c' hc hwz => ?_) hw.2
             rw [ih z (Nat.lt_trans (lt_of_child hz) (lt_of_child (e := .varDecl k ds sp) hy)) m c' hwz,
               hc])
      rw [this]
      simp only [kidsD, ex_map]; simp [Hit, Es.children]
    | objectPat ps sp =>
      simp only [wf] at hw
      have h1 := keyL ps (fun y hy => hy) (patMode m) c rfl (by rw [isDecl_patMode]; exact hw)
      have : walk m c (.objectPat ps sp) = walkList (patMode m) c ps := by cases m <;> rfl
      rw [this, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children]
    | arrayPat ps sp =>
      simp only [wf] at hw
      have h1 := keyL ps (fun y hy => hy) (patMode m) c rfl (by rw [isDecl_patMode]; exact hw)
      have : walk m c (.arrayPat ps sp) = walkList (patMode m) c ps := by cases m <;> rfl
      rw [this, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children]
    | property ke v sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL ke (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.1
      have h2 := key v (by simp [Es.children]) m.base c rfl (by rw [isDecl_base]; exact hw.2)
      simp only [walk, pf_append, h1, h2]
      simp only [kidsD, ex_map]; simp [Hit, Es.children, or_and_right, exists_or]
    | defaultVal t v sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := fun m c' hc hw => key t (by simp [Es.children]) m c' hc hw
      have h2 := fun c' hc => key v (by simp [Es.children]) .expr c' hc hw.2
      have h1' := h1 m.base c rfl (by rw [isDecl_base]; exact hw.1)
      have : PF pl code s (walk m c (.defaultVal t v sp)) ↔
          Found pl code s (perfDepth c) t ∨ Found pl code s (perfDepth c) v := by
        cases m with
        | decl f i =>
          simp only [walk, pf_append]
          rw [h1 (.decl f i) { c with bindable := isBindableCall v } rfl hw.1,
            h2 { c with propsDefault := c.propsDefault || isPropsInit i } rfl]
        | _ => simp only [walk, pf_append]; rw [h1', h2 c rfl]
      rw [this]; simp only [kidsD, ex_map]; simp [Hit, Es.children]
    | rest a sp =>
      simp only [wf] at hw
      have h1 := key a (by simp [Es.children]) m.base c rfl (by rw [isDecl_base]; exact hw)
      simp only [walk, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children]
    | func k n ps body eb sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have hnm : ∀ (b1 b2 : Bool) c1 c2, PF pl code s (n.flatMap (fun i =>
          if b1 then [Item.decl i.name i.span .function_ c1 []]
          else if b2 then [Item.decl i.name i.span .functionName c2 []] else [])) ↔ False := by
        intro b1 b2 c1 c2
        apply pf_plain
        intro i hi
        obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp hi
        split at hi
        · simp only [List.mem_singleton] at hi; subst hi; simp
        · split at hi
          · simp only [List.mem_singleton] at hi; subst hi; simp
          · cases hi
      let c1 := if k == .expression && !n.isEmpty then c.push ⟨sp, .fnName⟩ else c
      let cp := (c1.enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩
      let cb := cp.enter ⟨sp, .fnBody⟩ (k == .arrow) eb
      have hcp : perfDepth cp = perfDepth c := by
        simp only [cp, c1, perfDepth_push, perfDepth_enterFn, perfDepth_pushIf]
      have h1 := keyL ps (fun y hy => by simp [Es.children, hy]) (.decl .parameter []) cp hcp hw.1.2
      have h2 : PF pl code s (walkList .expr cb body) ↔
          ∃ y ∈ body, Found pl code s (perfDepth c + if eb then 0 else 1) y := by
        apply walkList_perf
        intro y hy
        rw [ih y (lt_of_child (by simp [Es.children, hy])) .expr cb (mem_wfL hw.2 y hy)]
        simp only [cb, perfDepth_enter, hcp]
      have : PF pl code s (walk m c (.func k n ps body eb sp)) ↔
          (∃ y ∈ ps, Found pl code s (perfDepth c) y) ∨
          ∃ y ∈ body, Found pl code s (perfDepth c + if eb then 0 else 1) y := by
        cases m <;> first
          | (simp [isDeclMode] at hw; done)
          | (simp only [walk, pf_append, hnm, false_or]
             exact or_congr h1 h2)
      rw [this]
      simp only [Hit, false_or, kidsD, ex_append, ex_map, Nat.add_zero]
    | staticBlock body sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h2 : PF pl code s (walkList .expr (c.enter ⟨sp, .staticBlock⟩ false) body) ↔
          ∃ y ∈ body, Found pl code s (perfDepth c + 1) y := by
        apply walkList_perf
        intro y hy
        rw [ih y (lt_of_child (by simp [Es.children, hy])) .expr _ (mem_wfL hw.2 y hy)]
        simp [perfDepth_enter]
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, h2]; simp only [kidsD, ex_map]; simp [Hit])
    | cls d n sup ms sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have hnm : ∀ c1 c2 c3, PF pl code s (n.flatMap (fun i =>
          if d then [Item.decl i.name i.span .class_ c1 []]
          else [Item.classExpr i.name i.span c2, Item.decl i.name i.span .className c3 []])) ↔
            False := by
        intro c1 c2 c3
        apply pf_plain
        intro i hi
        obtain ⟨_, _, hi⟩ := List.mem_flatMap.mp hi
        split at hi
        · simp only [List.mem_singleton] at hi; subst hi; simp
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl <;> simp
      let cb := (if !d && !n.isEmpty then c.push ⟨sp, .classScope⟩ else c).push ⟨sp, .classBody⟩
      have hcb : perfDepth cb = perfDepth c := by simp only [cb, perfDepth_push, perfDepth_pushIf]
      have h1 := keyL sup (fun y hy => by simp [Es.children, hy]) .expr cb hcb hw.1.2
      have h2 := keyL ms (fun y hy => by simp [Es.children, hy]) .expr cb hcb hw.2
      have : PF pl code s (walk m c (.cls d n sup ms sp)) ↔
          ((d = true ∧ sp = s ∧ code = .perf_avoid_nested_class ∧
            nestedLimit pl < pl.base + perfDepth c) ∨
          (∃ y ∈ sup, Found pl code s (perfDepth c) y)) ∨
          ∃ y ∈ ms, Found pl code s (perfDepth c) y := by
        cases m <;> first
          | (simp [isDeclMode] at hw; done)
          | (simp only [walk, pf_append, hnm, false_or, pf_classNode]
             exact or_congr (or_congr Iff.rfl h1) h2)
      rw [this]
      simp only [kidsD, ex_map]
      cases d <;> simp [Hit, Es.children, or_and_right, exists_or, or_assoc]
    | new f args sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key f (by simp [Es.children]) .expr c rfl hw.1.2
      have h2 := keyL args (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.2
      have h3 : PF pl code s (if isClassExpr f then [.newClass sp c] else []) ↔
          isClassExpr f = true ∧ sp = s ∧ code = .perf_avoid_inline_class ∧
            0 < pl.base + perfDepth c := by
        cases isClassExpr f <;> simp [pf_nil, pf_newClass]
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2, h3]
           simp only [kidsD, ex_map]; simp [Hit, Es.children, or_assoc])
    | call f args o sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key f (by simp [Es.children]) .expr c rfl hw.1.2
      have h2 := keyL args (fun y hy => by simp [Es.children, hy]) .expr _
        (perfDepth_tracked (b := isTrackedRuneCallee f) (f := f)) hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | node t ks sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL ks (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | member o p k sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := fun (m : Es.Mode) (hm : isDeclMode m = false) => key o (by simp [Es.children]) m c rfl (by rw [hm]; exact hw.1.2)
      have h2 := keyL p (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1 (.memberRoot _ _) rfl, h2]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | assign op t v sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := fun (m : Es.Mode) (hm : isDeclMode m = false) => key t (by simp [Es.children]) m c rfl (by rw [hm]; exact hw.1.2)
      have h2 := key v (by simp [Es.children]) .expr c rfl hw.2
      have h3 : PF pl code s (if op == "=" then walk (.assign .assign false false) c t
          else walk .compound c t) ↔ Found pl code s (perfDepth c) t := by
        split
        · exact h1 _ rfl
        · exact h1 _ rfl
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h3, h2]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | update t sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key t (by simp [Es.children]) .updateOp c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | await a sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key a (by simp [Es.children]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, pf_await, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | field st k ke v sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL ke (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.1.2
      have h2 := keyL v (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]
           simp only [kidsD, ex_map]; simp [Hit, Es.children, or_and_right, exists_or])
    | method k st key' ke f sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL ke (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.1.2
      have h2 := key f (by simp [Es.children]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]
           simp only [kidsD, ex_map]; simp [Hit, Es.children, or_and_right, exists_or])
    | declarator t i sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key t (by simp [Es.children]) (.decl .let_ i) c rfl hw.1.2
      have h2 := keyL i (fun y hy => by simp [Es.children, hy]) .expr c rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | block body sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL body (fun y hy => by simp [Es.children, hy]) .expr (c.push ⟨sp, .block⟩) rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, h1]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | forStmt h b sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL h (fun y hy => by simp [Es.children, hy]) .expr (c.push ⟨sp, .forScope⟩) rfl
        hw.1.2
      have h2 := key b (by simp [Es.children]) .expr (c.push ⟨sp, .forScope⟩) rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]
           simp only [kidsD, ex_map]; simp [Hit, Es.children, or_and_right, exists_or])
    | forInOf aw l r b sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key l (by simp [Es.children]) (.assign .assign true false)
        (c.push ⟨sp, .forScope⟩) rfl hw.1.1.2
      have h2 := key r (by simp [Es.children]) .expr (c.push ⟨sp, .forScope⟩) rfl hw.1.2
      have h3 := key b (by simp [Es.children]) .expr (c.push ⟨sp, .forScope⟩) rfl hw.2
      have h4 : PF pl code s (if aw then [Item.await sp c true] else []) ↔ False := by
        apply pf_plain; cases aw <;> simp
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2, h3, h4]; simp only [kidsD, ex_map]; simp [Hit, Es.children, or_assoc])
    | catchClause ps b sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := keyL ps (fun y hy => by simp [Es.children, hy]) (.decl .catchParameter [])
        (c.push ⟨sp, .catchScope⟩) rfl hw.1.2
      have h2 := keyL b (fun y hy => by simp [Es.children, hy]) .expr
        (c.push ⟨sp, .catchScope⟩) rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]
           simp only [kidsD, ex_map]; simp [Hit, Es.children, or_and_right, exists_or])
    | switchStmt d cs sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key d (by simp [Es.children]) .expr c rfl hw.1.2
      have h2 := keyL cs (fun y hy => by simp [Es.children, hy]) .expr
        (c.push ⟨sp, .switchScope⟩) rfl hw.2
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h2]; simp only [kidsD, ex_map]; simp [Hit, Es.children])
    | labeled d b sp =>
      simp only [wf, Bool.and_eq_true] at hw
      have h1 := key b (by simp [Es.children]) .expr (c.label d sp) perfDepth_label hw.2
      have h4 : PF pl code s (if d then [Item.label sp] else []) ↔ False := by
        apply pf_plain; cases d <;> simp
      cases m <;> first
        | (simp [isDeclMode] at hw; done)
        | (simp only [walk, pf_append, h1, h4]; simp only [kidsD, ex_map]; simp [Hit, Es.children])

end SvelteStatic.Pkg04State03
