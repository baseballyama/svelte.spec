/-
  Annex D.5 (SvelteStatic), package 03-scoping-01: which identifiers of a syntax tree are
  references and which are declared names, stated on the structure of the tree and not on the
  analysis of the model (`Es.walk`): ECMA-262 IdentifierReference and BoundNames.

  * `parts b e`: the direct parts of the node `e`, each with whether it is a part of a binding
    pattern (`b` says this of `e` itself);
  * `Stands b e b' e'`: the node `e'` stands in `e`, at any depth;
  * `uses b e`, `binds b e`: the identifiers of the node `e` itself, without its parts, that are
    references, and those that are declared names;
  * `Uses b e i`, `Binds b e i`: the reference, or the declared name, `i` stands in `e`.

  `walk_refs` and `walk_decls` prove that the analysis finds exactly these references and
  declared names. The theorems about references (scope.class-expression, scope.expr.scope)
  therefore do not depend on what the analysis finds.
-/
import SvelteStatic.Pkg03Scoping01ClassWalk

namespace SvelteStatic.Pkg03Scoping01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The direct parts of a node that are nodes, each with whether it stands in a binding pattern
    (ECMA-262 BindingPattern; the parameters of a function, the parameter of a `catch` clause and
    the target of a declarator start one, a default value and a computed key leave it). The flag
    of the argument says whether the node itself is in a binding pattern. The local names of an
    `export` declaration are not parts (`uses`). -/
def parts : Bool → Es → List (Bool × Es)
  | b, .objectPat ps _ => ps.map (b, ·)
  | b, .arrayPat es _ => es.map (b, ·)
  | b, .property ke v _ => ke.map (false, ·) ++ [(b, v)]
  | b, .defaultVal t v _ => [(b, t), (false, v)]
  | b, .rest a _ => [(b, a)]
  | true, _ => []
  | false, .node _ ks _ => ks.map (false, ·)
  | false, .call f args _ _ => (false, f) :: args.map (false, ·)
  | false, .new f args _ => (false, f) :: args.map (false, ·)
  | false, .member o p _ _ => (false, o) :: p.map (false, ·)
  | false, .assign _ t v _ => [(false, t), (false, v)]
  | false, .update t _ => [(false, t)]
  | false, .await a _ => [(false, a)]
  | false, .func _ _ ps body _ _ => ps.map (true, ·) ++ body.map (false, ·)
  | false, .cls _ _ sup ms _ => (sup ++ ms).map (false, ·)
  | false, .field _ _ ke v _ => (ke ++ v).map (false, ·)
  | false, .method _ _ _ ke f _ => ke.map (false, ·) ++ [(false, f)]
  | false, .staticBlock body _ => body.map (false, ·)
  | false, .varDecl _ ds _ => ds.flatMap (fun
      | .declarator t i _ => (true, t) :: i.map (false, ·)
      | d => [(false, d)])
  | false, .declarator t i _ => (true, t) :: i.map (false, ·)
  | false, .block body _ => body.map (false, ·)
  | false, .forStmt head body _ => head.map (false, ·) ++ [(false, body)]
  | false, .forInOf _ l r body _ => [(false, l), (false, r), (false, body)]
  | false, .catchClause ps body _ => ps.map (true, ·) ++ body.map (false, ·)
  | false, .switchStmt d cs _ => (false, d) :: cs.map (false, ·)
  | false, .labeled _ body _ => [(false, body)]
  | false, _ => []

/-- The references that a node is or has by itself (ECMA-262 IdentifierReference): an identifier
    outside a binding pattern, and the local names of `export { ... }`. -/
def uses : Bool → Es → List Ident
  | false, .ident n sp => [⟨n, sp⟩]
  | false, .exportNamed ls _ => ls.filterMap (fun | .ident n sp => some ⟨n, sp⟩ | _ => none)
  | _, _ => []

/-- The names that a node declares by itself (ECMA-262 BoundNames): an identifier in a binding
    pattern, the name of a function declaration or function expression, the name of a class, and
    the local names of an import declaration. -/
def declared : Bool → Es → List Ident
  | true, .ident n sp => [⟨n, sp⟩]
  | false, .func k name _ _ _ _ => if k == .arrow then [] else name
  | false, .cls _ name _ _ _ => name
  | false, .importDecl _ specs _ _ => specs.map (·.1)
  | _, _ => []

/-- `Stands b e b' e'`: the node `e'` is `e` or stands in it at any depth; the flags say whether
    the nodes are in a binding pattern. -/
inductive Stands : Bool → Es → Bool → Es → Prop
  | refl (b : Bool) (e : Es) : Stands b e b e
  | step {b b₁ b' : Bool} {e e₁ e' : Es} : (b₁, e₁) ∈ parts b e → Stands b₁ e₁ b' e' →
      Stands b e b' e'

/-- The reference `i` stands in the node `e` (ECMA-262 IdentifierReference). -/
def Uses (b : Bool) (e : Es) (i : Ident) : Prop := ∃ b' e', Stands b e b' e' ∧ i ∈ uses b' e'

/-- The declared name `i` stands in the node `e` (ECMA-262 BoundNames). -/
def Binds (b : Bool) (e : Es) (i : Ident) : Prop := ∃ b' e', Stands b e b' e' ∧ i ∈ declared b' e'

/-- Whether a mode of the analysis is that of a binding pattern. -/
def isDecl : Es.Mode → Bool
  | .decl _ _ => true
  | _ => false

theorem mem_walkList {m : Es.Mode} {c : Es.Ctx} {es : List Es} {it : Item} :
    it ∈ walkList m c es ↔ ∃ e ∈ es, it ∈ walk m c e := by
  induction es with
  | nil => simp [walkList]
  | cons e es ih => simp [walkList, ih]

/-- The walks that the walk of a node consists of, one for each part: their modes, contexts and
    nodes (`mem_walk`). -/
def calls (m : Es.Mode) (c : Es.Ctx) : Es → List (Es.Mode × Es.Ctx × Es)
  | .objectPat ps _ | .arrayPat ps _ => ps.map (fun e => (match m with
      | .decl f i => .decl f i
      | .assign r h _ => .assign r h true
      | _ => .assign .assign false true, c, e))
  | .property ke v _ => ke.map (.expr, c, ·) ++ [(m.base, c, v)]
  | .defaultVal t v _ => match m with
    | .decl f i => [(.decl f i, { c with bindable := isBindableCall v }, t),
        (.expr, { c with propsDefault := c.propsDefault || isPropsInit i }, v)]
    | m => [(m.base, c, t), (.expr, c, v)]
  | .rest a _ => [(m.base, c, a)]
  | e => if isDecl m then [] else match e with
    | .node _ ks _ => ks.map (.expr, c, ·)
    | .call f args _ _ => (.expr, c, f) :: args.map
        (.expr, if isTrackedRuneCallee f then Es.Ctx.tracked c f else c, ·)
    | .new f args _ => (.expr, c, f) :: args.map (.expr, c, ·)
    | .member o p _ _ => (match m with
        | .assign _ _ _ | .compound => .memberRoot true false
        | .memberRoot mu ur => .memberRoot mu ur
        | .updateOp => .memberRoot true true
        | _ => .memberRoot false false, c, o) :: p.map (.expr, c, ·)
    | .assign op t v _ => [(if op == "=" then .assign .assign false false else .compound, c, t),
        (.expr, c, v)]
    | .update t _ => [(.updateOp, c, t)]
    | .await a _ => [(.expr, c, a)]
    | .func k name ps body eb sp =>
      let c1 := if k == .expression && !name.isEmpty then c.push ⟨sp, .fnName⟩ else c
      let cp := (c1.enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩
      ps.map (.decl .parameter [], cp, ·) ++
        body.map (.expr, cp.enter ⟨sp, .fnBody⟩ (k == .arrow) eb, ·)
    | .cls d name sup ms sp =>
      let c1 := if !d && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c
      (sup ++ ms).map (.expr, c1.push ⟨sp, .classBody⟩, ·)
    | .field _ _ ke v _ => (ke ++ v).map (.expr, c, ·)
    | .method _ _ _ ke f _ => ke.map (.expr, c, ·) ++ [(.expr, c, f)]
    | .staticBlock body sp => body.map (.expr, c.enter ⟨sp, .staticBlock⟩ false, ·)
    | .varDecl k ds _ => ds.flatMap (fun
      | .declarator t i _ => (.decl (Es.varForm k) i, c, t) :: i.map (.expr, c, ·)
      | d => [(.expr, c, d)])
    | .declarator t i _ => (.decl .let_ i, c, t) :: i.map (.expr, c, ·)
    | .block body sp => body.map (.expr, c.push ⟨sp, .block⟩, ·)
    | .forStmt head body sp => head.map (.expr, c.push ⟨sp, .forScope⟩, ·) ++
        [(.expr, c.push ⟨sp, .forScope⟩, body)]
    | .forInOf _ l r body sp => [(.assign .assign true false, c.push ⟨sp, .forScope⟩, l),
        (.expr, c.push ⟨sp, .forScope⟩, r), (.expr, c.push ⟨sp, .forScope⟩, body)]
    | .catchClause ps body sp => ps.map (.decl .catchParameter [], c.push ⟨sp, .catchScope⟩, ·) ++
        body.map (.expr, c.push ⟨sp, .catchScope⟩, ·)
    | .switchStmt d cs sp => (.expr, c, d) :: cs.map (.expr, c.push ⟨sp, .switchScope⟩, ·)
    | .labeled d body sp => [(.expr, c.label d sp, body)]
    | _ => []

/-- The walks of a node are those of its parts, in the same positions. -/
theorem calls_parts (m : Es.Mode) (c : Es.Ctx) (e : Es) :
    (calls m c e).map (fun x => (isDecl x.1, x.2.2)) = parts (isDecl m) e := by
  cases e with
  | varDecl k ds sp =>
    have key : ∀ ds : List Es, ((ds.flatMap (fun
      | .declarator t i _ => (Es.Mode.decl (Es.varForm k) i, c, t) :: i.map (Es.Mode.expr, c, ·)
      | d => [(Es.Mode.expr, c, d)])).map (fun x => (isDecl x.1, x.2.2))) =
        ds.flatMap (fun
          | .declarator t i _ => (true, t) :: i.map (false, ·)
          | d => [(false, d)]) := by
      intro ds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        rw [List.flatMap_cons, List.map_append, ih, List.flatMap_cons]
        cases d <;> simp [isDecl, Function.comp_def]
    cases m <;> first | rfl | exact key ds
  | assign op t v sp => cases m <;> by_cases h : op = "=" <;> simp [calls, parts, isDecl, h]
  | _ => cases m <;> simp [calls, parts, isDecl, Es.Mode.base, Function.comp_def]

/-- What an item that the walk of a node adds by itself is, if it is a reference or a declaration:
    one of `uses`, or one of `declared`; the name of a class expression is declared in the class
    scope of that class expression. -/
def Own (b : Bool) (e : Es) (it : Item) : Prop :=
  (∀ n sp r c h u p, it = .ref n sp r c h u p → ⟨n, sp⟩ ∈ uses b e) ∧
  (∀ n sp f c i, it = .decl n sp f c i → ⟨n, sp⟩ ∈ declared b e ∧
    ∀ ns sup ms s, e = .cls false ns sup ms s → f = .className ∧ ∃ c0 : Es.Ctx,
      c = c0.push ⟨s, .classScope⟩)

theorem ex_cons {α : Type} {a : α} {l : List α} {p : α → Prop} :
    (∃ x ∈ a :: l, p x) ↔ p a ∨ ∃ x ∈ l, p x := by simp
theorem ex_append {α : Type} {l l' : List α} {p : α → Prop} :
    (∃ x ∈ l ++ l', p x) ↔ (∃ x ∈ l, p x) ∨ ∃ x ∈ l', p x := by
  simp only [List.mem_append, or_and_right, exists_or]
theorem ex_map {α β : Type} {f : α → β} {l : List α} {p : β → Prop} :
    (∃ x ∈ l.map f, p x) ↔ ∃ a ∈ l, p (f a) := by
  constructor
  · rintro ⟨_, h, hp⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
    exact ⟨a, ha, hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨_, List.mem_map_of_mem ha, hp⟩
theorem ex_nil {α : Type} {p : α → Prop} : (∃ x ∈ ([] : List α), p x) ↔ False := by simp

theorem mem_walkDecls {k : VarKind} {c : Es.Ctx} {ds : List Es} {it : Item} :
    it ∈ walkDecls k c ds ↔ ∃ x ∈ ds.flatMap (fun
      | .declarator t i _ => (Es.Mode.decl (Es.varForm k) i, c, t) :: i.map (Es.Mode.expr, c, ·)
      | d => [(Es.Mode.expr, c, d)]), it ∈ walk x.1 x.2.1 x.2.2 := by
  induction ds with
  | nil => simp [walkDecls]
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.mem_append, or_and_right, exists_or, ← ih]
    cases d <;> simp only [walkDecls, List.mem_append, mem_walkList, ex_cons, ex_map, ex_nil,
      or_false, or_assoc]

theorem own_absurd {b : Bool} {e : Es} {it : Item} (h1 : ∀ n sp r c h u p, it ≠ .ref n sp r c h u p)
    (h2 : ∀ n sp f c i, it ≠ .decl n sp f c i) : Own b e it :=
  ⟨fun _ _ _ _ _ _ _ h => (h1 _ _ _ _ _ _ _ h).elim, fun _ _ _ _ _ h => (h2 _ _ _ _ _ h).elim⟩

theorem own_await {b : Bool} {e : Es} {it : Item} {sp : Span} {c : Es.Ctx}
    (h : it ∈ awaitItems sp c) : Own b e it := by
  simp only [awaitItems, List.mem_cons] at h
  rcases h with h | h
  · subst h; exact own_absurd (by simp) (by simp)
  · split at h
    · split at h
      · rw [List.mem_singleton] at h; subst h; exact own_absurd (by simp) (by simp)
      · cases h
    · cases h

/-- The walk of a node contains the walks of its parts, and nothing else than items of the node
    itself. -/
theorem mem_walk (m : Es.Mode) (c : Es.Ctx) (e : Es) (it : Item) :
    ((∃ x ∈ calls m c e, it ∈ walk x.1 x.2.1 x.2.2) → it ∈ walk m c e) ∧
    (it ∈ walk m c e → Own (isDecl m) e it ∨
      ∃ x ∈ calls m c e, it ∈ walk x.1 x.2.1 x.2.2) := by
  have pass : ∀ {A B C O : Prop}, (A ↔ B) → (C → O) → ((A → C ∨ B) ∧ (C ∨ B → O ∨ A)) :=
    fun h h' => ⟨fun a => .inr (h.mp a), fun x => x.elim (fun c => .inl (h' c)) (fun b => .inr (h.mpr b))⟩
  cases e with
  | varDecl k ds sp =>
    cases m <;> simp only [calls, isDecl, ex_nil, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [walk, mem_walkDecls, List.not_mem_nil, false_imp_iff, and_true] <;>
      exact ⟨id, .inr⟩
  | ident n sp =>
    cases m <;> simp only [calls, isDecl, walk, ex_nil, false_imp_iff, true_and, or_false,
      List.mem_singleton, Bool.false_eq_true, ↓reduceIte] <;>
      (rintro rfl
       exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩ <;> simp [uses],
        by rintro _ _ _ _ _ ⟨⟩ <;> exact ⟨by simp [declared], by rintro _ _ _ _ ⟨⟩⟩⟩)
  | assign op t v sp =>
    cases m <;> by_cases h : (op == "=") = true <;>
      simp only [calls, isDecl, ex_nil, ex_cons, h, Bool.false_eq_true, ↓reduceIte, or_false] <;>
      simp only [walk, h, List.mem_append, List.not_mem_nil, false_imp_iff, and_true,
        Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨id, .inr⟩
  | func k name ps body eb sp =>
    cases m <;> simp only [calls, isDecl, ex_nil, ex_append, ex_map, Bool.false_eq_true,
        ↓reduceIte] <;>
      simp only [walk, mem_walkList, List.mem_append, List.not_mem_nil, false_imp_iff, and_true,
        or_assoc] <;> first
        | exact .inr
        | exact id
        | (refine pass Iff.rfl fun h => ?_
           obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
           cases k
           case arrow => cases h
           all_goals
             have h := List.mem_singleton.mp h
             subst h
             exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩,
               by rintro _ _ _ _ _ ⟨⟩; exact ⟨hi, by rintro _ _ _ _ ⟨⟩⟩⟩)
  | cls d name sup ms sp =>
    cases m <;> simp only [calls, isDecl, ex_nil, ex_append, ex_map, Bool.false_eq_true,
        ↓reduceIte, List.map_append] <;>
      simp only [walk, mem_walkList, List.mem_append, List.not_mem_nil, false_imp_iff,
        and_true] <;> first
        | exact .inr
        | exact id
        | (rw [or_assoc]
           refine pass Iff.rfl fun h => ?_
           rcases h with h | h
           · obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
             cases d <;> simp at h
             · rcases h with h | h <;> subst h
               · exact own_absurd (by simp) (by simp)
               · exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩, by
                  rintro _ _ _ _ _ ⟨⟩
                  exact ⟨by simpa [declared] using hi, by rintro _ _ _ _ ⟨⟩; exact ⟨rfl, _, rfl⟩⟩⟩
             · subst h
               exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩, by
                  rintro _ _ _ _ _ ⟨⟩
                  exact ⟨by simpa [declared] using hi, by rintro _ _ _ _ ⟨⟩⟩⟩
           · rw [List.mem_singleton] at h; subst h; exact own_absurd (by simp) (by simp))
  | importDecl src specs imp sp =>
    cases m <;> simp only [calls, isDecl, ex_nil, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [walk, List.not_mem_nil, false_imp_iff, or_false, true_and] <;> first
        | trivial
        | (intro h
           obtain ⟨⟨i, t⟩, hi, h⟩ := List.mem_map.mp h
           subst h
           exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩, by
              rintro _ _ _ _ _ ⟨⟩
              exact ⟨List.mem_map.mpr ⟨_, hi, rfl⟩, by rintro _ _ _ _ ⟨⟩⟩⟩)
  | exportNamed ls sp =>
    cases m <;> simp only [calls, isDecl, ex_nil, Bool.false_eq_true, ↓reduceIte] <;>
      simp only [walk, List.not_mem_nil, false_imp_iff, or_false, true_and] <;> first
        | trivial
        | (intro h
           obtain ⟨x, hx, h⟩ := List.mem_flatMap.mp h
           cases x <;> simp at h
           subst h
           exact ⟨by rintro _ _ _ _ _ _ _ ⟨⟩; exact List.mem_filterMap.mpr ⟨_, hx, rfl⟩, by
              rintro _ _ _ _ _ ⟨⟩⟩)
  | _ =>
    cases m <;> simp only [calls, isDecl, ex_nil, ex_cons, ex_append, ex_map, Bool.false_eq_true,
        ↓reduceIte, Es.Mode.base, List.map_append, or_false] <;>
      simp only [walk, mem_walkList, List.mem_append, List.not_mem_nil, false_imp_iff, or_assoc,
        and_true, Es.Mode.base] <;>
    first
      | trivial
      | exact id
      | exact .inr
      | exact ⟨id, .inr⟩
      | (refine pass Iff.rfl fun h => ?_
         first
          | exact own_await h
          | (split at h
             · simp only [List.mem_singleton] at h; subst h; exact own_absurd (by simp) (by simp)
             · cases h))

/-! ## The analysis finds exactly the references and the declared names -/

theorem uses_walk {m : Es.Mode} {c : Es.Ctx} {e : Es} {i : Ident} (h : i ∈ uses (isDecl m) e) :
    ∃ x ∈ refs (walk m c e), x.name = i.name ∧ x.sp = i.span := by
  cases e with
  | ident n sp =>
    cases m <;> simp only [isDecl, uses, List.mem_singleton, List.not_mem_nil] at h <;>
      (subst h; simp [walk, refs])
  | exportNamed ls sp =>
    cases m <;> simp only [isDecl, uses, List.mem_filterMap, List.not_mem_nil] at h <;>
      (obtain ⟨x, hx, h⟩ := h
       cases x <;> simp at h
       subst h
       refine ⟨⟨_, _, .read, c, true, false, false⟩, ?_, rfl, rfl⟩
       simp only [refs, walk]
       exact List.mem_filterMap.mpr ⟨_, List.mem_flatMap.mpr ⟨_, hx, List.mem_singleton.mpr rfl⟩, rfl⟩)
  | _ => cases m <;> simp [isDecl, uses] at h

theorem declared_walk {m : Es.Mode} {c : Es.Ctx} {e : Es} {i : Ident}
    (h : i ∈ declared (isDecl m) e) :
    ∃ x ∈ decls (walk m c e), x.name = i.name ∧ x.sp = i.span := by
  suffices hs : ∃ f c' l, Item.decl i.name i.span f c' l ∈ walk m c e by
    obtain ⟨f, c', l, hs⟩ := hs
    exact ⟨⟨_, _, f, c', l⟩, List.mem_filterMap.mpr ⟨_, hs, rfl⟩, rfl, rfl⟩
  cases e with
  | ident n sp =>
    cases m <;> simp only [isDecl, declared, List.mem_singleton, List.not_mem_nil] at h
    subst h
    exact ⟨_, _, _, List.mem_singleton.mpr rfl⟩
  | func k name ps body eb sp =>
    cases m <;> simp only [isDecl, declared, List.not_mem_nil] at h <;>
      (cases k
       case arrow => cases h
       case declaration =>
         exact ⟨.function_, c, [], by
           simp only [walk]
           exact List.mem_append_left _ (List.mem_append_left _
             (List.mem_flatMap.mpr ⟨i, h, List.mem_singleton.mpr rfl⟩))⟩
       case expression =>
         exact ⟨.functionName, c.push ⟨sp, .fnName⟩, [], by
           simp only [walk]
           exact List.mem_append_left _ (List.mem_append_left _
             (List.mem_flatMap.mpr ⟨i, h, List.mem_singleton.mpr rfl⟩))⟩)
  | cls d name sup ms sp =>
    cases m <;> simp only [isDecl, declared, List.not_mem_nil] at h <;>
      (cases d
       · exact ⟨.className, c.push ⟨sp, .classScope⟩, [], by
           simp only [walk]
           exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
             (List.mem_flatMap.mpr ⟨i, h, by simp⟩)))⟩
       · exact ⟨.class_, c, [], by
           simp only [walk]
           exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
             (List.mem_flatMap.mpr ⟨i, h, by simp⟩)))⟩)
  | importDecl src specs imp sp =>
    cases m <;> simp only [isDecl, declared, List.not_mem_nil] at h <;>
      (obtain ⟨⟨j, t⟩, hj, rfl⟩ := List.mem_map.mp h
       exact ⟨_, _, _, by simp only [walk]; exact List.mem_map.mpr ⟨_, hj, rfl⟩⟩)
  | _ => cases m <;> simp [isDecl, declared] at h

theorem parts_children {b b' : Bool} {e e' : Es} (h : (b', e') ∈ parts b e) :
    e' ∈ children e ∨ ∃ d ∈ children e, e' ∈ children d := by
  cases e with
  | varDecl k ds sp =>
    cases b with
    | true => simp [parts] at h
    | false =>
      simp only [parts, List.mem_flatMap] at h
      obtain ⟨d, hd, h⟩ := h
      cases d with
      | declarator t i s =>
        refine .inr ⟨_, hd, ?_⟩
        simp only [List.mem_cons, Prod.mk.injEq, List.mem_map] at h
        rcases h with ⟨_, rfl⟩ | ⟨_, h, _, rfl⟩
        · simp [children]
        · simp [children, h]
      | _ =>
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        exact .inl (by rw [h.2]; exact hd)
  | _ =>
    left
    cases b <;> simp [parts] at h <;> simp [children] <;> grind

theorem parts_lt {b b' : Bool} {e e' : Es} (h : (b', e') ∈ parts b e) : sizeOf e' < sizeOf e := by
  rcases parts_children h with h | ⟨d, hd, h⟩
  · exact sizeOf_lt_of_mem_children h
  · exact Nat.lt_trans (sizeOf_lt_of_mem_children h) (sizeOf_lt_of_mem_children hd)

/-- A part is a node of the tree. -/
theorem parts_sub {b b' : Bool} {e e' : Es} (h : (b', e') ∈ parts b e) : Sub e' e := by
  rcases parts_children h with h | ⟨d, hd, h⟩
  · exact .child h (.refl _)
  · exact .child hd (.child h (.refl _))

/-- A node that stands in another one occurs in it. -/
theorem stands_sub {b b' : Bool} {e e' : Es} (h : Stands b e b' e') : Sub e' e := by
  induction h with
  | refl => exact .refl _
  | step hp _ ih => exact ih.trans (parts_sub hp)

/-- The analysis of a node contains the analysis of every node that stands in it. -/
theorem stands_walk {b b' : Bool} {e e' : Es} (h : Stands b e b' e') : ∀ (m : Es.Mode)
    (c : Es.Ctx), isDecl m = b → ∃ m' c', isDecl m' = b' ∧
      ∀ it ∈ walk m' c' e', it ∈ walk m c e := by
  induction h with
  | refl b e => exact fun m c hm => ⟨m, c, hm, fun _ h => h⟩
  | step hp _ ih =>
    intro m c hm
    rw [← hm, ← calls_parts m c, List.mem_map] at hp
    obtain ⟨x, hx, he⟩ := hp
    injection he with h1 h2
    obtain ⟨m', c', hm', hsub⟩ := ih x.1 x.2.1 h1
    exact ⟨m', c', hm', fun it hit => (mem_walk m c _ it).1 ⟨x, hx, by rw [h2]; exact hsub it hit⟩⟩

/-- Every item of the analysis is an item that a node standing in the analysed one adds by
    itself. -/
theorem walk_stands (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx), ∀ it ∈ walk m c e,
    ∃ b' e', Stands (isDecl m) e b' e' ∧ Own b' e' it := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c it hit
    rcases (mem_walk m c e it).2 hit with h | ⟨x, hx, h⟩
    · exact ⟨_, _, .refl _ _, h⟩
    · have hp : (isDecl x.1, x.2.2) ∈ parts (isDecl m) e := by
        rw [← calls_parts m c]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨b', e', hs, ho⟩ := ih x.2.2 (parts_lt hp) x.1 x.2.1 it h
      exact ⟨b', e', .step hp hs, ho⟩

/-- **The references of the analysis are the identifier references of the tree** (ECMA-262
    IdentifierReference, sec-resolvebinding): none is left out and none is added. -/
theorem walk_refs (m : Es.Mode) (c : Es.Ctx) (e : Es) (n : String) (sp : Span) :
    (∃ x ∈ refs (walk m c e), x.name = n ∧ x.sp = sp) ↔ Uses (isDecl m) e ⟨n, sp⟩ := by
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hx
    obtain ⟨b', e', hs, ho⟩ := walk_stands e m c it hit
    refine ⟨b', e', hs, ?_⟩
    cases it <;> cases hi
    exact ho.1 _ _ _ _ _ _ _ rfl
  · rintro ⟨b', e', hs, hi⟩
    obtain ⟨m', c', rfl, hsub⟩ := stands_walk hs m c rfl
    obtain ⟨x, hx, h⟩ := uses_walk (c := c') hi
    obtain ⟨it, h1, h2⟩ := List.mem_filterMap.mp hx
    exact ⟨x, List.mem_filterMap.mpr ⟨it, hsub it h1, h2⟩, h⟩

/-- **The declarations of the analysis are the declared names of the tree** (ECMA-262 BoundNames). -/
theorem walk_decls (m : Es.Mode) (c : Es.Ctx) (e : Es) (n : String) (sp : Span) :
    (∃ d ∈ decls (walk m c e), d.name = n ∧ d.sp = sp) ↔ Binds (isDecl m) e ⟨n, sp⟩ := by
  constructor
  · rintro ⟨x, hx, rfl, rfl⟩
    obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hx
    obtain ⟨b', e', hs, ho⟩ := walk_stands e m c it hit
    refine ⟨b', e', hs, ?_⟩
    cases it <;> cases hi
    exact (ho.2 _ _ _ _ _ rfl).1
  · rintro ⟨b', e', hs, hi⟩
    obtain ⟨m', c', rfl, hsub⟩ := stands_walk hs m c rfl
    obtain ⟨x, hx, h⟩ := declared_walk (c := c') hi
    obtain ⟨it, h1, h2⟩ := List.mem_filterMap.mp hx
    exact ⟨x, List.mem_filterMap.mpr ⟨it, hsub it h1, h2⟩, h⟩

/-- The references of the statements of a script, or of a template expression. -/
theorem analyze_refs (roots : List Es) (n : String) (sp : Span) :
    (∃ x ∈ refs (analyze roots), x.name = n ∧ x.sp = sp) ↔ ∃ r ∈ roots, Uses false r ⟨n, sp⟩ := by
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hx
    obtain ⟨r, hr, hit⟩ := mem_walkList.mp hit
    exact ⟨r, hr, (walk_refs .expr _ r n sp).mp ⟨x, List.mem_filterMap.mpr ⟨it, hit, hi⟩, h⟩⟩
  · rintro ⟨r, hr, hu⟩
    obtain ⟨x, hx, h⟩ := (walk_refs .expr Es.Ctx.root r n sp).mpr hu
    obtain ⟨it, hit, hi⟩ := List.mem_filterMap.mp hx
    exact ⟨x, List.mem_filterMap.mpr ⟨it, mem_walkList.mpr ⟨r, hr, hit⟩, hi⟩, h⟩

end SvelteStatic.Pkg03Scoping01
