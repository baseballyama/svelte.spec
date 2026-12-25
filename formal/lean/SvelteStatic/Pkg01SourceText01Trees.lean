/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: what mode determination reads in the syntax
  tree of a JavaScript fragment (sec-containstoplevelawait, sec-freerunereference), stated on the
  constructors of the tree and proved equal to what the scope analysis (`Es.walk`) records.

  * `kids` gives the children of a node with the position in which each is read (`Pos`: evaluated,
    or bound by a declaration) and the names that a function node binds as parameters around them;
  * `Occ` says that a name occurs in an evaluated position (an identifier reference, or the name
    of a class expression), at any depth, inside which functions with which parameter names;
  * `legal` is the part of the syntax of ECMA-262 that the statements need (a pattern where a
    pattern is required, no `await` in a parameter list or a class static block, the span of a
    node inside the span of its parent); it is decidable, and the command `check-mode` evaluates
    it on every input;
  * `walk_split` splits the analysis of a node into its own items and those of its children, and
    `occ_recorded`, `recorded_occ`, `await_recorded` and `await_of_recorded` are the two
    directions for occurrences and for `await` expressions.

  ECMAScript syntax stays an oracle: the tree is a parameter of every definition and theorem.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.UnifiedFull
import SvelteStatic.EsFnTheorems

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified

/-! ## Positions, children, occurrences -/

/-- How a node of the tree is read (sec-freerunereference: "a position where ECMA-262 evaluates it
    as a reference ... not as a property name or a declared name"): evaluated, or as the binding
    pattern of a declaration. -/
inductive Pos where
  | eval
  | bind
deriving Repr, DecidableEq, Inhabited

/-- A child of a node: its position, the names of the parameters of the node if the node is a
    function that contains it, and the child (sec-freerunereference). -/
abbrev Kid := Pos × List String × Es

/-- Children in evaluated positions (sec-freerunereference). -/
def evals (l : List Es) : List Kid := l.map (fun e => (.eval, [], e))

/-- Children that are binding patterns (sec-freerunereference). -/
def binds (l : List Es) : List Kid := l.map (fun e => (.bind, [], e))

/-- The parts of a declarator of a variable declaration: its binding pattern and its initializer
    (sec-freerunereference). -/
def declKids : Es → List Kid
  | .declarator t i _ => (.bind, [], t) :: evals i
  | e => [(.eval, [], e)]

/-- Whether a node is an identifier (the local names of an export specifier,
    sec-freerunereference). -/
def isIdent : Es → Bool
  | .ident _ _ => true
  | _ => false

/-- The children of a node read at a position, with their positions (sec-freerunereference): the
    parameters of a function, the parameter of a `catch` clause and the target of a declarator
    are binding patterns; in a binding pattern the computed keys and the default values are
    evaluated; every other child is evaluated. The parts of the declarators of a variable
    declaration are children of the declaration; the local names of an export specifier are read
    by `Occ`. -/
def kids : Pos → Es → List Kid
  | .eval, .func _ _ ps body _ _ =>
    ps.map (fun e => (.bind, boundNamesList ps, e)) ++
      body.map (fun e => (.eval, boundNamesList ps, e))
  | .eval, .varDecl _ ds _ => ds.flatMap declKids
  | .eval, .declarator t i _ => (.bind, [], t) :: evals i
  | .eval, .catchClause ps body _ => binds ps ++ evals body
  | .eval, .exportNamed _ _ => []
  | .eval, e => evals (children e)
  | .bind, .objectPat ps _ => binds ps
  | .bind, .arrayPat es _ => binds es
  | .bind, .property ke v _ => evals ke ++ [(.bind, [], v)]
  | .bind, .defaultVal t v _ => [(.bind, [], t), (.eval, [], v)]
  | .bind, .rest a _ => [(.bind, [], a)]
  | .bind, _ => []

/-- `Here e cls n sp` (sec-freerunereference): the node `e`, evaluated, is an occurrence of the name
    `n` at `sp`: an identifier or the local name of an export specifier (`cls = false`), or a
    class expression with that name (`cls = true`, scope.dollar.class-expression). -/
inductive Here : Es → Bool → String → Span → Prop
  | ident {n : String} {sp : Span} : Here (.ident n sp) false n sp
  | exported {ls : List Es} {n : String} {sp s : Span} :
      .ident n sp ∈ ls → Here (.exportNamed ls s) false n sp
  | className {name : List Ident} {sup ms : List Es} {sp : Span} {i : Ident} :
      i ∈ name → Here (.cls false name sup ms sp) true i.name i.span

/-- `Occ p e cls n sp ps` (sec-freerunereference): in the tree `e` read at position `p`, the name
    `n` occurs at `sp` in an evaluated position (`Here`, at any depth); `ps` are the names bound
    by the parameters of the functions of `e` that contain the occurrence. -/
inductive Occ : Pos → Es → Bool → String → Span → List String → Prop
  | here {e : Es} {cls : Bool} {n : String} {sp : Span} : Here e cls n sp → Occ .eval e cls n sp []
  | inside {p q : Pos} {e k : Es} {ns ps : List String} {cls : Bool} {n : String} {sp : Span} :
      (q, ns, k) ∈ kids p e → Occ q k cls n sp ps → Occ p e cls n sp (ns ++ ps)

theorem declKids_lt {q : Pos} {ns : List String} {d k : Es} (h : (q, ns, k) ∈ declKids d) :
    sizeOf k < sizeOf d + 1 := by
  cases d <;> simp only [declKids, evals, List.mem_cons, List.mem_map, Prod.mk.injEq,
    List.not_mem_nil, or_false] at h <;>
    first
    | (obtain ⟨-, -, rfl⟩ := h; omega)
    | (rcases h with ⟨-, -, rfl⟩ | ⟨x, hx, -, -, rfl⟩
       · simp; omega
       · have := List.sizeOf_lt_of_mem hx; simp; omega)

/-- The children are smaller than the node. -/
theorem kids_lt {p q : Pos} {ns : List String} {e k : Es} (h : (q, ns, k) ∈ kids p e) :
    sizeOf k < sizeOf e := by
  have hc : ∀ {l : List Es} {q : Pos} {ns : List String} {k : Es},
      (q, ns, k) ∈ evals l → k ∈ l := by
    intro l q ns k h
    simp only [evals, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, -, -, rfl⟩ := h
    exact hx
  have hb : ∀ {l : List Es} {q : Pos} {ns : List String} {k : Es},
      (q, ns, k) ∈ binds l → k ∈ l := by
    intro l q ns k h
    simp only [binds, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, -, -, rfl⟩ := h
    exact hx
  cases p with
  | bind =>
    cases e <;> simp only [kids, List.not_mem_nil] at h
    case objectPat => have := List.sizeOf_lt_of_mem (hb h); simp; omega
    case arrayPat => have := List.sizeOf_lt_of_mem (hb h); simp; omega
    case property =>
      rcases List.mem_append.mp h with h | h
      · have := List.sizeOf_lt_of_mem (hc h); simp; omega
      · simp at h; obtain ⟨-, -, rfl⟩ := h; simp; omega
    case defaultVal =>
      simp at h; rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp <;> omega
    case rest => simp at h; obtain ⟨-, -, rfl⟩ := h; simp; omega
  | eval =>
    cases e
    case func =>
      simp only [kids, List.mem_append, List.mem_map, Prod.mk.injEq] at h
      rcases h with ⟨x, hx, -, -, rfl⟩ | ⟨x, hx, -, -, rfl⟩ <;>
        (have := List.sizeOf_lt_of_mem hx; simp; omega)
    case varDecl =>
      simp only [kids, List.mem_flatMap] at h
      obtain ⟨d, hd, h⟩ := h
      have h1 := declKids_lt h
      have h2 := List.sizeOf_lt_of_mem hd
      simp; omega
    case declarator =>
      simp only [kids, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨-, -, rfl⟩ | h
      · simp; omega
      · have := List.sizeOf_lt_of_mem (hc h); simp; omega
    case catchClause =>
      simp only [kids, List.mem_append] at h
      rcases h with h | h
      · have := List.sizeOf_lt_of_mem (hb h); simp; omega
      · have := List.sizeOf_lt_of_mem (hc h); simp; omega
    case exportNamed => simp [kids] at h
    all_goals exact sizeOf_lt_of_mem_children (hc h)

/-! ## The syntax that the statements need -/

/-- What `legal` requires of a node itself: a binding pattern where one is required, `await` only
    where `a` allows it, identifiers and `await` expressions that are not empty, declarators in a
    variable declaration, and identifiers as the local names of `export { ... }`
    (sec-containstoplevelawait; ECMA-262 13.3.3, 14.3, 16.2.3). -/
def nodeOk (a : Bool) : Pos → Es → Bool
  | _, .ident _ sp => sp.start < sp.stop
  | .eval, .await _ sp => a && sp.start < sp.stop
  | .eval, .cls false name _ _ _ => name.all (fun i => i.span.start < i.span.stop)
  | .eval, .exportNamed ls _ => ls.all (fun k => isIdent k && k.span.start < k.span.stop)
  | .eval, _ => true
  | .bind, .objectPat _ _ | .bind, .arrayPat _ _ | .bind, .property _ _ _
  | .bind, .defaultVal _ _ _ | .bind, .rest _ _ => true
  | .bind, _ => false

/-- Whether an `await` expression is allowed in a child: in the body of a function (ECMA-262
    decides there by the kind of the function), not in its parameters nor in a class static block
    (ECMA-262 15.1.1, 15.3.1, 15.8.1 and 15.7.1), and elsewhere as in the node
    (sec-containstoplevelawait). -/
def awaitOk (a : Bool) (q : Pos) : Es → Bool
  | .func _ _ _ _ _ _ => decide (q = .eval)
  | .staticBlock _ _ => false
  | _ => a

/-- The name spans that a node reads itself lie in the node (sec-annex-d-core: spans). -/
def namesIn : Es → Bool
  | .cls false name _ _ sp => name.all (fun i => within sp i.span)
  | .exportNamed ls sp => ls.all (fun k => within sp k.span)
  | _ => true

/-- The syntax tree of an ECMAScript fragment, as far as the statements of this package need it
    (`nodeOk`, `awaitOk`), with the span of every child inside the span of its parent. A decidable
    property of the answers of the syntax oracle; `check-mode` evaluates it
    (sec-containstoplevelawait, sec-freerunereference). -/
def legal (a : Bool) (p : Pos) (e : Es) : Bool :=
  nodeOk a p e && namesIn e &&
    (kids p e).attach.all (fun ⟨(q, _, k), _⟩ =>
      within e.span k.span && legal (awaitOk a q e) q k)
termination_by sizeOf e
decreasing_by exact kids_lt (by assumption)

theorem legal_node {a : Bool} {p : Pos} {e : Es} (h : legal a p e = true) :
    nodeOk a p e = true ∧ namesIn e = true := by
  rw [legal] at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem legal_kid {a : Bool} {p q : Pos} {ns : List String} {e k : Es}
    (h : legal a p e = true) (hk : (q, ns, k) ∈ kids p e) :
    within e.span k.span = true ∧ legal (awaitOk a q e) q k = true := by
  rw [legal] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_attach, forall_const, Subtype.forall] at h
  simpa using h.2 (q, ns, k) hk

/-! ## The analysis of a node, one level at a time -/

/-- The position of a mode of the analysis (sec-freerunereference). -/
def posOf : Es.Mode → Pos
  | .decl _ _ => .bind
  | _ => .eval

/-- One child as the analysis walks it. -/
abbrev Visit := Es.Mode × Es.Ctx × Es

/-- The children walked in mode `m` and context `c`. -/
def visits (m : Es.Mode) (c : Es.Ctx) (l : List Es) : List Visit := l.map (fun e => (m, c, e))

/-- The parts of a declarator as the analysis walks them. -/
def declVisits (k : VarKind) (c : Es.Ctx) : Es → List Visit
  | .declarator t i _ => (.decl (Es.varForm k) i, c, t) :: visits .expr c i
  | e => [(.expr, c, e)]

/-- The children of a node as the analysis walks them: with their mode and context
    (sec-scope-tree item 4; the recursive calls of `Es.walk`). -/
def steps (m : Es.Mode) (c : Es.Ctx) : Es → List Visit
  | .ident _ _ | .leaf _ _ | .lit _ _ | .importDecl _ _ _ _ => []
  | .objectPat ps _ | .arrayPat ps _ =>
    match m.base with
    | .expr => visits (.assign .assign false true) c ps
    | .assign r h _ => visits (.assign r h true) c ps
    | b => visits b c ps
  | .property ke v _ => visits .expr c ke ++ [(m.base, c, v)]
  | .defaultVal t v _ =>
    match m with
    | .decl _ init =>
      [(m, { c with bindable := isBindableCall v }, t),
        (.expr, { c with propsDefault := c.propsDefault || isPropsInit init }, v)]
    | _ => [(m.base, c, t), (.expr, c, v)]
  | .rest a _ => [(m.base, c, a)]
  | e => match m with
    | .decl _ _ => []
    | _ => match e with
      | .node _ ks _ => visits .expr c ks
      | .call f args _ _ => (.expr, c, f) ::
          visits .expr (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c) args
      | .new f args _ => (.expr, c, f) :: visits .expr c args
      | .member o p _ _ =>
        (match m with
          | .assign _ _ _ | .compound => .memberRoot true false
          | .memberRoot mu ur => .memberRoot mu ur
          | .updateOp => .memberRoot true true
          | _ => .memberRoot false false, c, o) :: visits .expr c p
      | .assign op t v _ =>
        [(if op == "=" then .assign .assign false false else .compound, c, t), (.expr, c, v)]
      | .update t _ => [(.updateOp, c, t)]
      | .await a _ => [(.expr, c, a)]
      | .func k name ps body eb sp =>
        visits (.decl .parameter []) (fnParamsCtx c k name sp) ps ++
          visits .expr (fnBodyCtx c k name sp eb) body
      | .cls decl name sup ms sp =>
        visits .expr ((if !decl && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c).push
          ⟨sp, .classBody⟩) (sup ++ ms)
      | .field _ _ ke v _ => visits .expr c (ke ++ v)
      | .method _ _ _ ke f _ => visits .expr c (ke ++ [f])
      | .staticBlock body sp => visits .expr (c.enter ⟨sp, .staticBlock⟩ false) body
      | .varDecl k ds _ => ds.flatMap (declVisits k c)
      | .declarator t i _ => (.decl .let_ i, c, t) :: visits .expr c i
      | .block body sp => visits .expr (c.push ⟨sp, .block⟩) body
      | .forStmt head body sp => visits .expr (c.push ⟨sp, .forScope⟩) (head ++ [body])
      | .forInOf _ l r body sp =>
        (.assign .assign true false, c.push ⟨sp, .forScope⟩, l) ::
          visits .expr (c.push ⟨sp, .forScope⟩) [r, body]
      | .catchClause ps body sp =>
        visits (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩) ps ++
          visits .expr (c.push ⟨sp, .catchScope⟩) body
      | .switchStmt d cs sp => (.expr, c, d) :: visits .expr (c.push ⟨sp, .switchScope⟩) cs
      | .labeled dollar body sp => [(.expr, c.label dollar sp, body)]
      | _ => []

/-- The items that the analysis records for a node itself (sec-identifier-resolution,
    sec-containstoplevelawait; the items that `Es.walk` adds to those of the children). -/
def own (m : Es.Mode) (c : Es.Ctx) : Es → List Item
  | .ident n sp => walk m c (.ident n sp)
  | e => match m with
    | .decl _ _ => []
    | _ => match e with
      | .new f _ sp => if isClassExpr f then [.newClass sp c] else []
      | .await _ sp => awaitItems sp c
      | .func k name _ _ _ sp => fnNameItems c k name sp
      | .cls decl name _ ms sp =>
        name.flatMap (fun i =>
          if decl then [Item.decl i.name i.span .class_ c []]
          else [Item.classExpr i.name i.span c,
            Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) ++
          [.classNode decl ms sp c]
      | .forInOf isAwait _ _ _ sp => if isAwait then [Item.await sp c true] else []
      | .labeled dollar _ sp => if dollar then [Item.label sp] else []
      | .importDecl s specs im sp => walk m c (.importDecl s specs im sp)
      | .exportNamed ls sp => walk m c (.exportNamed ls sp)
      | _ => []

theorem mem_walkList {m : Es.Mode} {c : Es.Ctx} {it : Item} {l : List Es} :
    it ∈ walkList m c l ↔ ∃ s ∈ visits m c l, it ∈ walk s.1 s.2.1 s.2.2 := by
  induction l with
  | nil => simp [walkList, visits]
  | cons e es ih => simp [walkList, visits] at ih ⊢; simp [ih]

theorem mem_walkDecls {k : VarKind} {c : Es.Ctx} {it : Item} {l : List Es} :
    it ∈ walkDecls k c l ↔ ∃ s ∈ l.flatMap (declVisits k c), it ∈ walk s.1 s.2.1 s.2.2 := by
  induction l with
  | nil => simp [walkDecls]
  | cons e es ih =>
    have hs : (∃ s ∈ (e :: es).flatMap (declVisits k c), it ∈ walk s.1 s.2.1 s.2.2) ↔
        (∃ s ∈ declVisits k c e, it ∈ walk s.1 s.2.1 s.2.2) ∨
          (∃ s ∈ es.flatMap (declVisits k c), it ∈ walk s.1 s.2.1 s.2.2) := by
      simp only [List.flatMap_cons, List.mem_append, or_and_right, exists_or]
    rw [hs, ← ih]
    cases e <;> simp only [walkDecls, declVisits, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, exists_eq_left, mem_walkList, or_and_right, exists_or]

/-- The items of a list of visits. -/
def Items (l : List Visit) (it : Item) : Prop := ∃ s ∈ l, it ∈ walk s.1 s.2.1 s.2.2

theorem items_nil {it : Item} : Items [] it ↔ False := by simp [Items]

theorem items_cons {s : Visit} {l : List Visit} {it : Item} :
    Items (s :: l) it ↔ it ∈ walk s.1 s.2.1 s.2.2 ∨ Items l it := by
  simp [Items]

theorem items_append {l l' : List Visit} {it : Item} :
    Items (l ++ l') it ↔ Items l it ∨ Items l' it := by
  simp [Items, or_and_right, exists_or]

theorem visits_append {m : Es.Mode} {c : Es.Ctx} {l l' : List Es} :
    visits m c (l ++ l') = visits m c l ++ visits m c l' := by simp [visits]

theorem visits_cons {m : Es.Mode} {c : Es.Ctx} {e : Es} {l : List Es} :
    visits m c (e :: l) = (m, c, e) :: visits m c l := rfl

theorem visits_nil {m : Es.Mode} {c : Es.Ctx} : visits m c [] = [] := rfl

/-- **The analysis of a node is what the node records itself and the analysis of its children**
    (sec-scope-tree item 4). -/
theorem walk_split (m : Es.Mode) (c : Es.Ctx) (e : Es) (it : Item) :
    it ∈ walk m c e ↔ it ∈ own m c e ∨ Items (steps m c e) it := by
  have hl : ∀ {m : Es.Mode} {c : Es.Ctx} {l : List Es},
      it ∈ walkList m c l ↔ Items (visits m c l) it := mem_walkList
  have hd : ∀ {k : VarKind} {c : Es.Ctx} {l : List Es},
      it ∈ walkDecls k c l ↔ Items (l.flatMap (declVisits k c)) it := mem_walkDecls
  cases e
  case func k name ps body eb sp =>
    cases m
    case decl => simp [walk, own, steps, items_nil]
    all_goals
      rw [walk_func (by intros; simp)]
      simp only [own, steps, List.mem_append, hl, items_append, or_assoc]
  case assign op t v sp =>
    cases m <;> simp only [walk, own, steps, List.mem_append, items_cons, items_nil, or_false,
      false_or, List.not_mem_nil] <;> split <;> simp_all
  all_goals
    cases m <;> simp only [walk, own, steps, Mode.base, List.mem_append, hl, hd, items_append,
      items_cons, items_nil, visits_append, visits_cons, visits_nil, or_false, false_or,
      List.not_mem_nil, or_assoc]

/-! ## Contexts of the children -/

/-- Whether the child of `e` at position `q` is in a new function body (sec-functiondepth step 5:
    the body of a function or a class static block). -/
def inBody (q : Pos) : Es → Bool
  | .func _ _ _ _ _ _ => decide (q = .eval)
  | .staticBlock _ _ => true
  | _ => false

/-- What the context `c'` of a child of `e` adds to the context `c` of `e`: scopes that `e`
    creates, at most one function body, and, for the parameters `ns` of a function, the scope of
    the parameters, where they are declared (sec-scope-tree item 4, sec-functiondepth). -/
structure Into (m : Es.Mode) (c : Es.Ctx) (e : Es) (q : Pos) (ns : List String) (c' : Es.Ctx) :
    Prop where
  chain : ∃ l, c'.chain = l ++ c.chain ∧ ∀ s ∈ l, s.sp = e.span ∧ s.tag ≠ .outer
  same : inBody q e = false → c'.fns = c.fns
  body : inBody q e = true → ∃ x, c'.fns = x :: c.fns ∧ x.sp = e.span
  params : ∀ n ∈ ns, ∃ s ∈ c'.chain, s.tag ≠ .outer ∧ s.sp = e.span ∧
    ∃ sp cd, Item.decl n sp .parameter cd [] ∈ walk m c e ∧ declScopeOf .parameter cd = s

theorem into_plain {m : Es.Mode} {c c' : Es.Ctx} {e : Es} {q : Pos}
    (h1 : c'.chain = c.chain) (h2 : c'.fns = c.fns) (h3 : inBody q e = false) :
    Into m c e q [] c' :=
  ⟨⟨[], by simp [h1], by simp⟩, fun _ => h2, fun h => (by rw [h3] at h; cases h), by simp⟩

theorem into_push {m : Es.Mode} {c : Es.Ctx} {e : Es} {q : Pos} {t : ScopeTag}
    (ht : t ≠ .outer) (h3 : inBody q e = false) : Into m c e q [] (c.push ⟨e.span, t⟩) :=
  ⟨⟨[⟨e.span, t⟩], rfl, by simp [ht]⟩, fun _ => rfl, fun h => (by rw [h3] at h; cases h), by simp⟩

theorem into_label (m : Es.Mode) (c : Es.Ctx) (d : Bool) (b : Es) (sp : Span) :
    Into m c (.labeled d b sp) .eval [] (c.label d sp) := by
  unfold Es.Ctx.label
  split
  · exact into_push (e := .labeled d b sp) (by simp) rfl
  · exact into_plain rfl rfl rfl

theorem fnParams_chain (c : Es.Ctx) (k : FnKind) (name : List Ident) (sp : Span) :
    ∃ l, (fnParamsCtx c k name sp).chain = ⟨sp, .fnParams⟩ :: (l ++ c.chain) ∧
      ∀ s ∈ l, s.sp = sp ∧ s.tag ≠ .outer := by
  unfold fnParamsCtx; split
  · exact ⟨[⟨sp, .fnName⟩], rfl, by simp⟩
  · exact ⟨[], rfl, by simp⟩

theorem into_params {m : Es.Mode} (hm : posOf m = .eval) (c : Es.Ctx) (k : FnKind)
    (name : List Ident) (ps body : List Es) (eb : Bool) (sp : Span) :
    Into m c (.func k name ps body eb sp) .bind (boundNamesList ps) (fnParamsCtx c k name sp) := by
  have hm' : ∀ f i, m ≠ .decl f i := by rintro f i rfl; simp [posOf] at hm
  obtain ⟨l, h, hl⟩ := fnParams_chain c k name sp
  refine ⟨⟨⟨sp, .fnParams⟩ :: l, by simp [h], ?_⟩, fun _ => fnParamsCtx_fns c k name sp,
    fun h => by simp [inBody] at h, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨rfl, by simp⟩
    · exact hl s hs
  · intro n hn
    obtain ⟨s, cd, hd, hs⟩ := func_params_declared hm' c k name ps body eb sp n hn
    exact ⟨⟨sp, .fnParams⟩, by simp [h], by simp, rfl, s, cd, hd, hs⟩

theorem into_body {m : Es.Mode} (hm : posOf m = .eval) (c : Es.Ctx) (k : FnKind)
    (name : List Ident) (ps body : List Es) (eb : Bool) (sp : Span) :
    Into m c (.func k name ps body eb sp) .eval (boundNamesList ps) (fnBodyCtx c k name sp eb) := by
  have hp := into_params hm c k name ps body eb sp
  obtain ⟨l, h, hl⟩ := hp.chain
  have hc : (fnBodyCtx c k name sp eb).chain = ⟨sp, .fnBody⟩ :: (fnParamsCtx c k name sp).chain := rfl
  refine ⟨⟨⟨sp, .fnBody⟩ :: l, by simp [hc, h], ?_⟩, fun h => by simp [inBody] at h,
    fun _ => ⟨_, fnBodyCtx_fns c k name sp eb, rfl⟩, ?_⟩
  · intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨rfl, by simp⟩
    · exact hl s hs
  · intro n hn
    obtain ⟨s, hs, h⟩ := hp.params n hn
    exact ⟨s, by rw [hc]; exact List.mem_cons_of_mem _ hs, h⟩

/-- A list of visits corresponds to a list of children: the same nodes at the same positions, in
    contexts entered from the node. -/
def Match (m : Es.Mode) (c : Es.Ctx) (e : Es) (l : List Visit) (l' : List Kid) : Prop :=
  (∀ s ∈ l, ∃ ns, (posOf s.1, ns, s.2.2) ∈ l' ∧ Into m c e (posOf s.1) ns s.2.1) ∧
  (∀ k ∈ l', ∃ s ∈ l, posOf s.1 = k.1 ∧ s.2.2 = k.2.2 ∧ Into m c e k.1 k.2.1 s.2.1)

theorem match_nil {m : Es.Mode} {c : Es.Ctx} {e : Es} : Match m c e [] [] := by simp [Match]

theorem match_append {m : Es.Mode} {c : Es.Ctx} {e : Es} {a b : List Visit} {a' b' : List Kid}
    (h : Match m c e a a') (h' : Match m c e b b') : Match m c e (a ++ b) (a' ++ b') := by
  constructor
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨ns, hk, hi⟩ := h.1 s hs
      exact ⟨ns, List.mem_append_left _ hk, hi⟩
    · obtain ⟨ns, hk, hi⟩ := h'.1 s hs
      exact ⟨ns, List.mem_append_right _ hk, hi⟩
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · obtain ⟨s, hs, hi⟩ := h.2 k hk
      exact ⟨s, List.mem_append_left _ hs, hi⟩
    · obtain ⟨s, hs, hi⟩ := h'.2 k hk
      exact ⟨s, List.mem_append_right _ hs, hi⟩

theorem match_cons {m : Es.Mode} {c : Es.Ctx} {e : Es} {s : Visit} {k : Kid} {b : List Visit}
    {b' : List Kid} (h1 : posOf s.1 = k.1) (h2 : s.2.2 = k.2.2)
    (hi : Into m c e k.1 k.2.1 s.2.1) (h' : Match m c e b b') :
    Match m c e (s :: b) (k :: b') := by
  obtain ⟨m1, c1, e1⟩ := s
  obtain ⟨q, ns, e2⟩ := k
  cases h1; cases h2
  refine match_append (a := [_]) (a' := [_]) ⟨?_, ?_⟩ h'
  · intro s hs; cases List.mem_singleton.mp hs; exact ⟨ns, List.mem_singleton.mpr rfl, hi⟩
  · intro k hk; cases List.mem_singleton.mp hk; exact ⟨_, List.mem_singleton.mpr rfl, rfl, rfl, hi⟩

/-- A first child in a given context, then the others. -/
macro "first_kid" t:term : tactic =>
  `(tactic| (refine match_cons ?_ ?_ ?_ ?_; rfl; rfl; exact $t))

/-- A first child in the scope of the node, then the others. -/
macro "plain_kid" : tactic => `(tactic| first_kid (into_plain rfl rfl rfl))

theorem match_visits {m m' : Es.Mode} {c c' : Es.Ctx} {e : Es} {ns : List String} {q : Pos}
    (hq : posOf m' = q) (hi : Into m c e q ns c') (l : List Es) :
    Match m c e (visits m' c' l) (l.map (fun e => (q, ns, e))) := by
  induction l with
  | nil => exact match_nil
  | cons a l ih => exact match_cons hq rfl hi ih

theorem match_flat {m : Es.Mode} {c : Es.Ctx} {e : Es} {f : Es → List Visit} {g : Es → List Kid}
    (h : ∀ x, Match m c e (f x) (g x)) : ∀ l : List Es, Match m c e (l.flatMap f) (l.flatMap g)
  | [] => match_nil
  | x :: l => by
    simp only [List.flatMap_cons]
    exact match_append (h x) (match_flat h l)

theorem match_evals {m m' : Es.Mode} {c c' : Es.Ctx} {e : Es} (hq : posOf m' = .eval)
    (hi : Into m c e .eval [] c') (l : List Es) : Match m c e (visits m' c' l) (evals l) :=
  match_visits hq hi l

theorem match_binds {m m' : Es.Mode} {c c' : Es.Ctx} {e : Es} (hq : posOf m' = .bind)
    (hi : Into m c e .bind [] c') (l : List Es) : Match m c e (visits m' c' l) (binds l) :=
  match_visits hq hi l

/-- **The analysis visits exactly the children of `kids`, at their positions**
    (sec-freerunereference, sec-scope-tree item 4). -/
theorem steps_match (m : Es.Mode) (c : Es.Ctx) (e : Es) :
    Match m c e (steps m c e) (kids (posOf m) e) := by
  cases e
  case func k name ps body eb sp =>
    cases m
    case decl => exact match_nil
    all_goals
      exact match_append (match_visits rfl (into_params rfl c k name ps body eb sp) _)
        (match_visits rfl (into_body rfl c k name ps body eb sp) _)
  case varDecl k ds sp =>
    cases m
    case decl => exact match_nil
    all_goals
      refine match_flat (fun x => ?_) ds
      cases x
      case declarator =>
        exact match_cons rfl rfl (into_plain rfl rfl rfl) (match_visits rfl (into_plain rfl rfl rfl) _)
      all_goals (plain_kid; exact match_nil)
  case call f args o sp =>
    cases m
    case decl => exact match_nil
    all_goals
      refine match_cons rfl rfl (into_plain rfl rfl rfl) (match_evals rfl ?_ args)
      split <;> exact into_plain rfl rfl rfl
  case member o p k sp =>
    cases m
    case decl => exact match_nil
    all_goals
      plain_kid
      exact match_evals rfl (into_plain rfl rfl rfl) _
  case assign op t v sp =>
    cases m
    case decl => exact match_nil
    all_goals
      simp only [steps]
      split <;> (plain_kid; plain_kid; exact match_nil)
  case cls decl name sup ms sp =>
    cases m
    case decl => exact match_nil
    all_goals
      refine match_evals rfl ?_ _
      refine ⟨?_, fun _ => ?_, fun h => by simp [inBody] at h, by simp⟩
      · split
        · exact ⟨[⟨sp, .classBody⟩, ⟨sp, .classScope⟩], rfl, by simp [Es.span]⟩
        · exact ⟨[⟨sp, .classBody⟩], rfl, by simp [Es.span]⟩
      · split <;> rfl
  case staticBlock body sp =>
    cases m
    case decl => exact match_nil
    all_goals
      exact match_evals rfl ⟨⟨[⟨sp, .staticBlock⟩], rfl, by simp [Es.span]⟩,
        fun h => by simp [inBody] at h, fun _ => ⟨_, rfl, rfl⟩, by simp⟩ _
  case catchClause ps body sp =>
    cases m
    case decl => exact match_nil
    all_goals
      exact match_append (match_binds rfl (into_push (t := .catchScope) (by decide) rfl) _)
        (match_evals rfl (into_push (t := .catchScope) (by decide) rfl) _)
  case declarator t i sp =>
    cases m
    case decl => exact match_nil
    all_goals
      plain_kid
      exact match_evals rfl (into_plain rfl rfl rfl) _
  case block body sp =>
    cases m
    case decl => exact match_nil
    all_goals exact match_evals rfl (into_push (t := .block) (by decide) rfl) _
  case forStmt head body sp =>
    cases m
    case decl => exact match_nil
    all_goals exact match_evals rfl (into_push (t := .forScope) (by decide) rfl) _
  case forInOf a l r body sp =>
    cases m
    case decl => exact match_nil
    all_goals
      first_kid (into_push (t := .forScope) (by decide) rfl)
      exact match_evals rfl (into_push (t := .forScope) (by decide) rfl) _
  case switchStmt d cs sp =>
    cases m
    case decl => exact match_nil
    all_goals
      plain_kid
      exact match_evals rfl (into_push (t := .switchScope) (by decide) rfl) _
  case objectPat ps sp =>
    cases m
    case decl => exact match_binds rfl (into_plain rfl rfl rfl) _
    all_goals exact match_evals rfl (into_plain rfl rfl rfl) _
  case arrayPat ps sp =>
    cases m
    case decl => exact match_binds rfl (into_plain rfl rfl rfl) _
    all_goals exact match_evals rfl (into_plain rfl rfl rfl) _
  case property ke v sp =>
    cases m
    case decl =>
      refine match_append (match_evals rfl (into_plain rfl rfl rfl) _) ?_
      plain_kid
      exact match_nil
    all_goals
      show Match _ _ _ _ (evals (ke ++ [v]))
      rw [show evals (ke ++ [v]) = evals ke ++ evals [v] by simp [evals]]
      refine match_append (match_evals rfl (into_plain rfl rfl rfl) _) ?_
      plain_kid
      exact match_nil
  case defaultVal t v sp =>
    cases m
    all_goals (plain_kid; plain_kid; exact match_nil)
  case rest a sp =>
    cases m
    all_goals (plain_kid; exact match_nil)
  all_goals
    cases m
    all_goals first
      | exact match_nil
      | exact match_evals rfl (into_plain rfl rfl rfl) _
      | (plain_kid; exact match_nil)
      | (plain_kid; exact match_evals rfl (into_plain rfl rfl rfl) _)
      | (first_kid (into_label ..); exact match_nil)

/-! ## Occurrences are what the analysis records -/

/-- The occurrence that an item of the analysis records, if it records one: a reference, or the
    name of a class expression, with its context (sec-freerunereference). -/
def occOf : Item → Option (Bool × String × Span × Es.Ctx)
  | .ref n sp _ c _ _ _ => some (false, n, sp, c)
  | .classExpr n sp c => some (true, n, sp, c)
  | _ => none

theorem awaitItems_mem {sp : Span} {c : Es.Ctx} {it : Item} (h : it ∈ awaitItems sp c) :
    it = .await sp c false ∨ ∃ f, it = .arrowAwait f := by
  unfold awaitItems at h
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · right
    split at h
    · split at h
      · exact ⟨_, List.mem_singleton.mp h⟩
      · cases h
    · cases h

theorem fnNameItems_decl {c : Es.Ctx} {k : FnKind} {name : List Ident} {sp : Span} {it : Item}
    (h : it ∈ fnNameItems c k name sp) : ∃ n s f c' i, it = .decl n s f c' i := by
  simp only [fnNameItems, List.mem_flatMap] at h
  obtain ⟨i, _, h⟩ := h
  split at h
  · exact ⟨_, _, _, _, _, List.mem_singleton.mp h⟩
  · split at h
    · exact ⟨_, _, _, _, _, List.mem_singleton.mp h⟩
    · cases h

/-- A node records an occurrence itself exactly when it is one (`Here`),
    in its own context. -/
theorem own_occ {m : Es.Mode} {c c' : Es.Ctx} {e : Es} {it : Item} {cls : Bool} {n : String}
    {sp : Span} (h : it ∈ own m c e) (ho : occOf it = some (cls, n, sp, c')) :
    c' = c ∧ posOf m = .eval ∧ Here e cls n sp := by
  cases e
  case ident n' sp' =>
    cases m <;> simp only [own, walk, List.mem_singleton] at h <;> subst h <;>
      simp only [occOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ho <;>
      (obtain ⟨rfl, rfl, rfl, rfl⟩ := ho; exact ⟨rfl, rfl, .ident⟩)
  case await a sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      rcases awaitItems_mem h with rfl | ⟨f, rfl⟩ <;> simp [occOf] at ho
  case func k name ps body eb sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      (obtain ⟨_, _, _, _, _, rfl⟩ := fnNameItems_decl h; simp [occOf] at ho)
  case cls decl name sup ms sp' =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, List.mem_append, List.mem_flatMap, List.mem_singleton] at h
      rcases h with ⟨i, hi, h⟩ | rfl
      · split at h
        · cases List.mem_singleton.mp h; simp [occOf] at ho
        · rename_i hd
          have hd : decl = false := by simpa using hd
          subst hd
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · simp only [occOf, Option.some.injEq, Prod.mk.injEq] at ho
            obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
            exact ⟨rfl, rfl, .className hi⟩
          · simp [occOf] at ho
      · simp [occOf] at ho
  case new f args sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> simp [occOf] at ho
  case forInOf a l r b sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> simp [occOf] at ho
  case labeled a b sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;>
      simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h <;> simp [occOf] at ho
  case importDecl s specs im sp' =>
    cases m <;> simp only [own, walk, List.not_mem_nil, List.mem_map] at h <;>
      (obtain ⟨⟨i, t⟩, _, rfl⟩ := h; simp [occOf] at ho)
  case exportNamed ls sp' =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, walk, List.mem_flatMap] at h
      obtain ⟨k, hk, h⟩ := h
      split at h
      · cases List.mem_singleton.mp h
        simp only [occOf, Option.some.injEq, Prod.mk.injEq] at ho
        obtain ⟨rfl, rfl, rfl, rfl⟩ := ho
        exact ⟨rfl, rfl, .exported hk⟩
      · cases h
  all_goals cases m <;> simp [own] at h

/-- **Every occurrence is recorded** (sec-freerunereference): an identifier reference or class
    expression name of a tree, at any depth and in any function, is recorded by the analysis of
    the tree. -/
theorem occ_recorded {p : Pos} {e : Es} {cls : Bool} {n : String} {sp : Span} {ps : List String}
    (h : Occ p e cls n sp ps) : ∀ (m : Es.Mode) (c : Es.Ctx), posOf m = p →
      ∃ it ∈ walk m c e, ∃ c', occOf it = some (cls, n, sp, c') := by
  induction h with
  | @here e cls n sp h =>
   intro m c hm
   cases h with
   | ident => cases m <;> simp [posOf] at hm <;> simp [walk, occOf]
   | className hi =>
    rename_i name sup ms i
    refine ⟨.classExpr i.name i.span c, (walk_split m c _ _).mpr (.inl ?_), c, rfl⟩
    cases m <;> simp only [posOf, reduceCtorEq] at hm <;>
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, hi, by simp⟩)
   | exported hi =>
    refine ⟨.ref n sp .read c true false false, (walk_split m c _ _).mpr (.inl ?_), c, rfl⟩
    cases m <;> simp only [posOf, reduceCtorEq] at hm <;>
      (simp only [own, walk]; exact List.mem_flatMap.mpr ⟨_, hi, by simp⟩)
  | inside hk _ ih =>
    intro m c hm
    subst hm
    obtain ⟨s, hs, hp, he, _⟩ := (steps_match m c _).2 _ hk
    obtain ⟨it, hit, c', ho⟩ := ih s.1 s.2.1 hp
    exact ⟨it, (walk_split m c _ it).mpr (.inr ⟨s, hs, by rw [he]; exact hit⟩), c', ho⟩

/-- **Every recorded occurrence is one of the tree** (sec-freerunereference): what the analysis
    records as a reference or class expression name occurs in an evaluated position of the tree;
    each name `n'` that the parameters of an enclosing function bind is declared, as a parameter,
    in a scope of the chain of the occurrence that is inside the tree. -/
theorem recorded_occ (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {it : Item} {cls : Bool}
    {n : String} {sp : Span} {c' : Es.Ctx}, it ∈ walk m c e → occOf it = some (cls, n, sp, c') →
      ∃ ps, Occ (posOf m) e cls n sp ps ∧ (∃ l, c'.chain = l ++ c.chain) ∧
        ∀ n' ∈ ps, ∃ s ∈ c'.chain, s.tag ≠ .outer ∧
          ∃ spd cd, Item.decl n' spd .parameter cd [] ∈ walk m c e ∧
            declScopeOf .parameter cd = s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro m c it cls n sp c' hit ho
    rcases (walk_split m c e it).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨rfl, hp, hocc⟩ := own_occ h ho
      exact ⟨[], hp ▸ .here hocc, ⟨[], rfl⟩, by simp⟩
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      obtain ⟨ps, hocc, ⟨l, hl⟩, hps⟩ := ih s.2.2 (kids_lt hk) s.1 s.2.1 h ho
      obtain ⟨l', hl', _⟩ := hi.chain
      refine ⟨ns ++ ps, .inside hk hocc, ⟨l ++ l', by rw [hl, hl', List.append_assoc]⟩, ?_⟩
      intro n' hn'
      rcases List.mem_append.mp hn' with hn' | hn'
      · obtain ⟨s0, hs0, ht, _, spd, cd, hd, hsc⟩ := hi.params n' hn'
        exact ⟨s0, by rw [hl]; exact List.mem_append_right _ hs0, ht, spd, cd, hd, hsc⟩
      · obtain ⟨s0, hs0, ht, spd, cd, hd, hsc⟩ := hps n' hn'
        exact ⟨s0, hs0, ht, spd, cd, (walk_split m c e _).mpr (.inr ⟨s, hs, hd⟩), hsc⟩

/-! ## Spans -/

theorem within_iff {f a : Span} : within f a = true ↔ f.start ≤ a.start ∧ a.stop ≤ f.stop := by
  simp [within]

theorem within_trans {a b c : Span} (h : within a b = true) (h' : within b c = true) :
    within a c = true := by
  rw [within_iff] at *; omega

theorem within_self (a : Span) : within a a = true := by simp [within]

/-- An item that has a span and a context which the statements read: an occurrence or an `await`
    expression (sec-freerunereference, sec-containstoplevelawait). -/
def spot : Item → Option (Span × Es.Ctx)
  | .ref _ sp _ c _ _ _ | .classExpr _ sp c | .await sp c false => some (sp, c)
  | _ => none

theorem spot_of_occ {it : Item} {cls : Bool} {n : String} {sp : Span} {c : Es.Ctx}
    (h : occOf it = some (cls, n, sp, c)) : spot it = some (sp, c) := by
  cases it <;> simp only [occOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (obtain ⟨-, -, rfl, rfl⟩ := h; rfl)

theorem own_await {m : Es.Mode} {c c' : Es.Ctx} {e : Es} {sp : Span}
    (h : Item.await sp c' false ∈ own m c e) :
    c' = c ∧ posOf m = .eval ∧ ∃ a, e = .await a sp := by
  cases e
  case ident => cases m <;> simp [own, walk] at h
  case await a sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      rcases awaitItems_mem h with h | ⟨f, h⟩ <;> cases h <;> exact ⟨rfl, rfl, _, rfl⟩
  case func k name ps body eb sp' =>
    cases m <;> simp only [own, List.not_mem_nil] at h <;>
      (obtain ⟨_, _, _, _, _, h⟩ := fnNameItems_decl h; cases h)
  case cls decl name sup ms sp' =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, List.mem_append, List.mem_flatMap, List.mem_singleton, reduceCtorEq,
        or_false] at h
      obtain ⟨i, _, h⟩ := h
      split at h <;> simp at h
  case new => cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;> simp at h
  case forInOf => cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;> simp at h
  case labeled => cases m <;> simp only [own, List.not_mem_nil] at h <;> split at h <;> simp at h
  case importDecl => cases m <;> simp [own, walk] at h
  case exportNamed =>
    cases m
    case decl => simp [own] at h
    all_goals
      simp only [own, walk, List.mem_flatMap] at h
      obtain ⟨k, _, h⟩ := h
      split at h <;> simp at h
  all_goals cases m <;> simp [own] at h

theorem own_spot {a : Bool} {m : Es.Mode} {c c' : Es.Ctx} {e : Es} {it : Item} {sp : Span}
    (hl : legal a (posOf m) e = true) (h : it ∈ own m c e) (ho : spot it = some (sp, c')) :
    c' = c ∧ within e.span sp = true ∧ sp.start < sp.stop := by
  obtain ⟨hn, hs⟩ := legal_node hl
  have key : ∀ cls n, occOf it = some (cls, n, sp, c') →
      c' = c ∧ within e.span sp = true ∧ sp.start < sp.stop := by
    intro cls n ho
    obtain ⟨rfl, hp, hocc⟩ := own_occ h ho
    refine ⟨rfl, ?_⟩
    rw [hp] at hn
    cases hocc with
    | ident => exact ⟨within_self _, by simpa [nodeOk] using hn⟩
    | className hi =>
      simp only [nodeOk, List.all_eq_true, decide_eq_true_eq] at hn
      simp only [namesIn, List.all_eq_true] at hs
      exact ⟨hs _ hi, hn _ hi⟩
    | exported hi =>
      simp only [nodeOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hn
      simp only [namesIn, List.all_eq_true] at hs
      exact ⟨hs _ hi, (hn _ hi).2⟩
  cases it <;> simp only [spot, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ho
  case ref => obtain ⟨rfl, rfl⟩ := ho; exact key _ _ rfl
  case classExpr => obtain ⟨rfl, rfl⟩ := ho; exact key _ _ rfl
  case await sp1 c1 fa =>
    cases fa <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at ho
    obtain ⟨rfl, rfl⟩ := ho
    obtain ⟨rfl, hp, a', rfl⟩ := own_await h
    rw [hp] at hn
    simp only [nodeOk, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact ⟨rfl, within_self _, hn.2⟩

/-- **Where an item of the analysis is** (sec-annex-d-core: spans): an occurrence or `await`
    expression of a tree lies in the span of the tree and is not empty; the scopes and function
    bodies that its context adds to the context of the tree are created by nodes of the tree. -/
theorem spot_in (e : Es) : ∀ (a : Bool) (m : Es.Mode) (c : Es.Ctx) {it : Item} {sp : Span}
    {c' : Es.Ctx}, legal a (posOf m) e = true → it ∈ walk m c e → spot it = some (sp, c') →
      within e.span sp = true ∧ sp.start < sp.stop ∧
        (∃ l, c'.chain = l ++ c.chain ∧ ∀ s ∈ l, within e.span s.sp = true ∧ s.tag ≠ .outer) ∧
        ∃ l, c'.fns = l ++ c.fns ∧ ∀ x ∈ l, within e.span x.sp = true := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro a m c it sp c' hl hit ho
    rcases (walk_split m c e it).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨rfl, h1, h2⟩ := own_spot hl h ho
      exact ⟨h1, h2, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩⟩
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      obtain ⟨hw, hl'⟩ := legal_kid hl hk
      obtain ⟨h1, h2, ⟨l, hc, hcs⟩, ⟨l2, hf, hfs⟩⟩ := ih s.2.2 (kids_lt hk) _ s.1 s.2.1 hl' h ho
      obtain ⟨l', hc', hcs'⟩ := hi.chain
      refine ⟨within_trans hw h1, h2, ⟨l ++ l', by rw [hc, hc', List.append_assoc], ?_⟩, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨within_trans hw (hcs x hx).1, (hcs x hx).2⟩
        · rw [(hcs' x hx).1]; exact ⟨within_self _, (hcs' x hx).2⟩
      · cases hb : inBody (posOf s.1) e with
        | false =>
          exact ⟨l2, by rw [hf, hi.same hb], fun x hx => within_trans hw (hfs x hx)⟩
        | true =>
          obtain ⟨x0, hx0, hsp⟩ := hi.body hb
          refine ⟨l2 ++ [x0], by rw [hf, hx0]; simp, ?_⟩
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact within_trans hw (hfs x hx)
          · cases List.mem_singleton.mp hx; rw [hsp]; exact within_self _

/-! ## `await` expressions outside functions -/

/-- `AwaitIn` along the children of the analysis: `await` at `sp` with no function body between it
    and the root (sec-containstoplevelawait). -/
inductive AwaitK : Pos → Es → Span → Prop
  | here {a : Es} {sp : Span} : AwaitK .eval (.await a sp) sp
  | inside {p q : Pos} {e k : Es} {ns : List String} {sp : Span} :
      (q, ns, k) ∈ kids p e → inBody q e = false → AwaitK q k sp → AwaitK p e sp

/-- Where `await` is not allowed there is none (ECMA-262 15.1.1, 15.8.1, 15.7.1). -/
theorem no_await {p : Pos} {e : Es} {sp : Span} (h : AwaitK p e sp) : legal false p e = false := by
  induction h with
  | here =>
    cases h : legal false .eval _ with
    | false => rfl
    | true => have := (legal_node h).1; simp [nodeOk] at this
  | @inside p q e k ns sp hk hb _ ih =>
    cases h : legal false p e with
    | false => rfl
    | true =>
      have hl := (legal_kid h hk).2
      have : awaitOk false q e = false := by
        cases e <;> simp only [awaitOk] <;> simpa [inBody] using hb
      rw [this, ih] at hl; cases hl

theorem mem_evals {l : List Es} {x : Es} (h : x ∈ l) : ((.eval, [], x) : Kid) ∈ evals l :=
  List.mem_map.mpr ⟨x, h, rfl⟩

theorem mem_binds {l : List Es} {x : Es} (h : x ∈ l) : ((.bind, [], x) : Kid) ∈ binds l :=
  List.mem_map.mpr ⟨x, h, rfl⟩

/-- In a legal tree, a child of a node that is not a function is read by the analysis; the
    exceptions are the declarators of a variable declaration, whose own children are, and the
    identifiers of an export specifier. -/
theorem child_kid {a : Bool} {p : Pos} {e x : Es} (hl : legal a p e = true)
    (hf : isFunc e = false) (hx : x ∈ children e) :
    (∃ q ns, (q, ns, x) ∈ kids p e) ∨
      ((∀ a s, x ≠ .await a s) ∧ ∀ y ∈ children x, ∃ q, (q, [], y) ∈ kids p e) := by
  have hn := (legal_node hl).1
  cases p with
  | bind =>
    cases e <;> simp only [nodeOk, Bool.false_eq_true] at hn <;>
      simp only [children, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx <;> left
    case objectPat => exact ⟨_, _, mem_binds hx⟩
    case arrayPat => exact ⟨_, _, mem_binds hx⟩
    case property =>
      rcases hx with hx | rfl
      · exact ⟨_, _, List.mem_append_left _ (mem_evals hx)⟩
      · exact ⟨.bind, [], List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
    case defaultVal =>
      rcases hx with rfl | rfl
      · exact ⟨.bind, [], by simp [kids]⟩
      · exact ⟨.eval, [], by simp [kids]⟩
    case rest => subst hx; exact ⟨.bind, [], by simp [kids]⟩
  | eval =>
    cases e
    case func => simp [isFunc] at hf
    case varDecl k ds sp =>
      simp only [children] at hx
      by_cases hd : ∃ t i s, x = .declarator t i s
      · obtain ⟨t, i, s, rfl⟩ := hd
        right
        refine ⟨by simp, ?_⟩
        intro y hy
        simp only [children, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨.bind, List.mem_flatMap.mpr ⟨_, hx, List.mem_cons_self⟩⟩
        · exact ⟨.eval, List.mem_flatMap.mpr ⟨_, hx, List.mem_cons_of_mem _ (mem_evals hy)⟩⟩
      · left
        refine ⟨.eval, [], List.mem_flatMap.mpr ⟨x, hx, ?_⟩⟩
        cases x <;> first | exact List.mem_singleton.mpr rfl | exact absurd ⟨_, _, _, rfl⟩ hd
    case declarator =>
      left
      simp only [children, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨.bind, [], List.mem_cons_self⟩
      · exact ⟨.eval, [], List.mem_cons_of_mem _ (mem_evals hx)⟩
    case catchClause =>
      left
      simp only [children, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ⟨.bind, [], List.mem_append_left _ (mem_binds hx)⟩
      · exact ⟨.eval, [], List.mem_append_right _ (mem_evals hx)⟩
    case exportNamed ls sp =>
      right
      simp only [children] at hx
      simp only [nodeOk, List.all_eq_true, Bool.and_eq_true] at hn
      have := (hn x hx).1
      cases x <;> simp [isIdent] at this
      simp [children]
    all_goals exact .inl ⟨_, _, mem_evals hx⟩

/-- The kids of a node that is not a function are its children, or the children of the
    declarators of a variable declaration. -/
theorem kid_child {p q : Pos} {ns : List String} {e k : Es} (h : (q, ns, k) ∈ kids p e)
    (hf : isFunc e = false) :
    k ∈ children e ∨ ∃ d ∈ children e, isFunc d = false ∧ k ∈ children d := by
  have hc : ∀ {l : List Es}, (q, ns, k) ∈ evals l → k ∈ l := by
    intro l h
    simp only [evals, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, -, -, rfl⟩ := h
    exact hx
  have hb : ∀ {l : List Es}, (q, ns, k) ∈ binds l → k ∈ l := by
    intro l h
    simp only [binds, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨x, hx, -, -, rfl⟩ := h
    exact hx
  cases p with
  | bind =>
    cases e <;> simp only [kids, List.not_mem_nil] at h <;> left
    case objectPat => exact hb h
    case arrayPat => exact hb h
    case property =>
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (hc h)
      · simp at h; simp [children, h.2.2]
    case defaultVal => simp at h; rcases h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [children]
    case rest => simp at h; simp [children, h.2.2]
  | eval =>
    cases e
    case func => simp [isFunc] at hf
    case varDecl vk ds sp =>
      simp only [kids, List.mem_flatMap] at h
      obtain ⟨d, hd, h⟩ := h
      cases d
      case declarator t i s =>
        right
        refine ⟨_, hd, rfl, ?_⟩
        simp only [declKids, List.mem_cons, Prod.mk.injEq] at h
        rcases h with ⟨-, -, rfl⟩ | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hc h)
      all_goals
        simp only [declKids, List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact .inl hd
    case declarator =>
      left
      simp only [kids, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨-, -, rfl⟩ | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hc h)
    case catchClause =>
      left
      simp only [kids, List.mem_append] at h
      rcases h with h | h
      · exact List.mem_append_left _ (hb h)
      · exact List.mem_append_right _ (hc h)
    case exportNamed => simp [kids] at h
    all_goals exact .inl (hc h)

/-- **The `await` expressions that the analysis records outside function bodies** are the
    `await` expressions of `AwaitK` (sec-containstoplevelawait). -/
theorem recorded_await (e : Es) : ∀ (m : Es.Mode) (c : Es.Ctx) {sp : Span},
    (∃ c', Item.await sp c' false ∈ walk m c e ∧ c'.fns = c.fns) → AwaitK (posOf m) e sp := by
  have suffix : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx) {sp : Span} {c' : Es.Ctx},
      Item.await sp c' false ∈ walk m c e → c.fns.length ≤ c'.fns.length := by
    intro e
    induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
    | h e ih =>
      intro m c sp c' hit
      rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
      · rw [(own_await h).1]; exact Nat.le_refl _
      · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
        have := ih s.2.2 (kids_lt hk) s.1 s.2.1 h
        cases hb : inBody (posOf s.1) e with
        | false => rw [← hi.same hb]; exact this
        | true => obtain ⟨x, hx, _⟩ := hi.body hb; rw [hx] at this; simp at this; omega
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rintro m c sp ⟨c', hit, hf⟩
    rcases (walk_split m c e _).mp hit with h | ⟨s, hs, h⟩
    · obtain ⟨_, hp, a, rfl⟩ := own_await h
      rw [hp]; exact .here
    · obtain ⟨ns, hk, hi⟩ := (steps_match m c e).1 s hs
      cases hb : inBody (posOf s.1) e with
      | false =>
        exact .inside hk hb (ih s.2.2 (kids_lt hk) s.1 s.2.1 ⟨c', h, by rw [hf, hi.same hb]⟩)
      | true =>
        obtain ⟨x, hx, _⟩ := hi.body hb
        have := suffix _ _ _ h
        rw [hx, hf, List.length_cons] at this; omega

/-- The other direction of `recorded_await` (sec-containstoplevelawait). -/
theorem await_recorded {p : Pos} {e : Es} {sp : Span} (h : AwaitK p e sp) :
    ∀ (m : Es.Mode) (c : Es.Ctx), posOf m = p →
      ∃ c', Item.await sp c' false ∈ walk m c e ∧ c'.fns = c.fns := by
  induction h with
  | here =>
    intro m c hm
    refine ⟨c, (walk_split m c _ _).mpr (.inl ?_), rfl⟩
    cases m <;> simp only [posOf, reduceCtorEq] at hm <;> exact List.mem_cons_self
  | inside hk hb _ ih =>
    intro m c hm
    subst hm
    obtain ⟨s, hs, hp, he, hi⟩ := (steps_match m c _).2 _ hk
    obtain ⟨c', hit, hf⟩ := ih s.1 s.2.1 hp
    exact ⟨c', (walk_split m c _ _).mpr (.inr ⟨s, hs, by rw [he]; exact hit⟩),
      by rw [hf, hi.same hb]⟩

/-- In a legal tree, `AwaitK` is `AwaitIn`: an `await` expression that no function node of the
    tree contains (sec-containstoplevelawait). -/
theorem awaitK_iff (e : Es) : ∀ (a : Bool) (p : Pos) (sp : Span), legal a p e = true →
    (AwaitK p e sp ↔ AwaitIn e sp) := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro a p sp hl
    constructor
    · intro h
      cases h with
      | here => exact .here
      | inside hk hb hs =>
        rename_i q k ns
        have hlk := (legal_kid hl hk).2
        have hf : isFunc e = false := by
          cases e <;> try rfl
          simp only [awaitOk] at hlk
          simp only [inBody] at hb
          rw [hb, no_await hs] at hlk
          cases hlk
        have hw := (ih k (kids_lt hk) _ q sp hlk).mp hs
        rcases kid_child hk hf with hc | ⟨d, hd, hfd, hc⟩
        · exact .child hf hc hw
        · exact .child hf hd (.child hfd hc hw)
    · intro h
      have go : ∀ {q : Pos} {ns : List String} {k : Es}, (q, ns, k) ∈ kids p e →
          isFunc e = false → AwaitIn k sp → AwaitK p e sp := by
        intro q ns k hk hf hw
        have hlk := (legal_kid hl hk).2
        have hs := (ih k (kids_lt hk) _ q sp hlk).mpr hw
        refine .inside hk ?_ hs
        cases e <;> try rfl
        · simp [isFunc] at hf
        · simp only [awaitOk] at hlk
          rw [no_await hs] at hlk; cases hlk
      cases h with
      | here =>
        cases p with
        | eval => exact .here
        | bind => have := (legal_node hl).1; simp [nodeOk] at this
      | child hf hc hw =>
        rcases child_kid hl hf hc with ⟨q, ns, hk⟩ | ⟨hna, hy⟩
        · exact go hk hf hw
        · cases hw with
          | here => exact absurd rfl (hna _ _)
          | child hf' hc' hw' =>
            obtain ⟨q, hk⟩ := hy _ hc'
            exact go hk hf hw'

end SvelteStatic.Pkg01SourceText01
