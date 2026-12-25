/-
  Annex D.5 (SvelteStatic): theorems about the runes of Svelte modules
  (`SvelteStatic/ModRunes.lean`, sec-svelte-modules, sec-runes-early-errors). They hold for every
  syntax tree of the ECMAScript oracle (`Es` is a parameter, never an axiom).

  The walk `sw` is decomposed into the sites it records at a node and the positions of the nodes
  it walks next (`sw_eq`), and `SOcc roots p` says that the walk of the module reaches the node of
  position `p` (with its mode, its steps, its parent and its context). Every site recorded at a
  reached position is a site of the module (`SOcc.sub`). From this, the rules of the runes are
  stated for every node of the module, at any depth, in the terms of the requirements: where a rune
  call is reported and where it is accepted.
-/
import SvelteStatic.ModRunes
import SvelteStatic.EsTheorems

namespace SvelteStatic

open SvelteCore

namespace Es

/-! ## Positions of the walk -/

/-- A position of the walk `sw`: a node with the mode, the steps, the parent and the context in
    which `sw` reads it (sec-getrunename, sec-isvalidstateruneplacement). -/
structure Pos where
  m : SMode
  st : List RefStep
  par : SParent
  c : Ctx
  e : Es

/-- The sites that `sw` records for a position. (sec-getrunename) -/
def Pos.sw (p : Pos) : List SiteRef := Es.sw p.m p.st p.par p.c p.e

/-- The positions of the nodes of a list read by `swList`. (sec-getrunename) -/
def listPos (m : SMode) (par : SParent) (c : Ctx) (es : List Es) : List Pos :=
  es.map (fun e => ⟨m, [], par, c, e⟩)

/-- The positions of the statements read by `swStmts`. (sec-getrunename) -/
def stmtPos (ctor : Bool) : Bool → Ctx → List Es → List Pos
  | _, _, [] => []
  | first, c, e :: es => ⟨.expr, [], .stmt first ctor, c, e⟩ :: stmtPos ctor false c es

/-- The positions of the parts of the declarators read by `swDecls`. (sec-isvalidstateruneplacement) -/
def declPos (k : VarKind) (top : Bool) (c : Ctx) : List Es → List Pos
  | [] => []
  | .declarator t i _ :: ds =>
    ⟨.decl, [], .declTarget i, c, t⟩ :: listPos .expr (.declInit k (targetOf t) top) c i ++
      declPos k top c ds
  | e :: ds => ⟨.expr, [], .other, c, e⟩ :: declPos k top c ds

/-- The sites that `sw` records at the node of a position itself: an identifier in an expression
    or assignment position (sec-identifier-resolution). -/
def Pos.own (p : Pos) : List SiteRef :=
  match p.m, p.e with
  | .decl, _ => []
  | _, .ident n sp => [⟨n, sp, p.c, p.st, p.par⟩]
  | _, _ => []

/-- The positions of the nodes that `sw` reads next from a position, in order (the recursive calls
    of `sw`). (sec-getrunename, sec-scope-tree item 4) -/
def Pos.kids (p : Pos) : List Pos :=
  match p.m, p.e with
  | .decl, .objectPat ps _ => listPos SMode.decl.pat (p.par.propsOf .decl) p.c ps
  | .decl, .arrayPat es _ => listPos SMode.decl.pat .other p.c es
  | .decl, .property ke v _ => listPos .expr .other p.c ke ++ [⟨.decl, [], p.par.valueOf .decl, p.c, v⟩]
  | .decl, .defaultVal t v _ =>
    [⟨.decl, [], .other, p.c, t⟩, ⟨.expr, [], .bindableDefault (p.par.defaultInit .decl), p.c, v⟩]
  | .decl, .rest a _ => [⟨.decl, [], .other, p.c, a⟩]
  | .decl, _ => []
  | _, .node t ks _ => listPos .expr (stmtNodeParent (p.par.here p.st) t) p.c ks
  | _, .call callee args opt _ =>
    ⟨.expr, .callee (args.map isSpreadArg) opt false :: p.st, p.par, p.c, callee⟩ ::
      listPos .expr .argument
        (if isTrackedRuneCallee callee then Es.Ctx.tracked p.c callee else p.c) args
  | _, .new callee args _ => ⟨.expr, [], .other, p.c, callee⟩ :: listPos .expr .other p.c args
  | _, .member o pr k _ => ⟨.expr, memberStep k :: p.st, p.par, p.c, o⟩ :: listPos .expr .other p.c pr
  | _, .assign op t v _ =>
    [⟨.assign, [], .other, p.c, t⟩,
     ⟨.expr, [], .assignment op (isThisMember t) (validMemberKey t) (p.par.here p.st).ctorStmt, p.c, v⟩]
  | _, .update t _ => [⟨.assign, [], .other, p.c, t⟩]
  | _, .await a _ => [⟨.expr, [], .other, p.c, a⟩]
  | _, .func k name params body eb sp =>
    let c1 := if k == .expression && !name.isEmpty then p.c.push ⟨sp, .fnName⟩ else p.c
    let cp := (c1.enterFn sp (k == .arrow)).push ⟨sp, .fnParams⟩
    let cb := cp.enter ⟨sp, .fnBody⟩ (k == .arrow) eb
    listPos .decl .other cp params ++
      (if eb then listPos .expr .other cb body else stmtPos (p.par.here p.st).isCtorFn true cb body)
  | _, .cls decl name sup members sp =>
    let c1 := if !decl && !name.isEmpty then p.c.push ⟨sp, .classScope⟩ else p.c
    let cb := c1.push ⟨sp, .classBody⟩
    listPos .expr .other cb sup ++ listPos .expr .other cb members
  | _, .field s _ ke v _ => listPos .expr .other p.c ke ++ listPos .expr (.classField s !ke.isEmpty) p.c v
  | _, .method kind _ _ ke f _ =>
    listPos .expr .other p.c ke ++
      [⟨.expr, [], if kind == .constructor then .ctorFn else .other, p.c, f⟩]
  | _, .staticBlock body sp => stmtPos false false (p.c.enter ⟨sp, .staticBlock⟩ false) body
  | m, .objectPat ps _ => listPos m.pat (p.par.propsOf m) p.c ps
  | m, .arrayPat es _ => listPos m.pat .other p.c es
  | m, .property ke v _ => listPos .expr .other p.c ke ++ [⟨m, [], p.par.valueOf m, p.c, v⟩]
  | m, .defaultVal t v _ =>
    [⟨m, [], .other, p.c, t⟩, ⟨.expr, [], .bindableDefault (p.par.defaultInit m), p.c, v⟩]
  | m, .rest a _ => [⟨m, [], .other, p.c, a⟩]
  | _, .varDecl k ds _ => declPos k false p.c ds
  | _, .declarator t i _ =>
    ⟨.decl, [], .declTarget i, p.c, t⟩ :: listPos .expr (.declInit .let_ (targetOf t) false) p.c i
  | _, .block body sp => listPos .expr .other (p.c.push ⟨sp, .block⟩) body
  | _, .forStmt head body sp =>
    listPos .expr .other (p.c.push ⟨sp, .forScope⟩) head ++
      [⟨.expr, [], .other, p.c.push ⟨sp, .forScope⟩, body⟩]
  | _, .forInOf _ l r body sp =>
    [⟨.assign, [], .other, p.c.push ⟨sp, .forScope⟩, l⟩, ⟨.expr, [], .other, p.c.push ⟨sp, .forScope⟩, r⟩,
     ⟨.expr, [], .other, p.c.push ⟨sp, .forScope⟩, body⟩]
  | _, .catchClause ps body sp =>
    listPos .decl .other (p.c.push ⟨sp, .catchScope⟩) ps ++
      listPos .expr .other (p.c.push ⟨sp, .catchScope⟩) body
  | _, .switchStmt d cs sp =>
    ⟨.expr, [], .other, p.c, d⟩ :: listPos .expr .other (p.c.push ⟨sp, .switchScope⟩) cs
  | _, .labeled dollar body sp => [⟨.expr, [], .other, p.c.label dollar sp, body⟩]
  | _, _ => []

theorem swList_eq (m : SMode) (par : SParent) (c : Ctx) :
    ∀ es, swList m par c es = (listPos m par c es).flatMap Pos.sw
  | [] => by simp [swList, listPos]
  | e :: es => by
    rw [swList, swList_eq m par c es]
    simp [listPos, Pos.sw]

theorem swStmts_eq (ctor : Bool) :
    ∀ (first : Bool) (c : Ctx) (es : List Es),
      swStmts ctor first c es = (stmtPos ctor first c es).flatMap Pos.sw
  | _, _, [] => by simp [swStmts, stmtPos]
  | first, c, e :: es => by
    rw [swStmts, swStmts_eq ctor false c es]
    simp [stmtPos, Pos.sw]

theorem swDecls_eq (k : VarKind) (top : Bool) (c : Ctx) :
    ∀ ds, swDecls k top c ds = (declPos k top c ds).flatMap Pos.sw
  | [] => by simp [swDecls, declPos]
  | .declarator t i sp :: ds => by
    rw [swDecls, swDecls_eq k top c ds, swList_eq]
    simp [declPos, Pos.sw]
  | .ident n sp :: ds | .leaf n sp :: ds | .lit n sp :: ds | .node _ _ sp :: ds
  | .call _ _ _ sp :: ds | .new _ _ sp :: ds | .member _ _ _ sp :: ds | .assign _ _ _ sp :: ds
  | .update _ sp :: ds | .await _ sp :: ds | .func _ _ _ _ _ sp :: ds | .cls _ _ _ _ sp :: ds
  | .field _ _ _ _ sp :: ds | .method _ _ _ _ _ sp :: ds | .staticBlock _ sp :: ds
  | .objectPat _ sp :: ds | .arrayPat _ sp :: ds | .property _ _ sp :: ds
  | .defaultVal _ _ sp :: ds | .rest _ sp :: ds | .varDecl _ _ sp :: ds | .block _ sp :: ds
  | .forStmt _ _ sp :: ds | .forInOf _ _ _ _ sp :: ds | .catchClause _ _ sp :: ds
  | .switchStmt _ _ sp :: ds | .labeled _ _ sp :: ds | .importDecl _ _ _ sp :: ds
  | .exportNamed _ sp :: ds => by
    simp [swDecls, declPos, Pos.sw, swDecls_eq k top c ds]

/-- **The walk is its own sites and the walks of the next positions** (sec-getrunename): for every
    position, `sw` records the sites of the node itself and then those of the positions of
    `Pos.kids`, in order. -/
theorem sw_eq (p : Pos) : p.sw = p.own ++ p.kids.flatMap Pos.sw := by
  obtain ⟨m, st, par, c, e⟩ := p
  cases e <;> cases m <;>
    simp [Pos.sw, Pos.own, Pos.kids, sw, swList_eq, swStmts_eq, swDecls_eq, listPos,
      List.flatMap_append, SMode.pat, apply_ite (List.flatMap Pos.sw)]

/-! ## The positions that the walk of a module reaches -/

/-- The positions of the statements of a module (`siteRefs`): a variable declaration that is a
    statement of the module gives the positions of its declarators with `top`.
    (sec-isvalidstateruneplacement) -/
def rootPos : List Es → List Pos
  | [] => []
  | e :: es =>
    (match e with
     | .varDecl k ds _ => declPos k true Ctx.root ds
     | _ => [⟨.expr, [], .other, Ctx.root, e⟩]) ++ rootPos es

theorem siteRefs_eq : ∀ roots, siteRefs roots = (rootPos roots).flatMap Pos.sw
  | [] => by simp [siteRefs, rootPos]
  | e :: es => by
    cases e <;> simp [siteRefs, rootPos, swDecls_eq, Pos.sw, siteRefs_eq es, List.flatMap_append]

/-- `SOcc roots p`: the walk of the module with statements `roots` reaches the node of `p`, read
    in the mode, with the steps, the parent and the context of `p` (sec-getrunename,
    sec-scope-tree item 4). -/
inductive SOcc (roots : List Es) : Pos → Prop
  | root {p : Pos} : p ∈ rootPos roots → SOcc roots p
  | kid {p q : Pos} : SOcc roots p → q ∈ p.kids → SOcc roots q

/-- **Every site recorded at a reached position is a site of the module**. (sec-getrunename) -/
theorem SOcc.sub {roots : List Es} {p : Pos} (h : SOcc roots p) :
    ∀ x ∈ p.sw, x ∈ siteRefs roots := by
  induction h with
  | root hp =>
    intro x hx
    rw [siteRefs_eq]
    exact List.mem_flatMap.mpr ⟨_, hp, hx⟩
  | kid _ hq ih =>
    intro x hx
    apply ih
    rw [sw_eq]
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, hq, hx⟩)

/-- An identifier read in an expression or assignment position at a reached position is a site of
    the module, with the steps and the parent of that position. (sec-identifier-resolution) -/
theorem SOcc.ident {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {n : String} {sp : Span} (h : SOcc roots ⟨m, st, par, c, .ident n sp⟩) (hm : m ≠ .decl) :
    (⟨n, sp, c, st, par⟩ : SiteRef) ∈ siteRefs roots := by
  apply h.sub
  rw [sw_eq]
  apply List.mem_append_left
  cases m <;> simp_all [Pos.own]

theorem mem_listPos {m : SMode} {par : SParent} {c : Ctx} {es : List Es} {e : Es} (h : e ∈ es) :
    (⟨m, [], par, c, e⟩ : Pos) ∈ listPos m par c es :=
  List.mem_map.mpr ⟨e, h, rfl⟩

/-- The callee of a reached call. (sec-getrunename step 2) -/
theorem SOcc.callee {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {f : Es} {args : List Es} {o : Bool} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl) :
    SOcc roots ⟨.expr, .callee (args.map isSpreadArg) o false :: st, par, c, f⟩ := by
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]

/-- An argument of a reached call: its parent is `argument`. (state.rune.missing-parentheses-argument) -/
theorem SOcc.arg {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {f : Es} {args : List Es} {o : Bool} {sp : Span} {a : Es}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl) (ha : a ∈ args) :
    ∃ c', SOcc roots ⟨.expr, [], .argument, c', a⟩ := by
  refine ⟨if isTrackedRuneCallee f then Es.Ctx.tracked c f else c, SOcc.kid h ?_⟩
  cases m <;> simp_all [Pos.kids]
  all_goals exact mem_listPos ha

/-- The object of a reached member access. (sec-getrunename step 3) -/
theorem SOcc.object {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {o : Es} {pr : List Es} {k : Key} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .member o pr k sp⟩) (hm : m ≠ .decl) :
    SOcc roots ⟨.expr, memberStep k :: st, par, c, o⟩ := by
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]

/-- The callee of a reached `new` expression: no steps (state.rune.missing-parentheses). -/
theorem SOcc.newCallee {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {f : Es} {args : List Es} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .new f args sp⟩) (hm : m ≠ .decl) :
    SOcc roots ⟨.expr, [], .other, c, f⟩ := by
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]

/-- The expression of a reached `ExpressionStatement`: its parent is an expression statement
    (effect.placement). -/
theorem SOcc.exprStmt {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {ks : List Es} {sp : Span} {k : Es}
    (h : SOcc roots ⟨m, st, par, c, .node "ExpressionStatement" ks sp⟩) (hm : m ≠ .decl) (hk : k ∈ ks) :
    ∃ first ctor, SOcc roots ⟨.expr, [], .exprStmt first ctor, c, k⟩ := by
  have hp : ∃ first ctor, stmtNodeParent (par.here st) "ExpressionStatement" = .exprStmt first ctor := by
    generalize par.here st = q
    cases q <;> simp [stmtNodeParent, nodeParent]
  obtain ⟨first, ctor, he⟩ := hp
  refine ⟨first, ctor, SOcc.kid h ?_⟩
  cases m <;> simp_all [Pos.kids]
  all_goals rw [← he]; exact mem_listPos hk

/-- A child of a reached `ChainExpression`: its parent is the chain (state.placement.optional-call). -/
theorem SOcc.chain {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {ks : List Es} {sp : Span} {k : Es}
    (h : SOcc roots ⟨m, st, par, c, .node "ChainExpression" ks sp⟩) (hm : m ≠ .decl) (hk : k ∈ ks) :
    SOcc roots ⟨.expr, [], .chain, c, k⟩ := by
  have he : stmtNodeParent (par.here st) "ChainExpression" = .chain := by
    generalize par.here st = q
    cases q <;> simp [stmtNodeParent, nodeParent]
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]
  all_goals rw [← he]; exact mem_listPos hk

/-- A child of a reached node of another ESTree type `t` (an operand, an element, a property): no
    rule names its parent. (sec-isvalidstateruneplacement step 5) -/
theorem SOcc.operand {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {t : String} {ks : List Es} {sp : Span} {k : Es}
    (h : SOcc roots ⟨m, st, par, c, .node t ks sp⟩) (hm : m ≠ .decl)
    (ht1 : t ≠ "ExpressionStatement") (ht2 : t ≠ "ChainExpression") (hk : k ∈ ks) :
    SOcc roots ⟨.expr, [], .other, c, k⟩ := by
  have he : stmtNodeParent (par.here st) t = .other := by
    generalize par.here st = q
    cases q <;> simp [stmtNodeParent, nodeParent, ht1, ht2]
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]
  all_goals rw [← he]; exact mem_listPos hk

theorem mem_declPos_init {k : VarKind} {top : Bool} {c : Ctx} {t : Es} {i : List Es} {dsp : Span}
    {x : Es} (hx : x ∈ i) :
    ∀ ds, Es.declarator t i dsp ∈ ds →
      (⟨.expr, [], .declInit k (targetOf t) top, c, x⟩ : Pos) ∈ declPos k top c ds
  | [], h => by simp at h
  | d :: ds, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp [declPos, mem_listPos hx]
    · have ih := mem_declPos_init (k := k) (top := top) (c := c) (dsp := dsp) hx ds h
      cases d <;> simp [declPos, ih]

/-- The initializer of a declarator of a variable declaration, reached or a statement of the
    module (`top`): its parent is the declarator (IsValidStateRunePlacement step 2). -/
theorem SOcc.declInit {roots : List Es} {k : VarKind} {ds : List Es} {sp : Span} {t : Es}
    {i : List Es} {dsp : Span} {x : Es}
    (hd : (∃ m st par c, m ≠ .decl ∧ SOcc roots ⟨m, st, par, c, .varDecl k ds sp⟩) ∨
      Es.varDecl k ds sp ∈ roots)
    (ht : Es.declarator t i dsp ∈ ds) (hx : x ∈ i) :
    ∃ c top, SOcc roots ⟨.expr, [], .declInit k (targetOf t) top, c, x⟩ := by
  rcases hd with ⟨m, st, par, c, hm, h⟩ | hr
  · refine ⟨c, false, SOcc.kid h ?_⟩
    cases m <;> simp_all [Pos.kids]
    all_goals exact mem_declPos_init hx ds ht
  · refine ⟨Ctx.root, true, SOcc.root ?_⟩
    induction roots with
    | nil => simp at hr
    | cons e es ih =>
      rcases List.mem_cons.mp hr with rfl | hr
      · simp only [rootPos]
        exact List.mem_append_left _ (mem_declPos_init hx ds ht)
      · simp only [rootPos]
        exact List.mem_append_right _ (ih hr)

/-! ## Rune references -/

/-- A name that no declaration of the module declares resolves to nothing in any scope chain
    (sec-resolvebinding). -/
theorem resolveIn_none_of_undeclared (ds : List Decl) (n : String)
    (h : ∀ d ∈ ds, d.name ≠ n) : ∀ ch, resolveIn ds ch n = none
  | [] => rfl
  | s :: ch => by
    have hf : (frameOf ds s).find? (fun d => d.name == n) = none := by
      rw [List.find?_eq_none]
      intro d hd
      have := h d (List.mem_filter.mp hd).1
      simpa using this
    simp only [resolveIn, hf]
    exact resolveIn_none_of_undeclared ds n h ch

/-- The diagnostics of a rune reference of the module are diagnostics of the module
    (sec-runes-early-errors). -/
theorem mem_moduleRuneDiags {roots : List Es} {r : SiteRef} {d : Diagnostic}
    (hr : r ∈ siteRefs roots) (hn : Rune.baseNames.contains r.name = true)
    (hu : ∀ x ∈ decls (analyze roots), x.name ≠ r.name) (hd : d ∈ modRuneDiags r) :
    d ∈ moduleRuneDiags roots := by
  unfold moduleRuneDiags
  refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
  have hn' : r.name ∈ Rune.baseNames := by simpa using hn
  have : isModRuneRef (decls (analyze roots)) r = true := by
    simp [isModRuneRef, hn', resolveIn_none_of_undeclared _ _ hu]
  simp [this, hd]

/-- **Only rune references are checked** (sec-rune-references, state.rune.shadowed,
    source.module.runes): every diagnostic of the runes of a module is at a site of the module
    whose name is a base rune name and that resolves to no binding of the module. A parameter or
    a variable named `$state` is an ordinary identifier, whatever the compile options (a Svelte
    module has none that change this). -/
theorem moduleRuneDiags_sound (roots : List Es) (d : Diagnostic) (hd : d ∈ moduleRuneDiags roots) :
    ∃ r ∈ siteRefs roots, Rune.baseNames.contains r.name = true ∧
      resolveIn (decls (analyze roots)) r.ctx.chain r.name = none ∧ d ∈ modRuneDiags r := by
  unfold moduleRuneDiags at hd
  obtain ⟨r, hr, hd⟩ := List.mem_flatMap.mp hd
  by_cases h : isModRuneRef (decls (analyze roots)) r = true
  · simp only [isModRuneRef, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [isModRuneRef, h] at hd
    exact ⟨r, hr, h.1, h.2, hd⟩
  · simp [h] at hd

theorem ofName_state : Rune.ofName? "$state" = some .state := by decide
theorem ofName_derived : Rune.ofName? "$derived" = some .derived := by decide
theorem ofName_effect : Rune.ofName? "$effect" = some .effect := by decide
theorem ofName_props : Rune.ofName? "$props" = some .props := by decide
theorem ofName_propsId : Rune.ofName? "$props.id" = some .propsId := by decide
theorem ofName_host : Rune.ofName? "$host" = some .host := by decide
theorem ofName_stateFoo : Rune.ofName? "$state.foo" = none := by decide

/-- A call of `$state` or `$derived` whose parent is not a valid placement is reported with
    `state_invalid_placement`, whatever its arguments (state.placement.invalid,
    derived.placement.invalid; the NOTE of sec-runes-early-errors: all applicable codes are
    listed). -/
theorem stateLike_call_invalid (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (n : String) (hn : n = "$state" ∨ n = "$derived") (hv : modValidState par = false) :
    diag .state_invalid_placement sp ∈ modKeypath sp par n [.callee spr o false] := by
  rcases hn with rfl | rfl <;>
    simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_state, ofName_derived, Ctx.spreadPrecedes,
      modPlacement, hv]

/-- A call of `$state` with at most one argument, no spread argument and a valid placement has no
    diagnostic (state.placement.valid, state.rune.arguments-state). -/
theorem state_call_ok (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (hs : spr.any id = false) (hl : spr.length ≤ 1) (hv : modValidState par = true) :
    modKeypath sp par "$state" [.callee spr o false] = [] := by
  have hs' : true ∉ spr := fun h => by simp at hs; exact hs h
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_state,
    Ctx.spreadPrecedes, Ctx.argsAllowed, Ctx.noArguments, modPlacement, hv, hl, hs']


/-- Every diagnostic of the keypath rules of a reference is at the reference
    (sec-runes-early-errors). -/
theorem modKeypath_span (sp : Span) (par : SParent) (n : String) (st : List RefStep)
    (d : Diagnostic) (h : d ∈ modKeypath sp par n st) : d.span = sp := by
  obtain ⟨c, -, rfl⟩ := List.mem_map.mp h
  rfl

theorem no_spread {spr : List Bool} (hs : spr.any id = false) : true ∉ spr :=
  fun h => by simp at hs; exact hs h

/-- `$effect(f)` with one argument that is not a spread element, as the expression of an
    expression statement, has no diagnostic (effect.placement, effect.arguments). -/
theorem effect_call_ok (sp : Span) (first ctor : Bool) (spr : List Bool) (o : Bool)
    (hs : spr.any id = false) (hl : spr.length = 1) :
    modKeypath sp (.exprStmt first ctor) "$effect" [.callee spr o false] = [] := by
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_effect,
    Ctx.spreadPrecedes, Ctx.argsAllowed, Ctx.noArguments, modPlacement, hl, no_spread hs]

/-- `$effect(...)` whose parent is not an expression statement is reported with
    `effect_invalid_placement` (effect.placement). -/
theorem effect_call_invalid (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (hp : ∀ f c, par ≠ .exprStmt f c) :
    diag .effect_invalid_placement sp ∈ modKeypath sp par "$effect" [.callee spr o false] := by
  have : modPlacement .effect par = some .effect_invalid_placement := by
    cases par <;> simp_all [modPlacement]
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_effect,
    Ctx.spreadPrecedes, this]

/-- `$props(...)` without spread arguments is reported with `props_invalid_placement` wherever it
    is in a module, whatever follows the call (props.early.placement). -/
theorem props_call_invalid (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (st : List RefStep) (hs : spr.any id = false) :
    diag .props_invalid_placement sp ∈ modKeypath sp par "$props" (.callee spr o false :: st) := by
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_props,
    Ctx.spreadPrecedes, modPlacement, no_spread hs]

/-- `$props.id(...)` without spread arguments is reported with `props_id_invalid_placement`
    wherever it is in a module (props.id.early.placement). -/
theorem propsId_call_invalid (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (st : List RefStep) (hs : spr.any id = false) :
    diag .props_id_invalid_placement sp ∈
      modKeypath sp par "$props" (.member "id" :: .callee spr o false :: st) := by
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes,
    ofName_propsId, Ctx.spreadPrecedes, modPlacement, no_spread hs]

/-- `$host()` is reported with `host_invalid_placement` wherever it is in a module
    (host.early.placement). -/
theorem host_call_invalid (sp : Span) (par : SParent) (o : Bool) (st : List RefStep) :
    diag .host_invalid_placement sp ∈ modKeypath sp par "$host" (.callee [] o false :: st) := by
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_host,
    Ctx.spreadPrecedes, Ctx.noArguments, Ctx.argsAllowed, modPlacement]

/-- `$state(...)` with two or more arguments is reported with `rune_invalid_arguments_length`,
    wherever it is and whatever follows (state.rune.arguments-state). -/
theorem state_call_length (sp : Span) (par : SParent) (spr : List Bool) (o : Bool)
    (st : List RefStep) (hl : 2 ≤ spr.length) :
    diag .rune_invalid_arguments_length sp ∈ modKeypath sp par "$state" (.callee spr o false :: st) := by
  have : ¬ spr.length ≤ 1 := by omega
  simp (config := { decide := true }) [modKeypath, modKeypathCodes, modCallCodes, ofName_state,
    Ctx.spreadPrecedes, Ctx.argsAllowed, this]

/-! ## The rules of the runes at any depth of a module -/

theorem baseNames_state : Rune.baseNames.contains "$state" = true := by decide
theorem baseNames_derived : Rune.baseNames.contains "$derived" = true := by decide
theorem baseNames_effect : Rune.baseNames.contains "$effect" = true := by decide
theorem baseNames_props : Rune.baseNames.contains "$props" = true := by decide
theorem baseNames_host : Rune.baseNames.contains "$host" = true := by decide

/-- **A `$state` or `$derived` call that is an argument of a call is rejected**, at any depth of a
    Svelte module (state.placement.invalid and derived.placement.invalid: "an argument
    `f($state(0))`"), unless the module declares a binding of that name (state.rune.shadowed). -/
theorem module_state_argument {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {f : Es} {args : List Es} {o : Bool} {sp : Span} {n : String} {s : Span}
    {as : List Es} {o' : Bool} {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl)
    (ha : Es.call (.ident n s) as o' sp' ∈ args) (hn : n = "$state" ∨ n = "$derived")
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n) :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨c', h1⟩ := h.arg hm ha
  have h3 := (h1.callee (by simp)).ident (by simp)
  have hb : Rune.baseNames.contains n = true := by
    rcases hn with rfl | rfl
    · exact baseNames_state
    · exact baseNames_derived
  exact mem_moduleRuneDiags h3 hb hu (stateLike_call_invalid s .argument _ o' n hn rfl)

/-- **A `$state` or `$derived` call that is the expression of an expression statement is
    rejected**, at any depth (state.placement.invalid: "an expression statement `$state(0);`",
    derived.placement.invalid). -/
theorem module_state_statement {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {ks : List Es} {sp : Span} {n : String} {s : Span} {as : List Es} {o' : Bool}
    {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .node "ExpressionStatement" ks sp⟩) (hm : m ≠ .decl)
    (hk : Es.call (.ident n s) as o' sp' ∈ ks) (hn : n = "$state" ∨ n = "$derived")
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n) :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨first, ctor, h1⟩ := h.exprStmt hm hk
  have h3 := (h1.callee (by simp)).ident (by simp)
  have hb : Rune.baseNames.contains n = true := by
    rcases hn with rfl | rfl
    · exact baseNames_state
    · exact baseNames_derived
  exact mem_moduleRuneDiags h3 hb hu (stateLike_call_invalid s _ _ o' n hn rfl)

/-- **A `$state` or `$derived` call that is an operand of another expression is rejected**
    (state.placement.invalid: "an operand `c ? $state(0) : 1`, an element of an array literal",
    sec-isvalidstateruneplacement step 5): a child of a node of any ESTree type other than an
    expression statement or a chain, at any depth. -/
theorem module_state_operand {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {t : String} {ks : List Es} {sp : Span} {n : String} {s : Span} {as : List Es}
    {o' : Bool} {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .node t ks sp⟩) (hm : m ≠ .decl)
    (ht1 : t ≠ "ExpressionStatement") (ht2 : t ≠ "ChainExpression")
    (hk : Es.call (.ident n s) as o' sp' ∈ ks) (hn : n = "$state" ∨ n = "$derived")
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n) :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  have h1 := h.operand hm ht1 ht2 hk
  have h3 := (h1.callee (by simp)).ident (by simp)
  have hb : Rune.baseNames.contains n = true := by
    rcases hn with rfl | rfl
    · exact baseNames_state
    · exact baseNames_derived
  exact mem_moduleRuneDiags h3 hb hu (stateLike_call_invalid s _ _ o' n hn rfl)

/-- **A `$state` call that initializes a declarator is accepted**, at any depth (state.placement.valid:
    `let`, `const` and `var` declarations, with a destructuring pattern, in nested functions, blocks
    and class static blocks, and the initializer of a `for` statement), when it has at most one
    argument and no spread argument: the walk records the call with no diagnostic. -/
theorem module_state_declarator {roots : List Es} {k : VarKind} {ds : List Es} {sp : Span} {t : Es}
    {dsp : Span} {s : Span} {as : List Es} {o' : Bool} {sp' : Span}
    (hd : (∃ m st par c, m ≠ .decl ∧ SOcc roots ⟨m, st, par, c, .varDecl k ds sp⟩) ∨
      Es.varDecl k ds sp ∈ roots)
    (ht : Es.declarator t [.call (.ident "$state" s) as o' sp'] dsp ∈ ds)
    (hs : (as.map isSpreadArg).any id = false) (hl : as.length ≤ 1) :
    ∃ r ∈ siteRefs roots, r.name = "$state" ∧ r.sp = s ∧ modRuneDiags r = [] := by
  obtain ⟨c, top, h1⟩ := SOcc.declInit hd ht (List.mem_singleton_self _)
  have h3 := (h1.callee (by simp)).ident (by simp)
  refine ⟨_, h3, rfl, rfl, ?_⟩
  exact state_call_ok s _ _ o' hs (by simpa using hl) rfl

/-- **An optional `$state` call that initializes a declarator is rejected**: its parent is the
    `ChainExpression` (state.placement.optional-call, sec-getrunename). -/
theorem module_state_optional_call {roots : List Es} {k : VarKind} {ds : List Es} {sp : Span}
    {t : Es} {dsp : Span} {s : Span} {as : List Es} {sp' csp : Span}
    (hd : (∃ m st par c, m ≠ .decl ∧ SOcc roots ⟨m, st, par, c, .varDecl k ds sp⟩) ∨
      Es.varDecl k ds sp ∈ roots)
    (ht : Es.declarator t [.node "ChainExpression" [.call (.ident "$state" s) as true sp'] csp] dsp ∈ ds)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨c, top, h1⟩ := SOcc.declInit hd ht (List.mem_singleton_self _)
  have h2 := h1.chain (by simp) (List.mem_singleton_self _)
  have h3 := (h2.callee (by simp)).ident (by simp)
  exact mem_moduleRuneDiags h3 baseNames_state hu
    (stateLike_call_invalid s .chain _ true "$state" (Or.inl rfl) rfl)

/-- **`$effect(f)` is accepted as the expression of an expression statement**, at any depth
    (effect.placement: "accepted anywhere a statement may appear"). -/
theorem module_effect_statement {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {ks : List Es} {sp : Span} {s : Span} {a : Es} {o' : Bool} {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .node "ExpressionStatement" ks sp⟩) (hm : m ≠ .decl)
    (hk : Es.call (.ident "$effect" s) [a] o' sp' ∈ ks) (ha : isSpreadArg a = false) :
    ∃ r ∈ siteRefs roots, r.name = "$effect" ∧ r.sp = s ∧ modRuneDiags r = [] := by
  obtain ⟨first, ctor, h1⟩ := h.exprStmt hm hk
  have h3 := (h1.callee (by simp)).ident (by simp)
  exact ⟨_, h3, rfl, rfl, effect_call_ok s first ctor _ o' (by simp [ha]) (by simp)⟩

/-- **`$effect(...)` as an argument of a call is rejected** (effect.placement: `f($effect.pre(fn))`
    and the like), at any depth. -/
theorem module_effect_argument {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {f : Es} {args : List Es} {o : Bool} {sp : Span} {s : Span} {as : List Es}
    {o' : Bool} {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl)
    (ha : Es.call (.ident "$effect" s) as o' sp' ∈ args)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$effect") :
    diag .effect_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨c', h1⟩ := h.arg hm ha
  have h3 := (h1.callee (by simp)).ident (by simp)
  exact mem_moduleRuneDiags h3 baseNames_effect hu
    (effect_call_invalid s .argument _ o' (fun _ _ => SParent.noConfusion))

/-- **`$props()` is rejected everywhere in a Svelte module** (props.early.placement: "`$props()`
    is rejected ... in a `.svelte.js` or `.svelte.ts` module"), at any reached call, when its
    arguments have no spread element (props.early.spread-precedence). -/
theorem module_props {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {s : Span} {args : List Es} {o : Bool} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .call (.ident "$props" s) args o sp⟩) (hm : m ≠ .decl)
    (hs : (args.map isSpreadArg).any id = false)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$props") :
    diag .props_invalid_placement s ∈ moduleRuneDiags roots :=
  mem_moduleRuneDiags ((h.callee hm).ident (by simp)) baseNames_props hu
    (props_call_invalid s par _ o st hs)

/-- **`$props.id()` is rejected everywhere in a Svelte module** (props.id.early.placement). -/
theorem module_props_id {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {s msp : Span} {args : List Es} {o : Bool} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .call (.member (.ident "$props" s) [] (.name "id") msp) args o sp⟩)
    (hm : m ≠ .decl) (hs : (args.map isSpreadArg).any id = false)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$props") :
    diag .props_id_invalid_placement s ∈ moduleRuneDiags roots :=
  mem_moduleRuneDiags (((h.callee hm).object (by simp)).ident (by simp)) baseNames_props hu
    (propsId_call_invalid s par _ o st hs)

/-- **`$host()` is rejected everywhere in a Svelte module** (host.early.placement). -/
theorem module_host {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent} {c : Ctx}
    {s : Span} {o : Bool} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .call (.ident "$host" s) [] o sp⟩) (hm : m ≠ .decl)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$host") :
    diag .host_invalid_placement s ∈ moduleRuneDiags roots :=
  mem_moduleRuneDiags ((h.callee hm).ident (by simp)) baseNames_host hu
    (host_call_invalid s par o st)

/-- **`$state(...)` with two or more arguments is rejected**, wherever it is in a module
    (state.rune.arguments-state). -/
theorem module_state_length {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {s : Span} {args : List Es} {o : Bool} {sp : Span}
    (h : SOcc roots ⟨m, st, par, c, .call (.ident "$state" s) args o sp⟩) (hm : m ≠ .decl)
    (hl : 2 ≤ args.length) (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    diag .rune_invalid_arguments_length s ∈ moduleRuneDiags roots :=
  mem_moduleRuneDiags ((h.callee hm).ident (by simp)) baseNames_state hu
    (state_call_length s par _ o st (by simpa using hl))

/-- **A rune name passed as an argument is rejected with `rune_missing_parentheses`**, at any
    depth (state.rune.missing-parentheses-argument: `console.log($state)`). -/
theorem module_rune_argument {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {f : Es} {args : List Es} {o : Bool} {sp : Span} {n : String} {s : Span}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl)
    (ha : Es.ident n s ∈ args) (hn : Rune.baseNames.contains n = true)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n) :
    diag .rune_missing_parentheses s ∈ moduleRuneDiags roots := by
  obtain ⟨c', h1⟩ := h.arg hm ha
  exact mem_moduleRuneDiags (h1.ident (by simp)) hn hu (by simp [modRuneDiags, modKeypath, modKeypathCodes])

/-- **A rune name as the callee of `new` is rejected with `rune_missing_parentheses`**
    (state.rune.missing-parentheses: `new $state(0)`), at any depth. -/
theorem module_rune_new {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {args : List Es} {sp : Span} {n : String} {s : Span}
    (h : SOcc roots ⟨m, st, par, c, .new (.ident n s) args sp⟩) (hm : m ≠ .decl)
    (hn : Rune.baseNames.contains n = true) (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n) :
    diag .rune_missing_parentheses s ∈ moduleRuneDiags roots :=
  mem_moduleRuneDiags ((h.newCallee hm).ident (by simp)) hn hu (by simp [modRuneDiags, modKeypath, modKeypathCodes])

/-- **A member of a rune that is not a rune name is rejected with `rune_invalid_name`**
    (state.rune.invalid-name: `$state.foo`), at any reached member access. -/
theorem module_rune_invalid_name {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {s : Span} {msp : Span}
    (h : SOcc roots ⟨m, st, par, c, .member (.ident "$state" s) [] (.name "foo") msp⟩)
    (hm : m ≠ .decl) (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    diag .rune_invalid_name s ∈ moduleRuneDiags roots := by
  exact mem_moduleRuneDiags ((h.object hm).ident (by simp)) baseNames_state hu
    (by simp (config := { decide := true }) [modRuneDiags, modKeypath, modKeypathCodes, memberStep])

/-- **A rune whose name resolves to a binding of the module is not checked**
    (state.rune.shadowed): when every site of the module with span `s` resolves to a binding,
    no diagnostic of the runes is at `s`. -/
theorem module_shadowed (roots : List Es) (s : Span)
    (h : ∀ r ∈ siteRefs roots, r.sp = s →
      (resolveIn (decls (analyze roots)) r.ctx.chain r.name).isSome = true) :
    ∀ d ∈ moduleRuneDiags roots, d.span ≠ s := by
  intro d hd hds
  obtain ⟨r, hr, -, hres, hdr⟩ := moduleRuneDiags_sound roots d hd
  have hsp : r.sp = s := by
    rw [← hds]
    -- every diagnostic of a rune reference is at the reference
    revert hdr
    unfold modRuneDiags
    generalize r.name = n
    generalize r.steps = st0
    intro hdr
    exact (modKeypath_span r.sp r.parent n st0 d hdr).symm
  have := h r hr hsp
  rw [hres] at this
  simp at this

/-! ## Class fields and constructors -/

/-- A member of a reached class. (sec-state-fields) -/
theorem SOcc.classMember {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {decl : Bool} {name : List Ident} {sup members : List Es} {sp : Span} {x : Es}
    (h : SOcc roots ⟨m, st, par, c, .cls decl name sup members sp⟩) (hm : m ≠ .decl)
    (hx : x ∈ members) : ∃ c', SOcc roots ⟨.expr, [], .other, c', x⟩ := by
  refine ⟨(if !decl && !name.isEmpty then c.push ⟨sp, .classScope⟩ else c).push ⟨sp, .classBody⟩,
    SOcc.kid h ?_⟩
  cases m <;> simp_all [Pos.kids]
  all_goals exact Or.inr (mem_listPos hx)

/-- The value of a reached class field: its parent is the field (IsValidStateRunePlacement
    step 3). -/
theorem SOcc.fieldValue {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {fs : Bool} {k : Key} {ke v : List Es} {sp : Span} {x : Es}
    (h : SOcc roots ⟨m, st, par, c, .field fs k ke v sp⟩) (hm : m ≠ .decl) (hx : x ∈ v) :
    SOcc roots ⟨.expr, [], .classField fs !ke.isEmpty, c, x⟩ := by
  apply SOcc.kid h
  cases m <;> simp_all [Pos.kids]
  all_goals exact Or.inr (mem_listPos hx)

theorem mem_stmtPos {ctor : Bool} {c : Ctx} {x : Es} :
    ∀ (es : List Es) (first : Bool), x ∈ es →
      ∃ f, (⟨.expr, [], .stmt f ctor, c, x⟩ : Pos) ∈ stmtPos ctor first c es
  | [], _, h => by simp at h
  | e :: es, first, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨first, by simp [stmtPos]⟩
    · obtain ⟨f, hf⟩ := mem_stmtPos (ctor := ctor) (c := c) es false h
      exact ⟨f, by simp [stmtPos, hf]⟩

/-- A statement of the body of the constructor of a reached class: its parent says that it is a
    statement of a constructor body (IsValidStateRunePlacement step 4.e). -/
theorem SOcc.ctorStmt {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {fs : Bool} {k : Key} {ke : List Es} {msp : Span} {params body : List Es}
    {fsp : Span} {x : Es}
    (h : SOcc roots ⟨m, st, par, c, .method .constructor fs k ke (.func .expression [] params body false fsp) msp⟩)
    (hm : m ≠ .decl) (hx : x ∈ body) :
    ∃ c' first, SOcc roots ⟨.expr, [], .stmt first true, c', x⟩ := by
  have h1 : SOcc roots ⟨.expr, [], .ctorFn, c, .func .expression [] params body false fsp⟩ := by
    apply SOcc.kid h
    cases m <;> simp_all (config := { decide := true }) [Pos.kids]
  obtain ⟨f, hf⟩ := mem_stmtPos (ctor := true)
    (c := (((c.enterFn fsp false).push ⟨fsp, .fnParams⟩).enter ⟨fsp, .fnBody⟩ false false)) body true hx
  refine ⟨((c.enterFn fsp false).push ⟨fsp, .fnParams⟩).enter ⟨fsp, .fnBody⟩ false false, f,
    SOcc.kid h1 ?_⟩
  simp [Pos.kids, SParent.here, SParent.isCtorFn]
  exact Or.inr hf

/-- **A state field declared in a constructor is accepted** (sec-isvalidstateruneplacement step 4,
    state.placement.valid): `this.x = $state(v);` as a statement of the body of the constructor of
    any class of the module, with at most one argument and no spread argument, has no
    diagnostic. -/
theorem module_constructor_state {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {decl : Bool} {name : List Ident} {sup members : List Es} {sp : Span} {fs : Bool}
    {k : Key} {ke : List Es} {msp : Span} {params body : List Es} {fsp tsp msp2 : Span}
    {key : String} {s : Span} {as : List Es} {o : Bool} {sp' asp esp : Span}
    (h : SOcc roots ⟨m, st, par, c, .cls decl name sup members sp⟩) (hm : m ≠ .decl)
    (hmem : Es.method .constructor fs k ke (.func .expression [] params body false fsp) msp ∈ members)
    (hst : Es.node "ExpressionStatement"
      [.assign "=" (.member (.leaf "ThisExpression" tsp) [] (.name key) msp2)
        (.call (.ident "$state" s) as o sp') asp] esp ∈ body)
    (hs : (as.map isSpreadArg).any id = false) (hl : as.length ≤ 1) :
    ∃ r ∈ siteRefs roots, r.name = "$state" ∧ r.sp = s ∧ modRuneDiags r = [] := by
  obtain ⟨c1, h1⟩ := h.classMember hm hmem
  obtain ⟨c2, first, h2⟩ := h1.ctorStmt (by simp) hst
  have h3 : SOcc roots ⟨.expr, [], .exprStmt first true, c2,
      .assign "=" (.member (.leaf "ThisExpression" tsp) [] (.name key) msp2)
        (.call (.ident "$state" s) as o sp') asp⟩ := by
    apply SOcc.kid h2
    simp [Pos.kids, SParent.here, stmtNodeParent, listPos]
  have h4 : SOcc roots ⟨.expr, [], .assignment "=" true true true, c2,
      .call (.ident "$state" s) as o sp'⟩ := by
    apply SOcc.kid h3
    simp [Pos.kids, SParent.here, isThisMember, validMemberKey, SParent.ctorStmt]
  have h5 := (h4.callee (by simp)).ident (by simp)
  exact ⟨_, h5, rfl, rfl, state_call_ok s _ _ o hs (by simpa using hl) rfl⟩

/-- **A state field assignment that is not an expression statement of the constructor is
    rejected** (state.placement.constructor-return): `return this.x = $state(v);` in the body of
    the constructor of any class of the module gets `state_invalid_placement`. -/
theorem module_constructor_return {roots : List Es} {m : SMode} {st : List RefStep}
    {par : SParent} {c : Ctx} {decl : Bool} {name : List Ident} {sup members : List Es}
    {sp : Span} {fs : Bool} {k : Key} {ke : List Es} {msp : Span} {params body : List Es}
    {fsp tsp msp2 : Span} {key : String} {s : Span} {as : List Es} {o : Bool} {sp' asp esp : Span}
    (h : SOcc roots ⟨m, st, par, c, .cls decl name sup members sp⟩) (hm : m ≠ .decl)
    (hmem : Es.method .constructor fs k ke (.func .expression [] params body false fsp) msp ∈ members)
    (hst : Es.node "ReturnStatement"
      [.assign "=" (.member (.leaf "ThisExpression" tsp) [] (.name key) msp2)
        (.call (.ident "$state" s) as o sp') asp] esp ∈ body)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨c1, h1⟩ := h.classMember hm hmem
  obtain ⟨c2, first, h2⟩ := h1.ctorStmt (by simp) hst
  have h3 : SOcc roots ⟨.expr, [], .other, c2,
      .assign "=" (.member (.leaf "ThisExpression" tsp) [] (.name key) msp2)
        (.call (.ident "$state" s) as o sp') asp⟩ := by
    apply SOcc.kid h2
    simp [Pos.kids, SParent.here, stmtNodeParent, nodeParent, listPos]
  have h4 : SOcc roots ⟨.expr, [], .assignment "=" true true false, c2,
      .call (.ident "$state" s) as o sp'⟩ := by
    apply SOcc.kid h3
    simp [Pos.kids, SParent.here, isThisMember, validMemberKey, SParent.ctorStmt]
  have h5 := (h4.callee (by simp)).ident (by simp)
  exact mem_moduleRuneDiags h5 baseNames_state hu
    (stateLike_call_invalid s _ _ o "$state" (Or.inl rfl) rfl)

/-- **A static class field initialized by `$state` is rejected** (IsValidStateRunePlacement
    step 3.a), in any class of the module; a field that is neither static nor computed is accepted
    (step 3.c) when the call has at most one argument and no spread argument. -/
theorem module_field_state {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {decl : Bool} {name : List Ident} {sup members : List Es} {sp : Span} {fs : Bool}
    {k : Key} {ke : List Es} {fsp : Span} {s : Span} {as : List Es} {o : Bool} {sp' : Span}
    (h : SOcc roots ⟨m, st, par, c, .cls decl name sup members sp⟩) (hm : m ≠ .decl)
    (hmem : Es.field fs k ke [.call (.ident "$state" s) as o sp'] fsp ∈ members)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    (fs = true → diag .state_invalid_placement s ∈ moduleRuneDiags roots) ∧
    (fs = false → ke = [] → (as.map isSpreadArg).any id = false → as.length ≤ 1 →
      ∃ r ∈ siteRefs roots, r.name = "$state" ∧ r.sp = s ∧ modRuneDiags r = []) := by
  obtain ⟨c1, h1⟩ := h.classMember hm hmem
  have h2 := h1.fieldValue (by simp) (List.mem_singleton_self _)
  have h3 := (h2.callee (by simp)).ident (by simp)
  constructor
  · intro hfs
    subst hfs
    exact mem_moduleRuneDiags h3 baseNames_state hu
      (stateLike_call_invalid s _ _ o "$state" (Or.inl rfl) (by simp [modValidState]))
  · intro hfs hke hs hl
    subst hfs; subst hke
    exact ⟨_, h3, rfl, rfl, state_call_ok s _ _ o hs (by simpa using hl) (by simp [modValidState])⟩

end Es

end SvelteStatic
