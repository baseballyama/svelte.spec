/-
  Annex D.5 (SvelteStatic): the parents that `sw` records are the parents of the syntax tree
  (sec-isvalidstateruneplacement, sec-getrunename, effect.placement,
  inspect.trace.early.placement).

  `TOcc roots e anc` says that the node `e` occurs in the module with statements `roots`, with the
  ancestors `anc` (the parent first). It is defined from the children of each node (`children`)
  only, independently of `sw`. IsValidStateRunePlacement is stated over it as the algorithm of
  sec-isvalidstateruneplacement reads the tree (`ValidStatePlacement`).

  The invariant `PosInv` holds at every position that the walk of the module reaches
  (`SOcc.inv`): the node occurs in the tree, the steps of the position are the member accesses
  and calls from the node outward, and the parent marker of the position (`SParent`) describes
  the real parent of the outermost expression so reached (`ParInv`). From it, every call of a
  state creation rune that the module accepts (no `state_invalid_placement` at the rune) is a call
  for which IsValidStateRunePlacement is true on the syntax tree (`module_state_accepted`); the
  same holds for `$effect` (`module_effect_accepted`) and `$inspect.trace`
  (`module_inspect_trace_accepted`). The ECMAScript syntax tree stays a parameter.
-/
import SvelteStatic.ModRunesTheorems

namespace SvelteStatic

open SvelteCore

namespace Es

/-! ## The syntax tree -/

/-- The children of a node of the syntax tree, in source order (the ESTree children of the node,
    `Es` of SvelteStatic/EsScope.lean). (sec-isvalidstateruneplacement step 1: "the parent node") -/
def children : Es → List Es
  | .ident .. | .leaf .. | .lit .. | .importDecl .. => []
  | .node _ ks _ => ks
  | .call f args _ _ => f :: args
  | .new f args _ => f :: args
  | .member o p _ _ => o :: p
  | .assign _ t v _ => [t, v]
  | .update t _ => [t]
  | .await a _ => [a]
  | .func _ _ ps body _ _ => ps ++ body
  | .cls _ _ sup ms _ => sup ++ ms
  | .field _ _ ke v _ => ke ++ v
  | .method _ _ _ ke f _ => ke ++ [f]
  | .staticBlock body _ => body
  | .objectPat ps _ => ps
  | .arrayPat es _ => es
  | .property ke v _ => ke ++ [v]
  | .defaultVal t v _ => [t, v]
  | .rest a _ => [a]
  | .varDecl _ ds _ => ds
  | .declarator t i _ => t :: i
  | .block b _ => b
  | .forStmt h b _ => h ++ [b]
  | .forInOf _ l r b _ => [l, r, b]
  | .catchClause ps b _ => ps ++ b
  | .switchStmt d cs _ => d :: cs
  | .labeled _ b _ => [b]
  | .exportNamed ls _ => ls

/-- `TOcc roots e anc`: the node `e` occurs in the module with statements `roots`, and `anc` are
    its ancestors, the parent first (sec-isvalidstateruneplacement step 1). -/
inductive TOcc (roots : List Es) : Es → List Es → Prop
  | root {e : Es} : e ∈ roots → TOcc roots e []
  | kid {e x : Es} {anc : List Es} : TOcc roots e anc → x ∈ children e → TOcc roots x (e :: anc)

/-- Step 4.e of IsValidStateRunePlacement: the statement `s`, with ancestors `anc`, is an element
    of the body of the function of a `MethodDefinition` whose kind is `"constructor"` (the
    function of a method is a `FunctionExpression` with a block body, ECMA-262 15.4).
    (sec-isvalidstateruneplacement) -/
def CtorBodyStmt (s : Es) (anc : List Es) : Prop :=
  ∃ (k : FnKind) (nm : List Ident) (ps body : List Es) (fsp : Span) (fs : Bool) (key : Key)
    (ke : List Es) (msp : Span) (rest : List Es),
    anc = .func k nm ps body false fsp ::
      .method .constructor fs key ke (.func k nm ps body false fsp) msp :: rest ∧ s ∈ body

/-- The statement `s`, with ancestors `anc`, is the first statement of the block body of a
    function (inspect.trace.early.placement). -/
def FirstStmt (s : Es) (anc : List Es) : Prop :=
  ∃ (k : FnKind) (nm : List Ident) (ps body : List Es) (fsp : Span) (rest : List Es),
    anc = .func k nm ps (s :: body) false fsp :: rest

/-- Step 4.d of IsValidStateRunePlacement for the key `k` and the computed property expression
    `ps` of a member access: a non-computed `Identifier` (`name`), a `PrivateIdentifier`
    (`privateName`), or a computed `Literal`: a string, numeric or BigInt literal (`literal`), or
    another literal, whose key is `computed` and whose property expression is the literal.
    (sec-isvalidstateruneplacement) -/
def ValidKey (ps : List Es) (k : Key) : Prop :=
  (∃ n, k = .name n) ∨ (∃ n, k = .privateName n) ∨ (∃ n, k = .literal n) ∨
    (k = .computed ∧ ((∃ l lsp, ps = [.lit l lsp]) ∨ ∃ lsp, ps = [.leaf "Literal" lsp]))

/-- Step 4.c and 4.d of IsValidStateRunePlacement: the left operand is a `MemberExpression` whose
    object is a `ThisExpression` and whose property is valid (`ValidKey`).
    (sec-isvalidstateruneplacement) -/
def ThisMemberTarget (t : Es) : Prop :=
  ∃ (tsp : Span) (ps : List Es) (k : Key) (msp : Span),
    t = .member (.leaf "ThisExpression" tsp) ps k msp ∧ ValidKey ps k

/-- **IsValidStateRunePlacement(call)** (sec-isvalidstateruneplacement) in a Svelte module, for
    a call with ancestors `anc`, read on the syntax tree: step 2 (the initializer of a
    `VariableDeclarator`; a module has no `{@const}` tag), step 3 (the value of a class field that
    is neither static nor computed: a computed key has a key expression), step 4 (the right
    operand of an assignment `=` to a member of `this` with a valid key, which is the expression
    of an `ExpressionStatement` of the body of a constructor), step 5 (false otherwise). -/
def ValidStatePlacement (call : Es) : List Es → Prop
  | .declarator _ i _ :: _ => call ∈ i
  | .field s _ ke v _ :: _ => call ∈ v ∧ s = false ∧ ke = []
  | .assign op t v asp :: rest =>
    v = call ∧ op = "=" ∧ ThisMemberTarget t ∧
      ∃ ks esp rest', rest = .node "ExpressionStatement" ks esp :: rest' ∧
        Es.assign op t v asp ∈ ks ∧ CtorBodyStmt (.node "ExpressionStatement" ks esp) rest'
  | _ => False

/-! ## The invariant of the positions of the walk -/

/-- What the parent marker `par` of a position says about the tree, for the outermost expression
    `x` reached from the node by the steps of the position and the ancestors `anc` of `x`
    (sec-getrunename, sec-isvalidstateruneplacement, effect.placement,
    inspect.trace.early.placement). The markers that no rule of this file reads say nothing. -/
def ParInv (par : SParent) (x : Es) (anc : List Es) : Prop :=
  match par with
  | .argument => ∃ f args o sp rest, anc = .call f args o sp :: rest ∧ x ∈ args
  | .chain => ∃ ks sp rest, anc = .node "ChainExpression" ks sp :: rest ∧ x ∈ ks
  | .exprStmt first ctor =>
    ∃ ks sp rest, anc = .node "ExpressionStatement" ks sp :: rest ∧ x ∈ ks ∧
      (ctor = true → CtorBodyStmt (.node "ExpressionStatement" ks sp) rest) ∧
      (first = true → FirstStmt (.node "ExpressionStatement" ks sp) rest)
  | .declInit _ target top =>
    ∃ t i sp rest, anc = .declarator t i sp :: rest ∧ x ∈ i ∧ targetOf t = target ∧
      (top = true → ∃ k ds dsp, rest = [.varDecl k ds dsp])
  | .classField s comp =>
    ∃ k ke v sp rest, anc = .field s k ke v sp :: rest ∧ x ∈ v ∧ comp = !ke.isEmpty
  | .assignment op tm vk ctor =>
    ∃ t sp rest, anc = .assign op t x sp :: rest ∧ isThisMember t = tm ∧ validMemberKey t = vk ∧
      (ctor = true → ∃ ks esp rest', rest = .node "ExpressionStatement" ks esp :: rest' ∧
        Es.assign op t x sp ∈ ks ∧ CtorBodyStmt (.node "ExpressionStatement" ks esp) rest')
  | .stmt first ctor => (ctor = true → CtorBodyStmt x anc) ∧ (first = true → FirstStmt x anc)
  | .ctorFn => ∃ fs k ke msp rest, anc = .method .constructor fs k ke x msp :: rest
  | _ => True

/-- One step outward from the node `e` to its parent `a` (sec-getrunename steps 2 and 3): `a` is
    a call whose callee is `e`, or a member access whose object is `e`, as the step says. -/
def StepOK (e : Es) : RefStep → Es → Prop
  | .callee spr o _, a => ∃ args sp, a = .call e args o sp ∧ args.map isSpreadArg = spr
  | .member n, a => ∃ ps k sp, a = .member e ps k sp ∧ memberStep k = .member n
  | .computed, a => ∃ ps k sp, a = .member e ps k sp ∧ memberStep k = .computed

/-- The steps `st` from the node `e` with ancestors `anc` lead to the outermost expression `x`
    (sec-getrunename). -/
def ChainOK : Es → List RefStep → List Es → Es → Prop
  | e, [], _, x => x = e
  | e, s :: st, a :: anc, x => StepOK e s a ∧ ChainOK a st anc x
  | _, _ :: _, [], _ => False

/-- **The invariant of a position** of the walk of a module: its node occurs in the tree, its
    steps lead to the outermost expression `x`, and its parent marker describes the parent of `x`
    (sec-getrunename, sec-isvalidstateruneplacement). -/
def PosInv (roots : List Es) (p : Pos) : Prop :=
  ∃ anc x, TOcc roots p.e anc ∧ ChainOK p.e p.st anc x ∧ ParInv p.par x (anc.drop p.st.length)

theorem here_stmt {st : List RefStep} {par : SParent} {f c : Bool}
    (h : par.here st = .stmt f c) : st = [] ∧ par = .stmt f c := by
  cases st <;> simp_all [SParent.here]

theorem here_ctorStmt {st : List RefStep} {par : SParent} (h : (par.here st).ctorStmt = true) :
    st = [] ∧ ∃ f, par = .exprStmt f true := by
  cases st with
  | nil => cases par <;> simp_all [SParent.here, SParent.ctorStmt]
  | cons _ _ => simp [SParent.here, SParent.ctorStmt] at h

theorem here_ctorFn {st : List RefStep} {par : SParent} (h : (par.here st).isCtorFn = true) :
    st = [] ∧ par = .ctorFn := by
  cases st with
  | nil => cases par <;> simp_all [SParent.here, SParent.isCtorFn]
  | cons _ _ => simp [SParent.here, SParent.isCtorFn] at h

/-- A child with no steps whose parent marker holds is a position of the invariant. -/
theorem inv_child {roots : List Es} {e y : Es} {anc : List Es} {m : SMode} {par : SParent}
    {c : Ctx} (ht : TOcc roots e anc) (hy : y ∈ children e) (hp : ParInv par y (e :: anc)) :
    PosInv roots ⟨m, [], par, c, y⟩ :=
  ⟨e :: anc, y, TOcc.kid ht hy, rfl, hp⟩

theorem mem_listPos_iff {q : Pos} {m : SMode} {par : SParent} {c : Ctx} {es : List Es} :
    q ∈ listPos m par c es ↔ ∃ y ∈ es, q = ⟨m, [], par, c, y⟩ := by
  simp [listPos, eq_comm]

theorem mem_stmtPos_iff {q : Pos} {ctor : Bool} {c : Ctx} :
    ∀ (es : List Es) (first : Bool), q ∈ stmtPos ctor first c es →
      ∃ y f, y ∈ es ∧ q = ⟨.expr, [], .stmt f ctor, c, y⟩ ∧
        (f = true → first = true ∧ ∃ es', es = y :: es')
  | [], _, h => by simp [stmtPos] at h
  | e :: es, first, h => by
    simp only [stmtPos, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨e, first, List.mem_cons_self .., rfl, fun _ => ⟨by assumption, es, rfl⟩⟩
    · obtain ⟨y, f, hy, rfl, hf⟩ := mem_stmtPos_iff es false h
      refine ⟨y, f, List.mem_cons_of_mem _ hy, rfl, fun h => ?_⟩
      exact absurd (hf h).1 (by simp)

theorem mem_declPos_iff {q : Pos} {k : VarKind} {top : Bool} {c : Ctx} :
    ∀ (ds : List Es), q ∈ declPos k top c ds →
      (∃ t i dsp, Es.declarator t i dsp ∈ ds ∧
        (q = ⟨.decl, [], .declTarget i, c, t⟩ ∨
          ∃ y ∈ i, q = ⟨.expr, [], .declInit k (targetOf t) top, c, y⟩)) ∨
      ∃ y ∈ ds, q = ⟨.expr, [], .other, c, y⟩
  | [], h => by simp [declPos] at h
  | e :: ds, h => by
    have ih := fun h => mem_declPos_iff (q := q) (k := k) (top := top) (c := c) ds h
    cases e with
    | declarator t i dsp =>
      simp only [declPos, List.mem_cons, List.mem_append] at h
      rcases h with (rfl | h) | h
      · exact .inl ⟨t, i, dsp, List.mem_cons_self .., .inl rfl⟩
      · obtain ⟨y, hy, rfl⟩ := mem_listPos_iff.mp h
        exact .inl ⟨t, i, dsp, List.mem_cons_self .., .inr ⟨y, hy, rfl⟩⟩
      · rcases ih h with ⟨t', i', dsp', hd, hq⟩ | ⟨y, hy, rfl⟩
        · exact .inl ⟨t', i', dsp', List.mem_cons_of_mem _ hd, hq⟩
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩
    | _ =>
      simp only [declPos, List.mem_cons] at h
      rcases h with rfl | h
      · exact .inr ⟨_, List.mem_cons_self .., rfl⟩
      · rcases ih h with ⟨t', i', dsp', hd, hq⟩ | ⟨y, hy, rfl⟩
        · exact .inl ⟨t', i', dsp', List.mem_cons_of_mem _ hd, hq⟩
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-- The positions of the declarators of a variable declaration that occurs in the tree satisfy
    the invariant; `top` only for a statement of the module (sec-isvalidstateruneplacement
    step 2). -/
theorem declPos_inv {roots : List Es} {k : VarKind} {top : Bool} {c : Ctx} {ds : List Es}
    {sp : Span} {anc : List Es} (hv : TOcc roots (.varDecl k ds sp) anc)
    (htop : top = true → anc = []) {q : Pos} (hq : q ∈ declPos k top c ds) : PosInv roots q := by
  rcases mem_declPos_iff ds hq with ⟨t, i, dsp, hd, hq⟩ | ⟨y, hy, rfl⟩
  · have hdo : TOcc roots (.declarator t i dsp) (.varDecl k ds sp :: anc) := TOcc.kid hv hd
    rcases hq with rfl | ⟨y, hy, rfl⟩
    · exact inv_child hdo (by simp [children]) trivial
    · refine inv_child hdo (by simp [children, hy]) ⟨t, i, dsp, _, rfl, hy, rfl, fun h => ?_⟩
      exact ⟨k, ds, sp, by rw [htop h]⟩
  · exact inv_child hv hy trivial

theorem nodeParent_inv {t : String} {ks : List Es} {sp : Span} {anc : List Es} {y : Es}
    (hy : y ∈ ks) : ParInv (nodeParent t) y (.node t ks sp :: anc) := by
  unfold nodeParent
  by_cases h1 : t = "ExpressionStatement"
  · subst h1
    exact ⟨ks, sp, anc, rfl, hy, by simp, by simp⟩
  · by_cases h2 : t = "ChainExpression"
    · subst h2
      simp only [beq_iff_eq, h1, ite_false, ite_true]
      exact ⟨ks, sp, anc, rfl, hy⟩
    · simp [h1, h2, ParInv]

theorem stmtNodeParent_inv {f cr : Bool} {t : String} {ks : List Es} {sp : Span} {anc : List Es}
    {y : Es} (hy : y ∈ ks) (hp : ParInv (.stmt f cr) (.node t ks sp) anc) :
    ParInv (stmtNodeParent (.stmt f cr) t) y (.node t ks sp :: anc) := by
  unfold stmtNodeParent
  by_cases h1 : t = "ExpressionStatement"
  · subst h1
    simp only
    exact ⟨ks, sp, anc, rfl, hy, hp.1, hp.2⟩
  · simp only [beq_iff_eq, h1, ite_false]
    exact nodeParent_inv hy

/-- **The walk preserves the invariant** from a position to the positions it reads next
    (sec-getrunename, sec-isvalidstateruneplacement). -/
theorem kid_inv {roots : List Es} {p q : Pos} (hp : PosInv roots p) (hq : q ∈ p.kids) :
    PosInv roots q := by
  obtain ⟨m, st, par, c, e⟩ := p
  obtain ⟨anc, x, ht, hc, hpar⟩ := hp
  -- a child of the node read from the list `es`, with no steps
  have lst : ∀ {es : List Es} {m' : SMode} {par' : SParent} {c' : Ctx},
      q ∈ listPos m' par' c' es → (∀ y ∈ es, y ∈ children e) →
      (∀ y ∈ es, ParInv par' y (e :: anc)) → PosInv roots q := by
    intro es m' par' c' h hs hpp
    obtain ⟨y, hy, rfl⟩ := mem_listPos_iff.mp h
    exact inv_child ht (hs y hy) (hpp y hy)
  -- the object of a member access or the callee of a call: one more step outward
  have outer : ∀ {y : Es} {s : RefStep}, q = ⟨.expr, s :: st, par, c, y⟩ →
      y ∈ children e → StepOK y s e → PosInv roots q := by
    intro y s h hy hs
    subst h
    exact ⟨e :: anc, x, TOcc.kid ht hy, ⟨hs, hc⟩, by simpa using hpar⟩
  cases e with
  | ident n sp => cases m <;> simp [Pos.kids] at hq
  | leaf _ _ => cases m <;> simp [Pos.kids] at hq
  | lit _ _ => cases m <;> simp [Pos.kids] at hq
  | importDecl _ _ _ _ => cases m <;> simp [Pos.kids] at hq
  | exportNamed _ _ => cases m <;> simp [Pos.kids] at hq
  | node t ks sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids] at hq
      refine lst hq (fun y hy => by simpa [children] using hy) (fun y hy => ?_)
      by_cases hs : ∃ f cr, par.here st = .stmt f cr
      · obtain ⟨f, cr, hs⟩ := hs
        rw [hs]
        obtain ⟨rfl, rfl⟩ := here_stmt hs
        simp only [ChainOK] at hc
        subst hc
        exact stmtNodeParent_inv hy (by simpa using hpar)
      · have he : stmtNodeParent (par.here st) t = nodeParent t := by
          generalize par.here st = q' at hs
          cases q' <;> simp_all [stmtNodeParent]
        rw [he]
        exact nodeParent_inv hy
  | call f args o sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons] at hq
      rcases hq with hq | hq
      · exact outer hq (by simp [children]) ⟨args, sp, rfl, rfl⟩
      · exact lst hq (fun y hy => by simp [children, hy]) (fun y hy => ⟨f, args, o, sp, anc, rfl, hy⟩)
  | new f args sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact inv_child ht (by simp [children]) trivial
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | member o pr k sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons] at hq
      rcases hq with hq | hq
      · refine outer hq (by simp [children]) ?_
        cases k <;> exact ⟨pr, _, sp, rfl, rfl⟩
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | assign op t v sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl
      · exact inv_child ht (by simp [children]) trivial
      · refine inv_child ht (by simp [children]) ⟨t, sp, anc, rfl, rfl, rfl, fun h => ?_⟩
        obtain ⟨rfl, f, rfl⟩ := here_ctorStmt h
        simp only [ChainOK] at hc
        subst hc
        obtain ⟨ks, esp, rest, h1, h2, h3, -⟩ := hpar
        exact ⟨ks, esp, rest, h1, h2, h3 rfl⟩
  | update t sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_singleton] at hq
      subst hq
      exact inv_child ht (by simp [children]) trivial
  | await a sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_singleton] at hq
      subst hq
      exact inv_child ht (by simp [children]) trivial
  | func k name params body eb sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append] at hq
      rcases hq with hq | hq
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      · split at hq
        · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
        · rename_i heb
          simp at heb
          subst heb
          obtain ⟨y, f, hy, rfl, hf⟩ := mem_stmtPos_iff body true hq
          refine inv_child ht (by simp [children, hy]) ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨rfl, rfl⟩ := here_ctorFn h
            simp only [ChainOK] at hc
            subst hc
            obtain ⟨fs, key, ke, msp, rest, h1⟩ := hpar
            exact ⟨k, name, params, body, sp, fs, key, ke, msp, rest, by simpa using h1, hy⟩
          · obtain ⟨-, es', rfl⟩ := hf h
            exact ⟨k, name, params, es', sp, anc, rfl⟩
  | cls decl name sup members sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append] at hq
      rcases hq with hq | hq
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | field s key ke v sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append] at hq
      rcases hq with hq | hq
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      · exact lst hq (fun y hy => by simp [children, hy]) (fun y hy => ⟨key, ke, v, sp, anc, rfl, hy, rfl⟩)
  | method kind fs key ke f sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      · refine inv_child ht (by simp [children]) ?_
        cases kind <;> first | exact trivial | exact ⟨fs, key, ke, sp, anc, rfl⟩
  | staticBlock body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids] at hq
      obtain ⟨y, f, hy, rfl, hf⟩ := mem_stmtPos_iff body false hq
      refine inv_child ht (by simp [children, hy]) ⟨fun h => by simp at h, fun h => ?_⟩
      exact absurd (hf h).1 (by simp)
  | objectPat ps sp =>
    simp only [Pos.kids] at hq
    cases m <;> exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => by
      cases par <;> simp [SParent.propsOf, ParInv])
  | arrayPat es sp =>
    simp only [Pos.kids] at hq
    cases m <;> exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | property ke v sp =>
    cases m <;> simp only [Pos.kids, List.mem_append, List.mem_singleton] at hq <;>
      rcases hq with hq | rfl <;>
      first
      | exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      | exact inv_child ht (by simp [children]) (by cases par <;> simp [SParent.valueOf, ParInv])
  | defaultVal t v sp =>
    cases m <;> simp only [Pos.kids, List.mem_cons, List.mem_nil_iff, or_false] at hq <;>
      rcases hq with rfl | rfl <;> exact inv_child ht (by simp [children]) trivial
  | rest a sp =>
    cases m <;> simp only [Pos.kids, List.mem_singleton] at hq <;> subst hq <;>
      exact inv_child ht (by simp [children]) trivial
  | varDecl k ds sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids] at hq
      exact declPos_inv ht (fun h => by simp at h) hq
  | declarator t i sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact inv_child ht (by simp [children]) trivial
      · exact lst hq (fun y hy => by simp [children, hy]) (fun y hy => ⟨t, i, sp, anc, rfl, hy, rfl, fun h => by simp at h⟩)
  | block body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids] at hq
      exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | forStmt head body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
      · exact inv_child ht (by simp [children]) trivial
  | forInOf aw l r body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact inv_child ht (by simp [children]) trivial
  | catchClause ps body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_append] at hq
      rcases hq with hq | hq <;>
        exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | switchStmt d cs sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact inv_child ht (by simp [children]) trivial
      · exact lst hq (fun y hy => by simp [children, hy]) (fun _ _ => trivial)
  | labeled dl body sp =>
    cases m with
    | decl => simp [Pos.kids] at hq
    | _ =>
      simp only [Pos.kids, List.mem_singleton] at hq
      subst hq
      exact inv_child ht (by simp [children]) trivial

/-- **Every position that the walk of a module reaches satisfies the invariant**
    (sec-getrunename, sec-isvalidstateruneplacement): its node occurs in the syntax tree, and its
    steps and parent marker describe the ancestors of the node in the tree. -/
theorem SOcc.inv {roots : List Es} {p : Pos} (h : SOcc roots p) : PosInv roots p := by
  induction h with
  | root hp =>
    rename_i p
    induction roots with
    | nil => simp [rootPos] at hp
    | cons e es ih =>
      simp only [rootPos, List.mem_append] at hp
      have lift : ∀ {e' : Es} {anc : List Es}, TOcc es e' anc → TOcc (e :: es) e' anc := by
        intro e' anc h
        induction h with
        | root h => exact TOcc.root (List.mem_cons_of_mem _ h)
        | kid _ hy ih => exact TOcc.kid ih hy
      rcases hp with hp | hp
      · cases e with
        | varDecl k ds sp =>
          exact declPos_inv (TOcc.root (List.mem_cons_self ..)) (fun _ => rfl) hp
        | _ =>
          simp only [List.mem_singleton] at hp
          subst hp
          exact ⟨[], _, TOcc.root (List.mem_cons_self ..), rfl, trivial⟩
      · obtain ⟨anc, x, ht, hc, hpar⟩ := ih hp
        exact ⟨anc, x, lift ht, hc, hpar⟩
  | kid _ hq ih => exact kid_inv ih hq

/-! ## Accepted rune calls are valid on the syntax tree -/

theorem validMemberKey_spec {o : Es} {ps : List Es} {k : Key} {msp : Span}
    (h : validMemberKey (.member o ps k msp) = true) : ValidKey ps k := by
  unfold validMemberKey at h
  split at h
  all_goals first
    | (simp at h; done)
    | (rename_i heq; simp only [Es.member.injEq] at heq; obtain ⟨-, rfl, rfl, -⟩ := heq; simp [ValidKey])

/-- **The placements that the module accepts are valid** (sec-isvalidstateruneplacement): if
    `modValidState` accepts the parent marker of the outermost expression `x` and the marker
    describes the ancestors `anc` of `x`, IsValidStateRunePlacement is true for `x`. -/
theorem modValidState_valid {par : SParent} {x : Es} {anc : List Es}
    (hv : modValidState par = true) (hp : ParInv par x anc) : ValidStatePlacement x anc := by
  cases par with
  | declInit k tg top =>
    obtain ⟨t, i, sp, rest, rfl, hx, -⟩ := hp
    exact hx
  | classField s comp =>
    obtain ⟨k, ke, v, sp, rest, rfl, hx, hc⟩ := hp
    simp only [modValidState, Bool.and_eq_true, Bool.not_eq_true'] at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨hx, rfl, ?_⟩
    cases ke <;> simp_all
  | assignment op tm vk ctor =>
    obtain ⟨t, sp, rest, rfl, htm, hvk, hctor⟩ := hp
    simp only [modValidState, Bool.and_eq_true, beq_iff_eq] at hv
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hv
    refine ⟨rfl, rfl, ?_, hctor rfl⟩
    have : ∃ tsp ps k msp, t = .member (.leaf "ThisExpression" tsp) ps k msp := by
      cases t with
      | member o ps k msp =>
        cases o with
        | leaf ty tsp =>
          by_cases hty : ty = "ThisExpression"
          · subst hty; exact ⟨tsp, ps, k, msp, rfl⟩
          · simp [isThisMember, hty] at htm
        | _ => simp [isThisMember] at htm
      | _ => simp [isThisMember] at htm
    obtain ⟨tsp, ps, k, msp, rfl⟩ := this
    exact ⟨tsp, ps, k, msp, rfl, validMemberKey_spec hvk⟩
  | _ => simp [modValidState] at hv

theorem ofName_stateRaw : Rune.ofName? "$state.raw" = some .stateRaw := by decide
theorem ofName_derivedBy : Rune.ofName? "$derived.by" = some .derivedBy := by decide
theorem ofName_inspectTrace : Rune.ofName? "$inspect.trace" = some .inspectTrace := by decide
theorem baseNames_inspect : Rune.baseNames.contains "$inspect" = true := by decide

/-- A call of a state creation rune `r` with the steps `rest` after the call is reported with
    `state_invalid_placement` unless it is the outermost expression and its parent is valid
    (state.placement.invalid, derived.placement.invalid). -/
theorem stateCall_codes {r : Rune} (hr : r = .state ∨ r = .stateRaw ∨ r = .derived ∨ r = .derivedBy)
    (par : SParent) (n : String) (hn : Rune.ofName? n = some r) (spr : List Bool) (o b : Bool)
    (rest : List RefStep) (h : ¬(rest = [] ∧ modValidState par = true)) :
    Code.state_invalid_placement ∈ modKeypathCodes par n (.callee spr o b :: rest) := by
  have hp : modPlacement r (if rest.isEmpty then par else .other) = some .state_invalid_placement := by
    cases rest with
    | nil =>
      have : modValidState par = false := by simpa using h
      rcases hr with rfl | rfl | rfl | rfl <;> simp [modPlacement, this]
    | cons _ _ => rcases hr with rfl | rfl | rfl | rfl <;> simp [modPlacement, modValidState]
  simp only [List.isEmpty_iff] at hp
  rcases hr with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) [modKeypathCodes, modCallCodes, hn, Ctx.spreadPrecedes, hp]

/-- The callee of a call of a state creation rune: `$state`, `$derived`, `$state.raw` or
    `$derived.by`, whose identifier `n` has the span `s` (sec-getrunename). -/
def StateCallee (f : Es) (n : String) (s : Span) : Prop :=
  (n = "$state" ∨ n = "$derived") ∧
    (f = .ident n s ∨
      ∃ msp, (n = "$state" ∧ f = .member (.ident n s) [] (.name "raw") msp) ∨
        (n = "$derived" ∧ f = .member (.ident n s) [] (.name "by") msp))

/-- **Every call of a state creation rune that a Svelte module accepts is valid on the syntax
    tree** (state.placement.valid, state.placement.invalid, derived.placement.invalid,
    state.placement.constructor-return, sec-isvalidstateruneplacement): for every call of
    `$state`, `$state.raw`, `$derived` or `$derived.by` that the walk of the module reaches, whose
    name is not declared in the module (state.rune.shadowed), if `moduleRuneDiags` has no
    `state_invalid_placement` at the rune, then the call occurs in the syntax tree with ancestors
    for which IsValidStateRunePlacement(call) is true. In particular a constructor assignment that
    is not the expression of an expression statement of the constructor body is never accepted,
    whatever expression contains it. -/
theorem module_state_accepted {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {f : Es} {args : List Es} {o : Bool} {sp : Span} {n : String} {s : Span}
    (h : SOcc roots ⟨m, st, par, c, .call f args o sp⟩) (hm : m ≠ .decl) (hf : StateCallee f n s)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ n)
    (hno : diag .state_invalid_placement s ∉ moduleRuneDiags roots) :
    ∃ anc, TOcc roots (.call f args o sp) anc ∧ ValidStatePlacement (.call f args o sp) anc := by
  have hok : st = [] ∧ modValidState par = true := by
    apply Classical.byContradiction
    intro hbad
    apply hno
    have h1 := h.callee hm
    obtain ⟨hn, hf⟩ := hf
    have hb : Rune.baseNames.contains n = true := by
      rcases hn with rfl | rfl <;> decide
    rcases hf with rfl | ⟨msp, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have h2 := h1.ident (by simp)
      refine mem_moduleRuneDiags h2 hb hu ?_
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      rcases hn with rfl | rfl
      · exact stateCall_codes (.inl rfl) par _ ofName_state _ o false st hbad
      · exact stateCall_codes (.inr (.inr (.inl rfl))) par _ ofName_derived _ o false st hbad
    · have h2 := (h1.object (by simp)).ident (by simp)
      refine mem_moduleRuneDiags h2 hb hu ?_
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      have : ("$state" ++ "." ++ "raw") = "$state.raw" := rfl
      simp only [memberStep, modKeypathCodes, this, ofName_stateRaw, Option.isSome_some, ite_true]
      exact stateCall_codes (.inr (.inl rfl)) par _ ofName_stateRaw _ o false st hbad
    · have h2 := (h1.object (by simp)).ident (by simp)
      refine mem_moduleRuneDiags h2 hb hu ?_
      refine List.mem_map.mpr ⟨_, ?_, rfl⟩
      have : ("$derived" ++ "." ++ "by") = "$derived.by" := rfl
      simp only [memberStep, modKeypathCodes, this, ofName_derivedBy, Option.isSome_some, ite_true]
      exact stateCall_codes (.inr (.inr (.inr rfl))) par _ ofName_derivedBy _ o false st hbad
  obtain ⟨rfl, hv⟩ := hok
  obtain ⟨anc, x, ht, hc, hpar⟩ := h.inv
  simp only [ChainOK] at hc
  subst hc
  exact ⟨anc, ht, modValidState_valid hv (by simpa using hpar)⟩

/-- **Every `$effect(...)` call that a Svelte module accepts is the expression of an expression
    statement** (effect.placement): for every call of `$effect` that the walk reaches, not
    declared in the module, if `moduleRuneDiags` has no `effect_invalid_placement` at the rune,
    the parent of the call in the syntax tree is an `ExpressionStatement` whose expression it
    is. -/
theorem module_effect_accepted {roots : List Es} {m : SMode} {st : List RefStep} {par : SParent}
    {c : Ctx} {args : List Es} {o : Bool} {sp : Span} {s : Span}
    (h : SOcc roots ⟨m, st, par, c, .call (.ident "$effect" s) args o sp⟩) (hm : m ≠ .decl)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$effect")
    (hno : diag .effect_invalid_placement s ∉ moduleRuneDiags roots) :
    ∃ ks esp rest, TOcc roots (.call (.ident "$effect" s) args o sp)
      (.node "ExpressionStatement" ks esp :: rest) ∧ Es.call (.ident "$effect" s) args o sp ∈ ks := by
  have hok : st = [] ∧ ∃ f ct, par = .exprStmt f ct := by
    apply Classical.byContradiction
    intro hbad
    apply hno
    refine mem_moduleRuneDiags ((h.callee hm).ident (by simp)) baseNames_effect hu ?_
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    have hp : modPlacement .effect (if st.isEmpty then par else .other) =
        some .effect_invalid_placement := by
      cases st with
      | nil =>
        cases par <;> simp_all [modPlacement]
      | cons _ _ => simp [modPlacement]
    simp only [List.isEmpty_iff] at hp
    simp (config := { decide := true }) [modKeypathCodes, modCallCodes, ofName_effect,
      Ctx.spreadPrecedes, hp]
  obtain ⟨rfl, f, ct, rfl⟩ := hok
  obtain ⟨anc, x, ht, hc, hpar⟩ := h.inv
  simp only [ChainOK] at hc
  subst hc
  obtain ⟨ks, esp, rest, rfl, hx, -⟩ := hpar
  exact ⟨ks, esp, rest, ht, hx⟩

/-- **Every `$inspect.trace(...)` call that a Svelte module accepts is the first statement of
    the block body of a function** (inspect.trace.early.placement): for every call of
    `$inspect.trace` without spread arguments (whose check precedes the placement,
    props.early.spread-precedence) that the walk reaches, not declared in the module, if
    `moduleRuneDiags` has no `inspect_trace_invalid_placement` at the rune, the parent of the call is an
    `ExpressionStatement` that is the first statement of the block body of a function. -/
theorem module_inspect_trace_accepted {roots : List Es} {m : SMode} {st : List RefStep}
    {par : SParent} {c : Ctx} {args : List Es} {o : Bool} {sp msp : Span} {s : Span}
    (h : SOcc roots ⟨m, st, par, c,
      .call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o sp⟩) (hm : m ≠ .decl)
    (hs : (args.map isSpreadArg).any id = false)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$inspect")
    (hno : diag .inspect_trace_invalid_placement s ∉ moduleRuneDiags roots) :
    ∃ ks esp rest, TOcc roots (.call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o sp)
      (.node "ExpressionStatement" ks esp :: rest) ∧
      Es.call (.member (.ident "$inspect" s) [] (.name "trace") msp) args o sp ∈ ks ∧
      FirstStmt (.node "ExpressionStatement" ks esp) rest := by
  have hok : st = [] ∧ ∃ ct, par = .exprStmt true ct := by
    apply Classical.byContradiction
    intro hbad
    apply hno
    refine mem_moduleRuneDiags (((h.callee hm).object (by simp)).ident (by simp)) baseNames_inspect hu ?_
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    have hp : modPlacement .inspectTrace (if st.isEmpty then par else .other) =
        some .inspect_trace_invalid_placement := by
      cases st with
      | nil =>
        cases par with
        | exprStmt f ct => cases f <;> simp_all [modPlacement]
        | _ => simp [modPlacement]
      | cons _ _ => simp [modPlacement]
    simp only [List.isEmpty_iff] at hp
    have : ("$inspect" ++ "." ++ "trace") = "$inspect.trace" := rfl
    simp only [memberStep, modKeypathCodes, this, ofName_inspectTrace, Option.isSome_some, ite_true,
      modCallCodes]
    simp (config := { decide := true }) [Ctx.spreadPrecedes, hs, hp]
  obtain ⟨rfl, ct, rfl⟩ := hok
  obtain ⟨anc, x, ht, hc, hpar⟩ := h.inv
  simp only [ChainOK] at hc
  subst hc
  obtain ⟨ks, esp, rest, rfl, hx, -, hf⟩ := hpar
  exact ⟨ks, esp, rest, ht, hx, hf rfl⟩

/-- **A constructor assignment that is an operand of a member access is rejected**
    (IsValidStateRunePlacement step 4.e, state.placement.constructor-return): in the statement
    `(this.x = $state(v)).y;` of the body of the constructor of any class of the module, the
    assignment is not the expression of the expression statement (its parent is the member
    access), and the call gets `state_invalid_placement`. -/
theorem module_constructor_operand {roots : List Es} {m : SMode} {st : List RefStep}
    {par : SParent} {c : Ctx} {decl : Bool} {name : List Ident} {sup members : List Es}
    {sp : Span} {fs : Bool} {k : Key} {ke : List Es} {msp : Span} {params body : List Es}
    {fsp tsp msp2 : Span} {key : String} {s : Span} {as : List Es} {o : Bool}
    {sp' asp esp : Span} {pr : List Es} {k2 : Key} {msp3 : Span}
    (h : SOcc roots ⟨m, st, par, c, .cls decl name sup members sp⟩) (hm : m ≠ .decl)
    (hmem : Es.method .constructor fs k ke (.func .expression [] params body false fsp) msp ∈ members)
    (hst : Es.node "ExpressionStatement"
      [.member (.assign "=" (.member (.leaf "ThisExpression" tsp) [] (.name key) msp2)
        (.call (.ident "$state" s) as o sp') asp) pr k2 msp3] esp ∈ body)
    (hu : ∀ d ∈ decls (analyze roots), d.name ≠ "$state") :
    diag .state_invalid_placement s ∈ moduleRuneDiags roots := by
  obtain ⟨c1, h1⟩ := h.classMember hm hmem
  obtain ⟨c2, first, h2⟩ := h1.ctorStmt (by simp) hst
  obtain ⟨f', ct, h3⟩ := h2.exprStmt (by simp) (List.mem_singleton_self _)
  have h4 := h3.object (by simp)
  have h5 : SOcc roots ⟨.expr, [], .assignment "=" true true false, c2,
      .call (.ident "$state" s) as o sp'⟩ := by
    apply SOcc.kid h4
    simp [Pos.kids, SParent.here, isThisMember, validMemberKey, SParent.ctorStmt]
  have h6 := (h5.callee (by simp)).ident (by simp)
  exact mem_moduleRuneDiags h6 baseNames_state hu
    (stateLike_call_invalid s _ _ o "$state" (Or.inl rfl) rfl)

end Es

end SvelteStatic
