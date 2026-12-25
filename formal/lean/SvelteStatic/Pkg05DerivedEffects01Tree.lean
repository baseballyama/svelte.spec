/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: the walk `sw` reaches every node of a
  tree that has the shape of a parsed tree, and what it records there is what the tree says.

  `Under e anc x anc'` says that the node `x` occurs in the tree `e`, with the ancestors `anc'`
  (the parent first); it is defined from the children of each node only. `reach` is the main
  result: at every such occurrence, except the local names of export specifiers, `sw` reads the
  node in a position whose parent marker is exact (`Mark`): it is valid for
  IsValidStateRunePlacement exactly when `ValidStatePlacement` holds of the ancestors, and it is
  that of an expression statement exactly when the parent is one.
-/
import SvelteStatic.Pkg05DerivedEffects01Model

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es

/-! ## Occurrences -/

/-- `Under e anc x anc'`: the node `x` occurs in the tree `e`, whose own ancestors are `anc`, and
    `anc'` are the ancestors of the occurrence, the parent first (sec-isvalidstateruneplacement
    step 1: "the parent node of call"). -/
inductive Under : Es → List Es → Es → List Es → Prop
  | refl (e : Es) (anc : List Es) : Under e anc e anc
  | kid {e y x : Es} {anc anc' : List Es} : y ∈ Es.children e → Under y (e :: anc) x anc' →
      Under e anc x anc'

/-- The node `x` occurs in the program, in the fragment `f`, with the ancestors `anc`
    (sec-annex-d-static-es). -/
def Occ (p : Prog) (f : Frag) (x : Es) (anc : List Es) : Prop :=
  f ∈ p.frags ∧ Under f.root [] x anc

theorem Under.trans {a b c : Es} {l m n : List Es} (h1 : Under a l b m) (h2 : Under b m c n) :
    Under a l c n := by
  induction h1 with
  | refl => exact h2
  | kid hy _ ih => exact .kid hy (ih h2)

theorem children_eq (e : Es) : Unified.children e = Es.children e := by cases e <;> rfl

theorem Under.sub {e x : Es} {l m : List Es} (h : Under e l x m) : Unified.Sub x e := by
  induction h with
  | refl => exact .refl _
  | kid hy _ ih => exact .child (by rw [children_eq]; exact hy) ih

theorem under_of_sub {x e : Es} (h : Unified.Sub x e) : ∀ l, ∃ m, Under e l x m := by
  induction h with
  | refl => exact fun l => ⟨l, .refl _ _⟩
  | child hc _ ih =>
    intro l
    obtain ⟨m, hm⟩ := ih (_ :: l)
    exact ⟨m, .kid (by rw [← children_eq]; exact hc) hm⟩

/-- **The nodes that the rules of the package read are the nodes of the trees** (`Prog.nodes`). -/
theorem mem_nodes_iff {p : Prog} {x : Es} : x ∈ p.nodes ↔ ∃ f anc, Occ p f x anc := by
  unfold Prog.nodes
  rw [Unified.mem_nodesL_iff]
  constructor
  · rintro ⟨r, hr, hs⟩
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hr
    obtain ⟨m, hm⟩ := under_of_sub hs []
    exact ⟨f, m, hf, hm⟩
  · rintro ⟨f, m, hf, hm⟩
    exact ⟨_, List.mem_map.mpr ⟨f, hf, rfl⟩, hm.sub⟩

/-- The functions among the ancestors of an occurrence, innermost first, by their spans
    (derived.referenced-locally). -/
def funcSpans (anc : List Es) : List Span := (anc.filter isFunc).map Es.span

/-! ## The exact parent markers -/

/-- The parent of the call is an `ExpressionStatement` (effect.placement). -/
def InExprStmt : List Es → Prop
  | .node "ExpressionStatement" _ _ :: _ => True
  | _ => False

/-- The parent of an assignment is an `ExpressionStatement` of a constructor body
    (IsValidStateRunePlacement step 4.e). -/
def CtorStmtParent (anc : List Es) : Prop :=
  ∃ ks esp rest, anc = .node "ExpressionStatement" ks esp :: rest ∧
    CtorBodyStmt (.node "ExpressionStatement" ks esp) rest

/-- Whether the marker is that of a statement of a constructor body. (IsValidStateRunePlacement
    step 4.e) -/
def isCtorStmt : SParent → Bool
  | .stmt _ c => c
  | _ => false

/-- What the marker `par` says exactly about a node `y` with the ancestors `anc`, for the nodes
    that the placement rules look at: a call (valid for IsValidStateRunePlacement; in an
    expression statement), an assignment (an expression statement of a constructor body), an
    expression statement (a statement of a constructor body) and a function (that of a
    constructor). (sec-isvalidstateruneplacement, effect.placement) -/
def Mark (par : SParent) (y : Es) (anc : List Es) : Prop :=
  match y with
  | .call .. => (modValidState par = true ↔ ValidStatePlacement y anc) ∧
      ((∃ f c, par = .exprStmt f c) ↔ InExprStmt anc)
  | .assign .. => (par.ctorStmt = true ↔ CtorStmtParent anc)
  | .node .. => (isCtorStmt par = true ↔ CtorBodyStmt y anc)
  | .func .. => (par.isCtorFn = true ↔
      ∃ s k ke msp rest, anc = .method .constructor s k ke y msp :: rest)
  | _ => True

/-- The markers that no placement rule accepts. (sec-isvalidstateruneplacement) -/
def Inert (par : SParent) : Prop :=
  modValidState par = false ∧ (∀ f c, par ≠ .exprStmt f c) ∧ isCtorStmt par = false ∧
    par.isCtorFn = false

theorem Inert.ctorStmt {par : SParent} (h : Inert par) : par.ctorStmt = false := by
  cases par <;> simp_all [Inert, SParent.ctorStmt]

/-- The parents that no placement rule looks at. (sec-isvalidstateruneplacement) -/
def Plain : Es → Prop
  | .declarator .. | .field .. | .assign .. | .node .. | .method .. | .func .. => False
  | _ => True

theorem mark_plain {par : SParent} {y h : Es} {anc : List Es} (hp : Inert par) (hh : Plain h) :
    Mark par y (h :: anc) := by
  have hc := hp.ctorStmt
  obtain ⟨h1, h2, h3, h4⟩ := hp
  cases y <;> cases h <;> simp_all [Mark, Plain, ValidStatePlacement, InExprStmt, CtorStmtParent,
    CtorBodyStmt]

theorem inert_other : Inert .other := by simp [Inert, modValidState, isCtorStmt, SParent.isCtorFn]
theorem inert_argument : Inert .argument := by simp [Inert, modValidState, isCtorStmt, SParent.isCtorFn]
theorem inert_default {i : Option Es} : Inert (.bindableDefault i) := by
  simp [Inert, modValidState, isCtorStmt, SParent.isCtorFn]
theorem inert_stmt {f : Bool} : Inert (.stmt f false) := by
  simp [Inert, modValidState, isCtorStmt, SParent.isCtorFn]

/-- A marker behind a member access or a call is not a placement (sec-getrunename). -/
theorem mark_steps {s : RefStep} {st : List RefStep} {par : SParent} {y h : Es} {anc : List Es}
    (hh : Plain h) : Mark (par.here (s :: st)) y (h :: anc) := by
  simpa [SParent.here] using mark_plain inert_other hh

/-! ## Positions of `sw` -/

/-- A position of `sw` (sec-getrunename): a node read with its mode, steps, parent marker and
    context, or a declarator of a declaration of kind `k`. -/
inductive PPos where
  | node (m : SMode) (st : List RefStep) (par : SParent) (c : Es.Ctx) (e : Es)
  | decl (k : VarKind) (c : Es.Ctx) (e : Es)

/-- The node of a position. -/
def PPos.e : PPos → Es
  | .node _ _ _ _ e | .decl _ _ e => e

/-- The sites that `sw` records in a position (sec-identifier-resolution). -/
def PPos.sites : PPos → List SiteRef
  | .node m st par c e => sw m st par c e
  | .decl k c e => swDecls k false c [e]

/-- The context of a position (sec-scope-tree). -/
def PPos.ctx : PPos → Es.Ctx
  | .node _ _ _ c _ | .decl _ c _ => c

/-- The mode of a position: a declarator is read as a statement. -/
def PPos.mode : PPos → SMode
  | .node m _ _ _ _ => m
  | .decl _ _ _ => .expr

/-- An occurrence in a binding pattern: a binding occurrence of a name, not a reference
    (sec-derived-variables, ECMA-262 BoundNames). `b` is whether the root of the tree is a pattern
    (Role.isPattern). -/
def BindPos (b : Prop) : Es → List Es → Prop
  | _, [] => b
  | y, .declarator t _ _ :: _ => y = t
  | y, .func _ _ ps _ _ _ :: _ => y ∈ ps
  | y, .catchClause ps _ _ :: _ => y ∈ ps
  | _, .objectPat ps s :: rest => BindPos b (.objectPat ps s) rest
  | _, .arrayPat es s :: rest => BindPos b (.arrayPat es s) rest
  | _, .rest a s :: rest => BindPos b (.rest a s) rest
  | y, .property ke v s :: rest => y = v ∧ BindPos b (.property ke v s) rest
  | y, .defaultVal t v s :: rest => y = t ∧ BindPos b (.defaultVal t v s) rest
  | _, _ => False

/-- The invariant of a position reached at an occurrence with ancestors `anc`: the tree has the
    shape of a parsed tree, the functions of the context are the function ancestors, in a binding
    pattern the occurrence is a binding position, and elsewhere the parent marker is exact. -/
def PPos.Inv (b : Prop) (base : List Span) (P : PPos) (anc : List Es) : Prop :=
  wf (decide (P.mode = .decl)) P.e = true ∧
  P.ctx.encl.map (·.sp) = funcSpans anc ++ base ∧
  (P.mode = .decl → BindPos b P.e anc) ∧
  match P with
  | .node m st par _ e => m ≠ .decl → Mark (par.here st) e anc
  | .decl .. => ∃ t i s, P.e = .declarator t i s

theorem mem_wfL {d : Bool} : ∀ {es : List Es}, wfL d es = true → ∀ y ∈ es, wf d y = true
  | [], _, _, h => by cases h
  | e :: es, h, y, hy => by
    simp only [wfL, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · exact mem_wfL h.2 y hy

theorem sub_swList {m : SMode} {par : SParent} {c : Es.Ctx} : ∀ {es : List Es} {y : Es}, y ∈ es →
    sw m [] par c y ⊆ swList m par c es
  | e :: es, y, h => by
    intro r hr
    simp only [swList, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact .inl hr
    · exact .inr (sub_swList h hr)

theorem sub_swStmts {ctor : Bool} {c : Es.Ctx} : ∀ {es : List Es} {first : Bool} {y : Es}, y ∈ es →
    ∃ f, sw .expr [] (.stmt f ctor) c y ⊆ swStmts ctor first c es
  | e :: es, first, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨first, fun r hr => by simp only [swStmts, List.mem_append]; exact .inl hr⟩
    · obtain ⟨f, hf⟩ := sub_swStmts (first := false) h
      exact ⟨f, fun r hr => by simp only [swStmts, List.mem_append]; exact .inr (hf hr)⟩

theorem sub_swDecls {k : VarKind} {c : Es.Ctx} : ∀ {ds : List Es} {y : Es}, y ∈ ds →
    (∃ t i s, y = .declarator t i s) → swDecls k false c [y] ⊆ swDecls k false c ds
  | e :: ds, y, h, hd => by
    intro r hr
    obtain ⟨t, i, s, rfl⟩ := hd
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp only [swDecls, List.append_nil] at hr ⊢
      exact List.mem_append_left _ hr
    · have := sub_swDecls h ⟨t, i, s, rfl⟩ hr
      cases e <;> simp only [swDecls] <;> exact List.mem_append_right _ this

theorem encl_tracked (b : Bool) (c : Es.Ctx) (f : Es) :
    (if b then c.tracked f else c).encl = c.encl := by cases b <;> rfl

theorem encl_pushIf (b : Bool) (c : Es.Ctx) (s : ScopeId) :
    (if b then c.push s else c).encl = c.encl := by cases b <;> rfl

/-- The parent marker of a declarator's initializer is exact (IsValidStateRunePlacement step 2). -/
theorem mark_init {k : VarKind} {tg : DeclTarget} {top : Bool} {t y : Es} {i : List Es} {s : Span}
    {anc : List Es} (hy : y ∈ i) :
    Mark (.declInit k tg top) y (.declarator t i s :: anc) := by
  cases y <;> simp_all [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
    CtorStmtParent, isCtorStmt, CtorBodyStmt, SParent.isCtorFn]

/-- The parent marker of the value of a class field is exact (IsValidStateRunePlacement step 3). -/
theorem mark_field {st : Bool} {k : Key} {ke v : List Es} {y : Es} {s : Span} {anc : List Es}
    (hy : y ∈ v) : Mark (.classField st !ke.isEmpty) y (.field st k ke v s :: anc) := by
  cases y <;> simp_all [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
    CtorStmtParent, isCtorStmt, CtorBodyStmt, SParent.isCtorFn]

/-- A call in the computed key of a class field is not a valid placement
    (IsValidStateRunePlacement step 3.b). -/
theorem mark_fieldKey {st : Bool} {k : Key} {ke v : List Es} {y : Es} {s : Span} {anc : List Es}
    (hy : y ∈ ke) : Mark .other y (.field st k ke v s :: anc) := by
  have : ke ≠ [] := List.ne_nil_of_mem hy
  cases y <;> simp_all [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
    CtorStmtParent, isCtorStmt, CtorBodyStmt, SParent.isCtorFn]

theorem target_spec {t : Es} : (isThisMember t = true ∧ validMemberKey t = true) ↔
    ThisMemberTarget t := by
  constructor
  · rintro ⟨h1, h2⟩
    unfold isThisMember at h1
    split at h1
    · exact ⟨_, _, _, _, rfl, validMemberKey_spec h2⟩
    · cases h1
  · rintro ⟨tsp, ps, k, msp, rfl, h⟩
    refine ⟨rfl, ?_⟩
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨rfl, ⟨_, _, rfl⟩ | ⟨_, rfl⟩⟩ <;>
      simp [validMemberKey]

/-- The parent marker of the right operand of an assignment is exact (IsValidStateRunePlacement
    step 4). -/
theorem mark_assign {op : String} {t y : Es} {s : Span} {par : SParent} {anc : List Es}
    (h : par.ctorStmt = true ↔ CtorStmtParent anc)
    (hks : ∀ ks esp rest, anc = .node "ExpressionStatement" ks esp :: rest → .assign op t y s ∈ ks) :
    Mark (.assignment op (isThisMember t) (validMemberKey t) par.ctorStmt) y
      (.assign op t y s :: anc) := by
  cases y with
  | call f args o cs =>
    refine ⟨?_, by simp [InExprStmt]⟩
    simp only [modValidState, Bool.and_eq_true, beq_iff_eq, ValidStatePlacement, h, true_and,
      and_assoc]
    rw [← target_spec, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro ⟨ks, esp, rest, h1, h2⟩
      exact ⟨ks, esp, rest, h1, hks _ _ _ h1, h2⟩
    · rintro ⟨ks, esp, rest, h1, _, h2⟩
      exact ⟨ks, esp, rest, h1, h2⟩
  | _ => simp [Mark, SParent.ctorStmt, CtorStmtParent, isCtorStmt, CtorBodyStmt, SParent.isCtorFn]

/-- The marker that a node other than an expression statement gives its children is inert, and the
    marker that an expression statement gives them is exact (effect.placement). -/
theorem mark_node {par : SParent} {t : String} {ks : List Es} {s : Span} {y : Es} {anc : List Es}
    (h : Mark par (.node t ks s) anc) :
    Mark (stmtNodeParent par t) y (.node t ks s :: anc) := by
  simp only [Mark] at h
  by_cases ht : t = "ExpressionStatement"
  · subst ht
    have hp : stmtNodeParent par "ExpressionStatement" = .exprStmt
        (match par with | .stmt f _ => f | _ => false) (isCtorStmt par) := by
      cases par <;> simp [stmtNodeParent, nodeParent, isCtorStmt]
    rw [hp]
    cases y with
    | assign op t v as =>
      simp only [Mark, SParent.ctorStmt, h, CtorStmtParent]
      constructor
      · intro hc; exact ⟨_, _, _, rfl, hc⟩
      · rintro ⟨_, _, _, h1, hc⟩; cases h1; exact hc
    | _ => simp [Mark, modValidState, ValidStatePlacement, InExprStmt, isCtorStmt, CtorBodyStmt,
        SParent.isCtorFn]
  · have hp : stmtNodeParent par t = .chain ∨ stmtNodeParent par t = .other := by
      have : nodeParent t = .chain ∨ nodeParent t = .other := by
        unfold nodeParent; rw [ite_eq_right (by simpa using ht)]; split <;> simp
      cases par <;> simp only [stmtNodeParent] <;> try exact this
      rw [ite_eq_right (by simpa using ht)]; exact this
    rcases hp with hp | hp <;> rw [hp] <;> cases y <;>
      simp [Mark, modValidState, ValidStatePlacement, InExprStmt, isCtorStmt, CtorBodyStmt,
        SParent.isCtorFn, SParent.ctorStmt, CtorStmtParent, ht]

/-- The marker of a statement of the body of a function is exact (IsValidStateRunePlacement
    step 4.e). -/
theorem mark_body {par : SParent} {k : FnKind} {n : List Ident} {ps body : List Es} {s : Span}
    {f : Bool} {y : Es} {anc : List Es} (h : Mark par (.func k n ps body false s) anc)
    (hy : y ∈ body) :
    Mark (.stmt f par.isCtorFn) y (.func k n ps body false s :: anc) := by
  simp only [Mark] at h
  cases y with
  | node t ks ns =>
    simp only [Mark, isCtorStmt, h, CtorBodyStmt]
    constructor
    · rintro ⟨st, key, ke, msp, rest, rfl⟩
      exact ⟨_, _, _, _, _, _, _, _, _, _, rfl, hy⟩
    · rintro ⟨_, _, _, _, _, st, key, ke, msp, rest, h1, _⟩
      cases h1
      exact ⟨_, _, _, _, _, rfl⟩
  | _ => simp [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
      CtorStmtParent, SParent.isCtorFn]

/-- The marker of the expression body of an arrow function is exact. -/
theorem mark_exprBody {k : FnKind} {n : List Ident} {ps body : List Es} {s : Span}
    {y : Es} {anc : List Es} : Mark .other y (.func k n ps body true s :: anc) := by
  cases y <;> simp [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
      CtorStmtParent, SParent.isCtorFn, isCtorStmt, CtorBodyStmt]

/-- The marker of the function of a method is exact (IsValidStateRunePlacement step 4.e). -/
theorem mark_method {k : MethodKind} {st : Bool} {key : Key} {ke : List Es} {y : Es} {s : Span}
    {anc : List Es} : Mark (if k == .constructor then .ctorFn else .other) y
      (.method k st key ke y s :: anc) := by
  have h : (if (k == .constructor) = true then SParent.ctorFn else .other) = .ctorFn ∧
      k = .constructor ∨ (if (k == .constructor) = true then SParent.ctorFn else .other) = .other ∧
      k ≠ .constructor := by
    cases k <;> first | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, by simp⟩
  rcases h with ⟨h, rfl⟩ | ⟨h, hk⟩ <;> rw [h] <;> cases y <;>
    simp_all [Mark, modValidState, ValidStatePlacement, InExprStmt, SParent.ctorStmt,
      CtorStmtParent, SParent.isCtorFn, isCtorStmt, CtorBodyStmt]

/-- The marker of the computed key of a method is exact (a constructor has none). -/
theorem mark_methodKey {k : MethodKind} {st : Bool} {key : Key} {ke : List Es} {f y : Es} {s : Span}
    {anc : List Es} (hk : k ≠ .constructor) : Mark .other y (.method k st key ke f s :: anc) := by
  cases k <;> cases y <;> simp_all [Mark, modValidState, ValidStatePlacement, InExprStmt,
      SParent.ctorStmt, CtorStmtParent, SParent.isCtorFn, isCtorStmt, CtorBodyStmt]

/-! ## The walk reaches the children of a position -/

section Step

variable {b : Prop} {base : List Span}

/-- A child read as an expression or an assignment target. -/
theorem inv_expr {m : SMode} {st : List RefStep} {par : SParent} {c : Es.Ctx} {y : Es}
    {anc : List Es} (hm : m ≠ .decl) (hw : wf false y = true)
    (he : c.encl.map (·.sp) = funcSpans anc ++ base) (hk : Mark (par.here st) y anc) :
    (PPos.node m st par c y).Inv b base anc := by
  refine ⟨by simpa [PPos.mode, PPos.e, hm] using hw, he, fun h => absurd h hm, fun _ => hk⟩

/-- A child read as a binding pattern. -/
theorem inv_decl {st : List RefStep} {par : SParent} {c : Es.Ctx} {y : Es}
    {anc : List Es} (hw : wf true y = true)
    (he : c.encl.map (·.sp) = funcSpans anc ++ base) (hb : BindPos b y anc) :
    (PPos.node .decl st par c y).Inv b base anc := by
  refine ⟨by simpa [PPos.mode, PPos.e] using hw, he, fun _ => hb, fun h => absurd rfl h⟩

theorem funcSpans_cons {e : Es} {anc : List Es} (h : isFunc e = false) :
    funcSpans (e :: anc) = funcSpans anc := by simp [funcSpans, h]

theorem funcSpans_func {k : FnKind} {n : List Ident} {ps body : List Es} {eb : Bool} {s : Span}
    {anc : List Es} : funcSpans (.func k n ps body eb s :: anc) = s :: funcSpans anc := rfl

/-- **The walk reads every child of a node that it reads** (sec-getrunename,
    sec-isvalidstateruneplacement): from a position of the invariant, `sw` reads each child of the
    node, except the local names of an export specifier, in a position of the invariant, whose
    sites are among those of the first. -/
theorem step {P : PPos} {anc : List Es} {y : Es} (hp : P.Inv b base anc)
    (hpar : ∀ h rest, anc = h :: rest → P.e ∈ Es.children h)
    (hne : ∀ ls s, P.e ≠ .exportNamed ls s) (hy : y ∈ Es.children P.e) :
    ∃ Q : PPos, Q.e = y ∧ Q.sites ⊆ P.sites ∧ Q.Inv b base (P.e :: anc) := by
  obtain ⟨hw, he, hb, hk⟩ := hp
  cases P with
  | decl k c e =>
    obtain ⟨t, i, s, rfl⟩ := hk
    simp only [PPos.e, PPos.mode, PPos.ctx] at *
    simp only [wf, Bool.and_eq_true] at hw
    have he' : c.encl.map (·.sp) = funcSpans (.declarator t i s :: anc) ++ base := he
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨.node .decl [] (.declTarget i) c y, rfl, fun r hr => by
        simp only [PPos.sites, swDecls, List.append_nil] at hr ⊢
        exact List.mem_append_left _ hr, inv_decl hw.1.2 he' rfl⟩
    · exact ⟨.node .expr [] (.declInit k (targetOf t) false) c y, rfl, fun r hr => by
        simp only [PPos.sites, swDecls, List.append_nil] at hr ⊢
        exact List.mem_append_right _ (sub_swList hy hr),
        inv_expr (by simp) (mem_wfL hw.2 y hy) he' (mark_init hy)⟩
  | node m st par c e =>
    simp only [PPos.e, PPos.mode, PPos.ctx] at *
    cases e with
    | ident n s => simp [Es.children] at hy
    | leaf t s => simp [Es.children] at hy
    | lit t s => simp [Es.children] at hy
    | importDecl _ _ _ s => simp [Es.children] at hy
    | exportNamed ls s => exact absurd rfl (hne ls s)
    | objectPat ps s =>
      simp only [Es.children] at hy
      simp only [wf] at hw
      refine ⟨.node m.pat [] (par.propsOf m) c y, rfl,
        fun r hr => by simp only [PPos.sites, sw]; exact sub_swList hy hr, ?_⟩
      have he' : c.encl.map (·.sp) = funcSpans (.objectPat ps s :: anc) ++ base := he
      cases m with
      | decl => exact inv_decl (mem_wfL (by simpa using hw) y hy) he' (hb rfl)
      | _ => exact inv_expr (by simp [SMode.pat]) (mem_wfL (by simpa using hw) y hy) he'
              (mark_plain (by cases par <;> exact inert_other) trivial)
    | arrayPat ps s =>
      simp only [Es.children] at hy
      simp only [wf] at hw
      refine ⟨.node m.pat [] .other c y, rfl,
        fun r hr => by simp only [PPos.sites, sw]; exact sub_swList hy hr, ?_⟩
      have he' : c.encl.map (·.sp) = funcSpans (.arrayPat ps s :: anc) ++ base := he
      cases m with
      | decl => exact inv_decl (mem_wfL (by simpa using hw) y hy) he' (hb rfl)
      | _ => exact inv_expr (by simp [SMode.pat]) (mem_wfL (by simpa using hw) y hy) he'
              (mark_plain inert_other trivial)
    | rest a s =>
      simp only [wf] at hw
      obtain rfl : y = a := by simpa [Es.children] using hy
      refine ⟨.node m [] .other c y, rfl, fun r hr => by simpa only [PPos.sites, sw] using hr, ?_⟩
      have he' : c.encl.map (·.sp) = funcSpans (.rest y s :: anc) ++ base := he
      cases m with
      | decl => exact inv_decl (by simpa using hw) he' (hb rfl)
      | _ => exact inv_expr (by simp) (by simpa using hw) he' (mark_plain inert_other trivial)
    | property ke v s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have he' : c.encl.map (·.sp) = funcSpans (.property ke v s :: anc) ++ base := he
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr),
          inv_expr (by simp) (mem_wfL hw.1 y hy) he' (mark_plain inert_other trivial)⟩
      · obtain rfl : y = v := by simpa using hy
        refine ⟨.node m [] (par.valueOf m) c y, rfl, fun r hr => by
          simp only [PPos.sites, sw]; exact List.mem_append_right _ hr, ?_⟩
        cases m with
        | decl => exact inv_decl (by simpa using hw.2) he' ⟨rfl, hb rfl⟩
        | _ => exact inv_expr (by simp) (by simpa using hw.2) he'
                (mark_plain (by cases par <;> exact inert_other) trivial)
    | defaultVal t v s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have he' : c.encl.map (·.sp) = funcSpans (.defaultVal t v s :: anc) ++ base := he
      rcases List.mem_cons.mp hy with rfl | hy
      · refine ⟨.node m [] .other c y, rfl, fun r hr => by
          simp only [PPos.sites, sw]; exact List.mem_append_left _ hr, ?_⟩
        cases m with
        | decl => exact inv_decl (by simpa using hw.1) he' ⟨rfl, hb rfl⟩
        | _ => exact inv_expr (by simp) (by simpa using hw.1) he' (mark_plain inert_other trivial)
      · obtain rfl : y = v := by simpa using hy
        exact ⟨.node .expr [] (.bindableDefault (par.defaultInit m)) c y, rfl, fun r hr => by
          simp only [PPos.sites, sw]; exact List.mem_append_right _ hr,
          inv_expr (by simp) hw.2 he' (mark_plain inert_default trivial)⟩
    | node t ks s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      exact ⟨.node .expr [] (stmtNodeParent (par.here st) t) c y, rfl, fun r hr => by
        cases m <;> first | exact absurd rfl hm | (simp only [PPos.sites, sw]; exact sub_swList hy hr),
        inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_node (hk hm))⟩
    | call f args o s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .expr (.callee (args.map isSpreadArg) o false :: st) par c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr),
          inv_expr (by simp) hw.1.2 he (mark_steps trivial)⟩
      · exact ⟨.node .expr [] .argument
            (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) (by rw [encl_tracked]; exact he)
            (mark_plain inert_argument trivial)⟩
    | new f args s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr),
          inv_expr (by simp) hw.1.2 he (mark_plain inert_other trivial)⟩
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_other trivial)⟩
    | member o pr k s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .expr (memberStep k :: st) par c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr),
          inv_expr (by simp) hw.1.2 he (mark_steps trivial)⟩
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_other trivial)⟩
    | assign op t v s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .assign [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr),
          inv_expr (by simp) hw.1.2 he (by
            have := hw.1.1.2
            cases y <;> simp [isTarget] at this <;> trivial)⟩
      · obtain rfl : y = v := by simpa using hy
        refine ⟨.node .expr [] (.assignment op (isThisMember t) (validMemberKey t)
            (par.here st).ctorStmt) c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ hr),
          inv_expr (by simp) hw.2 he (mark_assign (hk hm) ?_)⟩
        intro ks esp rest h
        exact hpar _ _ h
    | update t s =>
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      obtain rfl : y = t := by simpa [Es.children] using hy
      exact ⟨.node .assign [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact hr),
          inv_expr (by simp) hw.2 he (mark_plain inert_other trivial)⟩
    | await a s =>
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      obtain rfl : y = a := by simpa [Es.children] using hy
      exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact hr),
          inv_expr (by simp) hw.2 he (mark_plain inert_other trivial)⟩
    | func k n ps body eb s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      have he' : s :: (c.encl.map (·.sp)) = funcSpans (.func k n ps body eb s :: anc) ++ base := by
        rw [funcSpans_func, he]; rfl
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .decl [] .other (((if k == .expression && !n.isEmpty then c.push ⟨s, .fnName⟩
            else c).enterFn s (k == .arrow)).push ⟨s, .fnParams⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_decl (mem_wfL hw.1.2 y hy) (by
            simp only [Ctx.push, Ctx.enterFn, List.map_cons]
            rw [← he']; congr 2; split <;> rfl) hy⟩
      · have hx : ∀ e', ((((if k == .expression && !n.isEmpty then c.push ⟨s, .fnName⟩
            else c).enterFn s (k == .arrow)).push ⟨s, .fnParams⟩).enter ⟨s, .fnBody⟩
              (k == .arrow) e').encl.map (·.sp) =
              funcSpans (.func k n ps body eb s :: anc) ++ base := by
          intro e'
          simp only [Ctx.push, Ctx.enterFn, Ctx.enter, List.map_cons]
          rw [← he']; congr 2; split <;> rfl
        cases eb with
        | true =>
          exact ⟨.node .expr [] .other _ y, rfl, fun r hr => by
            cases m <;> first
              | exact absurd rfl hm
              | (simp only [PPos.sites, sw, ↓reduceIte]
                 exact List.mem_append_right _ (sub_swList hy hr)),
            inv_expr (by simp) (mem_wfL hw.2 y hy) (hx true) mark_exprBody⟩
        | false =>
          obtain ⟨f, hf⟩ := sub_swStmts (ctor := (par.here st).isCtorFn)
            (c := ((((if k == .expression && !n.isEmpty then c.push ⟨s, .fnName⟩
              else c).enterFn s (k == .arrow)).push ⟨s, .fnParams⟩).enter ⟨s, .fnBody⟩
                (k == .arrow) false)) (first := true) hy
          exact ⟨.node .expr [] (.stmt f (par.here st).isCtorFn) _ y, rfl, fun r hr => by
            cases m <;> first
              | exact absurd rfl hm
              | (simp only [PPos.sites, sw, Bool.false_eq_true, ↓reduceIte]
                 exact List.mem_append_right _ (hf hr)),
            inv_expr (by simp) (mem_wfL hw.2 y hy) (hx false) (mark_body (hk hm) hy)⟩
    | cls d n sup ms s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      have hx : ((if !d && !n.isEmpty then c.push ⟨s, .classScope⟩ else c).push ⟨s, .classBody⟩).encl.map
          (·.sp) = funcSpans (.cls d n sup ms s :: anc) ++ base := by
        simp only [Ctx.push]; rw [← show _ = funcSpans (.cls d n sup ms s :: anc) ++ base from he]
        split <;> rfl
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .expr [] .other _ y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.1.2 y hy) hx (mark_plain inert_other trivial)⟩
      · exact ⟨.node .expr [] .other _ y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) hx (mark_plain inert_other trivial)⟩
    | field sta k ke v s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.1.2 y hy) he (mark_fieldKey hy)⟩
      · exact ⟨.node .expr [] (.classField sta !ke.isEmpty) c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_field hy)⟩
    | method k sta key ke f s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.1.2 y hy) he (mark_methodKey (by
            rintro rfl
            have := hw.1.1.2
            cases ke with
            | nil => cases hy
            | cons _ _ => exact absurd this (by simp [show (MethodKind.constructor !=
                MethodKind.constructor) = false from rfl])))⟩
      · obtain rfl : y = f := by simpa using hy
        exact ⟨.node .expr [] (if k == .constructor then .ctorFn else .other) c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ hr),
          inv_expr (by simp) hw.2 he mark_method⟩
    | staticBlock body s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      obtain ⟨f, hf⟩ := sub_swStmts (ctor := false)
        (c := c.enter ⟨s, .staticBlock⟩ false) (first := false) hy
      exact ⟨.node .expr [] (.stmt f false) (c.enter ⟨s, .staticBlock⟩ false) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact hf hr),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_stmt trivial)⟩
    | varDecl k ds s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true, List.all_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      have hd : ∃ t i s, y = .declarator t i s := by
        have := hw.1.2 y hy
        cases y <;> simp at this
        exact ⟨_, _, _, rfl⟩
      exact ⟨.decl k c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact sub_swDecls hy hd hr),
          by simpa [PPos.mode, PPos.e] using mem_wfL hw.2 y hy, he, by simp [PPos.mode], hd⟩
    | declarator t i s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .decl [] (.declTarget i) c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr), inv_decl hw.1.2 he rfl⟩
      · exact ⟨.node .expr [] (.declInit .let_ (targetOf t) false) c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_init hy)⟩
    | block body s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      exact ⟨.node .expr [] .other (c.push ⟨s, .block⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact sub_swList hy hr),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_other trivial)⟩
    | forStmt h bd s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .expr [] .other (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.1.2 y hy) he (mark_plain inert_other trivial)⟩
      · obtain rfl : y = bd := by simpa using hy
        exact ⟨.node .expr [] .other (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ hr),
          inv_expr (by simp) hw.2 he (mark_plain inert_other trivial)⟩
    | forInOf aw l rt bd s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ⟨.node .assign [] .other (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]
               exact List.mem_append_left _ (List.mem_append_left _ hr)),
          inv_expr (by simp) hw.1.1.2 he (mark_plain inert_other trivial)⟩
      · exact ⟨.node .expr [] .other (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]
               exact List.mem_append_left _ (List.mem_append_right _ hr)),
          inv_expr (by simp) hw.1.2 he (mark_plain inert_other trivial)⟩
      · exact ⟨.node .expr [] .other (c.push ⟨s, .forScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ hr),
          inv_expr (by simp) hw.2 he (mark_plain inert_other trivial)⟩
    | catchClause ps bd s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_append.mp hy with hy | hy
      · exact ⟨.node .decl [] .other (c.push ⟨s, .catchScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ (sub_swList hy hr)),
          inv_decl (mem_wfL hw.1.2 y hy) he hy⟩
      · exact ⟨.node .expr [] .other (c.push ⟨s, .catchScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_other trivial)⟩
    | switchStmt d cs s =>
      simp only [Es.children] at hy
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨.node .expr [] .other c y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_left _ hr),
          inv_expr (by simp) hw.1.2 he (mark_plain inert_other trivial)⟩
      · exact ⟨.node .expr [] .other (c.push ⟨s, .switchScope⟩) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact List.mem_append_right _ (sub_swList hy hr)),
          inv_expr (by simp) (mem_wfL hw.2 y hy) he (mark_plain inert_other trivial)⟩
    | labeled d bd s =>
      simp only [wf, Bool.and_eq_true] at hw
      have hm : m ≠ .decl := by rintro rfl; simp at hw
      obtain rfl : y = bd := by simpa [Es.children] using hy
      exact ⟨.node .expr [] .other (c.label d s) y, rfl, fun r hr => by
          cases m <;> first
            | exact absurd rfl hm
            | (simp only [PPos.sites, sw]; exact hr),
          inv_expr (by simp) hw.2 (by rw [Es.Ctx.label_encl]; exact he)
            (mark_plain inert_other trivial)⟩

/-- An occurrence that is not a local name of an export specifier (EC.2 ExportSpecifier: a
    reference, but not a node that `sw` reads as an expression; sec-svelte-modules). -/
def NotSpec : List Es → Prop
  | .exportNamed .. :: _ => False
  | _ => True

theorem reach_aux {e x : Es} {anc anc' : List Es} (h : Under e anc x anc') :
    ∀ P : PPos, P.e = e → P.Inv b base anc →
      (∀ h rest, anc = h :: rest → e ∈ Es.children h) →
      wf true e = true ∨ wf false e = true →
      (NotSpec anc' ∨ ∀ n s, x ≠ .ident n s) →
      ∃ Q : PPos, Q.e = x ∧ Q.sites ⊆ P.sites ∧ Q.Inv b base anc' := by
  induction h with
  | refl => exact fun P he hi _ _ _ => ⟨P, he, fun _ h => h, hi⟩
  | @kid e y x anc anc' hy hu ih =>
    intro P he hi hpar hw hn
    subst he
    by_cases hx : ∃ ls s, P.e = .exportNamed ls s
    · obtain ⟨ls, s, hx⟩ := hx
      exfalso
      rw [hx] at hy hu hw
      simp only [wf, Bool.and_eq_true, List.all_eq_true, Bool.not_true, Bool.false_eq_true,
        false_and, false_or] at hw
      have := hw.2 y hy
      cases y <;> simp at this
      cases hu with
      | refl => exact hn.elim id (fun h => h _ _ rfl)
      | kid hz _ => simp [Es.children] at hz
    · obtain ⟨Q, hQ, hsub, hinv⟩ := step hi hpar (fun ls s h => hx ⟨ls, s, h⟩) hy
      obtain ⟨R, hR, hsub', hinv'⟩ := ih Q hQ hinv
        (by intro h rest h1; cases h1; exact hy)
        (by have := hinv.1; rw [hQ] at this; cases hd : decide (Q.mode = .decl) <;>
              rw [hd] at this <;> simp [this]) hn
      exact ⟨R, hR, fun r hr => hsub (hsub' hr), hinv'⟩

end Step

/-- The position of the root of a fragment (sec-getrunename). -/
def Frag.pos (f : Frag) : PPos := .node f.role.smode [] .other f.ctx f.root

theorem root_inv {f : Frag} (hw : wf f.role.isPattern f.root = true) :
    f.pos.Inv (f.role.isPattern = true) (f.ctx.encl.map (·.sp)) [] := by
  have hd : decide (f.role.smode = .decl) = f.role.isPattern := by
    cases f.role <;> simp [Role.smode, Role.isPattern]
  refine ⟨by show wf (decide (f.role.smode = .decl)) f.root = true; rw [hd]; exact hw, rfl, fun h => ?_, fun _ => ?_⟩
  · rw [← hd]; simpa [BindPos, Frag.pos, PPos.mode] using h
  · show Mark (SParent.here [] .other) f.root []
    cases f.root <;> simp [Mark, SParent.here, modValidState, ValidStatePlacement, InExprStmt,
      SParent.ctorStmt, CtorStmtParent, isCtorStmt, CtorBodyStmt, SParent.isCtorFn]

/-- **The walk reaches every node** (sec-getrunename, sec-isvalidstateruneplacement,
    effect.placement): at every occurrence in a program of the shape of a parsed program, other
    than a local name of an export specifier, `sw` reads the node in a position of the invariant,
    and the sites of the position are sites of the fragment. -/
theorem reach {p : Prog} (hw : p.ok = true) {f : Frag} {x : Es} {anc : List Es}
    (h : Occ p f x anc) (hn : NotSpec anc ∨ ∀ n s, x ≠ .ident n s) :
    ∃ Q : PPos, Q.e = x ∧ Q.sites ⊆ f.sites ∧
      Q.Inv (f.role.isPattern = true) (f.ctx.encl.map (·.sp)) anc := by
  simp only [Prog.ok, Bool.and_eq_true, List.all_eq_true] at hw
  have hwf := hw.1.1.1.1.1 f h.1
  exact reach_aux h.2 f.pos rfl (root_inv hwf) (by simp)
    (by cases hd : f.role.isPattern <;> rw [hd] at hwf <;> simp [hwf]) hn

end SvelteStatic.Pkg05DerivedEffects01
