/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: a statement labelled `$` that is not at the
  top level of the instance script (mode.runes.nested-dollar-label), on the syntax trees.

  `relabel` removes the `$` from every label of a tree. `walk_relabel` states what the scope analysis
  records for the new tree: the same items except the labels themselves. `nested_label_kept`: in
  runes mode a component keeps its diagnostics when every label `$` that is nested in a statement of
  its scripts, or that is in the template, is replaced by another label.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode-errors).
-/
import SvelteStatic.Pkg01SourceText02Plain

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg01SourceText01

mutual

/-- The tree with another label than `$` for each of its labelled statements that is inside a scope
    of the tree, or for each one if `s` holds: the tree itself is then inside a scope
    (mode.runes.nested-dollar-label). A label `$` that no scope encloses is that of a reactive
    statement (`Es.Ctx.label`) and stays. -/
def relabel (s : Bool) : Es → Es
  | .ident n sp => .ident n sp
  | .leaf t sp => .leaf t sp
  | .lit l sp => .lit l sp
  | .node t ks sp => .node t (relabelL s ks) sp
  | .call f args o sp => .call (relabel s f) (relabelL s args) o sp
  | .new f args sp => .new (relabel s f) (relabelL s args) sp
  | .member o p key sp => .member (relabel s o) (relabelL s p) key sp
  | .assign op t v sp => .assign op (relabel s t) (relabel s v) sp
  | .update t sp => .update (relabel s t) sp
  | .await a sp => .await (relabel s a) sp
  | .func fk name ps body eb sp => .func fk name (relabelL true ps) (relabelL true body) eb sp
  | .cls d name sup ms sp => .cls d name (relabelL true sup) (relabelL true ms) sp
  | .field st key ke v sp => .field st key (relabelL s ke) (relabelL s v) sp
  | .method mk st key ke f sp => .method mk st key (relabelL s ke) (relabel s f) sp
  | .staticBlock body sp => .staticBlock (relabelL true body) sp
  | .objectPat ps sp => .objectPat (relabelL s ps) sp
  | .arrayPat es sp => .arrayPat (relabelL s es) sp
  | .property ke v sp => .property (relabelL s ke) (relabel s v) sp
  | .defaultVal t v sp => .defaultVal (relabel s t) (relabel s v) sp
  | .rest a sp => .rest (relabel s a) sp
  | .varDecl vk ds sp => .varDecl vk (relabelL s ds) sp
  | .declarator t i sp => .declarator (relabel s t) (relabelL s i) sp
  | .block body sp => .block (relabelL true body) sp
  | .forStmt head body sp => .forStmt (relabelL true head) (relabel true body) sp
  | .forInOf a l r body sp =>
    .forInOf a (relabel true l) (relabel true r) (relabel true body) sp
  | .catchClause ps body sp => .catchClause (relabelL true ps) (relabelL true body) sp
  | .switchStmt d cs sp => .switchStmt (relabel s d) (relabelL true cs) sp
  | .labeled d body sp => .labeled (d && !s) (relabel (s || d) body) sp
  | .importDecl s specs im sp => .importDecl s specs im sp
  | .exportNamed ls sp => .exportNamed (relabelL s ls) sp

/-- `relabel` for a list of trees (mode.runes.nested-dollar-label). -/
def relabelL (s : Bool) : List Es → List Es
  | [] => []
  | e :: es => relabel s e :: relabelL s es

end


/-- What `s` of `relabel s` says about the scope chain of the node (mode.runes.nested-dollar-label). -/
def Scoped (s : Bool) (c : Es.Ctx) : Prop := s = true → c.chain ≠ [outerScope]

theorem scoped_cons {c : Es.Ctx} {x : ScopeId} {l : List ScopeId} (h : c.chain = x :: l)
    (hx : x.tag ≠ .outer) : Scoped true c := by
  intro _ h'; rw [h] at h'; exact hx (by rw [(List.cons.inj h').1]; rfl)

theorem scoped_push (c : Es.Ctx) (sp : Span) {t : ScopeTag} (h : t ≠ .outer) :
    Scoped true (c.push ⟨sp, t⟩) := scoped_cons rfl h

theorem scoped_label {s : Bool} {c : Es.Ctx} (h : Scoped s c) (d : Bool) (sp : Span) :
    c.label (d && !s) sp = c.label d sp ∧ Scoped (s || d) (c.label d sp) := by
  unfold Es.Ctx.label
  have hs : s = true → (c.chain == [outerScope]) = false := fun hs => by simpa using h hs
  cases d <;> cases s <;> simp only [Bool.false_and, Bool.and_true, Bool.not_false, Bool.not_true,
    Bool.and_false, Bool.true_and, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨trivial, h⟩
  · exact ⟨trivial, h⟩
  · refine ⟨trivial, ?_⟩
    split
    · exact scoped_push _ _ (by simp)
    · rename_i hc; intro _ h'; rw [h'] at hc; exact hc (by decide)
  · rw [hs rfl]; exact ⟨rfl, h⟩

/-- An item of the analysis without the parts that hold syntax trees, and without the labels
    (sec-annex-d-static-es). -/
def coreItem : Item → Option Item
  | .label _ => none
  | .decl n sp f c _ => some (.decl n sp f c [])
  | .classNode d _ sp c => some (.classNode d [] sp c)
  | it => some it

/-- The items of a list without the labels (mode.runes.nested-dollar-label). -/
def core (l : List Item) : List Item := l.filterMap coreItem

theorem core_append (a b : List Item) : core (a ++ b) = core a ++ core b := by simp [core]

theorem core_nil : core [] = [] := rfl

/-- The mode in which the relabelled node is walked: the initializer that a declaration carries is
    relabelled too. -/
def relabelMode (s : Bool) : Es.Mode → Es.Mode
  | .decl f i => .decl f (relabelL s i)
  | m => m

theorem tracked_relabel (s : Bool) (e : Es) : isTrackedRuneCallee (relabel s e) = isTrackedRuneCallee e := by
  cases e <;> rfl

theorem trackedCtx_relabel (s : Bool) (c : Es.Ctx) (e : Es) :
    c.tracked (relabel s e) = c.tracked e := by
  cases e <;> rfl

theorem classExpr_relabel (s : Bool) (e : Es) : isClassExpr (relabel s e) = isClassExpr e := by
  cases e
  case cls d _ _ _ _ => cases d <;> rfl
  all_goals rfl

theorem bindable_relabel (s : Bool) (e : Es) : isBindableCall (relabel s e) = isBindableCall e := by
  cases e
  case call f args o sp =>
    cases f
    case ident => simp only [relabel, bindable_ident]
    all_goals rfl
  all_goals rfl

theorem propsInit_relabel (s : Bool) (i : List Es) : isPropsInit (relabelL s i) = isPropsInit i := by
  match i with
  | [] => rfl
  | [e] =>
    cases e
    case call f args o sp =>
      cases f
      case ident => simp only [relabel, relabelL, propsInit_ident]
      all_goals rfl
    all_goals rfl
  | a :: b :: l =>
    simp only [relabelL]
    cases a <;> simp [isPropsInit]

theorem fnParams_scoped (c : Es.Ctx) (fk : FnKind) (name : List Ident) (sp : Span) :
    Scoped true (fnParamsCtx c fk name sp) := by
  obtain ⟨l, h, _⟩ := fnParams_chain c fk name sp
  exact scoped_cons h (by simp)

mutual

/-- **The analysis of the relabelled tree** (mode.runes.nested-dollar-label): the same items in the
    same contexts, in the same order, except the labels. -/
theorem walk_relabel (s : Bool) : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx), Scoped s c →
    core (walk (relabelMode s m) c (relabel s e)) = core (walk m c e)
  | .ident n sp, m, c, h => by cases m <;> rfl
  | .leaf .., m, c, h => by cases m <;> rfl
  | .lit .., m, c, h => by cases m <;> rfl
  | .importDecl s specs im sp, m, c, h => by
    cases m <;> simp only [relabel, relabelMode, walk]
  | .node t ks sp, m, c, h => by
    have h1 := walkList_relabel s ks .expr c h
    cases m <;> simp only [relabel, relabelMode, walk, core_nil] <;> exact h1
  | .call f args o sp, m, c, h => by
    have h1 := walk_relabel s f .expr c h
    have h2 := walkList_relabel s args .expr
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
      (by split <;> exact h)
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      tracked_relabel, trackedCtx_relabel, h1, h2]
  | .new f args sp, m, c, h => by
    have h1 := walk_relabel s f .expr c h
    have h2 := walkList_relabel s args .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      classExpr_relabel, h1, h2] <;> split <;> rfl
  | .member o p key sp, m, c, h => by
    have h1 := fun m => walk_relabel s o m c h
    have h2 := walkList_relabel s p .expr c h
    have h3 := h1 (.memberRoot false false)
    have h4 := h1 (.memberRoot true false)
    have h5 := h1 (.memberRoot true true)
    simp only [relabelMode] at h2 h3 h4 h5
    cases m
    case memberRoot mu ur =>
      have h6 := h1 (.memberRoot mu ur)
      simp only [relabelMode] at h6
      simp only [relabel, relabelMode, walk, core_append, h2, h6]
    all_goals simp only [relabel, relabelMode, walk, core_nil, core_append, h2,
      h3, h4, h5]
  | .assign op t v sp, m, c, h => by
    have h1 := walk_relabel s t (.assign .assign false false) c h
    have h2 := walk_relabel s t .compound c h
    have h3 := walk_relabel s v .expr c h
    simp only [relabelMode] at h1 h2 h3
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h3] <;> split <;> simp only [h1, h2]
  | .update t sp, m, c, h => by
    have h1 := walk_relabel s t .updateOp c h
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, h1]
  | .await a sp, m, c, h => by
    have h1 := walk_relabel s a .expr c h
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append, h1]
  | .func fk name ps body eb sp, m, c, h => by
    have h1 := walkList_relabel true ps (.decl .parameter []) (fnParamsCtx c fk name sp) (fnParams_scoped _ _ _ _)
    have h2 := walkList_relabel true body .expr (fnBodyCtx c fk name sp eb) (scoped_cons rfl (by simp))
    simp only [relabelMode, relabelL] at h1 h2
    cases m
    case decl => rfl
    all_goals
      simp only [relabel, relabelMode]
      rw [walk_func (by intros; simp), walk_func (by intros; simp)]
      simp only [core_append, h1, h2]
  | .cls d name sup ms sp, m, c, h => by
    have h1 := fun c hc => walkList_relabel true sup .expr c hc
    have h2 := fun c hc => walkList_relabel true ms .expr c hc
    simp only [relabelMode] at h1 h2
    have h3 : ∀ l : List Ident, ∀ ms', core (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) ++
          [.classNode d ms' sp c]) = core (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) ++
          [.classNode d ms sp c]) := by
      intro l ms'
      rw [core_append, core_append]
      rfl
    cases m <;> simp only [relabel, relabelMode, walk, core_nil]
    all_goals
      rw [core_append, core_append, h1 _ (scoped_push _ _ (by simp)), h2 _ (scoped_push _ _ (by simp)),
        h3, ← core_append, ← core_append]
  | .field st key ke v sp, m, c, h => by
    have h1 := walkList_relabel s ke .expr c h
    have h2 := walkList_relabel s v .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .method mk st key ke f sp, m, c, h => by
    have h1 := walkList_relabel s ke .expr c h
    have h2 := walk_relabel s f .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .staticBlock body sp, m, c, h => by
    have h2 := walkList_relabel true body .expr (c.enter ⟨sp, .staticBlock⟩ false) (scoped_cons rfl (by simp))
    simp only [relabelMode] at h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, h2]
  | .objectPat ps sp, m, c, h => by
    have h1 := fun m => walkList_relabel s ps m c h
    cases m <;> simp only [relabel, relabelMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .arrayPat ps sp, m, c, h => by
    have h1 := fun m => walkList_relabel s ps m c h
    cases m <;> simp only [relabel, relabelMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .property ke v sp, m, c, h => by
    have h1 := walkList_relabel s ke .expr c h
    have h2 := walk_relabel s v m.base c h
    simp only [relabelMode] at h1
    have hb : (relabelMode s m).base = relabelMode s m.base := by cases m <;> rfl
    simp only [relabel, walk, core_append, h1, hb, h2]
  | .defaultVal t v sp, m, c, h => by
    cases m
    case decl f i =>
      have h1 := walk_relabel s t (.decl f i) { c with bindable := isBindableCall v } h
      have h2 := walk_relabel s v .expr { c with propsDefault := c.propsDefault || isPropsInit i } h
      simp only [relabelMode] at h1 h2
      simp only [relabel, relabelMode, walk, core_append, bindable_relabel, propsInit_relabel,
        h1, h2]
    all_goals
      have h1 := fun m => walk_relabel s t m c h
      have h2 := walk_relabel s v .expr c h
      simp only [relabelMode] at h2
      simp only [relabel, relabelMode, walk, Mode.base, core_append, h2]
      congr 1
      first
      | exact h1 .expr
      | exact h1 (.assign _ _ _)
  | .rest a sp, m, c, h => by
    have h2 := walk_relabel s a m.base c h
    have hb : (relabelMode s m).base = relabelMode s m.base := by cases m <;> rfl
    simp only [relabel, walk, hb, h2]
  | .varDecl vk ds sp, m, c, h => by
    have h1 := walkDecls_relabel s ds vk c h
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, h1]
  | .declarator t i sp, m, c, h => by
    have h1 := walk_relabel s t (.decl .let_ i) c h
    have h2 := walkList_relabel s i .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .block body sp, m, c, h => by
    have h1 := walkList_relabel true body .expr (c.push ⟨sp, .block⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, h1]
  | .forStmt head body sp, m, c, h => by
    have h1 := walkList_relabel true head .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h2 := walk_relabel true body .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .forInOf a l r body sp, m, c, h => by
    have h1 := walk_relabel true l (.assign .assign true false) (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h2 := walk_relabel true r .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h3 := walk_relabel true body .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2 h3
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2, h3]
  | .catchClause ps body sp, m, c, h => by
    have h1 := walkList_relabel true ps (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩) (scoped_push _ _ (by simp))
    have h2 := walkList_relabel true body .expr (c.push ⟨sp, .catchScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode, relabelL] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .switchStmt d cs sp, m, c, h => by
    have h1 := walk_relabel s d .expr c h
    have h2 := walkList_relabel true cs .expr (c.push ⟨sp, .switchScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append,
      h1, h2]
  | .labeled d body sp, m, c, h => by
    obtain ⟨hl, hs⟩ := scoped_label h d sp
    have h1 := walk_relabel (s || d) body .expr (c.label d sp) hs
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, core_nil, core_append, hl, h1]
    all_goals cases d <;> cases s <;> rfl
  | .exportNamed ls sp, m, c, h => by
    have h1 : ∀ l : List Es, core ((relabelL s l).flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) = core (l.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [relabelL, List.flatMap_cons, core_append, ih]
        congr 1
        cases e <;> rfl
    cases m <;> simp only [relabel, relabelMode, walk, core_nil] <;> exact h1 ls

theorem walkList_relabel (s : Bool) : ∀ (l : List Es) (m : Es.Mode) (c : Es.Ctx), Scoped s c →
    core (walkList (relabelMode s m) c (relabelL s l)) = core (walkList m c l)
  | [], m, c, h => by simp only [relabelL, walkList]
  | e :: es, m, c, h => by
    simp only [relabelL, walkList, core_append, walk_relabel s e m c h,
      walkList_relabel s es m c h]

theorem walkDecls_relabel (s : Bool) : ∀ (l : List Es) (vk : VarKind) (c : Es.Ctx), Scoped s c →
    core (walkDecls vk c (relabelL s l)) = core (walkDecls vk c l)
  | [], vk, c, h => by simp only [relabelL, walkDecls]
  | e :: es, vk, c, h => by
    have h2 := walkDecls_relabel s es vk c h
    match e with
    | .declarator t i sp =>
      have h1 := walk_relabel s t (.decl (Es.varForm vk) i) c h
      have h3 := walkList_relabel s i .expr c h
      simp only [relabelMode] at h1 h3
      simp only [relabelL, relabel, walkDecls, core_append, h1, h2, h3]
    | e =>
      have h1 := walk_relabel s e .expr c h
      simp only [relabelMode] at h1
      by_cases hd : ∃ t i sp, e = .declarator t i sp
      · obtain ⟨t, i, sp, rfl⟩ := hd
        have h1 := walk_relabel s t (.decl (Es.varForm vk) i) c h
        have h3 := walkList_relabel s i .expr c h
        simp only [relabelMode] at h1 h3
        simp only [relabelL, relabel, walkDecls, core_append, h1, h2, h3]
      · have hs : ¬∃ t i sp, relabel s e = .declarator t i sp := by
          rintro ⟨t, i, sp, he⟩
          cases e
          case declarator => exact hd ⟨_, _, _, rfl⟩
          all_goals simp [relabel] at he
        simp only [relabelL]
        rw [walkDecls_other vk c es hd, walkDecls_other vk c _ hs, core_append, h1, h2, core_append]

end

/-! ## The answers for the fragments -/

/-- The label `$` of a nested statement removed (mode.runes.nested-dollar-label): a label that no
    scope encloses, in particular that of the root itself, is kept, every other one is
    relabelled. -/
def relabelRoot : Es → Es := relabel false

theorem analyze_core (roots : List Es) :
    core (analyze (roots.map relabelRoot)) = core (analyze roots) := by
  have h := walkList_relabel false roots .expr Es.Ctx.root (fun h => by cases h)
  have hl : ∀ l : List Es, relabelL false l = l.map relabelRoot := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih => simp only [relabelL, List.map_cons, ih]; rfl
  rw [hl] at h
  exact h

theorem decls_core (A : List Item) : (decls A).map declKey = decls (core A) := by
  unfold decls core
  rw [List.filterMap_filterMap, List.map_filterMap]
  congr 1
  funext it
  cases it <;> rfl

theorem refs_core (A : List Item) : refs A = refs (core A) := by
  unfold refs core
  rw [List.filterMap_filterMap]
  congr 1
  funext it
  cases it <;> rfl

theorem cls_core (A : List Item) :
    A.filterMap (fun | .classExpr n sp c => some (n, sp, c) | _ => none) =
      (core A).filterMap (fun | .classExpr n sp c => some (n, sp, c) | _ => none) := by
  unfold core
  rw [List.filterMap_filterMap]
  congr 1
  funext it
  cases it <;> rfl

/-- The class expression names as additional references are the same
    (scope.dollar.class-expression). -/
theorem sites_same {A B : List Item} (h : SameNames A B) : classSites A = classSites B := by
  have key : ∀ l : List Item, classSites l = (l.filterMap (fun
      | .classExpr n sp c => some (n, sp, c) | _ => none)).map (fun x =>
        (⟨x.2.1, ⟨[], .other, ((resolveIn (decls l) x.2.2.chain (dropChars x.1 1)).map
          Decl.scope).any (fun s => s.tag != .outer), false⟩⟩ : SiteEntry)) := by
    intro l
    unfold classSites storeLocal
    rw [List.map_filterMap]
    congr 1
    funext it
    cases it with
    | classExpr n sp c =>
      simp only [Option.map_some]
      cases resolveIn (decls l) c.chain (dropChars n 1) <;> rfl
    | _ => rfl
  rw [key, key B]
  refine (congrArg (List.map _) h.cls).trans ?_
  congr 1
  funext x
  rw [h.resolve]

section Same
variable {A B : List Item} (h : core A = core B)
include h

theorem core_same : SameNames A B :=
  ⟨by rw [refs_core, refs_core B, h], by rw [decls_core, decls_core, h],
    (cls_core A).trans ((congrArg _ h).trans (cls_core B).symm)⟩

theorem core_classSites : classSites A = classSites B := sites_same (core_same h)

theorem core_declMap {α : Type} (f : Decl → α) (hf : ∀ d, f (declKey d) = f d) :
    (decls A).map f = (decls B).map f := by
  have : ∀ l : List Decl, l.map f = (l.map declKey).map f := by
    intro l; rw [List.map_map]; congr 1; funext d; exact (hf d).symm
  rw [this, this (decls B), decls_core, decls_core, h]

theorem core_declarations (f : Span) : fragDeclarations A f = fragDeclarations B f := by
  unfold fragDeclarations
  have key : ∀ l : List Decl, (l.filter (fun d => within f d.sp)).map
      (fun d => (⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩ : JsBinding)) =
      ((l.map declKey).filter (fun d => within f d.sp)).map
        (fun d => (⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩ : JsBinding)) := by
    intro l; rw [List.filter_map, List.map_map]; rfl
  rw [key, key (decls B), decls_core, decls_core, h]

theorem core_await (f : Span) (b : Bool) : fragAwait A f b = fragAwait B f b := by
  have key : ∀ l, fragAwait l f b = fragAwait (core l) f b := by
    intro l
    unfold fragAwait core
    rw [List.any_filterMap]
    congr 1
    funext it
    cases it <;> rfl
  rw [key, key B, h]

theorem core_arrow : arrowAwaits A = arrowAwaits B := by
  have key : ∀ l, arrowAwaits l = arrowAwaits (core l) := by
    intro l
    unfold arrowAwaits core
    rw [List.filterMap_filterMap]
    congr 1
    funext it
    cases it <;> rfl
  rw [key, key B, h]

theorem core_targets (f : Span) : fragAssignTargets A f = fragAssignTargets B f := by
  unfold fragAssignTargets; rw [refs_core, refs_core B, h]

theorem core_scopeList : scopeList A = scopeList B := by
  have key : ∀ l, scopeList l = ((decls l).map Decl.scope).foldl
      (fun acc s => if acc.contains s then acc else acc ++ [s]) [] := by
    intro l; unfold scopeList; rw [List.foldl_map]
  rw [key, key B, core_declMap h Decl.scope (fun _ => rfl)]

theorem core_entry (e : FragmentEntry) : fragmentEntry A e = fragmentEntry B e := by
  unfold fragmentEntry
  rw [core_declarations h, (core_same h).references, core_await h]

end Same

/-- The groups with every nested label `$` replaced by another label
    (mode.runes.nested-dollar-label). -/
def relabelGroups (gs : List PlacedGroup) : List PlacedGroup :=
  gs.map (fun g => { g with roots := g.roots.map relabelRoot })

theorem groupAt_relabel (gs : List PlacedGroup) (s : Span) :
    groupAt (relabelGroups gs) s =
      (groupAt gs s).map (fun g => { g with roots := g.roots.map relabelRoot }) := by
  unfold groupAt relabelGroups
  rw [List.find?_map]
  rfl

/-- The syntax oracle does not change (mode.runes.nested-dollar-label). -/
theorem uSyn_relabel (gs : List PlacedGroup) (t : SyntaxTable) :
    uSyn (relabelGroups gs) t = uSyn gs t := by
  unfold uSyn
  congr 1
  unfold deriveSyntax
  congr 2
  funext e
  rw [groupFor_eq, groupFor_eq, groupAt_relabel]
  cases groupAt gs e.span with
  | none => rfl
  | some g => exact core_entry (analyze_core g.roots) e

/-- Of the static oracle only the nested labels change (mode.runes.nested-dollar-label). -/
theorem uSt_relabel (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) :
    uSt (relabelGroups gs) t s =
      withDollar (uSt gs t s) (uSt (relabelGroups gs) t s).dollarLabels := by
  have hA : ∀ g : PlacedGroup, core (analyze (g.roots.map relabelRoot)) = core (analyze g.roots) :=
    fun g => analyze_core g.roots
  have h : deriveStatic (analysed (toGroups (relabelGroups gs))) t s =
      { deriveStatic (analysed (toGroups gs)) t s with
        labels := (deriveStatic (analysed (toGroups (relabelGroups gs))) t s).labels } := by
    unfold deriveStatic
    simp only [groupFor_eq, groupAt_relabel, Option.isSome_map, Option.map_map]
    have hG : analysed (toGroups gs) = gs.map (fun g => (⟨g.roots, g.span⟩, analyze g.roots)) := by
      unfold analysed toGroups; rw [List.map_map]; rfl
    have hG' : analysed (toGroups (relabelGroups gs)) = gs.map (fun g =>
        (⟨g.roots.map relabelRoot, g.span⟩, analyze (g.roots.map relabelRoot))) := by
      unfold analysed toGroups relabelGroups; rw [List.map_map, List.map_map]; rfl
    rw [hG, hG']
    simp only [List.zipIdx_map, List.flatMap_map, List.map_map]
    have hnum : ∀ (g : PlacedGroup) (x : ScopeId),
        scopeNumber (analyze (g.roots.map relabelRoot)) x = scopeNumber (analyze g.roots) x := by
      intro g x; unfold scopeNumber; rw [core_scopeList (hA g)]
    have hd : ∀ (g : PlacedGroup) (n : Nat),
        (decls (analyze (g.roots.map relabelRoot))).map
          (fun d => ScopeEntry.mk d.sp (n + scopeNumber (analyze g.roots) d.scope)) =
        (decls (analyze g.roots)).map
          (fun d => ScopeEntry.mk d.sp (n + scopeNumber (analyze g.roots) d.scope)) :=
      fun g n => core_declMap (hA g) _ (fun _ => rfl)
    simp only [Function.comp_def, Prod.map, core_scopeList (hA _), hnum, hd, core_arrow (hA _),
      core_targets (hA _), core_await (hA _), (core_same (hA _)).classNames,
      core_classSites (hA _), id]
  unfold uSt
  rw [h]
  rfl

/-- **A nested label `$` is an ordinary label** (mode.runes.nested-dollar-label): in runes mode the check
    gives the same diagnostics when every label `$` that a scope encloses (in a block, in a function,
    in a reactive statement; a label in the template is always in a function) is
    replaced by another label in the syntax trees. (The trees of a source text hold a statement labelled `$`
    that is the body of a top-level `if`, loop or labelled statement in a block of its own, see
    tools/lean-check/es.js, so these labels are included.) It is therefore accepted wherever the
    statement with another label is. -/
theorem nested_label_kept (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (jc : JsCodes)
    (co : OptValue) (filtered : List String) (c : Component)
    (hm : determineMode (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c = .runes) :
    checkAll (uSyn (relabelGroups gs) t) (uSt (relabelGroups gs) t s) jc co filtered c =
      checkAll (uSyn gs t) (uSt gs t s) jc co filtered c := by
  rw [uSyn_relabel, uSt_relabel]
  generalize (uSt (relabelGroups gs) t s).dollarLabels = d
  have h1 := checkAll_plain (uSyn gs t) (uSt gs t s) jc co filtered c d hm
  have hm2 : determineMode (uSyn gs t) (withDollar (uSt gs t s) d) (CheckOptions.ofCompile co) c =
      .runes := by
    have h2 := plain_mode (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c d
    have h3 := plain_mode (uSyn gs t) (withDollar (uSt gs t s) d) (CheckOptions.ofCompile co) c d
    exact h3.symm.trans (h2.trans hm)
  exact (checkAll_plain (uSyn gs t) (withDollar (uSt gs t s) d) jc co filtered c d hm2).symm.trans h1

end SvelteStatic.Pkg01SourceText02
