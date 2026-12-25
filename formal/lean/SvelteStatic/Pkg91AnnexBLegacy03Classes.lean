/-
  Annex D.3 (SvelteStatic), package 91-annex-b-legacy-03: the class rules and the labels `$`
  (legacy.reactive.runes-invalid).

  `Pkg01SourceText02Nested` compares the analysis of a tree with that of the tree without its nested
  labels `$`, but not the members of the classes. The errors of the class rules (sec-state-fields)
  are read from those members, which can hold labels, in the constructor for example. This module
  adds them: `walk_full` is the comparison with the members, `classDiags_relabel` says that a class
  has the same errors without the labels, and `classRules_relabel` is the result for a component.
-/
import SvelteStatic.Pkg01SourceText02Nested

namespace SvelteStatic.Pkg91AnnexBLegacy03

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg01SourceText01 SvelteStatic.Pkg01SourceText02

/-! ## Relabelling -/

theorem relabelL_map (s : Bool) : ∀ l : List Es, relabelL s l = l.map (relabel s)
  | [] => by simp [relabelL]
  | e :: l => by simp [relabelL, relabelL_map s l]

mutual

/-- Relabelling a relabelled tree is relabelling the tree. -/
theorem relabel_twice (s : Bool) : ∀ e : Es, relabel true (relabel s e) = relabel true e
  | .ident .. | .leaf .. | .lit .. | .importDecl .. => by simp only [relabel]
  | .node t ks sp | .exportNamed ks sp | .objectPat ks sp | .arrayPat ks sp => by
    simp only [relabel, relabelL_twice s ks]
  | .block ks sp | .staticBlock ks sp => by simp only [relabel, relabelL_twice true ks]
  | .call f as o sp => by simp only [relabel, relabel_twice s f, relabelL_twice s as]
  | .new f as sp => by simp only [relabel, relabel_twice s f, relabelL_twice s as]
  | .member o p k sp => by simp only [relabel, relabel_twice s o, relabelL_twice s p]
  | .assign op t v sp => by simp only [relabel, relabel_twice s t, relabel_twice s v]
  | .update a sp | .await a sp | .rest a sp => by simp only [relabel, relabel_twice s a]
  | .func k n ps b eb sp => by simp only [relabel, relabelL_twice true ps, relabelL_twice true b]
  | .cls d n sup ms sp => by simp only [relabel, relabelL_twice true sup, relabelL_twice true ms]
  | .field st k ke v sp => by simp only [relabel, relabelL_twice s ke, relabelL_twice s v]
  | .method mk st k ke f sp => by simp only [relabel, relabelL_twice s ke, relabel_twice s f]
  | .property ke v sp => by simp only [relabel, relabelL_twice s ke, relabel_twice s v]
  | .defaultVal t v sp => by simp only [relabel, relabel_twice s t, relabel_twice s v]
  | .varDecl k ds sp => by simp only [relabel, relabelL_twice s ds]
  | .declarator t i sp => by simp only [relabel, relabel_twice s t, relabelL_twice s i]
  | .forStmt h b sp => by simp only [relabel, relabelL_twice true h, relabel_twice true b]
  | .forInOf a l r b sp => by
    simp only [relabel, relabel_twice true l, relabel_twice true r, relabel_twice true b]
  | .catchClause ps b sp => by simp only [relabel, relabelL_twice true ps, relabelL_twice true b]
  | .switchStmt d cs sp => by simp only [relabel, relabel_twice s d, relabelL_twice true cs]
  | .labeled d b sp => by simp [relabel, relabel_twice (s || d) b]

theorem relabelL_twice (s : Bool) : ∀ l : List Es, relabelL true (relabelL s l) = relabelL true l
  | [] => by simp only [relabelL]
  | e :: l => by simp only [relabelL, relabel_twice s e, relabelL_twice s l]

end

/-- An item of the analysis without the labels in the trees that it holds; a label is no item. -/
def fullItem : Item → Option Item
  | .label _ => none
  | .decl n sp f c i => some (.decl n sp f c (relabelL true i))
  | .classNode d ms sp c => some (.classNode d (relabelL true ms) sp c)
  | it => some it

/-- The items of a list without the labels, those in the trees of the items included. -/
def full (l : List Item) : List Item := l.filterMap fullItem

theorem full_append (a b : List Item) : full (a ++ b) = full a ++ full b := by simp [full]

theorem full_nil : full [] = [] := rfl

/-! ## The walk -/

mutual

/-- `walk_full` for `full` (legacy.reactive.runes-invalid): the same items also with their class
    members and initializers, up to the labels in them. -/
theorem walk_full (s : Bool) : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx), Scoped s c →
    full (walk (relabelMode s m) c (relabel s e)) = full (walk m c e)
  | .ident n sp, m, c, h => by
    cases m
    case decl f i =>
      simp only [relabel, relabelMode, walk]
      show [Item.decl n sp f c (relabelL true (relabelL s i))] = [Item.decl n sp f c (relabelL true i)]
      rw [relabelL_twice]
    all_goals rfl
  | .leaf .., m, c, h => by cases m <;> rfl
  | .lit .., m, c, h => by cases m <;> rfl
  | .importDecl s specs im sp, m, c, h => by
    cases m <;> simp only [relabel, relabelMode, walk]
  | .node t ks sp, m, c, h => by
    have h1 := walkList_full s ks .expr c h
    cases m <;> simp only [relabel, relabelMode, walk, full_nil] <;> exact h1
  | .call f args o sp, m, c, h => by
    have h1 := walk_full s f .expr c h
    have h2 := walkList_full s args .expr
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
      (by split <;> exact h)
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      tracked_relabel, trackedCtx_relabel, h1, h2]
  | .new f args sp, m, c, h => by
    have h1 := walk_full s f .expr c h
    have h2 := walkList_full s args .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      classExpr_relabel, h1, h2] <;> split <;> rfl
  | .member o p key sp, m, c, h => by
    have h1 := fun m => walk_full s o m c h
    have h2 := walkList_full s p .expr c h
    have h3 := h1 (.memberRoot false false)
    have h4 := h1 (.memberRoot true false)
    have h5 := h1 (.memberRoot true true)
    simp only [relabelMode] at h2 h3 h4 h5
    cases m
    case memberRoot mu ur =>
      have h6 := h1 (.memberRoot mu ur)
      simp only [relabelMode] at h6
      simp only [relabel, relabelMode, walk, full_append, h2, h6]
    all_goals simp only [relabel, relabelMode, walk, full_nil, full_append, h2,
      h3, h4, h5]
  | .assign op t v sp, m, c, h => by
    have h1 := walk_full s t (.assign .assign false false) c h
    have h2 := walk_full s t .compound c h
    have h3 := walk_full s v .expr c h
    simp only [relabelMode] at h1 h2 h3
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h3] <;> split <;> simp only [h1, h2]
  | .update t sp, m, c, h => by
    have h1 := walk_full s t .updateOp c h
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, h1]
  | .await a sp, m, c, h => by
    have h1 := walk_full s a .expr c h
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append, h1]
  | .func fk name ps body eb sp, m, c, h => by
    have h1 := walkList_full true ps (.decl .parameter []) (fnParamsCtx c fk name sp) (fnParams_scoped _ _ _ _)
    have h2 := walkList_full true body .expr (fnBodyCtx c fk name sp eb) (scoped_cons rfl (by simp))
    simp only [relabelMode, relabelL] at h1 h2
    cases m
    case decl => rfl
    all_goals
      simp only [relabel, relabelMode]
      rw [walk_func (by intros; simp), walk_func (by intros; simp)]
      simp only [full_append, h1, h2]
  | .cls d name sup ms sp, m, c, h => by
    have h1 := fun c hc => walkList_full true sup .expr c hc
    have h2 := fun c hc => walkList_full true ms .expr c hc
    simp only [relabelMode] at h1 h2
    have h3 : full [.classNode d (relabelL true ms) sp c] = full [.classNode d ms sp c] := by
      show [Item.classNode d (relabelL true (relabelL true ms)) sp c] =
        [Item.classNode d (relabelL true ms) sp c]
      rw [relabelL_twice]
    cases m <;> simp only [relabel, relabelMode, walk, full_nil]
    all_goals
      rw [full_append, full_append, h1 _ (scoped_push _ _ (by simp)), h2 _ (scoped_push _ _ (by simp)),
        full_append, h3, ← full_append, ← full_append, ← full_append]
  | .field st key ke v sp, m, c, h => by
    have h1 := walkList_full s ke .expr c h
    have h2 := walkList_full s v .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .method mk st key ke f sp, m, c, h => by
    have h1 := walkList_full s ke .expr c h
    have h2 := walk_full s f .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .staticBlock body sp, m, c, h => by
    have h2 := walkList_full true body .expr (c.enter ⟨sp, .staticBlock⟩ false) (scoped_cons rfl (by simp))
    simp only [relabelMode] at h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, h2]
  | .objectPat ps sp, m, c, h => by
    have h1 := fun m => walkList_full s ps m c h
    cases m <;> simp only [relabel, relabelMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .arrayPat ps sp, m, c, h => by
    have h1 := fun m => walkList_full s ps m c h
    cases m <;> simp only [relabel, relabelMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .property ke v sp, m, c, h => by
    have h1 := walkList_full s ke .expr c h
    have h2 := walk_full s v m.base c h
    simp only [relabelMode] at h1
    have hb : (relabelMode s m).base = relabelMode s m.base := by cases m <;> rfl
    simp only [relabel, walk, full_append, h1, hb, h2]
  | .defaultVal t v sp, m, c, h => by
    cases m
    case decl f i =>
      have h1 := walk_full s t (.decl f i) { c with bindable := isBindableCall v } h
      have h2 := walk_full s v .expr { c with propsDefault := c.propsDefault || isPropsInit i } h
      simp only [relabelMode] at h1 h2
      simp only [relabel, relabelMode, walk, full_append, bindable_relabel, propsInit_relabel,
        h1, h2]
    all_goals
      have h1 := fun m => walk_full s t m c h
      have h2 := walk_full s v .expr c h
      simp only [relabelMode] at h2
      simp only [relabel, relabelMode, walk, Mode.base, full_append, h2]
      congr 1
      first
      | exact h1 .expr
      | exact h1 (.assign _ _ _)
  | .rest a sp, m, c, h => by
    have h2 := walk_full s a m.base c h
    have hb : (relabelMode s m).base = relabelMode s m.base := by cases m <;> rfl
    simp only [relabel, walk, hb, h2]
  | .varDecl vk ds sp, m, c, h => by
    have h1 := walkDecls_full s ds vk c h
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, h1]
  | .declarator t i sp, m, c, h => by
    have h1 := walk_full s t (.decl .let_ i) c h
    have h2 := walkList_full s i .expr c h
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .block body sp, m, c, h => by
    have h1 := walkList_full true body .expr (c.push ⟨sp, .block⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, h1]
  | .forStmt head body sp, m, c, h => by
    have h1 := walkList_full true head .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h2 := walk_full true body .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .forInOf a l r body sp, m, c, h => by
    have h1 := walk_full true l (.assign .assign true false) (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h2 := walk_full true r .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    have h3 := walk_full true body .expr (c.push ⟨sp, .forScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2 h3
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2, h3]
  | .catchClause ps body sp, m, c, h => by
    have h1 := walkList_full true ps (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩) (scoped_push _ _ (by simp))
    have h2 := walkList_full true body .expr (c.push ⟨sp, .catchScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode, relabelL] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .switchStmt d cs sp, m, c, h => by
    have h1 := walk_full s d .expr c h
    have h2 := walkList_full true cs .expr (c.push ⟨sp, .switchScope⟩) (scoped_push _ _ (by simp))
    simp only [relabelMode] at h1 h2
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append,
      h1, h2]
  | .labeled d body sp, m, c, h => by
    obtain ⟨hl, hs⟩ := scoped_label h d sp
    have h1 := walk_full (s || d) body .expr (c.label d sp) hs
    simp only [relabelMode] at h1
    cases m <;> simp only [relabel, relabelMode, walk, full_nil, full_append, hl, h1]
    all_goals cases d <;> cases s <;> rfl
  | .exportNamed ls sp, m, c, h => by
    have h1 : ∀ l : List Es, full ((relabelL s l).flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) = full (l.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [relabelL, List.flatMap_cons, full_append, ih]
        congr 1
        cases e <;> rfl
    cases m <;> simp only [relabel, relabelMode, walk, full_nil] <;> exact h1 ls

theorem walkList_full (s : Bool) : ∀ (l : List Es) (m : Es.Mode) (c : Es.Ctx), Scoped s c →
    full (walkList (relabelMode s m) c (relabelL s l)) = full (walkList m c l)
  | [], m, c, h => by simp only [relabelL, walkList]
  | e :: es, m, c, h => by
    simp only [relabelL, walkList, full_append, walk_full s e m c h,
      walkList_full s es m c h]

theorem walkDecls_full (s : Bool) : ∀ (l : List Es) (vk : VarKind) (c : Es.Ctx), Scoped s c →
    full (walkDecls vk c (relabelL s l)) = full (walkDecls vk c l)
  | [], vk, c, h => by simp only [relabelL, walkDecls]
  | e :: es, vk, c, h => by
    have h2 := walkDecls_full s es vk c h
    match e with
    | .declarator t i sp =>
      have h1 := walk_full s t (.decl (Es.varForm vk) i) c h
      have h3 := walkList_full s i .expr c h
      simp only [relabelMode] at h1 h3
      simp only [relabelL, relabel, walkDecls, full_append, h1, h2, h3]
    | e =>
      have h1 := walk_full s e .expr c h
      simp only [relabelMode] at h1
      by_cases hd : ∃ t i sp, e = .declarator t i sp
      · obtain ⟨t, i, sp, rfl⟩ := hd
        have h1 := walk_full s t (.decl (Es.varForm vk) i) c h
        have h3 := walkList_full s i .expr c h
        simp only [relabelMode] at h1 h3
        simp only [relabelL, relabel, walkDecls, full_append, h1, h2, h3]
      · have hs : ¬∃ t i sp, relabel s e = .declarator t i sp := by
          rintro ⟨t, i, sp, he⟩
          cases e
          case declarator => exact hd ⟨_, _, _, rfl⟩
          all_goals simp [relabel] at he
        simp only [relabelL]
        rw [walkDecls_other vk c es hd, walkDecls_other vk c _ hs, full_append, h1, h2, full_append]

end

/-! ## The class rules -/

theorem isThis_relabel (s : Bool) (e : Es) : isThis (relabel s e) = isThis e := by
  cases e <;> simp only [relabel, isThis]

theorem calleeRune_relabel (s : Bool) (e : Es) : calleeRune (relabel s e) = calleeRune e := by
  cases e with
  | member o p k sp =>
    cases o <;> cases p <;> simp only [relabel, relabelL] <;> simp [calleeRune]
  | _ => simp only [relabel] <;> rfl

theorem creation_relabel (s : Bool) (e : Es) :
    isStateCreationCall (relabel s e) = isStateCreationCall e := by
  cases e with
  | call f as o sp =>
    simp only [relabel, isStateCreationCall, runeCall, calleeRune_relabel]
    cases calleeRune f <;> rfl
  | _ => simp only [relabel, isStateCreationCall, runeCall]

theorem memberName_relabel (s : Bool) (e : Es) : thisMemberName (relabel s e) = thisMemberName e := by
  cases e <;> simp only [relabel, thisMemberName, isThis_relabel]

theorem ctorField_relabel (s : Bool) (e : Es) : ctorStateField (relabel s e) = ctorStateField e := by
  cases e with
  | node t ks sp =>
    simp only [relabel]
    match ks with
    | [] => simp only [relabelL]
    | [x] =>
      cases x with
      | assign op l v sp' =>
        simp only [relabelL, relabel]
        by_cases ht : t = "ExpressionStatement"
        · subst ht
          by_cases ho : op = "="
          · subst ho
            simp only [ctorStateField, creation_relabel, memberName_relabel]
          · unfold ctorStateField; split <;> simp_all
        · unfold ctorStateField; split <;> simp_all
      | _ => simp only [relabelL, relabel, ctorStateField]
    | a :: b :: l =>
      have h : ∀ x y l', ctorStateField (.node t (x :: y :: l') sp) = none := by
        intros; unfold ctorStateField; split <;> simp_all
      simp only [relabelL, h]
  | _ => simp only [relabel, ctorStateField]

theorem ctorFields_relabel (s : Bool) (l : List Es) :
    ctorStateFields (relabelL s l) = ctorStateFields l := by
  unfold ctorStateFields
  rw [relabelL_map, List.zipIdx_map, List.filterMap_map]
  congr 1
  funext ⟨e, i⟩
  simp only [Function.comp, Prod.map, id, ctorField_relabel]

theorem ctorParams_relabel (s : Bool) (l : List Es) :
    constructorParams (relabelL s l) = relabelL true (constructorParams l) := by
  unfold constructorParams
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [relabelL, List.findSome?_cons]
    cases e with
    | method mk st k ke f sp =>
      cases mk <;> cases f <;> simp only [relabel] <;> first | exact ih | rfl
    | _ => simp only [relabel]; exact ih

theorem ctorBody_relabel (s : Bool) (l : List Es) :
    constructorBody (relabelL s l) = relabelL true (constructorBody l) := by
  unfold constructorBody
  induction l with
  | nil => rfl
  | cons e l ih =>
    simp only [relabelL, List.findSome?_cons]
    cases e with
    | method mk st k ke f sp =>
      cases mk <;> cases f <;> simp only [relabel] <;> first | exact ih | rfl
    | _ => simp only [relabel]; exact ih

mutual

theorem thisTargets_relabel (s : Bool) : ∀ e : Es, thisTargets (relabel s e) = thisTargets e
  | .ident .. | .leaf .. | .lit .. | .importDecl .. | .func .. | .staticBlock .. => by
    simp only [relabel, thisTargets]
  | .cls d n sup ms sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel true sup, thisTargetsL_relabel true ms]
  | .node t ks sp | .exportNamed ks sp | .objectPat ks sp | .arrayPat ks sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel s ks]
  | .block ks sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel true ks]
  | .call f as o sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s f, thisTargetsL_relabel s as]
  | .new f as sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s f, thisTargetsL_relabel s as]
  | .member o p k sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s o, thisTargetsL_relabel s p]
  | .assign op t v sp => by
    simp only [relabel, thisTargets, memberName_relabel, thisTargets_relabel s t, thisTargets_relabel s v]
  | .update a sp => by simp only [relabel, thisTargets, memberName_relabel, thisTargets_relabel s a]
  | .await a sp | .rest a sp => by simp only [relabel, thisTargets, thisTargets_relabel s a]
  | .field st k ke v sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel s ke]
  | .method mk st k ke f sp => by simp only [relabel, thisTargets, thisTargetsL_relabel s ke]
  | .property ke v sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel s ke, thisTargets_relabel s v]
  | .defaultVal t v sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s t, thisTargets_relabel s v]
  | .varDecl k ds sp => by simp only [relabel, thisTargets, thisTargetsL_relabel s ds]
  | .declarator t i sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s t, thisTargetsL_relabel s i]
  | .forStmt h b sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel true h, thisTargets_relabel true b]
  | .forInOf a l r b sp => by
    simp only [relabel, thisTargets, thisTargets_relabel true l, thisTargets_relabel true r,
      thisTargets_relabel true b]
  | .catchClause ps b sp => by
    simp only [relabel, thisTargets, thisTargetsL_relabel true ps, thisTargetsL_relabel true b]
  | .switchStmt d cs sp => by
    simp only [relabel, thisTargets, thisTargets_relabel s d, thisTargetsL_relabel true cs]
  | .labeled d b sp => by simp only [relabel, thisTargets, thisTargets_relabel (s || d) b]

theorem thisTargetsL_relabel (s : Bool) : ∀ l : List Es,
    thisTargetsList (relabelL s l) = thisTargetsList l
  | [] => by simp only [relabelL]
  | e :: l => by
    simp only [relabelL, thisTargetsList, thisTargets_relabel s e, thisTargetsL_relabel s l]

end

theorem bodyFields_relabel (s : Bool) (l : List Es) :
    bodyStateFields (relabelL s l) = bodyStateFields l := by
  unfold bodyStateFields
  rw [relabelL_map, List.filterMap_map]
  congr 1
  funext e
  cases e with
  | field st k ke v sp =>
    match st, ke, v with
    | false, [], [] => simp only [Function.comp, relabel, relabelL]
    | false, [], [x] => simp only [Function.comp, relabel, relabelL, creation_relabel]
    | false, [], _ :: _ :: _ => simp only [Function.comp, relabel, relabelL]
    | false, _ :: _, _ => simp only [Function.comp, relabel, relabelL]
    | true, _, _ => simp only [Function.comp, relabel]
  | _ => simp only [Function.comp, relabel]

theorem scan_relabel (s : Bool) : ∀ (l : List Es) (ks : Kinds),
    scanMembers ks (relabelL s l) = scanMembers ks l
  | [], ks => by simp only [relabelL]
  | e :: l, ks => by
    have ih := scan_relabel s l
    cases e with
    | field st k ke v sp =>
      cases st with
      | true => simp only [relabelL, relabel, scanMembers, ih]
      | false =>
        cases ke with
        | cons _ _ => simp only [relabelL, relabel, scanMembers, ih]
        | nil =>
          match v with
          | [] => simp only [relabelL, relabel, scanMembers, ih, List.isEmpty_nil]
          | [x] => simp only [relabelL, relabel, scanMembers, ih, creation_relabel, List.isEmpty_cons]
          | _ :: _ :: _ => simp only [relabelL, relabel, scanMembers, ih, List.isEmpty_cons]
    | method mk st k ke f sp =>
      cases ke with
      | cons _ _ => simp only [relabelL, relabel, scanMembers, ih]
      | nil => simp only [relabelL, relabel, scanMembers, ih]
    | _ => simp only [relabelL, relabel, scanMembers, ih]

/-- **A class has the same errors without the labels in it** (legacy.reactive.runes-invalid,
    sec-state-fields). -/
theorem classDiags_relabel (s : Bool) (ms : List Es) (sp : Span) :
    classDiags (relabelL s ms) sp = classDiags ms sp := by
  have h1 : stateFields (relabelL s ms) = stateFields ms := by
    unfold stateFields; rw [bodyFields_relabel, ctorBody_relabel, ctorFields_relabel]
  have h2 : duplicateMembers (relabelL s ms) = duplicateMembers ms := by
    unfold duplicateMembers; rw [scan_relabel, ctorBody_relabel, ctorFields_relabel]
  have h3 : stateFieldDuplicate (relabelL s ms) = stateFieldDuplicate ms := by
    unfold stateFieldDuplicate; rw [h1]
  have h4 : stateFieldInvalidAssignment (relabelL s ms) = stateFieldInvalidAssignment ms := by
    unfold stateFieldInvalidAssignment
    have hf : (relabelL s ms).filterMap (fun
        | .field false (.literal n) (_ :: _) (_ :: _) sp => some (publicName n, sp)
        | _ => none) = ms.filterMap (fun
        | .field false (.literal n) (_ :: _) (_ :: _) sp => some (publicName n, sp)
        | _ => none) := by
      rw [relabelL_map, List.filterMap_map]
      congr 1
      funext e
      cases e with
      | field st k ke v sp =>
        cases st <;> cases k <;> cases ke <;> cases v <;> simp only [Function.comp, relabel, relabelL]
      | _ => simp only [Function.comp, relabel]
    dsimp only
    rw [h1, ctorBody_relabel, ctorFields_relabel]
    refine congr (congrArg _ ?_) ?_
    · refine congrArg _ (funext fun ⟨i, n, x⟩ => ?_)
      dsimp only
      have ht : constructorParams (relabelL s ms) ++ (relabelL true (constructorBody ms)).take i =
          relabelL true (constructorParams ms ++ (constructorBody ms).take i) := by
        rw [ctorParams_relabel, relabelL_map, relabelL_map, relabelL_map, List.map_append, List.map_take]
      rw [ht, thisTargetsL_relabel]
    · refine congrArg _ (funext fun x => ?_)
      exact congrArg (fun l => List.any l _) hf
  unfold classDiags
  rw [h2, h3, h4]

theorem classRules_full (A : List Item) : classRules (full A) = classRules A := by
  unfold classRules full
  induction A with
  | nil => rfl
  | cons it A ih =>
    rw [List.flatMap_cons, List.filterMap_cons, ← ih]
    cases it <;> simp only [fullItem, List.flatMap_cons, List.nil_append, classDiags_relabel]

/-- **The errors of the class rules do not change with the nested labels `$`**
    (legacy.reactive.runes-invalid). -/
theorem classRules_relabel (roots : List Es) :
    classRules (analyze (roots.map relabelRoot)) = classRules (analyze roots) := by
  have h := walkList_full false roots .expr Es.Ctx.root (fun h => by cases h)
  have hl : relabelL false roots = roots.map relabelRoot := relabelL_map false roots
  rw [hl] at h
  have h' : full (analyze (roots.map relabelRoot)) = full (analyze roots) := h
  rw [← classRules_full, h', classRules_full]

/-- The errors of the rules that read the syntax trees are those of the class rules, in runes mode
    (sec-state-fields). -/
theorem componentErrors (x : SvelteStatic.Ctx) (gs : List PlacedGroup) (d : EDiag)
    (hs : d.code.severity = .error) : d ∈ componentDiags x gs ↔ x.runes = true ∧
      ∃ g ∈ gs, d ∈ classRules (analyze g.roots) := by
  have hr : ∀ A f, d ∉ referencedLocally A f := by
    intro A f h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    cases hs
  have hf : ∀ A f, d ∉ referencedInFunctions A f := by
    intro A f h
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
    cases hs
  have hp : ∀ p A, d ∉ perfDiags p A := by
    intro p A h
    obtain ⟨it, _, h⟩ := List.mem_filterMap.mp h
    split at h
    · split at h <;> cases h; cases hs
    · dsimp only at h
      rw [Option.ite_none_right_eq_some] at h
      cases h.2; cases hs
    · cases h
  have hg : ∀ p A, d ∉ groupPerfDiags p A := by
    intro p A h
    exact (List.mem_append.mp h).elim (hp _ _) (hp _ _)
  have ht : ∀ A, d ∉ declTagDiags x A := by
    intro A h
    unfold declTagDiags at h
    split at h
    · cases h
    · dsimp only at h
      obtain ⟨v, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨b, _, h⟩ := List.mem_flatMap.mp h
      split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨r, _, h⟩ := List.mem_filterMap.mp h
          rw [Option.ite_none_right_eq_some] at h
          cases h.2; cases hs
  unfold componentDiags
  simp only [List.mem_append, List.mem_flatMap, ht, or_false, hg]
  constructor
  · rintro ⟨g, hgm, h | h⟩
    · split at h
      · cases h
      · split at h
        · exact absurd h (hf _ _)
        · exact absurd h (hr _ _)
    · split at h
      · rename_i hx; exact ⟨hx, g, hgm, h⟩
      · cases h
  · rintro ⟨hx, g, hgm, h⟩
    exact ⟨g, hgm, .inr (by simpa [hx] using h)⟩

/-- **The errors of the rules that read the syntax trees do not change with the nested labels `$`**
    (legacy.reactive.runes-invalid). -/
theorem componentErrors_relabel (x : SvelteStatic.Ctx) (gs : List PlacedGroup) (d : EDiag)
    (hs : d.code.severity = .error) :
    d ∈ componentDiags x (relabelGroups gs) ↔ d ∈ componentDiags x gs := by
  rw [componentErrors x _ d hs, componentErrors x _ d hs]
  refine and_congr_right fun _ => ?_
  unfold relabelGroups
  constructor
  · rintro ⟨g, hg, h⟩
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact ⟨g', hg', by rwa [classRules_relabel] at h⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨_, List.mem_map.mpr ⟨g, hg, rfl⟩, by rwa [classRules_relabel]⟩

end SvelteStatic.Pkg91AnnexBLegacy03
