/-
  Annex D.3 (SvelteStatic), package 01-source-text-01: rewriting `await` in the syntax trees
  (mode.await-in-function, mode.await-module-script, mode.for-await).

  `strip k e` rewrites a syntax tree: every `for await` statement to a `for`-`of` statement
  (`forAwait`), every `await e` inside a function to `e` (`inFn`), or every `await e` to `e`
  (`all`). `walk_strip` states what the scope analysis records for the rewritten tree: the same
  declarations and references in the same scopes, and the same `await` items except the rewritten
  ones. Pkg01SourceText01.lean derives that the mode of a component does not change.
  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode).
-/
import SvelteStatic.Pkg01SourceText01Trees

namespace SvelteStatic.Pkg01SourceText01

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified

/-- Which `await`s a rewriting removes: the `await` expressions inside functions (`inFn`, with
    whether the current node is inside one; mode.await-in-function), the `for await` statements
    (`forAwait`, mode.for-await), or all `await` expressions (`all`, mode.await-module-script). -/
inductive Strip where
  | inFn (inside : Bool)
  | forAwait
  | all
deriving Repr, DecidableEq

/-- The rewriting inside a function body (mode.await-in-function). -/
def Strip.enter : Strip → Strip
  | .inFn _ => .inFn true
  | k => k

/-- Whether an `await` expression at this place is rewritten (mode.await-in-function,
    mode.await-module-script). -/
def Strip.drops : Strip → Bool
  | .inFn b => b
  | .forAwait => false
  | .all => true

mutual

/-- The tree with the `await`s that `k` names removed: `await e` becomes a plain node with the
    child `e`, and a `for await` statement a `for`-`of` statement (mode.await-in-function,
    mode.await-module-script, mode.for-await). -/
def strip (k : Strip) : Es → Es
  | .ident n sp => .ident n sp
  | .leaf t sp => .leaf t sp
  | .lit l sp => .lit l sp
  | .node t ks sp => .node t (stripL k ks) sp
  | .call f args o sp => .call (strip k f) (stripL k args) o sp
  | .new f args sp => .new (strip k f) (stripL k args) sp
  | .member o p key sp => .member (strip k o) (stripL k p) key sp
  | .assign op t v sp => .assign op (strip k t) (strip k v) sp
  | .update t sp => .update (strip k t) sp
  | .await a sp =>
    if k.drops then .node "AwaitExpression" [strip k a] sp else .await (strip k a) sp
  | .func fk name ps body eb sp => .func fk name (stripL k ps) (stripL k.enter body) eb sp
  | .cls d name sup ms sp => .cls d name (stripL k sup) (stripL k ms) sp
  | .field st key ke v sp => .field st key (stripL k ke) (stripL k v) sp
  | .method mk st key ke f sp => .method mk st key (stripL k ke) (strip k f) sp
  | .staticBlock body sp => .staticBlock (stripL k.enter body) sp
  | .objectPat ps sp => .objectPat (stripL k ps) sp
  | .arrayPat es sp => .arrayPat (stripL k es) sp
  | .property ke v sp => .property (stripL k ke) (strip k v) sp
  | .defaultVal t v sp => .defaultVal (strip k t) (strip k v) sp
  | .rest a sp => .rest (strip k a) sp
  | .varDecl vk ds sp => .varDecl vk (stripL k ds) sp
  | .declarator t i sp => .declarator (strip k t) (stripL k i) sp
  | .block body sp => .block (stripL k body) sp
  | .forStmt head body sp => .forStmt (stripL k head) (strip k body) sp
  | .forInOf a l r body sp =>
    .forInOf (a && !decide (k = .forAwait)) (strip k l) (strip k r) (strip k body) sp
  | .catchClause ps body sp => .catchClause (stripL k ps) (stripL k body) sp
  | .switchStmt d cs sp => .switchStmt (strip k d) (stripL k cs) sp
  | .labeled d body sp => .labeled d (strip k body) sp
  | .importDecl s specs im sp => .importDecl s specs im sp
  | .exportNamed ls sp => .exportNamed (stripL k ls) sp

/-- `strip` for a list of trees (mode.for-await). -/
def stripL (k : Strip) : List Es → List Es
  | [] => []
  | e :: es => strip k e :: stripL k es

end

theorem stripL_eq (k : Strip) (l : List Es) : stripL k l = l.map (strip k) := by
  induction l with
  | nil => rfl
  | cons e es ih => simp [stripL, ih]

/-! ## What the analysis records for the rewritten tree -/

/-- What mode determination reads of an item of the analysis: a declaration without its
    initializer, a reference, the name of a class expression, an `await`
    (sec-containstoplevelawait, sec-freerunereference). -/
inductive Sig where
  | decl (name : String) (sp : Span) (form : DeclForm) (ctx : Es.Ctx)
  | ref (name : String) (sp : Span) (role : RefRole) (ctx : Es.Ctx) (head updateRoot pat : Bool)
  | cls (name : String) (sp : Span) (ctx : Es.Ctx)
  | await (sp : Span) (ctx : Es.Ctx) (forAwait : Bool)

/-- The part of an item that mode determination reads. -/
def sig : Item → Option Sig
  | .decl n sp f c _ => some (.decl n sp f c)
  | .ref n sp r c h u p => some (.ref n sp r c h u p)
  | .classExpr n sp c => some (.cls n sp c)
  | .await sp c fa => some (.await sp c fa)
  | _ => none

/-- Whether the rewriting keeps an item: only the `await` items that it names are dropped. -/
def Strip.keep : Strip → Sig → Bool
  | .inFn _, .await _ c false => c.fns.isEmpty
  | .all, .await _ _ false => false
  | .forAwait, .await _ _ true => false
  | _, _ => true

/-- The items of a list that mode determination reads and the rewriting keeps. -/
def kept (k : Strip) (l : List Item) : List Sig := (l.filterMap sig).filter k.keep

/-- All items of a list that mode determination reads. -/
def sigs (l : List Item) : List Sig := l.filterMap sig

theorem kept_append (k : Strip) (a b : List Item) : kept k (a ++ b) = kept k a ++ kept k b := by
  simp [kept]

theorem sigs_append (a b : List Item) : sigs (a ++ b) = sigs a ++ sigs b := by simp [sigs]

theorem kept_nil (k : Strip) : kept k [] = [] := rfl

theorem sigs_nil : sigs [] = [] := rfl

/-- `inFn` tracks whether the context is inside a function body. -/
def Inv (k : Strip) (c : Es.Ctx) : Prop := ∀ b, k = .inFn b → b = !c.fns.isEmpty

/-- The mode in which the rewritten node is walked: the initializer that a declaration carries is
    rewritten too. -/
def stripMode (k : Strip) : Es.Mode → Es.Mode
  | .decl f i => .decl f (stripL k i)
  | m => m

theorem inv_fns {k : Strip} {c c' : Es.Ctx} (h : Inv k c) (hf : c'.fns = c.fns) : Inv k c' := by
  intro b hb; rw [hf]; exact h b hb

theorem inv_enter {k : Strip} {c : Es.Ctx} (s : ScopeId) (a e : Bool) :
    Inv k.enter (c.enter s a e) := by
  intro b hb
  cases k <;> simp [Strip.enter] at hb
  simp [Ctx.enter, ← hb]

theorem tracked_strip (k : Strip) (e : Es) :
    isTrackedRuneCallee (strip k e) = isTrackedRuneCallee e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isTrackedRuneCallee]
  all_goals rfl

theorem trackedCtx_strip (k : Strip) (c : Es.Ctx) (e : Es) : c.tracked (strip k e) = c.tracked e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, Ctx.tracked]
  all_goals rfl

theorem classExpr_strip (k : Strip) (e : Es) : isClassExpr (strip k e) = isClassExpr e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isClassExpr]
  case cls d _ _ _ _ => cases d <;> rfl
  all_goals rfl

theorem bindable_ident (n : String) (s : Span) (args : List Es) (o : Bool) (sp : Span) :
    isBindableCall (.call (.ident n s) args o sp) = (n == "$bindable") := by
  by_cases h : n = "$bindable"
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h]
    unfold isBindableCall
    split
    · rename_i he; simp only [Es.call.injEq, Es.ident.injEq] at he; exact absurd he.1.1 h
    · rfl

theorem bindable_strip (k : Strip) (e : Es) : isBindableCall (strip k e) = isBindableCall e := by
  cases e
  case call f args o sp =>
    cases f
    case ident => simp only [strip, bindable_ident]
    case await => cases h : k.drops <;> simp [strip, h, isBindableCall]
    all_goals rfl
  case await => cases h : k.drops <;> simp [strip, h, isBindableCall]
  all_goals rfl

theorem propsInit_ident (n : String) (s : Span) (args : List Es) (o : Bool) (sp : Span) :
    isPropsInit [.call (.ident n s) args o sp] = (n == "$props") := by
  by_cases h : n = "$props"
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h]
    unfold isPropsInit
    split
    · rename_i he
      simp only [List.cons.injEq, Es.call.injEq, Es.ident.injEq] at he
      exact absurd he.1.1.1 h
    · rfl

theorem propsInit_strip (k : Strip) (i : List Es) : isPropsInit (stripL k i) = isPropsInit i := by
  match i with
  | [] => rfl
  | [e] =>
    cases e
    case call f args o sp =>
      cases f
      case ident => simp only [strip, stripL, propsInit_ident]
      case await => cases h : k.drops <;> simp [strip, stripL, h, isPropsInit]
      all_goals rfl
    case await => cases h : k.drops <;> simp [strip, stripL, h, isPropsInit]
    all_goals rfl
  | a :: b :: l =>
    simp only [stripL]
    cases a <;> simp [isPropsInit]

theorem awaitItems_kept {k : Strip} {c : Es.Ctx} (sp : Span) (h : Inv k c) :
    kept k (awaitItems sp c) = if k.drops then [] else sigs (awaitItems sp c) := by
  have hr : sigs (awaitItems sp c) = [.await sp c false] := by
    unfold awaitItems sigs
    split
    · split <;> rfl
    · rfl
  have hk : kept k (awaitItems sp c) = (sigs (awaitItems sp c)).filter k.keep := rfl
  rw [hk, hr]
  cases k with
  | inFn b =>
    have := h b rfl
    cases b <;> cases hc : c.fns.isEmpty <;> rw [hc] at this <;>
      simp [Strip.keep, Strip.drops, hc] at this ⊢
  | _ => simp [Strip.keep, Strip.drops]

theorem fnName_kept (k : Strip) (c : Es.Ctx) (fk : FnKind) (name : List Ident) (sp : Span) :
    kept k (fnNameItems c fk name sp) = sigs (fnNameItems c fk name sp) := by
  induction name with
  | nil => rfl
  | cons i is ih =>
    have : fnNameItems c fk (i :: is) sp = fnNameItems c fk [i] sp ++ fnNameItems c fk is sp := by
      simp [fnNameItems]
    rw [this, kept_append, sigs_append, ih]
    congr 1
    cases fk <;> cases k <;> rfl

theorem import_kept (k : Strip) (c : Es.Ctx) (specs : List (Ident × Bool)) :
    sigs (specs.map (fun (i, t) =>
      Item.decl i.name i.span (if t then .typeImport else .import_) c [])) =
    kept k (specs.map (fun (i, t) =>
      Item.decl i.name i.span (if t then .typeImport else .import_) c [])) := by
  induction specs with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ← List.singleton_append, sigs_append, kept_append, ih]
    congr 1
    cases k <;> rfl

theorem walkDecls_other (vk : VarKind) (c : Es.Ctx) {e : Es} (es : List Es)
    (h : ¬∃ t i sp, e = .declarator t i sp) :
    walkDecls vk c (e :: es) = walk .expr c e ++ walkDecls vk c es := by
  cases e
  case declarator => exact absurd ⟨_, _, _, rfl⟩ h
  all_goals simp only [walkDecls]

theorem kept_enter (k : Strip) (l : List Item) : kept k.enter l = kept k l := by
  cases k with
  | inFn b =>
    unfold kept
    congr 1
    funext s
    cases s with
    | await sp c fa => cases fa <;> rfl
    | _ => rfl
  | _ => rfl

mutual

/-- **The analysis of the rewritten tree** (mode.await-in-function, mode.await-module-script,
    mode.for-await): the same declarations and references in the same contexts, in the same order,
    and the `await` items that the rewriting keeps. -/
theorem walk_strip (k : Strip) : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx), Inv k c →
    sigs (walk (stripMode k m) c (strip k e)) = kept k (walk m c e)
  | .ident n sp, m, c, _ => by cases m <;> cases k <;> rfl
  | .leaf .., m, c, _ => by cases m <;> rfl
  | .lit .., m, c, _ => by cases m <;> rfl
  | .importDecl s specs im sp, m, c, _ => by
    cases m <;> simp only [strip, stripMode, walk] <;> first
      | rfl
      | exact import_kept k c specs
  | .node t ks sp, m, c, h => by
    have h1 := walkList_strip k ks .expr c h
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil] <;> exact h1
  | .call f args o sp, m, c, h => by
    have h1 := walk_strip k f .expr c h
    have h2 := walkList_strip k args .expr
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
      (inv_fns h (by split <;> rfl))
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      tracked_strip, trackedCtx_strip, h1, h2]
  | .new f args sp, m, c, h => by
    have h1 := walk_strip k f .expr c h
    have h2 := walkList_strip k args .expr c h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      classExpr_strip, h1, h2] <;> split <;> rfl
  | .member o p key sp, m, c, h => by
    have h1 := fun m => walk_strip k o m c h
    have h2 := walkList_strip k p .expr c h
    have h3 := h1 (.memberRoot false false)
    have h4 := h1 (.memberRoot true false)
    have h5 := h1 (.memberRoot true true)
    simp only [stripMode] at h2 h3 h4 h5
    cases m
    case memberRoot mu ur =>
      have h6 := h1 (.memberRoot mu ur)
      simp only [stripMode] at h6
      simp only [strip, stripMode, walk, sigs_append, kept_append, h2, h6]
    all_goals simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append, h2,
      h3, h4, h5]
  | .assign op t v sp, m, c, h => by
    have h1 := walk_strip k t (.assign .assign false false) c h
    have h2 := walk_strip k t .compound c h
    have h3 := walk_strip k v .expr c h
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h3] <;> split <;> simp only [h1, h2]
  | .update t sp, m, c, h => by
    have h1 := walk_strip k t .updateOp c h
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, h1]
  | .await a sp, m, c, h => by
    have h1 := walk_strip k a .expr c h
    have h2 := awaitItems_kept sp h
    simp only [stripMode] at h1
    cases hd : k.drops <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2 <;>
      cases m <;> simp only [strip, hd, Bool.false_eq_true, ↓reduceIte, stripMode, walk, walkList,
        sigs_nil, kept_nil, sigs_append, kept_append, h1, h2, List.nil_append, List.append_nil]
  | .func fk name ps body eb sp, m, c, h => by
    have h1 := walkList_strip k ps (.decl .parameter []) (fnParamsCtx c fk name sp)
      (inv_fns h (fnParamsCtx_fns c fk name sp))
    have h2 := walkList_strip k.enter body .expr (fnBodyCtx c fk name sp eb) (inv_enter _ _ _)
    have h3 := fnName_kept k c fk name sp
    simp only [stripMode, stripL] at h1 h2
    cases m
    case decl => rfl
    all_goals
      simp only [strip, stripMode]
      rw [walk_func (by intros; simp), walk_func (by intros; simp)]
      simp only [sigs_append, kept_append, h1, h2, h3, kept_enter]
  | .cls d name sup ms sp, m, c, h => by
    have h1 := fun c h => walkList_strip k sup .expr c h
    have h2 := fun c h => walkList_strip k ms .expr c h
    simp only [stripMode] at h1 h2
    have h4 : Inv k ((if (!d && !name.isEmpty) = true then c.push ⟨sp, .classScope⟩ else c).push
        ⟨sp, .classBody⟩) := inv_fns h (by split <;> rfl)
    have h3 : ∀ l : List Ident, ∀ ms', sigs (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) ++
          [.classNode d ms' sp c]) = kept k (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) ++
          [.classNode d ms sp c]) := by
      intro l ms'
      induction l with
      | nil => rfl
      | cons i l ih =>
        rw [List.flatMap_cons, List.append_assoc, List.append_assoc, sigs_append, kept_append, ih]
        congr 1
        cases d <;> cases k <;> rfl
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil]
    all_goals
      rw [sigs_append, sigs_append, kept_append, kept_append, h1 _ h4, h2 _ h4, h3]
  | .field st key ke v sp, m, c, h => by
    have h1 := walkList_strip k ke .expr c h
    have h2 := walkList_strip k v .expr c h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .method mk st key ke f sp, m, c, h => by
    have h1 := walkList_strip k ke .expr c h
    have h2 := walk_strip k f .expr c h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .staticBlock body sp, m, c, h => by
    have h2 := walkList_strip k.enter body .expr (c.enter ⟨sp, .staticBlock⟩ false) (inv_enter _ _ _)
    simp only [stripMode] at h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, h2, kept_enter]
  | .objectPat ps sp, m, c, h => by
    have h1 := fun m => walkList_strip k ps m c h
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .arrayPat ps sp, m, c, h => by
    have h1 := fun m => walkList_strip k ps m c h
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .property ke v sp, m, c, h => by
    have h1 := walkList_strip k ke .expr c h
    have h2 := walk_strip k v m.base c h
    simp only [stripMode] at h1
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, sigs_append, kept_append, h1, hb, h2]
  | .defaultVal t v sp, m, c, h => by
    cases m
    case decl f i =>
      have h1 := walk_strip k t (.decl f i) { c with bindable := isBindableCall v } h
      have h2 := walk_strip k v .expr { c with propsDefault := c.propsDefault || isPropsInit i } h
      simp only [stripMode] at h1 h2
      simp only [strip, stripMode, walk, sigs_append, kept_append, bindable_strip, propsInit_strip,
        h1, h2]
    all_goals
      have h1 := fun m => walk_strip k t m c h
      have h2 := walk_strip k v .expr c h
      simp only [stripMode] at h2
      simp only [strip, stripMode, walk, Mode.base, sigs_append, kept_append, h2]
      congr 1
      first
      | exact h1 .expr
      | exact h1 (.assign _ _ _)
  | .rest a sp, m, c, h => by
    have h2 := walk_strip k a m.base c h
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, hb, h2]
  | .varDecl vk ds sp, m, c, h => by
    have h1 := walkDecls_strip k ds vk c h
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, h1]
  | .declarator t i sp, m, c, h => by
    have h1 := walk_strip k t (.decl .let_ i) c h
    have h2 := walkList_strip k i .expr c h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .block body sp, m, c, h => by
    have h1 := walkList_strip k body .expr (c.push ⟨sp, .block⟩) h
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, h1]
  | .forStmt head body sp, m, c, h => by
    have h1 := walkList_strip k head .expr (c.push ⟨sp, .forScope⟩) h
    have h2 := walk_strip k body .expr (c.push ⟨sp, .forScope⟩) h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .forInOf a l r body sp, m, c, h => by
    have h1 := walk_strip k l (.assign .assign true false) (c.push ⟨sp, .forScope⟩) h
    have h2 := walk_strip k r .expr (c.push ⟨sp, .forScope⟩) h
    have h3 := walk_strip k body .expr (c.push ⟨sp, .forScope⟩) h
    have h4 : sigs (if (a && !decide (k = .forAwait)) = true then [Item.await sp c true] else []) =
        kept k (if a = true then [Item.await sp c true] else []) := by
      cases a <;> cases k <;> rfl
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2, h3, h4]
  | .catchClause ps body sp, m, c, h => by
    have h1 := walkList_strip k ps (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩) h
    have h2 := walkList_strip k body .expr (c.push ⟨sp, .catchScope⟩) h
    simp only [stripMode, stripL] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .switchStmt d cs sp, m, c, h => by
    have h1 := walk_strip k d .expr c h
    have h2 := walkList_strip k cs .expr (c.push ⟨sp, .switchScope⟩) h
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1, h2]
  | .labeled d body sp, m, c, h => by
    have h1 := walk_strip k body .expr (c.label d sp) (inv_fns h (Ctx.label_fns ..))
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil, sigs_append, kept_append,
      h1]
    all_goals cases d <;> rfl
  | .exportNamed ls sp, m, c, h => by
    have h1 : ∀ l : List Es, sigs ((stripL k l).flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) = kept k (l.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [stripL, List.flatMap_cons, sigs_append, kept_append, ih]
        congr 1
        cases e
        case ident => cases k <;> rfl
        case await => cases hd : k.drops <;> simp only [strip, hd] <;> rfl
        all_goals rfl
    cases m <;> simp only [strip, stripMode, walk, sigs_nil, kept_nil] <;> exact h1 ls

theorem walkList_strip (k : Strip) : ∀ (l : List Es) (m : Es.Mode) (c : Es.Ctx), Inv k c →
    sigs (walkList (stripMode k m) c (stripL k l)) = kept k (walkList m c l)
  | [], m, c, _ => by simp only [stripL, walkList]; rfl
  | e :: es, m, c, h => by
    simp only [stripL, walkList, sigs_append, kept_append, walk_strip k e m c h,
      walkList_strip k es m c h]

theorem walkDecls_strip (k : Strip) : ∀ (l : List Es) (vk : VarKind) (c : Es.Ctx), Inv k c →
    sigs (walkDecls vk c (stripL k l)) = kept k (walkDecls vk c l)
  | [], vk, c, _ => by simp only [stripL, walkDecls]; rfl
  | e :: es, vk, c, h => by
    have h2 := walkDecls_strip k es vk c h
    match e with
    | .declarator t i sp =>
      have h1 := walk_strip k t (.decl (Es.varForm vk) i) c h
      have h3 := walkList_strip k i .expr c h
      simp only [stripMode] at h1 h3
      simp only [stripL, strip, walkDecls, sigs_append, kept_append, h1, h2, h3]
    | e =>
      have h1 := walk_strip k e .expr c h
      simp only [stripMode] at h1
      by_cases hd : ∃ t i sp, e = .declarator t i sp
      · obtain ⟨t, i, sp, rfl⟩ := hd
        have h1 := walk_strip k t (.decl (Es.varForm vk) i) c h
        have h3 := walkList_strip k i .expr c h
        simp only [stripMode] at h1 h3
        simp only [stripL, strip, walkDecls, sigs_append, kept_append, h1, h2, h3]
      · have hs : ¬∃ t i sp, strip k e = .declarator t i sp := by
          rintro ⟨t, i, sp, he⟩
          cases e
          case await => cases h : k.drops <;> simp [strip, h] at he
          case declarator => exact hd ⟨_, _, _, rfl⟩
          all_goals simp [strip] at he
        simp only [stripL]
        rw [walkDecls_other vk c es hd, walkDecls_other vk c _ hs, sigs_append, kept_append, h1, h2]

end

/-! ## The answers for a fragment -/

/-- A declaration without its initializer. -/
def declKey (d : Decl) : Decl := { d with init := [] }

/-- The declaration, without its initializer, of a part of an item. -/
def Sig.decl? : Sig → Option Decl
  | .decl n sp f c => some ⟨n, sp, f, c, []⟩
  | _ => none

/-- The reference of a part of an item. -/
def Sig.ref? : Sig → Option Ref
  | .ref n sp r c h u p => some ⟨n, sp, r, c, h, u, p⟩
  | _ => none

theorem filterMap_kept {α : Type} (g : Sig → Option α) (k : Strip)
    (h : ∀ sp c fa, g (.await sp c fa) = none) (l : List Item) :
    (kept k l).filterMap g = (sigs l).filterMap g := by
  unfold kept sigs
  induction l.filterMap sig with
  | nil => rfl
  | cons s l ih =>
    cases hk : k.keep s with
    | true => simp [hk, List.filterMap_cons, ih]
    | false =>
      have : g s = none := by
        cases s with
        | await sp c fa => exact h sp c fa
        | _ => cases k <;> simp [Strip.keep] at hk
      simp [hk, ih, this]

theorem refs_sigs (l : List Item) : refs l = (sigs l).filterMap Sig.ref? := by
  unfold refs sigs
  rw [List.filterMap_filterMap]
  congr 1
  funext it
  cases it <;> rfl

theorem decls_sigs (l : List Item) : (decls l).map declKey = (sigs l).filterMap Sig.decl? := by
  unfold decls sigs
  rw [List.filterMap_filterMap, List.map_filterMap]
  congr 1
  funext it
  cases it <;> rfl

theorem resolveIn_key (ds : List Decl) (n : String) : ∀ ch : List ScopeId,
    resolveIn (ds.map declKey) ch n = (resolveIn ds ch n).map declKey
  | [] => rfl
  | s :: ch => by
    have h : (frameOf (ds.map declKey) s).find? (fun d => d.name == n) =
        ((frameOf ds s).find? (fun d => d.name == n)).map declKey := by
      unfold frameOf
      rw [List.filter_map, List.find?_map]
      rfl
    simp only [resolveIn, h]
    cases (frameOf ds s).find? (fun d => d.name == n) with
    | none => simp [resolveIn_key ds n ch]
    | some d => rfl

/-- Two analyses that record the same declarations (up to initializers), references and class
    names in the same scopes. -/
structure SameNames (A B : List Item) : Prop where
  refs : refs A = refs B
  decls : (decls A).map declKey = (decls B).map declKey
  cls : A.filterMap (fun | .classExpr n sp c => some (n, sp, c) | _ => none) =
    B.filterMap (fun | .classExpr n sp c => some (n, sp, c) | _ => none)

theorem SameNames.resolve {A B : List Item} (h : SameNames A B) (ch : List ScopeId) (n : String) :
    (resolveIn (Es.decls A) ch n).map Decl.scope = (resolveIn (Es.decls B) ch n).map Decl.scope := by
  have key : ∀ l : List Decl, (resolveIn l ch n).map Decl.scope =
      (resolveIn (l.map declKey) ch n).map Decl.scope := by
    intro l
    rw [resolveIn_key]
    cases resolveIn l ch n <;> rfl
  rw [key, key (Es.decls B), h.decls]

/-- The references of a fragment are the same (sec-identifier-resolution). -/
theorem SameNames.references {A B : List Item} (h : SameNames A B) (f : Span) :
    fragReferences A f = fragReferences B f := by
  unfold fragReferences
  rw [h.refs]
  congr 2
  funext r
  congr 1
  have := h.resolve r.ctx.chain r.name
  unfold isFreeIn Ref.resolved
  cases h1 : resolveIn (Es.decls A) r.ctx.chain r.name <;>
    cases h2 : resolveIn (Es.decls B) r.ctx.chain r.name <;> rw [h1, h2] at this <;>
    simp_all

/-- The class expression names of a fragment are the same (scope.dollar.class-expression). -/
theorem SameNames.classNames {A B : List Item} (h : SameNames A B) (f : Span) :
    fragClassNames A f = fragClassNames B f := by
  have key : ∀ l : List Item, fragClassNames l f = (l.filterMap (fun
      | .classExpr n sp c => some (n, sp, c) | _ => none)).filterMap (fun x =>
        if within f x.2.1 && (match (resolveIn (Es.decls l) x.2.2.chain x.1).map Decl.scope with
          | none => true
          | some s => !scopeIn f s) then some ⟨x.1, x.2.1⟩ else none) := by
    intro l
    unfold fragClassNames
    rw [List.filterMap_filterMap]
    congr 1
    funext it
    cases it with
    | classExpr n sp c =>
      simp only [Option.bind]
      cases resolveIn (Es.decls l) c.chain n <;> rfl
    | _ => rfl
  rw [key, key B, h.cls]
  congr 1
  funext x
  rw [h.resolve]

/-- Rewriting the roots of a group keeps the names (mode.await-in-function,
    mode.await-module-script, mode.for-await). -/
theorem strip_same (k : Strip) (hk : Inv k Es.Ctx.root) (roots : List Es) :
    SameNames (analyze (stripL k roots)) (analyze roots) := by
  have hs : sigs (analyze (stripL k roots)) = kept k (analyze roots) :=
    walkList_strip k roots .expr Es.Ctx.root hk
  refine ⟨?_, ?_, ?_⟩
  · rw [refs_sigs, refs_sigs, hs, filterMap_kept _ _ (by intros; rfl)]
  · rw [decls_sigs, decls_sigs, hs, filterMap_kept _ _ (by intros; rfl)]
  · have key : ∀ l : List Item, l.filterMap (fun
        | .classExpr n sp c => some (n, sp, c) | _ => none) = (sigs l).filterMap (fun
        | .cls n sp c => some (n, sp, c) | _ => none) := by
      intro l
      unfold sigs
      rw [List.filterMap_filterMap]
      congr 1
      funext it
      cases it <;> rfl
    rw [key, key, hs, filterMap_kept _ _ (by intros; rfl)]

/-- `fragAwait` on the parts of the items (sec-containstoplevelawait). -/
theorem fragAwait_sigs (l : List Item) (f : Span) :
    fragAwait l f false = (sigs l).any (fun
      | .await sp c fa => fa == false && within f sp && (fnsIn f c).isEmpty
      | _ => false) := by
  unfold fragAwait sigs
  induction l with
  | nil => rfl
  | cons it l ih =>
    rw [List.any_cons, ih, List.filterMap_cons]
    cases it <;> simp [sig]

/-- Rewriting `for await` statements does not change where `await` expressions are
    (mode.for-await). -/
theorem strip_forAwait (roots : List Es) (f : Span) :
    fragAwait (analyze (stripL .forAwait roots)) f false = fragAwait (analyze roots) f false := by
  have hs : sigs (analyze (stripL .forAwait roots)) = kept .forAwait (analyze roots) :=
    walkList_strip .forAwait roots .expr Es.Ctx.root (by intro b h; cases h)
  rw [fragAwait_sigs, fragAwait_sigs, hs]
  have hd : kept .forAwait (analyze roots) = (sigs (analyze roots)).filter (Strip.keep .forAwait) :=
    rfl
  rw [hd, List.any_filter]
  congr 1
  funext s
  cases s with
  | await sp c fa => cases fa <;> simp [Strip.keep]
  | _ => simp [Strip.keep]

/-- Rewriting the `await` expressions inside functions does not change whether a fragment has one
    outside functions, when the function bodies around an `await` of the fragment are in the
    fragment (mode.await-in-function). -/
theorem strip_inFn (roots : List Es) (f : Span)
    (hf : ∀ sp c, Item.await sp c false ∈ analyze roots → within f sp = true →
      ∀ x ∈ c.fns, within f x.sp = true) :
    fragAwait (analyze (stripL (.inFn false) roots)) f false =
      fragAwait (analyze roots) f false := by
  have hs : sigs (analyze (stripL (.inFn false) roots)) = kept (.inFn false) (analyze roots) :=
    walkList_strip (.inFn false) roots .expr Es.Ctx.root (by intro b h; cases h; rfl)
  have hd : kept (.inFn false) (analyze roots) =
      (sigs (analyze roots)).filter (Strip.keep (.inFn false)) := rfl
  rw [fragAwait_sigs, fragAwait_sigs, hs, hd, List.any_filter]
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨s, hs, h⟩
    rw [Bool.and_eq_true] at h
    exact ⟨s, hs, h.2⟩
  · rintro ⟨s, hm, h⟩
    refine ⟨s, hm, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, h⟩
    cases s with
    | await sp c fa =>
      cases fa with
      | true => rfl
      | false =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨it, hit, he⟩ := List.mem_filterMap.mp hm
        have hit' : Item.await sp c false ∈ analyze roots := by
          cases it <;> simp only [sig, Option.some.injEq, reduceCtorEq] at he
          cases he; exact hit
        have hx := hf sp c hit' h.1.2
        have h2 := h.2
        unfold fnsIn at h2
        rw [List.filter_eq_self.mpr hx] at h2
        exact h2
    | _ => rfl

end SvelteStatic.Pkg01SourceText01
