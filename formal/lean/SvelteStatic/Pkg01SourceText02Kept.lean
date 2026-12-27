/-
  Annex D.3 (SvelteStatic), package 01-source-text-02: an accepted `await` is no reason to reject a
  component. `source.tla.module-script` and `source.tla.instance-allowed` say that `await` is
  accepted; that the two codes of `await` are not reported (Pkg01SourceText02.lean) leaves open that
  another rule rejects it. This module compares a component with the one in which the `await`s of a
  script are removed (`strip`, Pkg01SourceText01Strip.lean): the check gives the same diagnostics.

  * `walk_kept`: the scope analysis of the rewritten tree records the same items in the same scopes,
    except the `await`s (and the initializers of the declarations, which hold trees);
  * `rules_kept`: no rule of the check except `checkAwait` and the determination of the mode reads
    where the `await`s are;
  * `module_script_accepted` and `instance_script_accepted` combine the two.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-mode-errors).
-/
import SvelteStatic.Pkg01SourceText02
import SvelteStatic.Pkg01SourceText02Nested

namespace SvelteStatic.Pkg01SourceText02

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified SvelteStatic.Rows
open SvelteStatic.Pkg01SourceText01

/-! ## The items of the rewritten tree -/

/-- Whether the rewriting `k` keeps an item (source.tla.module-script): `all` drops the `await`
    expressions, and with them the notes that the body of an arrow function has one; `forAwait`
    drops the `for await` statements. -/
def keepItem (k : Strip) : Item → Bool
  | .await _ _ fa => if fa then !decide (k = .forAwait) else !k.drops
  | .arrowAwait _ => !k.drops
  | _ => true

/-- An item without the syntax trees that it holds (sec-annex-d-static-es). -/
def eraseTrees : Item → Item
  | .decl n sp f c _ => .decl n sp f c []
  | .classNode d _ sp c => .classNode d [] sp c
  | it => it

/-- The items without the syntax trees that they hold (sec-annex-d-static-es). -/
def erased (l : List Item) : List Item := l.map eraseTrees

/-- The items that the rewriting keeps, without their syntax trees (source.tla.module-script). -/
def rest (k : Strip) (l : List Item) : List Item := (erased l).filter (keepItem k)

theorem erased_append (a b : List Item) : erased (a ++ b) = erased a ++ erased b := by simp [erased]
theorem erased_nil : erased [] = [] := rfl
theorem rest_append (k : Strip) (a b : List Item) : rest k (a ++ b) = rest k a ++ rest k b := by
  simp [rest, erased]
theorem rest_nil (k : Strip) : rest k [] = [] := rfl

/-- The rewriting is one of `all` and `forAwait`: it does not depend on the place. -/
def Whole (k : Strip) : Prop := ∀ b, k ≠ .inFn b

theorem Whole.enter {k : Strip} (h : Whole k) : k.enter = k := by
  cases k with
  | inFn b => exact absurd rfl (h b)
  | _ => rfl

theorem tracked_strip (k : Strip) (e : Es) : isTrackedRuneCallee (strip k e) = isTrackedRuneCallee e := by
  cases e
  case await => cases h : k.drops <;> simp only [strip, h] <;> rfl
  all_goals rfl

theorem trackedCtx_strip (k : Strip) (c : Es.Ctx) (e : Es) : c.tracked (strip k e) = c.tracked e := by
  cases e
  case await => cases h : k.drops <;> simp only [strip, h] <;> rfl
  all_goals rfl

theorem classExpr_strip (k : Strip) (e : Es) : isClassExpr (strip k e) = isClassExpr e := by
  cases e
  case await => cases h : k.drops <;> simp only [strip, h] <;> rfl
  case cls d _ _ _ _ => cases d <;> rfl
  all_goals rfl

/-- What the analysis records for an `await` expression itself. -/
theorem awaitItems_rest (k : Strip) (sp : Span) (c : Es.Ctx) :
    (if k.drops then [] else erased (awaitItems sp c)) = rest k (awaitItems sp c) := by
  unfold awaitItems rest erased
  cases h : k.drops <;> cases c.fns with
  | nil => simp [eraseTrees, keepItem, h]
  | cons f fs => cases hf : (f.arrow && !c.derivedArg) <;> simp [eraseTrees, keepItem, h, hf]

mutual

/-- **The analysis of the rewritten tree** (source.tla.module-script, source.tla.instance-allowed):
    the same items in the same contexts, in the same order, except the `await`s that the rewriting
    removes. -/
theorem walk_kept (k : Strip) (hk : Whole k) : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx),
    erased (walk (stripMode k m) c (strip k e)) = rest k (walk m c e)
  | .ident n sp, m, c => by cases m <;> rfl
  | .leaf .., m, c => by cases m <;> rfl
  | .lit .., m, c => by cases m <;> rfl
  | .importDecl s specs im sp, m, c => by
    have h : ∀ l : List (Ident × Bool), erased (l.map (fun (i, t) =>
        Item.decl i.name i.span (if t then .typeImport else .import_) c [])) =
        rest k (l.map (fun (i, t) =>
          Item.decl i.name i.span (if t then .typeImport else .import_) c [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        have h1 := rest_append k [Item.decl a.1.name a.1.span (if a.2 then .typeImport else .import_) c []]
          (l.map (fun (i, t) => Item.decl i.name i.span (if t then .typeImport else .import_) c []))
        rw [← ih] at h1
        exact h1.symm
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil] <;> exact h specs
  | .node t ks sp, m, c => by
    have h1 := walkList_kept k hk ks .expr c
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil] <;> exact h1
  | .call f args o sp, m, c => by
    have h1 := walk_kept k hk f .expr c
    have h2 := walkList_kept k hk args .expr
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      tracked_strip, trackedCtx_strip, h1, h2]
  | .new f args sp, m, c => by
    have h1 := walk_kept k hk f .expr c
    have h2 := walkList_kept k hk args .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      classExpr_strip, h1, h2] <;> split <;> rfl
  | .member o p key sp, m, c => by
    have h1 := fun m => walk_kept k hk o m c
    have h2 := walkList_kept k hk p .expr c
    have h3 := h1 (.memberRoot false false)
    have h4 := h1 (.memberRoot true false)
    have h5 := h1 (.memberRoot true true)
    simp only [stripMode] at h2 h3 h4 h5
    cases m
    case memberRoot mu ur =>
      have h6 := h1 (.memberRoot mu ur)
      simp only [stripMode] at h6
      simp only [strip, stripMode, walk, erased_append, rest_append, h2, h6]
    all_goals simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append, h2,
      h3, h4, h5]
  | .assign op t v sp, m, c => by
    have h1 := walk_kept k hk t (.assign .assign false false) c
    have h2 := walk_kept k hk t .compound c
    have h3 := walk_kept k hk v .expr c
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h3] <;> split <;> simp only [h1, h2]
  | .update t sp, m, c => by
    have h1 := walk_kept k hk t .updateOp c
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, h1]
  | .await a sp, m, c => by
    have h1 := walk_kept k hk a .expr c
    have h2 := awaitItems_rest k sp c
    simp only [stripMode] at h1
    cases hd : k.drops <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2 <;>
      cases m <;> simp only [strip, hd, Bool.false_eq_true, ↓reduceIte, stripMode, walk, walkList,
        erased_nil, rest_nil, List.append_nil, erased_append, rest_append, h1, ← h2, List.nil_append]
  | .func fk name ps body eb sp, m, c => by
    have h1 := walkList_kept k hk ps (.decl .parameter []) (fnParamsCtx c fk name sp)
    have h2 := walkList_kept k hk body .expr (fnBodyCtx c fk name sp eb)
    have hn : ∀ l : List Ident, erased (fnNameItems c fk l sp) = rest k (fnNameItems c fk l sp) := by
      intro l
      unfold fnNameItems
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, erased_append, rest_append, ih]
        congr 1
        split
        · rfl
        · split <;> rfl
    have hk' : k.enter = k := hk.enter
    simp only [stripMode, stripL] at h1 h2
    cases m
    case decl => rfl
    all_goals
      simp only [strip, stripMode, hk']
      rw [walk_func (by intros; simp), walk_func (by intros; simp)]
      simp only [erased_append, rest_append, h1, h2, hn]
  | .cls d name sup ms sp, m, c => by
    have h1 := fun c => walkList_kept k hk sup .expr c
    have h2 := fun c => walkList_kept k hk ms .expr c
    simp only [stripMode] at h1 h2
    have h3 : ∀ l : List Ident, erased (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []])) =
        rest k (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []])) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, erased_append, rest_append, ih]
        congr 1
        split <;> rfl
    have h4 : erased [Item.classNode d (stripL k ms) sp c] = rest k [Item.classNode d ms sp c] := rfl
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2, h3, h4]
  | .field st key ke v sp, m, c => by
    have h1 := walkList_kept k hk ke .expr c
    have h2 := walkList_kept k hk v .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .method mk st key ke f sp, m, c => by
    have h1 := walkList_kept k hk ke .expr c
    have h2 := walk_kept k hk f .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .staticBlock body sp, m, c => by
    have h2 := walkList_kept k hk body .expr (c.enter ⟨sp, .staticBlock⟩ false)
    have hk' : k.enter = k := hk.enter
    simp only [stripMode] at h2
    cases m <;> simp only [strip, stripMode, hk', walk, erased_nil, rest_nil, h2]
  | .objectPat ps sp, m, c => by
    have h1 := fun m => walkList_kept k hk ps m c
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .arrayPat ps sp, m, c => by
    have h1 := fun m => walkList_kept k hk ps m c
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .property ke v sp, m, c => by
    have h1 := walkList_kept k hk ke .expr c
    have h2 := walk_kept k hk v m.base c
    simp only [stripMode] at h1
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, erased_append, rest_append, h1, hb, h2]
  | .defaultVal t v sp, m, c => by
    cases m
    case decl f i =>
      have h1 := walk_kept k hk t (.decl f i) { c with bindable := isBindableCall v }
      have h2 := walk_kept k hk v .expr { c with propsDefault := c.propsDefault || isPropsInit i }
      simp only [stripMode] at h1 h2
      simp only [strip, stripMode, walk, erased_append, rest_append, bindable_strip, propsInit_strip,
        h1, h2]
    all_goals
      have h1 := fun m => walk_kept k hk t m c
      have h2 := walk_kept k hk v .expr c
      simp only [stripMode] at h2
      simp only [strip, stripMode, walk, Mode.base, erased_append, rest_append, h2]
      congr 1
      first
      | exact h1 .expr
      | exact h1 (.assign _ _ _)
  | .rest a sp, m, c => by
    have h2 := walk_kept k hk a m.base c
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, hb, h2]
  | .varDecl vk ds sp, m, c => by
    have h1 := walkDecls_kept k hk ds vk c
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, h1]
  | .declarator t i sp, m, c => by
    have h1 := walk_kept k hk t (.decl .let_ i) c
    have h2 := walkList_kept k hk i .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .block body sp, m, c => by
    have h1 := walkList_kept k hk body .expr (c.push ⟨sp, .block⟩)
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, h1]
  | .forStmt head body sp, m, c => by
    have h1 := walkList_kept k hk head .expr (c.push ⟨sp, .forScope⟩)
    have h2 := walk_kept k hk body .expr (c.push ⟨sp, .forScope⟩)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .forInOf a l r body sp, m, c => by
    have h1 := walk_kept k hk l (.assign .assign true false) (c.push ⟨sp, .forScope⟩)
    have h2 := walk_kept k hk r .expr (c.push ⟨sp, .forScope⟩)
    have h3 := walk_kept k hk body .expr (c.push ⟨sp, .forScope⟩)
    have h4 : erased (if (a && !decide (k = .forAwait)) = true then [Item.await sp c true] else []) =
        rest k (if a = true then [Item.await sp c true] else []) := by
      cases a <;> cases k <;> rfl
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2, h3, h4]
  | .catchClause ps body sp, m, c => by
    have h1 := walkList_kept k hk ps (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩)
    have h2 := walkList_kept k hk body .expr (c.push ⟨sp, .catchScope⟩)
    simp only [stripMode, stripL] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .switchStmt d cs sp, m, c => by
    have h1 := walk_kept k hk d .expr c
    have h2 := walkList_kept k hk cs .expr (c.push ⟨sp, .switchScope⟩)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1, h2]
  | .labeled d body sp, m, c => by
    have h1 := walk_kept k hk body .expr (c.label d sp)
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil, erased_append, rest_append,
      h1]
    all_goals cases d <;> rfl
  | .exportNamed ls sp, m, c => by
    have h1 : ∀ l : List Es, erased ((stripL k l).flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) = rest k (l.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [stripL, List.flatMap_cons, erased_append, rest_append, ih]
        congr 1
        cases e
        case await => cases hd : k.drops <;> simp only [strip, hd] <;> rfl
        all_goals rfl
    cases m <;> simp only [strip, stripMode, walk, erased_nil, rest_nil] <;> exact h1 ls

theorem walkList_kept (k : Strip) (hk : Whole k) : ∀ (l : List Es) (m : Es.Mode) (c : Es.Ctx),
    erased (walkList (stripMode k m) c (stripL k l)) = rest k (walkList m c l)
  | [], m, c => by simp only [stripL, walkList]; rfl
  | e :: es, m, c => by
    simp only [stripL, walkList, erased_append, rest_append, walk_kept k hk e m c,
      walkList_kept k hk es m c]

theorem walkDecls_kept (k : Strip) (hk : Whole k) : ∀ (l : List Es) (vk : VarKind) (c : Es.Ctx),
    erased (walkDecls vk c (stripL k l)) = rest k (walkDecls vk c l)
  | [], vk, c => by simp only [stripL, walkDecls]; rfl
  | e :: es, vk, c => by
    have h2 := walkDecls_kept k hk es vk c
    match e with
    | .declarator t i sp =>
      have h1 := walk_kept k hk t (.decl (Es.varForm vk) i) c
      have h3 := walkList_kept k hk i .expr c
      simp only [stripMode] at h1 h3
      simp only [stripL, strip, walkDecls, erased_append, rest_append, h1, h2, h3]
    | e =>
      have h1 := walk_kept k hk e .expr c
      simp only [stripMode] at h1
      by_cases hd : ∃ t i sp, e = .declarator t i sp
      · obtain ⟨t, i, sp, rfl⟩ := hd
        have h1 := walk_kept k hk t (.decl (Es.varForm vk) i) c
        have h3 := walkList_kept k hk i .expr c
        simp only [stripMode] at h1 h3
        simp only [stripL, strip, walkDecls, erased_append, rest_append, h1, h2, h3]
      · have hs : ¬∃ t i sp, strip k e = .declarator t i sp := by
          rintro ⟨t, i, sp, he⟩
          cases e
          case await => cases h : k.drops <;> simp [strip, h] at he
          case declarator => exact hd ⟨_, _, _, rfl⟩
          all_goals simp [strip] at he
        simp only [stripL]
        rw [Pkg01SourceText01.walkDecls_other vk c es hd, Pkg01SourceText01.walkDecls_other vk c _ hs,
          erased_append, rest_append, h1, h2]

end

/-! ## The rules of the check read the `await`s in two places only -/

/-- The syntax oracle with other answers about `await` expressions (sec-containstoplevelawait). -/
def withAwait (syn : JsSyntax) (a : Js → Bool) : JsSyntax := { syn with topLevelAwait := a }

/-- The static oracle with other answers about `for await` statements and about the bodies of arrow
    functions (source.tla.for-await, bind.early.await). -/
def withFor (st : JsStatic) (f b : Js → Bool) : JsStatic :=
  { st with forAwait := f, arrowBodyAwait := b }

/-- The context of the check with other answers about `await`s, in the same mode
    (source.tla.module-script). -/
def awCtx (x : Ctx) (a f b : Js → Bool) : Ctx :=
  { x with syn := withAwait x.syn a, st := withFor x.st f b }

section Analysis
variable (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component) (a f b : Js → Bool)

theorem aw_eraseTs (e : Js) : eraseTs (withAwait syn a) e = eraseTs syn e :=
  eraseTs_congr (syn := withAwait syn a) (syn' := syn) rfl e

theorem aw_rune (bd : Binding) : bindingRune (withAwait syn a) c bd = bindingRune syn c bd :=
  bindingRune_congr (syn := withAwait syn a) (syn' := syn) rfl c bd

theorem aw_getRune (env : Env) (e : Js) : getRuneName (withAwait syn a) env e = getRuneName syn env e := by
  unfold getRuneName
  rw [aw_eraseTs]
  simp only [calleePath_congr (syn := withAwait syn a) (syn' := syn) rfl]
  rfl

theorem aw_visits : fragVisits (withFor st f b) c = fragVisits st c :=
  fragVisits_congr (st := withFor st f b) (st' := st) rfl c

theorem aw_instanceFrame : instanceFrame (withFor st f b) c = instanceFrame st c := rfl

theorem aw_scopeEnv : instanceScopeEnv (withFor st f b) c = instanceScopeEnv st c := rfl

theorem aw_frags : fragOccs (withFor st f b) c = fragOccs st c :=
  fragOccs_congr (st := withFor st f b) (st' := st) rfl c

theorem aw_snippets : moduleSnippetFrame (withAwait syn a) (withFor st f b) c =
    moduleSnippetFrame syn st c := by
  unfold moduleSnippetFrame snippetExportable templateRefOccs
  rw [aw_frags, aw_visits]
  rfl

theorem aw_refs : refOccs (withAwait syn a) (withFor st f b) c = refOccs syn st c := by
  unfold refOccs
  rw [aw_frags, aw_visits, aw_snippets]
  rfl

theorem aw_classRefs : classRefOccs (withAwait syn a) (withFor st f b) c = classRefOccs syn st c := by
  unfold classRefOccs
  rw [aw_frags, aw_snippets]
  rfl

theorem aw_candidate (n : String) : isStoreCandidate (withAwait syn a) (withFor st f b) c n =
    isStoreCandidate syn st c n := by
  unfold isStoreCandidate
  simp only [aw_instanceFrame, aw_rune]

theorem aw_free (r : RefOcc) : r.isFreeRune (withAwait syn a) (withFor st f b) c =
    r.isFreeRune syn st c := by
  unfold RefOcc.isFreeRune; rw [aw_candidate]

theorem aw_storeSubscription (n : String) :
    isStoreSubscription (withAwait syn a) (withFor st f b) o c n = isStoreSubscription syn st o c n := by
  unfold isStoreSubscription
  simp only [aw_scopeEnv, aw_rune]
  rfl

theorem aw_storeSub (r : RefOcc) : r.isStoreSub (withAwait syn a) (withFor st f b) o c =
    r.isStoreSub syn st o c := by
  unfold RefOcc.isStoreSub; rw [aw_storeSubscription]

theorem aw_isRune (r : RefOcc) : r.isRune (withAwait syn a) (withFor st f b) o c =
    r.isRune syn st o c := by
  unfold RefOcc.isRune; rw [aw_storeSub]; rfl

theorem aw_unmarked : isUnmarked (withAwait syn a) (withFor st f b) o c = isUnmarked syn st o c := by
  unfold isUnmarked; rw [aw_refs]; rfl

end Analysis

section Rules
variable (x : Ctx) (a f b : Js → Bool)

theorem aw_storeDiags (n : String) : (awCtx x a f b).storeDiags n = x.storeDiags n := by
  unfold Ctx.storeDiags
  simp only [awCtx, aw_storeSub, aw_scopeEnv]
  rfl

theorem aw_storeNames : (awCtx x a f b).storeNames = x.storeNames := by
  unfold Ctx.storeNames
  simp only [awCtx, aw_storeSub]

theorem aw_memberRoot (e : Js) : (awCtx x a f b).memberRoot e = x.memberRoot e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.memberRoot, Ctx.memberRoot]
    have : (awCtx x a f b).syn.shape = x.syn.shape := rfl
    rw [this]
    split
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem aw_bareExpr (syn : JsSyntax) (e : Js) :
    Ctx.bareExpr (withAwait syn a) e = Ctx.bareExpr syn e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [Ctx.bareExpr, Ctx.bareExpr]
    have : (withAwait syn a).shape = syn.shape := rfl
    rw [this]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem aw_bindTarget (d : Directive) : (awCtx x a f b).bindTarget d = x.bindTarget d := by
  unfold Ctx.bindTarget
  simp only [aw_memberRoot]
  simp only [awCtx, aw_eraseTs, aw_bareExpr]
  rfl

theorem aw_reassigned (bd : Binding) : (awCtx x a f b).reassigned bd = x.reassigned bd := by
  unfold Ctx.reassigned
  simp only [aw_bindTarget]
  rfl

theorem aw_assignCode (i : Bool) (bd : Binding) :
    (awCtx x a f b).assignCode i bd = x.assignCode i bd := by
  unfold Ctx.assignCode Ctx.isLetPropsId
  simp only [awCtx, aw_rune]
  rfl

theorem aw_arrowOperand (o : Js) : (awCtx x a f b).arrowOperand o = x.arrowOperand o := by
  unfold Ctx.arrowOperand
  simp only [awCtx, aw_eraseTs]
  rfl

theorem aw_placement (occ : FragOcc) (r : Rune) (p : RefParent) :
    (awCtx x a f b).placementCode occ r p = x.placementCode occ r p := by
  unfold Ctx.placementCode
  simp only [awCtx, aw_getRune]
  rfl

theorem aw_callDiags (r : RefOcc) (site : RefSite) (n : String) (sp : List Bool) (aw : Bool)
    (rest : List RefStep) :
    (awCtx x a f b).callDiags r site n sp aw rest = x.callDiags r site n sp aw rest := by
  unfold Ctx.callDiags
  simp only [aw_placement]
  rfl

theorem aw_runeWalk (r : RefOcc) (site : RefSite) (sp : Span) :
    ∀ (steps : List RefStep) (n : String), Ctx.runeDiags.walk (awCtx x a f b) r site sp n steps =
      Ctx.runeDiags.walk x r site sp n steps
  | [], n => by simp only [Ctx.runeDiags.walk]
  | .computed :: _, n => by simp only [Ctx.runeDiags.walk]
  | .member p :: rest, n => by simp only [Ctx.runeDiags.walk, aw_runeWalk r site sp rest]
  | .callee .. :: _, n => by simp only [Ctx.runeDiags.walk, aw_callDiags]

theorem aw_runeDiags (r : RefOcc) : (awCtx x a f b).runeDiags r = x.runeDiags r := by
  unfold Ctx.runeDiags
  exact aw_runeWalk x a f b r _ _ _ _

theorem q1 : (awCtx x a f b).checkDuplicates = x.checkDuplicates := rfl
theorem q2 : (awCtx x a f b).checkDollarNames = x.checkDollarNames := rfl
theorem q3 : (awCtx x a f b).checkGlobalRefs = x.checkGlobalRefs := rfl
theorem q4 : (awCtx x a f b).checkArguments = x.checkArguments := rfl
theorem q5 : (awCtx x a f b).checkStores = x.checkStores := by
  unfold Ctx.checkStores
  rw [aw_storeNames]
  congr 1
  funext n
  exact aw_storeDiags x a f b n
theorem q6 : (awCtx x a f b).checkDollarSnippets = x.checkDollarSnippets := by
  unfold Ctx.checkDollarSnippets
  simp only [aw_storeDiags, aw_storeNames]
  simp only [awCtx, aw_storeSub]
  rfl
theorem q7 : (awCtx x a f b).checkImportsExports = x.checkImportsExports := by
  unfold Ctx.checkImportsExports
  simp only [aw_reassigned]
  simp only [awCtx, aw_rune, aw_snippets]
  rfl
theorem q8 : (awCtx x a f b).checkMode = x.checkMode := by
  unfold Ctx.checkMode
  simp only [awCtx, aw_unmarked]
  rfl
theorem q9 : (awCtx x a f b).checkBinds = x.checkBinds := by
  unfold Ctx.checkBinds
  simp only [aw_bindTarget, aw_assignCode]
  simp only [awCtx, aw_storeSubscription]
  rfl
theorem q11 : (awCtx x a f b).checkRunes = x.checkRunes := by
  unfold Ctx.checkRunes Ctx.runeRefs
  have h : (awCtx x a f b).runeDiags = x.runeDiags := funext (aw_runeDiags x a f b)
  rw [h]
  simp only [awCtx, aw_isRune]
  rfl
theorem q12 : (awCtx x a f b).checkProps = x.checkProps := by
  unfold Ctx.checkProps
  simp only [awCtx, aw_getRune, aw_scopeEnv]
  rfl
theorem q13 : (awCtx x a f b).checkAssignments = x.checkAssignments := by
  unfold Ctx.checkAssignments
  simp only [aw_assignCode]
  rfl
theorem aw_referenceName (e : Js) : referenceName (withAwait x.syn a) e = referenceName x.syn e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [referenceName, referenceName]
    have : (withAwait x.syn a).shape = x.syn.shape := rfl
    rw [this]
    split
    · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl
theorem aw_keyed (key : Option Js) (i : Option Ident) :
    isKeyedEachBlock (withAwait x.syn a) key i = isKeyedEachBlock x.syn key i := by
  unfold isKeyedEachBlock
  simp only [aw_referenceName]
theorem q14 : (awCtx x a f b).checkTemplate = x.checkTemplate := by
  unfold Ctx.checkTemplate
  have h : (awCtx x a f b).fragmentDiags = x.fragmentDiags := by
    funext v
    unfold Ctx.fragmentDiags
    simp only [awCtx, aw_keyed]
    rfl
  rw [h]
  rfl
theorem q15 : (awCtx x a f b).checkScriptWarnings = x.checkScriptWarnings := rfl
theorem q16 : (awCtx x a f b).checkNonReactive = x.checkNonReactive := by
  unfold Ctx.checkNonReactive
  simp only [aw_reassigned]
  simp only [awCtx, aw_rune]
  rfl
theorem q17 : (awCtx x a f b).checkLegacy = x.checkLegacy := by
  unfold Ctx.checkLegacy
  simp only [aw_reassigned]
  rfl
theorem q18 : (awCtx x a f b).checkAttributeDuplicates = x.checkAttributeDuplicates := rfl
theorem q19 : (awCtx x a f b).checkOptionsElement = x.checkOptionsElement := rfl

theorem aw_ignores (sp : Span) : (awCtx x a f b).scriptIgnoreCodes sp = x.scriptIgnoreCodes sp := rfl

/-- The groups of rules, for the same answers of `checkAwait` (source.tla.module-script). -/
theorem aw_base (h : (awCtx x a f b).checkAwait = x.checkAwait) : (awCtx x a f b).base = x.base := by
  unfold Ctx.base
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, h, q11, q12, q13, q14, q15, q16, q17, q18, q19]

theorem aw_withRef (r : RefOcc) : (awCtx x a f b).withRef r = awCtx (x.withRef r) a f b := by
  unfold Ctx.withRef awCtx
  have h : ({ x with syn := withAwait x.syn a, st := withFor x.st f b } : Ctx).modeWith r =
      x.modeWith r := by
    unfold Ctx.modeWith
    simp only [aw_free]
    rfl
  rw [h]

end Rules

section Extended
variable (y : XCtx) (a f b : Js → Bool)

/-- `awCtx` in the context of the extended model (source.tla.module-script). -/
def awX (y : XCtx) (a f b : Js → Bool) : XCtx := { y with x := awCtx y.x a f b }

theorem aw_stripParens (e : Js) : (awX y a f b).stripParens e = y.stripParens e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    rw [XCtx.stripParens, XCtx.stripParens]
    have : (awX y a f b).x.syn.shape = y.x.syn.shape := rfl
    rw [this]
    split
    · split
      · exact ih _ (by assumption)
      · rfl
    · rfl

theorem r3 : (awX y a f b).checkCustomElementProps = y.checkCustomElementProps := by
  unfold XCtx.checkCustomElementProps
  simp only [awX, awCtx, aw_getRune, aw_scopeEnv]
  rfl
theorem r8 : (awX y a f b).checkBindings = y.checkBindings := by
  unfold XCtx.checkBindings
  have h : ∀ d, (awX y a f b).x.bindTarget d = y.x.bindTarget d := aw_bindTarget y.x a f b
  simp only [h]
  rfl
theorem r9 : (awX y a f b).checkTags = y.checkTags := by
  have h : ∀ e, (awX y a f b).isCallApplyBind e = y.isCallApplyBind e := by
    intro e
    unfold XCtx.isCallApplyBind
    have : (awX y a f b).x.syn = withAwait y.x.syn a := rfl
    simp only [this, aw_bareExpr]
    rfl
  unfold XCtx.checkTags XCtx.renderDiags XCtx.debugDiags
  simp only [aw_stripParens, h]
  rfl
theorem r11 : (awX y a f b).checkRuneUsage = y.checkRuneUsage := by
  unfold XCtx.checkRuneUsage
  simp only [awX, awCtx, aw_storeSubscription]
  rfl
theorem aw_rules : (awX y a f b).rules = y.rules := by
  unfold XCtx.rules
  rw [r3, r8, r9, r11]
  rfl

end Extended

/-- What `check` reports for a context (sec-diagnostic-codes). -/
def checkCtx (x : Ctx) : List Diagnostic :=
  (x.base ++ x.checkClassNames).filter (!x.suppressed ·)

/-- What `checkAll` reports for a context (sec-annex-d-static-codes): the diagnostics of a component
    as a function of its mode, of its parts and of the answers of the oracles. -/
def allCtx (y : XCtx) (filtered : List String) : List XDiagnostic :=
  let ds := (checkCtx y.x).map XDiagnostic.ofBase ++
    y.rules.filter (fun d => !(d.severity == .warning &&
      (y.x.scriptIgnoreCodes d.span).contains d.code.name))
  let ds := if y.isCustomRenderer then ds.filter (fun d => !XCtx.rendererExempt d.code) else ds
  ds.filter (fun d => !(d.severity == .warning && filtered.contains d.code.name))

/-- `checkAll` is `allCtx` of the context of the component (sec-annex-d-static-codes). -/
theorem checkAll_eq (syn : JsSyntax) (st : JsStatic) (jc : JsCodes) (co : OptValue)
    (filtered : List String) (c : Component) : checkAll syn st jc co filtered c =
      allCtx ⟨mkCtx syn st (CheckOptions.ofCompile co) c, jc, co⟩ filtered := rfl

/-- **Only `checkAwait` and the mode read where the `await`s are** (source.tla.module-script,
    source.tla.instance-allowed): two contexts in the same mode that differ only in the answers
    about `await`s have the same diagnostics when `checkAwait` reports the same for them. -/
theorem rules_kept (y : XCtx) (filtered : List String) (a f b : Js → Bool)
    (h : (awCtx y.x a f b).checkAwait = y.x.checkAwait)
    (hr : ∀ r, (awCtx (y.x.withRef r) a f b).checkAwait = (y.x.withRef r).checkAwait) :
    allCtx (awX y a f b) filtered = allCtx y filtered := by
  have h1 : ∀ r, ((awCtx y.x a f b).withRef r).base = (y.x.withRef r).base := fun r =>
    (congrArg Ctx.base (aw_withRef y.x a f b r)).trans (aw_base _ _ _ _ (hr r))
  have h2 : (awCtx y.x a f b).checkClassNames = y.x.checkClassNames :=
    congrArg (fun g => y.x.classRefs.flatMap g)
      (funext fun r => congrArg (fun l => Ctx.classNameDiags l r) (h1 r))
  have h3 : (awCtx y.x a f b).suppressed = y.x.suppressed := by
    funext d; unfold Ctx.suppressed; rw [aw_ignores]
  have hc : checkCtx (awCtx y.x a f b) = checkCtx y.x := by
    unfold checkCtx
    rw [aw_base _ _ _ _ h, h2, h3]
  have hx : (awX y a f b).x = awCtx y.x a f b := rfl
  have hn : (awX y a f b).isCustomRenderer = y.isCustomRenderer := rfl
  unfold allCtx
  simp only [hx, hc, aw_rules, aw_ignores, hn]

/-! ## The oracle of the rewritten trees -/

section Trees
variable {k : Strip}

theorem Whole.inv (hk : Whole k) : Inv k Es.Ctx.root := fun b h => absurd h (hk b)

theorem analyze_kept (hk : Whole k) (roots : List Es) :
    erased (analyze (stripL k roots)) = rest k (analyze roots) :=
  walkList_kept k hk roots .expr Es.Ctx.root

theorem filterMap_kept' {α : Type} (g : Item → Option α) (h1 : ∀ it, g (eraseTrees it) = g it)
    (h2 : ∀ it, keepItem k it = false → g it = none) (hk : Whole k) (roots : List Es) :
    (analyze (stripL k roots)).filterMap g = (analyze roots).filterMap g := by
  have he : ∀ l : List Item, l.filterMap g = (erased l).filterMap g := by
    intro l; unfold erased; rw [List.filterMap_map]; congr 1; funext it; exact (h1 it).symm
  rw [he, analyze_kept hk, he (analyze roots)]
  unfold rest
  rw [List.filterMap_filter]
  congr 1
  funext it
  split
  · rfl
  · rename_i h; exact (h2 it (by simpa using h)).symm

/-- The labels are the same (sec-legacy-reactive-declarations). -/
theorem labels_kept (hk : Whole k) (roots : List Es) (f : Span) :
    fragLabels (analyze (stripL k roots)) f = fragLabels (analyze roots) f :=
  filterMap_kept' _ (fun it => by cases it <;> rfl) (fun it h => by
    cases it <;> first | rfl | (simp [keepItem] at h)) hk roots

/-- No arrow function gets an `await` (bind.early.await). -/
theorem arrows_kept (hk : Whole k) (roots : List Es) {sp : Span}
    (h : sp ∈ arrowAwaits (analyze (stripL k roots))) : sp ∈ arrowAwaits (analyze roots) := by
  have he : ∀ l : List Item, arrowAwaits l = arrowAwaits (erased l) := by
    intro l
    unfold arrowAwaits erased
    rw [List.filterMap_map]; congr 1; funext it; cases it <;> rfl
  rw [he, analyze_kept hk] at h
  rw [he]
  unfold arrowAwaits rest at *
  obtain ⟨it, hi, hs⟩ := List.mem_filterMap.mp h
  exact List.mem_filterMap.mpr ⟨it, (List.mem_filter.mp hi).1, hs⟩

theorem declMap_kept (hk : Whole k) (roots : List Es) {α : Type} (g : Decl → α)
    (hg : ∀ d, g (declKey d) = g d) :
    (decls (analyze (stripL k roots))).map g = (decls (analyze roots)).map g := by
  have : ∀ l : List Decl, l.map g = (l.map declKey).map g := by
    intro l; rw [List.map_map]; congr 1; funext d; exact (hg d).symm
  rw [this, this (decls (analyze roots)), (strip_same k hk.inv roots).decls]

theorem declarations_kept (hk : Whole k) (roots : List Es) (f : Span) :
    fragDeclarations (analyze (stripL k roots)) f = fragDeclarations (analyze roots) f := by
  unfold fragDeclarations
  have key : ∀ l : List Decl, (l.filter (fun d => within f d.sp)).map
      (fun d => (⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩ : JsBinding)) =
      ((l.map declKey).filter (fun d => within f d.sp)).map
        (fun d => (⟨d.name, d.sp, d.form, declDepthIn f d.ctx⟩ : JsBinding)) := by
    intro l; rw [List.filter_map, List.map_map]; rfl
  rw [key, key (decls (analyze roots)), (strip_same k hk.inv roots).decls]

theorem targets_kept (hk : Whole k) (roots : List Es) (f : Span) :
    fragAssignTargets (analyze (stripL k roots)) f = fragAssignTargets (analyze roots) f := by
  unfold fragAssignTargets; rw [(strip_same k hk.inv roots).refs]

theorem scopes_kept (hk : Whole k) (roots : List Es) :
    scopeList (analyze (stripL k roots)) = scopeList (analyze roots) := by
  have key : ∀ l, scopeList l = ((decls l).map Decl.scope).foldl
      (fun acc s => if acc.contains s then acc else acc ++ [s]) [] := by
    intro l; unfold scopeList; rw [List.foldl_map]
  rw [key, key (analyze roots), declMap_kept hk roots Decl.scope (fun _ => rfl)]

/-- The group after the rewriting. -/
def stripGroup (k : Strip) (p : PlacedGroup → Bool) (g : PlacedGroup) : PlacedGroup :=
  if p g then { g with roots := stripL k g.roots } else g

/-- The syntax oracle of the rewritten trees differs in the answers about `await`s only
    (source.tla.module-script). -/
theorem uSyn_strip (hk : Whole k) (p : PlacedGroup → Bool) (gs : List PlacedGroup) (t : SyntaxTable) :
    uSyn (stripGroups k p gs) t =
      withAwait (uSyn gs t) (uSyn (stripGroups k p gs) t).topLevelAwait := by
  have hr := (strip_names k hk.inv p gs t { bound := [], sites := [] }).1
  have hd : (uSyn (stripGroups k p gs) t).declarations = (uSyn gs t).declarations := by
    funext f
    unfold uSyn SyntaxTable.toJsSyntax
    simp only [derived_fragment?]
    cases t.fragment? f with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.elim, derivedEntry, groupAt_strip]
      cases groupAt gs e.span with
      | none => rfl
      | some g =>
        simp only [Option.map_some, fragmentEntry]
        split
        · exact declarations_kept hk g.roots _
        · rfl
  have ht : (uSyn (stripGroups k p gs) t).topLevel = (uSyn gs t).topLevel := by
    funext f
    unfold uSyn SyntaxTable.toJsSyntax
    simp only [derived_fragment?]
    cases t.fragment? f with
    | none => rfl
    | some e =>
      simp only [Option.map_some, Option.elim, derivedEntry]
      split <;> split <;> rfl
  have hs : (uSyn (stripGroups k p gs) t).shape = (uSyn gs t).shape := by
    rw [uSyn_shape, uSyn_shape]
  have he : (uSyn (stripGroups k p gs) t).external = (uSyn gs t).external := rfl
  generalize uSyn (stripGroups k p gs) t = A at *
  generalize uSyn gs t = B at *
  cases A; cases B
  simp only at hr hd ht hs he
  subst hr hd ht hs he
  rfl

/-- The static oracle of the rewritten trees differs in the answers about `await`s only
    (source.tla.module-script). -/
theorem uSt_strip (hk : Whole k) (p : PlacedGroup → Bool) (gs : List PlacedGroup) (t : SyntaxTable)
    (s : StaticTable) : uSt (stripGroups k p gs) t s =
      withFor (uSt gs t s) (uSt (stripGroups k p gs) t s).forAwait
        (uSt (stripGroups k p gs) t s).arrowBodyAwait := by
  have hg : ∀ {α : Type} (F : List Item → α),
      (∀ roots, F (analyze (stripL k roots)) = F (analyze roots)) → ∀ g : PlacedGroup,
      F (analyze (if p g = true then { g with roots := stripL k g.roots } else g).roots) =
        F (analyze g.roots) := by
    intro α F hF g; split
    · exact hF _
    · rfl
  have h : deriveStatic (analysed (toGroups (stripGroups k p gs))) t s =
      { deriveStatic (analysed (toGroups gs)) t s with
        forAwaits := (deriveStatic (analysed (toGroups (stripGroups k p gs))) t s).forAwaits
        arrowAwaits := (deriveStatic (analysed (toGroups (stripGroups k p gs))) t s).arrowAwaits } := by
    unfold deriveStatic
    simp only [groupFor_eq, groupAt_strip, Option.isSome_map, Option.map_map]
    have hG : analysed (toGroups gs) = gs.map (fun g => (⟨g.roots, g.span⟩, analyze g.roots)) := by
      unfold analysed toGroups; rw [List.map_map]; rfl
    have hG' : analysed (toGroups (stripGroups k p gs)) = gs.map (fun g =>
        (⟨(if p g = true then { g with roots := stripL k g.roots } else g).roots,
          (if p g = true then { g with roots := stripL k g.roots } else g).span⟩,
          analyze (if p g = true then { g with roots := stripL k g.roots } else g).roots)) := by
      unfold analysed toGroups stripGroups; rw [List.map_map, List.map_map]; rfl
    rw [hG, hG']
    simp only [List.zipIdx_map, List.flatMap_map, List.map_map]
    have h1 : ∀ g : PlacedGroup, _ := hg scopeList (scopes_kept hk)
    have h2 : ∀ (x : ScopeId) (g : PlacedGroup), _ := fun x => hg (fun l => scopeNumber l x)
      (fun roots => by unfold scopeNumber; rw [scopes_kept hk roots])
    have h3 : ∀ (n : Nat) (g : PlacedGroup), _ := fun n => hg (fun l => (decls l).map (fun d =>
        ScopeEntry.mk d.sp (n + scopeNumber l d.scope)))
      (fun roots => by
        have : ∀ x, scopeNumber (analyze (stripL k roots)) x = scopeNumber (analyze roots) x := by
          intro x; unfold scopeNumber; rw [scopes_kept hk roots]
        simp only [this]
        exact declMap_kept hk roots _ (fun _ => rfl))
    have h4 : ∀ (f : Span) (g : PlacedGroup), _ := fun f => hg (fun l => fragClassNames l f)
      (fun roots => (strip_same k hk.inv roots).classNames f)
    have h5 : ∀ (f : Span) (g : PlacedGroup), _ := fun f => hg (fun l => fragAssignTargets l f)
      (fun roots => targets_kept hk roots f)
    have h6 : ∀ (f : Span) (g : PlacedGroup), _ := fun f => hg (fun l => fragLabels l f)
      (fun roots => labels_kept hk roots f)
    have h7 : ∀ g : PlacedGroup, _ := hg classSites
      (fun roots => sites_same (strip_same k hk.inv roots))
    simp only [Function.comp_def, Prod.map, h1, h3, h4, h5, h6, h7, id]
  unfold uSt
  rw [h]
  rfl

end Trees

/-! ## Accepted `await`s (source.tla.module-script, source.tla.instance-allowed) -/

/-- No syntax tree at the place `pl` describes one of the fragments `fs`: they are at different
    places of the source text (sec-component-structure). Decidable; the command of this package
    evaluates it. -/
def Apart (gs : List PlacedGroup) (pl : Es.Place) (fs : List Js) : Prop :=
  ∀ f ∈ fs, (groupAt gs f.span).all (fun g => g.place != pl) = true

instance (gs : List PlacedGroup) (pl : Es.Place) (fs : List Js) : Decidable (Apart gs pl fs) := by
  unfold Apart; infer_instance

/-- The operands of the function bindings (sec-bind-directive-syntax). -/
def bindOperands (x : Ctx) : List Js :=
  x.binds.flatMap (fun b => ((b.d.value.bind (·.singleExpression?)).elim [] (fun e =>
    match x.syn.shape (eraseTs x.syn e) with
    | .sequence ops => ops.map x.arrowOperand
    | _ => [])))

/-- No arrow function of the syntax trees at the place `pl` is an operand of a function binding
    (sec-bind-directive-syntax): the operands are in the template. Decidable; the command of this
    package evaluates it. -/
def OperandsApart (gs : List PlacedGroup) (pl : Es.Place) (x : Ctx) : Prop :=
  ∀ g ∈ gs, g.place = pl → ∀ sp ∈ arrowAwaits (analyze g.roots), ∀ o ∈ bindOperands x, o.span ≠ sp

instance (gs : List PlacedGroup) (pl : Es.Place) (x : Ctx) : Decidable (OperandsApart gs pl x) := by
  unfold OperandsApart; infer_instance

/-- The trees of the scripts at `pl` with the `await`s that `k` names removed
    (source.tla.module-script). -/
def without (k : Strip) (pl : Es.Place) (gs : List PlacedGroup) : List PlacedGroup :=
  stripGroups k (fun g => g.place == pl) gs

section Answers
variable {k : Strip} {pl : Es.Place} {gs : List PlacedGroup} {t : SyntaxTable} {s : StaticTable}

theorem apart_at {fs : List Js} (h : Apart gs pl fs) {f : Js} (hf : f ∈ fs) {g : PlacedGroup}
    (hg : groupAt gs f.span = some g) : (g.place == pl) = false := by
  have := h f hf
  rw [hg] at this
  simp only [Option.all_some, bne, Bool.not_eq_true'] at this
  exact this

/-- The answers about `await` expressions of the fragments of other places are the same. -/
theorem without_await {fs : List Js} (h : Apart gs pl fs) {f : Js} (hf : f ∈ fs) :
    (uSyn (without k pl gs) t).topLevelAwait f = (uSyn gs t).topLevelAwait f :=
  strip_await k _ gs t f (fun g hg hp => by rw [apart_at h hf hg] at hp; cases hp)

/-- The answers about `for await` statements of the fragments of other places are the same. -/
theorem without_for {fs : List Js} (h : Apart gs pl fs) {f : Js} (hf : f ∈ fs) :
    (uSt (without k pl gs) t s).forAwait f = (uSt gs t s).forAwait f := by
  rw [uSt_forAwait, uSt_forAwait]
  unfold forTable without
  simp only [List.any_append, groupAt_strip, Option.isSome_map, List.any_filterMap]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  refine exists_congr fun e => and_congr_right fun _ => ?_
  by_cases hs : e.span = f.span
  · rw [hs]
    cases hg : groupAt gs f.span with
    | none => simp
    | some g => simp [apart_at h hf hg]
  · have hn : (e.span == f.span) = false := by
      cases hq : (e.span == f.span) with
      | false => rfl
      | true => exact absurd (span_eq_of_beq hq) hs
    cases groupAt gs e.span with
    | none => simp
    | some g => 
      simp only [Option.map_some, Option.bind_some]
      generalize fragAwait (analyze g.roots) e.span true = b1
      generalize fragAwait (analyze _) e.span true = b2
      cases b1 <;> cases b2 <;> simp [hn]

/-- The answers about the operands of the function bindings are the same. -/
theorem without_arrow (hk : Whole k) {x : Ctx} (h : OperandsApart gs pl x) {o : Js}
    (ho : o ∈ bindOperands x) :
    (uSt (without k pl gs) t s).arrowBodyAwait o = (uSt gs t s).arrowBodyAwait o := by
  have key : ∀ gs' : List PlacedGroup, (uSt gs' t s).arrowBodyAwait o =
      ((s.arrowAwaits.filter (fun e => !(groupAt gs' e.span).isSome)).any
        (fun e => e.kind == o.kind && e.span == o.span) ||
      (gs'.flatMap (fun g => arrowAwaits (analyze g.roots))).any
        (fun sp => JsKind.expression == o.kind && sp == o.span)) := by
    intro gs'
    unfold uSt StaticTable.toJsStatic deriveStatic
    simp only [groupFor_eq, Option.isSome_map, List.any_append, List.any_map]
    congr 1
    unfold analysed toGroups
    simp only [List.map_map, List.flatMap_map]
    rfl
  rw [key, key]
  unfold without
  simp only [groupAt_strip, Option.isSome_map]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  unfold stripGroups
  simp only [List.flatMap_map, List.mem_flatMap]
  refine exists_congr fun sp => and_congr_left fun hb => exists_congr fun g => and_congr_right fun hg => ?_
  rw [Bool.and_eq_true] at hb
  have hsp := span_eq_of_beq hb.2
  split
  · rename_i hp
    have hn := h g hg (by cases hq : g.place <;> cases pl <;> first | rfl | (rw [hq] at hp; cases hp))
    exact ⟨fun hm => absurd hsp.symm (hn sp (arrows_kept hk _ hm) o ho),
      fun hm => absurd hsp.symm (hn sp hm o ho)⟩
  · exact Iff.rfl

end Answers

theorem filterMap_ext' {α β : Type} {g h : α → Option β} : ∀ {l : List α}, (∀ a ∈ l, g a = h a) →
    l.filterMap g = l.filterMap h
  | [], _ => rfl
  | a :: l, H => by
    simp only [List.filterMap_cons, H a List.mem_cons_self,
      filterMap_ext' (l := l) (fun b hb => H b (List.mem_cons_of_mem _ hb))]

/-- The span of a statement of the instance script with an `await` (source.tla.instance-experimental). -/
def instSpan (x : Ctx) (it : TopLevelItem) : Option Span :=
  if x.syn.topLevelAwait (fragOccs.itemCode it) || x.st.forAwait (fragOccs.itemCode it) then
    some (fragOccs.itemCode it).span else none

/-- Whether a fragment is a template expression with an `await` (async.enable.required-template). -/
def tmplAwait (x : Ctx) (f : FragOcc) : Bool :=
  f.place == .template && f.role != .pattern && x.syn.topLevelAwait f.js

/-- The span of a function binding with an `await` in an operand (bind.early.await). -/
def bindSpan (x : Ctx) (d : Ctx.BindOcc) : Option Span :=
  (d.d.value.bind (·.singleExpression?)).bind (fun e =>
    match x.syn.shape (eraseTs x.syn e) with
    | .sequence ops =>
      if ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) then some e.span else none
    | _ => none)

/-- `checkAwait`, with names for its parts (sec-async-enabling-early-errors). -/
theorem checkAwait_eq (x : Ctx) : x.checkAwait =
    if !x.opts.experimentalAsync then
      (x.instItems.filterMap (instSpan x) ++ (x.frags.filter (tmplAwait x)).map (·.js.span) ++
        x.binds.filterMap (bindSpan x)).map (diag .experimental_async)
    else
      (if x.mode == .legacy then
        (x.instItems.filterMap (instSpan x) ++ (x.frags.filter (tmplAwait x)).map (·.js.span) ++
          x.binds.filterMap (bindSpan x)).take 1 |>.map (diag .legacy_await_invalid) else []) ++
      (x.frags.filter (tmplAwait x)).filterMap (fun f => match f.role with
        | .directive .use _ | .directive .transition _ | .directive .in_ _ | .directive .out _
        | .directive .animate _ | .directive .bind _ | .attach =>
          some (diag .illegal_await_expression f.js.span)
        | _ => none) ++
      (x.binds.filterMap (bindSpan x)).map (diag .illegal_await_expression) := rfl

/-- `checkAwait` from the answers that it reads (sec-async-enabling-early-errors): the same when the
    answers for the template and for the function bindings are, and the ones for the instance
    script are or do not count. -/
theorem checkAwait_kept (x : Ctx) (a f b : Js → Bool)
    (hi : (∀ it ∈ x.instItems, a (fragOccs.itemCode it) = x.syn.topLevelAwait (fragOccs.itemCode it) ∧
        f (fragOccs.itemCode it) = x.st.forAwait (fragOccs.itemCode it)) ∨
      (x.opts.experimentalAsync = true ∧ x.mode = .runes))
    (ht : ∀ o ∈ x.frags, o.place = .template → a o.js = x.syn.topLevelAwait o.js)
    (hb : ∀ o ∈ bindOperands x, b o = x.st.arrowBodyAwait o) :
    (awCtx x a f b).checkAwait = x.checkAwait := by
  have h1 : x.frags.filter (tmplAwait (awCtx x a f b)) = x.frags.filter (tmplAwait x) := by
    refine List.filter_congr fun o ho => ?_
    show (o.place == SvelteStatic.Place.template && o.role != .pattern && a o.js) =
      (o.place == SvelteStatic.Place.template && o.role != .pattern && x.syn.topLevelAwait o.js)
    cases hp : (o.place == SvelteStatic.Place.template) with
    | false => rfl
    | true => exact congrArg _ (ht o ho (by simpa using hp))
  have h2 : x.binds.filterMap (bindSpan (awCtx x a f b)) = x.binds.filterMap (bindSpan x) := by
    refine filterMap_ext' fun d hd => ?_
    have he : ∀ e, eraseTs (awCtx x a f b).syn e = eraseTs x.syn e := aw_eraseTs x.syn a
    have hs : (awCtx x a f b).syn.shape = x.syn.shape := rfl
    unfold bindSpan
    simp only [he, hs, aw_arrowOperand]
    cases hv : d.d.value.bind (·.singleExpression?) with
    | none => rfl
    | some e =>
      simp only [Option.bind_some]
      split
      · rename_i ops hsh
        have : ops.any (fun o => (awCtx x a f b).st.arrowBodyAwait (x.arrowOperand o)) =
            ops.any (fun o => x.st.arrowBodyAwait (x.arrowOperand o)) := by
          rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
          refine exists_congr fun o => and_congr_right fun ho => ?_
          have := hb (x.arrowOperand o) (List.mem_flatMap.mpr ⟨d, hd, by
            rw [hv]; simp only [Option.elim, hsh]; exact List.mem_map_of_mem ho⟩)
          exact iff_of_eq (congrArg (· = true) this)
        rw [this]
      · rfl
  have e1 : (awCtx x a f b).frags = x.frags := rfl
  have e2 : (awCtx x a f b).binds = x.binds := rfl
  have e3 : (awCtx x a f b).instItems = x.instItems := rfl
  have e4 : (awCtx x a f b).opts = x.opts := rfl
  have e5 : (awCtx x a f b).mode = x.mode := rfl
  rw [checkAwait_eq, checkAwait_eq, e1, e2, e3, e4, e5, h1, h2]
  rcases hi with hi | ⟨ha, hm⟩
  · have h3 : x.instItems.filterMap (instSpan (awCtx x a f b)) = x.instItems.filterMap (instSpan x) := by
      refine filterMap_ext' fun it hit => ?_
      show (if (a (fragOccs.itemCode it) || f (fragOccs.itemCode it)) = true then _ else _) = _
      rw [(hi it hit).1, (hi it hit).2]
      rfl
    rw [h3]
  · rw [ha, hm]
    rfl

/-- The context of the component with the syntax trees `gs`, in the mode `m`
    (sec-determinecomponentmode). -/
def ctxIn (m : SvelteStatic.Mode) (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable)
    (jc : JsCodes) (co : OptValue) (c : Component) : XCtx :=
  ⟨{ mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c with mode := m }, jc, co⟩

/-- The check of a component is that of its context in its mode. -/
theorem checkAll_ctxIn (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (jc : JsCodes)
    (co : OptValue) (filtered : List String) (c : Component) :
    checkAll (uSyn gs t) (uSt gs t s) jc co filtered c = allCtx (ctxIn
      (determineMode (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c) gs t s jc co c) filtered :=
  rfl

/-- The context of the rewritten trees is the context with other answers about `await`s. -/
theorem ctxIn_without {k : Strip} (hk : Whole k) (pl : Es.Place) (m : SvelteStatic.Mode)
    (gs : List PlacedGroup) (t : SyntaxTable) (s : StaticTable) (jc : JsCodes) (co : OptValue)
    (c : Component) : ctxIn m (without k pl gs) t s jc co c =
      awX (ctxIn m gs t s jc co c) (uSyn (without k pl gs) t).topLevelAwait
        (uSt (without k pl gs) t s).forAwait (uSt (without k pl gs) t s).arrowBodyAwait := by
  have h1 := uSyn_strip hk (fun g => g.place == pl) gs t
  have h2 := uSt_strip hk (fun g => g.place == pl) gs t s
  change uSyn (without k pl gs) t = _ at h1
  change uSt (without k pl gs) t s = _ at h2
  have key : ∀ (A : JsSyntax) (B : JsStatic), A = withAwait (uSyn gs t) A.topLevelAwait →
      B = withFor (uSt gs t s) B.forAwait B.arrowBodyAwait →
      (⟨{ mkCtx A B (CheckOptions.ofCompile co) c with mode := m }, jc, co⟩ : XCtx) =
        awX (ctxIn m gs t s jc co c) A.topLevelAwait B.forAwait B.arrowBodyAwait := by
    intro A B hA hB
    generalize A.topLevelAwait = a at *
    generalize B.forAwait = f at *
    generalize B.arrowBodyAwait = b at *
    subst hA hB
    unfold ctxIn awX awCtx mkCtx
    dsimp only
    rw [aw_frags, aw_refs, aw_visits, aw_classRefs]
  exact key _ _ h1 h2

/-- The mode does not depend on the `await`s of a script whose trees are apart from the instance
    script and the template (source.tla.module-script). -/
theorem mode_without {k : Strip} (hk : Whole k) (pl : Es.Place) (gs : List PlacedGroup)
    (t : SyntaxTable) (s : StaticTable) (o : CheckOptions) (c : Component)
    (h : Apart gs pl (awaitFragments (uSt gs t s) c)) :
    determineMode (uSyn (without k pl gs) t) (uSt (without k pl gs) t s) o c =
      determineMode (uSyn gs t) (uSt gs t s) o c := by
  have hf : fragOccs (uSt (without k pl gs) t s) c = fragOccs (uSt gs t s) c := by
    rw [show uSt (without k pl gs) t s = _ from uSt_strip hk _ gs t s, aw_frags]
  have h3 : hasTopLevelAwait (uSyn (without k pl gs) t) (uSt (without k pl gs) t s) c =
      hasTopLevelAwait (uSyn gs t) (uSt gs t s) c := by
    unfold hasTopLevelAwait
    rw [hf]
    congr 1
    · cases hs : instanceScript c with
      | none => rfl
      | some sc => exact without_await h (List.mem_append_left _ (by simp [hs]))
    · rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun o => and_congr_right fun ho => ?_
      cases hp : (o.place == SvelteStatic.Place.template) with
      | false => simp
      | true =>
        rw [without_await h (List.mem_append_right _ (List.mem_map.mpr
          ⟨o, List.mem_filter.mpr ⟨ho, hp⟩, rfl⟩))]
  unfold determineMode
  rw [h3, show uSyn (without k pl gs) t = _ from uSyn_strip hk _ gs t,
    show uSt (without k pl gs) t s = _ from uSt_strip hk _ gs t s, aw_refs]
  simp only [aw_free]
  rfl

/-- **`await` in the module script is accepted** (source.tla.module-script, source.tla.for-await): the
    check gives the same diagnostics, with any code, when every `await` expression (`k = .all`) or
    every `for await` statement (`k = .forAwait`) of the module script is removed, in either mode and
    for every value of `experimental.async`. The hypotheses say that the trees of the module
    script are not those of a fragment of the instance script or of the template. -/
theorem module_script_accepted {k : Strip} (hk : Whole k) (gs : List PlacedGroup) (t : SyntaxTable)
    (s : StaticTable) (jc : JsCodes) (co : OptValue) (filtered : List String) (c : Component)
    (h1 : Apart gs .moduleScript (awaitFragments (uSt gs t s) c))
    (h2 : Apart gs .moduleScript ((itemsOf (instanceScript c)).map fragOccs.itemCode))
    (h3 : OperandsApart gs .moduleScript
      (mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c)) :
    checkAll (uSyn (without k .moduleScript gs) t) (uSt (without k .moduleScript gs) t s) jc co
      filtered c = checkAll (uSyn gs t) (uSt gs t s) jc co filtered c := by
  rw [checkAll_ctxIn, checkAll_ctxIn, mode_without hk _ gs t s _ c h1, ctxIn_without hk]
  have key : ∀ x : Ctx, x.syn = uSyn gs t → x.st = uSt gs t s → x.c = c →
      x.frags = fragOccs (uSt gs t s) c →
      bindOperands x = bindOperands (mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c) →
      (awCtx x (uSyn (without k .moduleScript gs) t).topLevelAwait
        (uSt (without k .moduleScript gs) t s).forAwait
        (uSt (without k .moduleScript gs) t s).arrowBodyAwait).checkAwait = x.checkAwait := by
    intro x e1 e2 e3 e4 e5
    refine checkAwait_kept x _ _ _ (.inl fun it hit => ?_) (fun o ho hp => ?_) (fun o ho => ?_)
    · have hm : fragOccs.itemCode it ∈ (itemsOf (instanceScript c)).map fragOccs.itemCode := by
        unfold Ctx.instItems at hit; rw [e3] at hit; exact List.mem_map_of_mem hit
      rw [e1, e2]
      exact ⟨without_await h2 hm, without_for h2 hm⟩
    · rw [e4] at ho
      rw [e1]
      exact without_await h1 (List.mem_append_right _ (List.mem_map.mpr
        ⟨o, List.mem_filter.mpr ⟨ho, by rw [hp]; rfl⟩, rfl⟩))
    · rw [e5] at ho
      rw [e2]
      exact without_arrow hk h3 ho
  exact rules_kept _ _ _ _ _ (key _ rfl rfl rfl rfl rfl) (fun r => key _ rfl rfl rfl rfl rfl)

/-- **`await` in the instance script is accepted** (source.tla.instance-allowed, source.tla.for-await):
    for a component in runes mode, with `experimental.async`, the check gives the diagnostics, with
    any code, that its rules give in runes mode for the component in which every `await` expression
    (`k = .all`) or every `for await` statement (`k = .forAwait`) of the instance script is removed. The
    mode is a parameter of the right-hand side because the removed `await` can be what selects
    runes mode (mode.await-instance). -/
theorem instance_script_accepted {k : Strip} (hk : Whole k) (gs : List PlacedGroup) (t : SyntaxTable)
    (s : StaticTable) (jc : JsCodes) (co : OptValue) (filtered : List String) (c : Component)
    (ha : (CheckOptions.ofCompile co).experimentalAsync = true)
    (hm : determineMode (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c = .runes)
    (h1 : Apart gs .instanceScript
      (((fragOccs (uSt gs t s) c).filter (·.place == .template)).map (·.js)))
    (h3 : OperandsApart gs .instanceScript
      (mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c)) :
    allCtx (ctxIn .runes (without k .instanceScript gs) t s jc co c) filtered =
      checkAll (uSyn gs t) (uSt gs t s) jc co filtered c := by
  rw [checkAll_ctxIn, hm, ctxIn_without hk]
  have key : ∀ x : Ctx, x.syn = uSyn gs t → x.st = uSt gs t s →
      x.opts = CheckOptions.ofCompile co → x.mode = .runes →
      x.frags = fragOccs (uSt gs t s) c →
      bindOperands x = bindOperands (mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c) →
      (awCtx x (uSyn (without k .instanceScript gs) t).topLevelAwait
        (uSt (without k .instanceScript gs) t s).forAwait
        (uSt (without k .instanceScript gs) t s).arrowBodyAwait).checkAwait = x.checkAwait := by
    intro x e1 e2 e3 em e4 e5
    refine checkAwait_kept x _ _ _ (.inr ⟨by rw [e3]; exact ha, em⟩) (fun o ho hp => ?_)
      (fun o ho => ?_)
    · rw [e4] at ho
      rw [e1]
      exact without_await h1 (List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by rw [hp]; rfl⟩, rfl⟩)
    · rw [e5] at ho
      rw [e2]
      exact without_arrow hk h3 ho
  have hr : ∀ r, ((ctxIn .runes gs t s jc co c).x.withRef r).mode = .runes := by
    intro r
    have := withRef_runes hm r
    have he : ctxIn .runes gs t s jc co c =
        ⟨mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c, jc, co⟩ := by
      unfold ctxIn mkCtx; rw [hm]
    rw [he]
    unfold Ctx.runes at this
    cases hx : ((mkCtx (uSyn gs t) (uSt gs t s) (CheckOptions.ofCompile co) c).withRef r).mode with
    | runes => rfl
    | legacy => rw [hx] at this; cases this
  exact rules_kept _ _ _ _ _ (key _ rfl rfl rfl rfl rfl rfl)
    (fun r => key _ rfl rfl rfl (hr r) rfl rfl)

end SvelteStatic.Pkg01SourceText02
