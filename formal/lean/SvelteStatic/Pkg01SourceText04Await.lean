/-
  Annex D.5 (SvelteStatic), package 01-source-text-04: `await` at the top level of a Svelte module
  (source.module.top-level-await) is no reason to reject the module.

  `strip` (Pkg01SourceText01Strip.lean) rewrites every `await e` of a tree to an ordinary node with
  the operand `e`, or every `for await` statement to a `for`-`of` statement. This module proves that
  the check of a module gives the same diagnostics for the rewritten module:

  * `walk_strips`: the scope analysis records the same items in the same contexts, without the
    `await`s, and the trees that the items hold are the rewritten ones;
  * `sw_strips`: the sites of the runes are the same;
  * `moduleDiags_strip`, `moduleRuneDiags_strip`, `scopeDiags_strip`, `traceGen_strip`,
    `creation_strip`, `const_strip`: so are the diagnostics of every rule of a module but one;
  * `derivedAwait_strip`: the rule of `$derived` with an `await` in its argument
    (async.enable.required-derived) reports nothing new.

  See spec/93-annex-d-formal/05-static.md (sec-annex-d-static-modules).
-/
import SvelteStatic.Pkg01SourceText03Module
import SvelteStatic.Pkg01SourceText02Kept

namespace SvelteStatic.Pkg01SourceText04

open SvelteCore SvelteStatic SvelteStatic.Es SvelteStatic.Unified
open SvelteStatic.Pkg01SourceText01 (Strip strip stripL stripMode stripL_eq declKey tracked_strip
  trackedCtx_strip classExpr_strip bindable_strip propsInit_strip walkDecls_other)
open SvelteStatic.Pkg01SourceText02 (Whole keepItem)

/-! ## The scope analysis of the rewritten tree -/

/-- An item with its syntax trees rewritten (source.module.top-level-await): the initializer of a
    declaration and the members of a class. -/
def stripItem (k : Strip) : Item → Item
  | .decl n sp f c i => .decl n sp f c (stripL k i)
  | .classNode d ms sp c => .classNode d (stripL k ms) sp c
  | it => it

/-- The items without the `await`s that the rewriting removes, with their trees rewritten
    (source.module.top-level-await). -/
def keptI (k : Strip) (l : List Item) : List Item := (l.filter (keepItem k)).map (stripItem k)

theorem kept_append (k : Strip) (a b : List Item) : keptI k (a ++ b) = keptI k a ++ keptI k b := by
  simp [keptI]
theorem kept_nil (k : Strip) : keptI k [] = [] := rfl

theorem awaitItems_rest (k : Strip) (sp : Span) (c : Es.Ctx) :
    (if k.drops then [] else awaitItems sp c) = keptI k (awaitItems sp c) := by
  unfold awaitItems keptI
  cases h : k.drops <;> cases c.fns with
  | nil => simp [stripItem, keepItem, h]
  | cons f fs => cases hf : (f.arrow && !c.derivedArg) <;> simp [stripItem, keepItem, h, hf]

mutual

/-- **The analysis of the rewritten tree** (source.tla.module-script, source.tla.instance-allowed):
    the same items in the same contexts, in the same order, except the `await`s that the rewriting
    removes. -/
theorem walk_strips (k : Strip) (hk : Whole k) : ∀ (e : Es) (m : Es.Mode) (c : Es.Ctx),
    (walk (stripMode k m) c (strip k e)) = keptI k (walk m c e)
  | .ident n sp, m, c => by cases m <;> rfl
  | .leaf .., m, c => by cases m <;> rfl
  | .lit .., m, c => by cases m <;> rfl
  | .importDecl s specs im sp, m, c => by
    have h : ∀ l : List (Ident × Bool), (l.map (fun (i, t) =>
        Item.decl i.name i.span (if t then .typeImport else .import_) c [])) =
        keptI k (l.map (fun (i, t) =>
          Item.decl i.name i.span (if t then .typeImport else .import_) c [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        have h1 := kept_append k [Item.decl a.1.name a.1.span (if a.2 then .typeImport else .import_) c []]
          (l.map (fun (i, t) => Item.decl i.name i.span (if t then .typeImport else .import_) c []))
        rw [← ih] at h1
        exact h1.symm
    cases m <;> simp only [strip, stripMode, walk, kept_nil] <;> exact h specs
  | .node t ks sp, m, c => by
    have h1 := walkList_strips k hk ks .expr c
    cases m <;> simp only [strip, stripMode, walk, kept_nil] <;> exact h1
  | .call f args o sp, m, c => by
    have h1 := walk_strips k hk f .expr c
    have h2 := walkList_strips k hk args .expr
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      tracked_strip, trackedCtx_strip, h1, h2]
  | .new f args sp, m, c => by
    have h1 := walk_strips k hk f .expr c
    have h2 := walkList_strips k hk args .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      classExpr_strip, h1, h2] <;> split <;> rfl
  | .member o p key sp, m, c => by
    have h1 := fun m => walk_strips k hk o m c
    have h2 := walkList_strips k hk p .expr c
    have h3 := h1 (.memberRoot false false)
    have h4 := h1 (.memberRoot true false)
    have h5 := h1 (.memberRoot true true)
    simp only [stripMode] at h2 h3 h4 h5
    cases m
    case memberRoot mu ur =>
      have h6 := h1 (.memberRoot mu ur)
      simp only [stripMode] at h6
      simp only [strip, stripMode, walk, kept_append, h2, h6]
    all_goals simp only [strip, stripMode, walk, kept_nil, kept_append, h2,
      h3, h4, h5]
  | .assign op t v sp, m, c => by
    have h1 := walk_strips k hk t (.assign .assign false false) c
    have h2 := walk_strips k hk t .compound c
    have h3 := walk_strips k hk v .expr c
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h3] <;> split <;> simp only [h1, h2]
  | .update t sp, m, c => by
    have h1 := walk_strips k hk t .updateOp c
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, kept_nil, h1]
  | .await a sp, m, c => by
    have h1 := walk_strips k hk a .expr c
    have h2 := awaitItems_rest k sp c
    simp only [stripMode] at h1
    cases hd : k.drops <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h2 <;>
      cases m <;> simp only [strip, hd, Bool.false_eq_true, ↓reduceIte, stripMode, walk, walkList,
        kept_nil, List.append_nil, kept_append, h1, ← h2, List.nil_append]
  | .func fk name ps body eb sp, m, c => by
    have h1 := walkList_strips k hk ps (.decl .parameter []) (fnParamsCtx c fk name sp)
    have h2 := walkList_strips k hk body .expr (fnBodyCtx c fk name sp eb)
    have hn : ∀ l : List Ident, keptI k (fnNameItems c fk l sp) = fnNameItems c fk l sp := by
      intro l
      unfold fnNameItems
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, kept_append, ih]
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
      simp only [kept_append, h1, h2, hn]
  | .cls d name sup ms sp, m, c => by
    have h1 := fun c => walkList_strips k hk sup .expr c
    have h2 := fun c => walkList_strips k hk ms .expr c
    simp only [stripMode] at h1 h2
    have h3 : ∀ l : List Ident, keptI k (l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []])) =
        l.flatMap (fun i =>
        if d = true then [Item.decl i.name i.span .class_ c []]
        else [Item.classExpr i.name i.span c,
          Item.decl i.name i.span .className (c.push ⟨sp, .classScope⟩) []]) := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.flatMap_cons, kept_append, ih]
        congr 1
        split <;> rfl
    have h4 : [Item.classNode d (stripL k ms) sp c] = keptI k [Item.classNode d ms sp c] := rfl
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2, h3, h4]
  | .field st key ke v sp, m, c => by
    have h1 := walkList_strips k hk ke .expr c
    have h2 := walkList_strips k hk v .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .method mk st key ke f sp, m, c => by
    have h1 := walkList_strips k hk ke .expr c
    have h2 := walk_strips k hk f .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .staticBlock body sp, m, c => by
    have h2 := walkList_strips k hk body .expr (c.enter ⟨sp, .staticBlock⟩ false)
    have hk' : k.enter = k := hk.enter
    simp only [stripMode] at h2
    cases m <;> simp only [strip, stripMode, hk', walk, kept_nil, h2]
  | .objectPat ps sp, m, c => by
    have h1 := fun m => walkList_strips k hk ps m c
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .arrayPat ps sp, m, c => by
    have h1 := fun m => walkList_strips k hk ps m c
    cases m <;> simp only [strip, stripMode, walk, Mode.base] <;> first
      | exact h1 (.decl _ _)
      | exact h1 (.assign _ _ _)
  | .property ke v sp, m, c => by
    have h1 := walkList_strips k hk ke .expr c
    have h2 := walk_strips k hk v m.base c
    simp only [stripMode] at h1
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, kept_append, h1, hb, h2]
  | .defaultVal t v sp, m, c => by
    cases m
    case decl f i =>
      have h1 := walk_strips k hk t (.decl f i) { c with bindable := isBindableCall v }
      have h2 := walk_strips k hk v .expr { c with propsDefault := c.propsDefault || isPropsInit i }
      simp only [stripMode] at h1 h2
      simp only [strip, stripMode, walk, kept_append, bindable_strip, propsInit_strip,
        h1, h2]
    all_goals
      have h1 := fun m => walk_strips k hk t m c
      have h2 := walk_strips k hk v .expr c
      simp only [stripMode] at h2
      simp only [strip, stripMode, walk, Mode.base, kept_append, h2]
      congr 1
      first
      | exact h1 .expr
      | exact h1 (.assign _ _ _)
  | .rest a sp, m, c => by
    have h2 := walk_strips k hk a m.base c
    have hb : (stripMode k m).base = stripMode k m.base := by cases m <;> rfl
    simp only [strip, walk, hb, h2]
  | .varDecl vk ds sp, m, c => by
    have h1 := walkDecls_strips k hk ds vk c
    cases m <;> simp only [strip, stripMode, walk, kept_nil, h1]
  | .declarator t i sp, m, c => by
    have h1 := walk_strips k hk t (.decl .let_ i) c
    have h2 := walkList_strips k hk i .expr c
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .block body sp, m, c => by
    have h1 := walkList_strips k hk body .expr (c.push ⟨sp, .block⟩)
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, kept_nil, h1]
  | .forStmt head body sp, m, c => by
    have h1 := walkList_strips k hk head .expr (c.push ⟨sp, .forScope⟩)
    have h2 := walk_strips k hk body .expr (c.push ⟨sp, .forScope⟩)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .forInOf a l r body sp, m, c => by
    have h1 := walk_strips k hk l (.assign .assign true false) (c.push ⟨sp, .forScope⟩)
    have h2 := walk_strips k hk r .expr (c.push ⟨sp, .forScope⟩)
    have h3 := walk_strips k hk body .expr (c.push ⟨sp, .forScope⟩)
    have h4 : (if (a && !decide (k = .forAwait)) = true then [Item.await sp c true] else []) =
        keptI k (if a = true then [Item.await sp c true] else []) := by
      cases a <;> cases k <;> rfl
    simp only [stripMode] at h1 h2 h3
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2, h3, h4]
  | .catchClause ps body sp, m, c => by
    have h1 := walkList_strips k hk ps (.decl .catchParameter []) (c.push ⟨sp, .catchScope⟩)
    have h2 := walkList_strips k hk body .expr (c.push ⟨sp, .catchScope⟩)
    simp only [stripMode, stripL] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .switchStmt d cs sp, m, c => by
    have h1 := walk_strips k hk d .expr c
    have h2 := walkList_strips k hk cs .expr (c.push ⟨sp, .switchScope⟩)
    simp only [stripMode] at h1 h2
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1, h2]
  | .labeled d body sp, m, c => by
    have h1 := walk_strips k hk body .expr (c.label d sp)
    simp only [stripMode] at h1
    cases m <;> simp only [strip, stripMode, walk, kept_nil, kept_append,
      h1]
    all_goals cases d <;> rfl
  | .exportNamed ls sp, m, c => by
    have h1 : ∀ l : List Es, ((stripL k l).flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) = keptI k (l.flatMap (fun
        | .ident n sp => [Item.ref n sp .read c true false false]
        | _ => [])) := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        simp only [stripL, List.flatMap_cons, kept_append, ih]
        congr 1
        cases e
        case await => cases hd : k.drops <;> simp only [strip, hd] <;> rfl
        all_goals rfl
    cases m <;> simp only [strip, stripMode, walk, kept_nil] <;> exact h1 ls

theorem walkList_strips (k : Strip) (hk : Whole k) : ∀ (l : List Es) (m : Es.Mode) (c : Es.Ctx),
    (walkList (stripMode k m) c (stripL k l)) = keptI k (walkList m c l)
  | [], m, c => by simp only [stripL, walkList]; rfl
  | e :: es, m, c => by
    simp only [stripL, walkList, kept_append, walk_strips k hk e m c,
      walkList_strips k hk es m c]

theorem walkDecls_strips (k : Strip) (hk : Whole k) : ∀ (l : List Es) (vk : VarKind) (c : Es.Ctx),
    (walkDecls vk c (stripL k l)) = keptI k (walkDecls vk c l)
  | [], vk, c => by simp only [stripL, walkDecls]; rfl
  | e :: es, vk, c => by
    have h2 := walkDecls_strips k hk es vk c
    match e with
    | .declarator t i sp =>
      have h1 := walk_strips k hk t (.decl (Es.varForm vk) i) c
      have h3 := walkList_strips k hk i .expr c
      simp only [stripMode] at h1 h3
      simp only [stripL, strip, walkDecls, kept_append, h1, h2, h3]
    | e =>
      have h1 := walk_strips k hk e .expr c
      simp only [stripMode] at h1
      by_cases hd : ∃ t i sp, e = .declarator t i sp
      · obtain ⟨t, i, sp, rfl⟩ := hd
        have h1 := walk_strips k hk t (.decl (Es.varForm vk) i) c
        have h3 := walkList_strips k hk i .expr c
        simp only [stripMode] at h1 h3
        simp only [stripL, strip, walkDecls, kept_append, h1, h2, h3]
      · have hs : ¬∃ t i sp, strip k e = .declarator t i sp := by
          rintro ⟨t, i, sp, he⟩
          cases e
          case await => cases h : k.drops <;> simp [strip, h] at he
          case declarator => exact hd ⟨_, _, _, rfl⟩
          all_goals simp [strip] at he
        simp only [stripL]
        rw [walkDecls_other vk c es hd, walkDecls_other vk c _ hs,
          kept_append, h1, h2]

end

theorem analyze_strips {k : Strip} (hk : Whole k) (roots : List Es) :
    analyze (stripL k roots) = keptI k (analyze roots) :=
  walkList_strips k hk roots .expr Es.Ctx.root

/-! ## Declarations, references and the other items -/

/-- A declaration with its initializer rewritten (source.module.top-level-await). -/
def stripDecl (k : Strip) (d : Decl) : Decl := { d with init := stripL k d.init }

/-- A function of the items that ignores the `await`s gives the same results. -/
theorem filterMap_strips {α : Type} {k : Strip} (hk : Whole k) (f g : Item → Option α)
    (h1 : ∀ it, f (stripItem k it) = g it) (h2 : ∀ it, keepItem k it = false → g it = none)
    (roots : List Es) : (analyze (stripL k roots)).filterMap f = (analyze roots).filterMap g := by
  rw [analyze_strips hk]
  unfold keptI
  rw [List.filterMap_map, List.filterMap_filter]
  congr 1
  funext it
  split
  · exact h1 it
  · rename_i h; exact (h2 it (by simpa using h)).symm

theorem refs_strips {k : Strip} (hk : Whole k) (roots : List Es) :
    refs (analyze (stripL k roots)) = refs (analyze roots) := by
  unfold refs
  refine filterMap_strips hk _ _ (fun it => by cases it <;> rfl) (fun it h => ?_) roots
  cases it <;> first | rfl | (simp [keepItem] at h)

theorem decls_strips {k : Strip} (hk : Whole k) (roots : List Es) :
    decls (analyze (stripL k roots)) = (decls (analyze roots)).map (stripDecl k) := by
  unfold decls
  rw [List.map_filterMap]
  refine filterMap_strips hk _ _ (fun it => by cases it <;> rfl) (fun it h => ?_) roots
  cases it <;> first | rfl | (simp [keepItem] at h)

theorem resolveIn_strips (k : Strip) (ds : List Decl) (n : String) : ∀ ch : List ScopeId,
    resolveIn (ds.map (stripDecl k)) ch n = (resolveIn ds ch n).map (stripDecl k)
  | [] => rfl
  | s :: ch => by
    have h : (frameOf (ds.map (stripDecl k)) s).find? (fun d => d.name == n) =
        ((frameOf ds s).find? (fun d => d.name == n)).map (stripDecl k) := by
      unfold frameOf
      rw [List.filter_map, List.find?_map]
      rfl
    simp only [resolveIn, h]
    cases (frameOf ds s).find? (fun d => d.name == n) with
    | none => simp [resolveIn_strips k ds n ch]
    | some d => rfl

theorem resolved_strips (k : Strip) (ds : List Decl) (r : Ref) :
    r.resolved (ds.map (stripDecl k)) = (r.resolved ds).map (stripDecl k) :=
  resolveIn_strips k ds r.name r.ctx.chain

/-! ## The shapes that the rules read -/

theorem stripL_nil {k : Strip} {l : List Es} : stripL k l = [] ↔ l = [] := by
  cases l <;> simp [stripL]

theorem isEmpty_strips (k : Strip) (l : List Es) : (stripL k l).isEmpty = l.isEmpty := by
  cases l <;> rfl

theorem calleeRune_strips (k : Strip) (e : Es) : calleeRune (strip k e) = calleeRune e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, calleeRune]
  case ident => rfl
  case member o p key sp =>
    cases o
    case await => cases h : k.drops <;> simp [strip, h, calleeRune]
    case ident n s =>
      cases p with
      | nil => rfl
      | cons a p => simp [strip, stripL, calleeRune]
    all_goals simp [strip, calleeRune]
  all_goals simp [strip, calleeRune]

theorem calleeName_strips (k : Strip) (e : Es) : calleeName (strip k e) = calleeName e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, calleeName]
  case ident => rfl
  case member o p key sp =>
    cases o
    case await => cases h : k.drops <;> simp [strip, h, calleeName]
    all_goals simp [strip, calleeName]
  all_goals simp [strip, calleeName]

/-- A rune call with its arguments rewritten. -/
def stripCall (k : Strip) (x : Rune × List Es) : Rune × List Es := (x.1, stripL k x.2)

theorem runeCall_strips (k : Strip) (e : Es) :
    runeCall (strip k e) = (runeCall e).map (stripCall k) := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, runeCall]
  case call f args o sp =>
    simp only [strip, runeCall, calleeRune_strips, Option.map_map]
    rfl
  all_goals simp [strip, runeCall]

theorem initRune_strips (k : Strip) (i : List Es) :
    initRune (stripL k i) = (initRune i).map (stripCall k) := by
  match i with
  | [] => rfl
  | [e] => exact runeCall_strips k e
  | a :: b :: l => rfl

theorem declRune_strips (k : Strip) (ds : List Decl) (d : Decl) :
    declRune (ds.map (stripDecl k)) (stripDecl k d) = (declRune ds d).map (stripCall k) := by
  obtain ⟨n, sp, f, c, i⟩ := d
  match i with
  | [] => rfl
  | a :: b :: l => simp [declRune, stripDecl, stripL]
  | [e] =>
    cases e
    case await => cases h : k.drops <;> simp [declRune, stripDecl, stripL, strip, h]
    case call g args o s =>
      simp only [declRune, stripDecl, stripL, strip, calleeName_strips]
      rw [resolveIn_strips, Option.isNone_map]
      have := runeCall_strips k (.call g args o s)
      simp only [strip] at this
      split
      · exact this
      · rfl
    all_goals simp [declRune, stripDecl, stripL, strip]

theorem shape_strips (k : Strip) (e : Es) : nonProxyableShape (strip k e) = nonProxyableShape e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, nonProxyableShape]
  case func fk _ _ _ _ _ => cases fk <;> rfl
  all_goals rfl

theorem nonProxyable_ident (ds : List Decl) (re : Decl → Bool) (c : Es.Ctx) (e : Es)
    (h : ∀ n s, e ≠ .ident n s) : nonProxyable ds re c e = nonProxyableShape e := by
  cases e with
  | ident n s => exact absurd rfl (h n s)
  | _ => rfl

theorem nonProxyable_strips (k : Strip) (ds : List Decl) (re re' : Decl → Bool)
    (hr : ∀ d, re' (stripDecl k d) = re d) (c : Es.Ctx) (e : Es) :
    nonProxyable (ds.map (stripDecl k)) re' c (strip k e) = nonProxyable ds re c e := by
  by_cases hi : ∃ n s, e = .ident n s
  · obtain ⟨n, s, rfl⟩ := hi
    simp only [strip, nonProxyable, resolveIn_strips]
    cases resolveIn ds c.chain n with
    | none => rfl
    | some d =>
      simp only [Option.map_some, hr]
      congr 2
      show (match stripL k d.init with | [e] => nonProxyableShape e | _ => false) = _
      match d.init with
      | [] => rfl
      | [e] => exact shape_strips k e
      | a :: b :: l => rfl
  · have h1 : ∀ n s, e ≠ .ident n s := fun n s h => hi ⟨n, s, h⟩
    have h2 : ∀ n s, strip k e ≠ .ident n s := by
      intro n s h
      cases e
      case ident => exact h1 _ _ rfl
      case await => cases hd : k.drops <;> simp [strip, hd] at h
      all_goals simp [strip] at h
    rw [nonProxyable_ident _ _ _ _ h1, nonProxyable_ident _ _ _ _ h2, shape_strips]

theorem referenceable_strips (k : Strip) (ds : List Decl) (re re' : Decl → Bool)
    (hr : ∀ d, re' (stripDecl k d) = re d) (d : Decl) :
    locallyReferenceable (ds.map (stripDecl k)) re' (stripDecl k d) = locallyReferenceable ds re d := by
  unfold locallyReferenceable
  rw [declRune_strips]
  cases declRune ds d with
  | none => rfl
  | some x =>
    obtain ⟨r, args⟩ := x
    simp only [Option.map_some, stripCall]
    cases r <;> try rfl
    simp only [hr]
    congr 1
    match args with
    | [] => rfl
    | a :: b :: l => rfl
    | [a] =>
      simp only [stripL]
      rw [show (stripDecl k d).ctx = d.ctx from rfl, nonProxyable_strips k ds re re' hr]
      congr 1
      cases a
      case await => cases hd : k.drops <;> simp [strip, hd]
      all_goals rfl

theorem inRuneArg_strips (k : Strip) (ds : List Decl) (c : Es.Ctx) :
    c.inRuneArg (ds.map (stripDecl k)) = c.inRuneArg ds := by
  unfold Es.Ctx.inRuneArg
  congr 1
  funext ⟨n, ch⟩
  simp only [resolveIn_strips, Option.isNone_map]

theorem refWarns_strips (k : Strip) (ds : List Decl) (re re' : Decl → Bool)
    (hr : ∀ d, re' (stripDecl k d) = re d) (r : Ref) :
    refWarns (ds.map (stripDecl k)) re' r = refWarns ds re r := by
  unfold refWarns
  rw [inRuneArg_strips, resolved_strips]
  split
  · rfl
  · cases r.resolved ds with
    | none => rfl
    | some d => simp only [Option.map_some, referenceable_strips k ds re re' hr]; rfl

/-! ## The rules of classes -/

theorem isThis_strips (k : Strip) (e : Es) : isThis (strip k e) = isThis e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isThis]
  all_goals rfl

theorem thisMemberName_strips (k : Strip) (e : Es) :
    thisMemberName (strip k e) = thisMemberName e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, thisMemberName]
  case member => simp only [strip, thisMemberName, isThis_strips]
  all_goals rfl

theorem stateCall_strips (k : Strip) (e : Es) :
    isStateCreationCall (strip k e) = isStateCreationCall e := by
  unfold isStateCreationCall
  rw [runeCall_strips]
  cases runeCall e <;> rfl

mutual

theorem thisTargets_strips (k : Strip) : ∀ e : Es, thisTargets (strip k e) = thisTargets e
  | .assign op t v sp => by
    simp only [strip, thisTargets, thisMemberName_strips, thisTargets_strips k t, thisTargets_strips k v]
  | .update t sp => by simp only [strip, thisTargets, thisMemberName_strips, thisTargets_strips k t]
  | .func .. | .staticBlock .. => rfl
  | .cls _ _ sup ms _ => by simp only [strip, thisTargets, thisTargetsL_strips k sup, thisTargetsL_strips k ms]
  | .ident .. => rfl
  | .leaf .. => rfl
  | .lit .. => rfl
  | .importDecl .. => rfl
  | .node _ ks _ => by simp only [strip, thisTargets, thisTargetsL_strips k ks]
  | .exportNamed ks _ => by simp only [strip, thisTargets, thisTargetsL_strips k ks]
  | .block ks _ => by simp only [strip, thisTargets, thisTargetsL_strips k ks]
  | .objectPat ks _ => by simp only [strip, thisTargets, thisTargetsL_strips k ks]
  | .arrayPat ks _ => by simp only [strip, thisTargets, thisTargetsL_strips k ks]
  | .call f as _ _ => by simp only [strip, thisTargets, thisTargets_strips k f, thisTargetsL_strips k as]
  | .new f as _ => by simp only [strip, thisTargets, thisTargets_strips k f, thisTargetsL_strips k as]
  | .member o p _ _ => by simp only [strip, thisTargets, thisTargets_strips k o, thisTargetsL_strips k p]
  | .await a _ => by
    cases h : k.drops <;> simp [strip, h, thisTargets, thisTargetsList, thisTargets_strips k a]
  | .rest a _ => by simp only [strip, thisTargets, thisTargets_strips k a]
  | .field _ _ ke _ _ => by simp only [strip, thisTargets, thisTargetsL_strips k ke]
  | .method _ _ _ ke _ _ => by simp only [strip, thisTargets, thisTargetsL_strips k ke]
  | .property ke v _ => by simp only [strip, thisTargets, thisTargetsL_strips k ke, thisTargets_strips k v]
  | .defaultVal t v _ => by simp only [strip, thisTargets, thisTargets_strips k t, thisTargets_strips k v]
  | .varDecl _ ds _ => by simp only [strip, thisTargets, thisTargetsL_strips k ds]
  | .declarator t i _ => by simp only [strip, thisTargets, thisTargets_strips k t, thisTargetsL_strips k i]
  | .forStmt h b _ => by simp only [strip, thisTargets, thisTargetsL_strips k h, thisTargets_strips k b]
  | .forInOf _ l r b _ => by
    simp only [strip, thisTargets, thisTargets_strips k l, thisTargets_strips k r, thisTargets_strips k b]
  | .catchClause p b _ => by simp only [strip, thisTargets, thisTargetsL_strips k p, thisTargetsL_strips k b]
  | .switchStmt d cs _ => by simp only [strip, thisTargets, thisTargets_strips k d, thisTargetsL_strips k cs]
  | .labeled _ b _ => by simp only [strip, thisTargets, thisTargets_strips k b]

theorem thisTargetsL_strips (k : Strip) : ∀ l : List Es,
    thisTargetsList (stripL k l) = thisTargetsList l
  | [] => rfl
  | e :: es => by simp only [stripL, thisTargetsList, thisTargets_strips k e, thisTargetsL_strips k es]

end

/-- The state field of a class member (sec-state-field-declarations item 1). -/
def fieldOf : Es → Option (String × Span)
  | .field false k [] [v] sp => if isStateCreationCall v then k.fieldName.map (·, sp) else none
  | _ => none

theorem bodyStateFields_eq (ms : List Es) : bodyStateFields ms = ms.filterMap fieldOf := by
  unfold bodyStateFields; congr 1

theorem fieldOf_strips (k : Strip) (e : Es) : fieldOf (strip k e) = fieldOf e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, fieldOf]
  case field s key ke v sp =>
    cases s with
    | true => rfl
    | false =>
      match ke, v with
      | [], [v] => simp only [strip, stripL, fieldOf, stateCall_strips]
      | [], [] => rfl
      | [], a :: b :: l => rfl
      | a :: l, v => rfl
  all_goals rfl

theorem bodyStateFields_strips (k : Strip) (ms : List Es) :
    bodyStateFields (stripL k ms) = bodyStateFields ms := by
  rw [bodyStateFields_eq, bodyStateFields_eq, stripL_eq, List.filterMap_map]
  congr 1
  funext e
  exact fieldOf_strips k e

/-- The body of a constructor (sec-state-field-declarations item 2). -/
def ctorOf : Es → Option (List Es)
  | .method .constructor _ _ _ (.func _ _ _ body _ _) _ => some body
  | _ => none

theorem constructorBody_eq (ms : List Es) : constructorBody ms = (ms.findSome? ctorOf).getD [] := by
  unfold constructorBody; congr 2

theorem ctorOf_strips {k : Strip} (hk : Whole k) (e : Es) :
    ctorOf (strip k e) = (ctorOf e).map (stripL k) := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, ctorOf]
  case method mk s key ke f sp =>
    cases mk <;> try rfl
    cases f
    case await => cases h : k.drops <;> simp [strip, h, ctorOf]
    case func => simp only [strip, ctorOf, hk.enter, Option.map_some]
    all_goals rfl
  all_goals rfl

theorem constructorBody_strips {k : Strip} (hk : Whole k) (ms : List Es) :
    constructorBody (stripL k ms) = stripL k (constructorBody ms) := by
  rw [constructorBody_eq, constructorBody_eq, stripL_eq]
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    simp only [List.map_cons, List.findSome?_cons, ctorOf_strips hk]
    cases ctorOf e with
    | none => exact ih
    | some b => rfl

theorem constructorParams_strips (k : Strip) (ms : List Es) :
    constructorParams (stripL k ms) = stripL k (constructorParams ms) := by
  unfold constructorParams
  induction ms with
  | nil => rfl
  | cons e ms ih =>
    simp only [stripL, List.findSome?_cons]
    cases e
    case await => cases h : k.drops <;> simp only [strip, h, Bool.false_eq_true, ite_true, ite_false] <;> exact ih
    case method mk s key ke f sp =>
      cases mk <;> first | exact ih | skip
      cases f
      case await => cases h : k.drops <;> simp only [strip, h, Bool.false_eq_true, ite_true, ite_false] <;> exact ih
      case func => rfl
      all_goals exact ih
    all_goals exact ih

theorem ctorStateField_strips (k : Strip) (e : Es) : ctorStateField (strip k e) = ctorStateField e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, ctorStateField]
  case node t ks sp =>
    match ks with
    | [] => rfl
    | a :: b :: l => simp [strip, stripL, ctorStateField]
    | [a] =>
      cases a
      case await => cases h : k.drops <;> simp [strip, stripL, h, ctorStateField]
      case assign op t' v s =>
        simp only [strip, stripL]
        unfold ctorStateField
        split
        · rename_i heq
          simp only [Es.node.injEq, List.cons.injEq, Es.assign.injEq, and_true] at heq
          obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := heq
          simp only [stateCall_strips, thisMemberName_strips]
        · rename_i hn
          split
          · rename_i heq
            simp only [Es.node.injEq, List.cons.injEq, Es.assign.injEq, and_true] at heq
            obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := heq
            exact absurd rfl (hn _ _ _ _)
          · rfl
      all_goals simp [strip, stripL, ctorStateField]
  all_goals rfl

theorem ctorStateFields_strips (k : Strip) (l : List Es) :
    ctorStateFields (stripL k l) = ctorStateFields l := by
  unfold ctorStateFields
  rw [stripL_eq, List.zipIdx_map, List.filterMap_map]
  congr 1
  funext ⟨e, i⟩
  simp only [Function.comp, Prod.map, ctorStateField_strips, id]

theorem scanMembers_strips (k : Strip) : ∀ (ms : List Es) (ks : Kinds),
    scanMembers ks (stripL k ms) = scanMembers ks ms
  | [], _ => rfl
  | e :: ms, ks => by
    have ih := scanMembers_strips k ms
    cases e
    case await => cases h : k.drops <;> simp [strip, stripL, h, scanMembers, ih]
    case field s key ke v sp =>
      cases s with
      | true => simp only [stripL, strip, scanMembers, ih]
      | false =>
        cases ke with
        | cons a l => simp only [stripL, strip, scanMembers, ih]
        | nil =>
          match v with
          | [] => simp only [stripL, strip, scanMembers, ih]
          | [x] => simp only [stripL, strip, scanMembers, ih, stateCall_strips, List.isEmpty_cons]
          | a :: b :: l => simp only [stripL, strip, scanMembers, ih, List.isEmpty_cons]
    case method mk st key ke f sp =>
      cases ke with
      | cons a l => simp only [stripL, strip, scanMembers, ih]
      | nil => simp only [stripL, strip, scanMembers, ih]
    all_goals simp only [stripL, strip, scanMembers, ih]

/-- A class field with a literal key and an initializer (state.field.invalid-assignment-field). -/
def literalField : Es → Option (String × Span)
  | .field false (.literal n) (_ :: _) (_ :: _) sp => some (publicName n, sp)
  | _ => none

theorem literalField_strips (k : Strip) (e : Es) : literalField (strip k e) = literalField e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, literalField]
  case field s key ke v sp => cases s <;> cases key <;> cases ke <;> cases v <;> rfl
  all_goals rfl

theorem any_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.any p = l.any q
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.any_cons, h a List.mem_cons_self,
      any_congr (l := l) (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem invalidAssignment_eq (ms : List Es) : stateFieldInvalidAssignment ms =
    ((ctorStateFields (constructorBody ms)).any (fun x =>
        (thisTargetsList (constructorParams ms ++ (constructorBody ms).take x.1)).any (fun (m, _) => m == x.2.1)) ||
      (stateFields ms).any (fun (n, dsp) =>
        (ms.filterMap literalField).any (fun (m, fsp) => m == n && fsp.start < dsp.start))) := by
  unfold stateFieldInvalidAssignment
  congr 1

theorem stateFields_strips {k : Strip} (hk : Whole k) (ms : List Es) :
    stateFields (stripL k ms) = stateFields ms := by
  unfold stateFields
  rw [bodyStateFields_strips, constructorBody_strips hk, ctorStateFields_strips]

theorem classDiags_strips {k : Strip} (hk : Whole k) (ms : List Es) (sp : Span) :
    classDiags (stripL k ms) sp = classDiags ms sp := by
  have h1 : duplicateMembers (stripL k ms) = duplicateMembers ms := by
    unfold duplicateMembers
    rw [scanMembers_strips, constructorBody_strips hk, ctorStateFields_strips]
  have h2 : stateFieldDuplicate (stripL k ms) = stateFieldDuplicate ms := by
    unfold stateFieldDuplicate; rw [stateFields_strips hk]
  have h3 : stateFieldInvalidAssignment (stripL k ms) = stateFieldInvalidAssignment ms := by
    rw [invalidAssignment_eq, invalidAssignment_eq, stateFields_strips hk, constructorBody_strips hk,
      ctorStateFields_strips]
    congr 1
    · refine any_congr fun ⟨i, n, s⟩ _ => ?_
      have ht : constructorParams (stripL k ms) ++ (stripL k (constructorBody ms)).take i =
          stripL k (constructorParams ms ++ (constructorBody ms).take i) := by
        rw [constructorParams_strips, stripL_eq, stripL_eq, stripL_eq, List.map_append, List.map_take]
      simp only [ht, thisTargetsL_strips]
    · have hl : (stripL k ms).filterMap literalField = ms.filterMap literalField := by
        rw [stripL_eq, List.filterMap_map]
        exact congrArg (fun g => ms.filterMap g) (funext fun e => literalField_strips k e)
      rw [hl]
  unfold classDiags
  rw [h1, h2, h3]

/-! ## The sites of the runes in the rewritten tree -/

/-- The parent of a site with its trees rewritten (sec-isvalidstateruneplacement). -/
def stripPar (k : Strip) : SParent → SParent
  | .bindableDefault i => .bindableDefault (i.map (strip k))
  | .declTarget i => .declTarget (stripL k i)
  | .propOf i => .propOf (stripL k i)
  | .defaultOf i => .defaultOf (stripL k i)
  | p => p

/-- A site with the trees of its parent rewritten. -/
def stripSite (k : Strip) (r : SiteRef) : SiteRef := { r with parent := stripPar k r.parent }

theorem here_strips (k : Strip) (st : List RefStep) (p : SParent) :
    (stripPar k p).here st = stripPar k (p.here st) := by
  unfold SParent.here; split <;> rfl

theorem nodeParent_strips (k : Strip) (t : String) : stripPar k (nodeParent t) = nodeParent t := by
  unfold nodeParent; repeat' split
  all_goals rfl

theorem stmtParent_strips (k : Strip) (p : SParent) (t : String) :
    stmtNodeParent (stripPar k p) t = stripPar k (stmtNodeParent p t) := by
  have h := (nodeParent_strips k t).symm
  cases p
  case stmt =>
    show (if _ then _ else _) = stripPar k (if _ then _ else _)
    split
    · rfl
    · exact h
  all_goals exact h

theorem ctorStmt_strips (k : Strip) (p : SParent) : (stripPar k p).ctorStmt = p.ctorStmt := by
  cases p <;> rfl

theorem isCtorFn_strips (k : Strip) (p : SParent) : (stripPar k p).isCtorFn = p.isCtorFn := by
  cases p <;> rfl

theorem propsOf_strips (k : Strip) (p : SParent) (m : SMode) :
    (stripPar k p).propsOf m = stripPar k (p.propsOf m) := by
  cases m <;> cases p <;> rfl

theorem valueOf_strips (k : Strip) (p : SParent) (m : SMode) :
    (stripPar k p).valueOf m = stripPar k (p.valueOf m) := by
  cases m <;> cases p <;> rfl

theorem defaultInit_strips (k : Strip) (p : SParent) (m : SMode) :
    (stripPar k p).defaultInit m = (p.defaultInit m).map (strip k) := by
  cases m <;> cases p <;> try rfl
  rename_i i
  cases i <;> rfl

theorem thisMember_eq (o : Es) (p : List Es) (key : Key) (sp : Span) :
    isThisMember (.member o p key sp) = isThis o := by
  cases o
  case leaf t s =>
    by_cases h : t = "ThisExpression"
    · subst h; rfl
    · simp [isThisMember, isThis, h]
  all_goals rfl

theorem thisMember_strips (k : Strip) (e : Es) : isThisMember (strip k e) = isThisMember e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isThisMember]
  case member o p key sp => simp only [strip, thisMember_eq, isThis_strips]
  all_goals rfl

theorem validKey_strips (k : Strip) (e : Es) : validMemberKey (strip k e) = validMemberKey e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, validMemberKey]
  case member o p key sp =>
    match p with
    | [] => cases key <;> rfl
    | a :: b :: l => cases key <;> simp [strip, stripL, validMemberKey]
    | [a] =>
      cases a
      case await => cases h : k.drops <;> cases key <;> simp [strip, stripL, h, validMemberKey]
      case leaf t s =>
        by_cases ht : t = "Literal"
        · subst ht; cases key <;> simp only [strip, stripL, validMemberKey]
        · cases key <;> simp [strip, stripL, validMemberKey, ht]
      all_goals cases key <;> simp [strip, stripL, validMemberKey]
  all_goals rfl

theorem targetOf_strips (k : Strip) (e : Es) : targetOf (strip k e) = targetOf e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, targetOf]
  all_goals rfl

theorem spread_strips (k : Strip) (l : List Es) :
    (stripL k l).map isSpreadArg = l.map isSpreadArg := by
  rw [stripL_eq, List.map_map]
  congr 1
  funext e
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isSpreadArg]
  all_goals rfl

mutual

/-- **The sites of the rewritten tree** (source.module.top-level-await): the same identifiers with the
    same steps and parents, in the same contexts. -/
theorem sw_strips (k : Strip) (hk : Whole k) : ∀ (e : Es) (m : SMode) (st : List RefStep)
    (par : SParent) (c : Es.Ctx),
    sw m st (stripPar k par) c (strip k e) = (sw m st par c e).map (stripSite k)
  | .ident n sp, m, st, par, c => by cases m <;> rfl
  | .leaf .., m, st, par, c => by cases m <;> rfl
  | .lit .., m, st, par, c => by cases m <;> rfl
  | .importDecl .., m, st, par, c => by cases m <;> rfl
  | .exportNamed .., m, st, par, c => by cases m <;> rfl
  | .node t ks sp, m, st, par, c => by
    have h := swList_strips k hk ks .expr (stmtNodeParent (par.here st) t) c
    cases m <;> simp only [strip, sw, List.map_nil, here_strips, stmtParent_strips, h]
  | .call f args o sp, m, st, par, c => by
    have h1 := sw_strips k hk f .expr (.callee (args.map isSpreadArg) o false :: st) par c
    have h2 := swList_strips k hk args .expr .argument
      (if isTrackedRuneCallee f then Es.Ctx.tracked c f else c)
    simp only [stripPar] at h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, spread_strips, h1, h2,
      tracked_strip, trackedCtx_strip]
  | .new f args sp, m, st, par, c => by
    have h1 := sw_strips k hk f .expr [] .other c
    have h2 := swList_strips k hk args .expr .other c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .member o p key sp, m, st, par, c => by
    have h1 := sw_strips k hk o .expr (memberStep key :: st) par c
    have h2 := swList_strips k hk p .expr .other c
    simp only [stripPar] at h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .assign op t v sp, m, st, par, c => by
    have h1 := sw_strips k hk t .assign [] .other c
    have h2 := sw_strips k hk v .expr []
      (.assignment op (isThisMember t) (validMemberKey t) (par.here st).ctorStmt) c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2, here_strips,
      ctorStmt_strips, thisMember_strips, validKey_strips]
  | .update t sp, m, st, par, c => by
    have h1 := sw_strips k hk t .assign [] .other c
    simp only [stripPar] at h1
    cases m <;> simp only [strip, sw, List.map_nil, h1]
  | .await a sp, m, st, par, c => by
    have h1 := sw_strips k hk a .expr [] .other c
    simp only [stripPar] at h1
    have h2 : stmtNodeParent ((stripPar k par).here st) "AwaitExpression" = .other := by
      rw [here_strips]
      unfold SParent.here
      split
      · cases par <;> rfl
      · rfl
    cases hd : k.drops <;> cases m <;>
      simp only [strip, hd, Bool.false_eq_true, ↓reduceIte, sw, swList, List.map_nil, h1, h2,
        List.append_nil]
  | .func fk name ps body eb sp, m, st, par, c => by
    have h1 := fun c => swList_strips k hk ps .decl .other c
    have h2 := fun c => swList_strips k hk body .expr .other c
    have h3 := fun c => swStmts_strips k hk body (par.here st).isCtorFn true c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, hk.enter, sw, List.map_nil, List.map_append, h1, here_strips,
      isCtorFn_strips] <;> congr 1 <;> split <;> simp only [h2, h3]
  | .cls d name sup ms sp, m, st, par, c => by
    have h1 := fun c => swList_strips k hk sup .expr .other c
    have h2 := fun c => swList_strips k hk ms .expr .other c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .field s key ke v sp, m, st, par, c => by
    have h1 := swList_strips k hk ke .expr .other c
    have h2 := swList_strips k hk v .expr (.classField s !ke.isEmpty) c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2, isEmpty_strips]
  | .method mk s key ke f sp, m, st, par, c => by
    have h1 := swList_strips k hk ke .expr .other c
    have h2 := sw_strips k hk f .expr [] (if mk == .constructor then .ctorFn else .other) c
    have h3 : stripPar k (if (mk == .constructor) = true then .ctorFn else .other) =
        if (mk == .constructor) = true then .ctorFn else .other := by split <;> rfl
    rw [h3] at h2
    simp only [stripPar] at h1
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .staticBlock body sp, m, st, par, c => by
    have h1 := swStmts_strips k hk body false false (c.enter ⟨sp, .staticBlock⟩ false)
    cases m <;> simp only [strip, hk.enter, sw, List.map_nil, h1]
  | .objectPat ps sp, m, st, par, c => by
    have h1 := swList_strips k hk ps m.pat (par.propsOf m) c
    simp only [strip, sw, propsOf_strips, h1]
  | .arrayPat es sp, m, st, par, c => by
    have h1 := swList_strips k hk es m.pat .other c
    simp only [stripPar] at h1
    simp only [strip, sw, h1]
  | .property ke v sp, m, st, par, c => by
    have h1 := swList_strips k hk ke .expr .other c
    have h2 := sw_strips k hk v m [] (par.valueOf m) c
    simp only [stripPar] at h1
    simp only [strip, sw, valueOf_strips, List.map_append, h1, h2]
  | .defaultVal t v sp, m, st, par, c => by
    have h1 := sw_strips k hk t m [] .other c
    have h2 := sw_strips k hk v .expr [] (.bindableDefault (par.defaultInit m)) c
    simp only [stripPar] at h1 h2
    simp only [strip, sw, defaultInit_strips, List.map_append, h1, h2]
  | .rest a sp, m, st, par, c => by
    have h1 := sw_strips k hk a m [] .other c
    simp only [stripPar] at h1
    simp only [strip, sw, h1]
  | .varDecl vk ds sp, m, st, par, c => by
    have h1 := swDecls_strips k hk ds vk false c
    cases m <;> simp only [strip, sw, List.map_nil, h1]
  | .declarator t i sp, m, st, par, c => by
    have h1 := sw_strips k hk t .decl [] (.declTarget i) c
    have h2 := swList_strips k hk i .expr (.declInit .let_ (targetOf t) false) c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, targetOf_strips, h1, h2]
  | .block body sp, m, st, par, c => by
    have h1 := fun c => swList_strips k hk body .expr .other c
    simp only [stripPar] at h1
    cases m <;> simp only [strip, sw, List.map_nil, h1]
  | .forStmt head body sp, m, st, par, c => by
    have h1 := fun c => swList_strips k hk head .expr .other c
    have h2 := fun c => sw_strips k hk body .expr [] .other c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .forInOf a l r body sp, m, st, par, c => by
    have h1 := fun c => sw_strips k hk l .assign [] .other c
    have h2 := fun c => sw_strips k hk r .expr [] .other c
    have h3 := fun c => sw_strips k hk body .expr [] .other c
    simp only [stripPar] at h1 h2 h3
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2, h3]
  | .catchClause ps body sp, m, st, par, c => by
    have h1 := fun c => swList_strips k hk ps .decl .other c
    have h2 := fun c => swList_strips k hk body .expr .other c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .switchStmt d cs sp, m, st, par, c => by
    have h1 := fun c => sw_strips k hk d .expr [] .other c
    have h2 := fun c => swList_strips k hk cs .expr .other c
    simp only [stripPar] at h1 h2
    cases m <;> simp only [strip, sw, List.map_nil, List.map_append, h1, h2]
  | .labeled d body sp, m, st, par, c => by
    have h1 := fun c => sw_strips k hk body .expr [] .other c
    simp only [stripPar] at h1
    cases m <;> simp only [strip, sw, List.map_nil, h1]

theorem swList_strips (k : Strip) (hk : Whole k) : ∀ (l : List Es) (m : SMode) (par : SParent)
    (c : Es.Ctx), swList m (stripPar k par) c (stripL k l) = (swList m par c l).map (stripSite k)
  | [], _, _, _ => rfl
  | e :: es, m, par, c => by
    simp only [stripL, swList, List.map_append, sw_strips k hk e m [] par c, swList_strips k hk es m par c]

theorem swStmts_strips (k : Strip) (hk : Whole k) : ∀ (l : List Es) (ctor first : Bool) (c : Es.Ctx),
    swStmts ctor first c (stripL k l) = (swStmts ctor first c l).map (stripSite k)
  | [], _, _, _ => rfl
  | e :: es, ctor, first, c => by
    have h := sw_strips k hk e .expr [] (.stmt first ctor) c
    simp only [stripPar] at h
    simp only [stripL, swStmts, List.map_append, h, swStmts_strips k hk es ctor false c]

theorem swDecls_strips (k : Strip) (hk : Whole k) : ∀ (l : List Es) (vk : VarKind) (top : Bool)
    (c : Es.Ctx), swDecls vk top c (stripL k l) = (swDecls vk top c l).map (stripSite k)
  | [], _, _, _ => rfl
  | e :: es, vk, top, c => by
    have h2 := swDecls_strips k hk es vk top c
    have h1 := sw_strips k hk e .expr [] .other c
    simp only [stripPar] at h1
    cases e
    case declarator t i sp =>
      have h1 := sw_strips k hk t .decl [] (.declTarget i) c
      have h3 := swList_strips k hk i .expr (.declInit vk (targetOf t) top) c
      simp only [stripPar] at h1 h3
      simp only [stripL, strip, swDecls, List.map_append, targetOf_strips, h1, h2, h3]
    case await a s =>
      cases hd : k.drops <;> simp only [strip, hd, Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp only [stripL, strip, hd, Bool.false_eq_true, ↓reduceIte, swDecls, List.map_append, h1, h2]
    all_goals
      simp only [strip] at h1
      simp only [stripL, strip, swDecls, List.map_append]
      rw [← h1, ← h2]

end

theorem siteRefs_strips {k : Strip} (hk : Whole k) : ∀ roots : List Es,
    siteRefs (stripL k roots) = (siteRefs roots).map (stripSite k)
  | [] => rfl
  | e :: es => by
    have h2 := siteRefs_strips hk es
    have h1 := sw_strips k hk e .expr [] .other Es.Ctx.root
    simp only [stripPar] at h1
    cases e
    case varDecl vk ds sp =>
      simp only [stripL, strip, siteRefs, List.map_append, swDecls_strips k hk ds vk true, h2]
    case await a s =>
      cases hd : k.drops <;> simp only [strip, hd, Bool.false_eq_true, ↓reduceIte] at h1 <;>
        simp only [stripL, strip, hd, Bool.false_eq_true, ↓reduceIte, siteRefs, List.map_append, h1, h2]
    all_goals
      simp only [strip] at h1
      simp only [stripL, strip, siteRefs, List.map_append]
      rw [← h1, ← h2]

theorem propsCall_ident (n : String) (s : Span) (args : List Es) (o : Bool) (sp : Span) :
    isPropsCallEs (some (.call (.ident n s) args o sp)) = (n == "$props") := by
  by_cases h : n = "$props"
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h]
    unfold isPropsCallEs
    split
    · rename_i he
      simp only [Option.some.injEq, Es.call.injEq, Es.ident.injEq] at he
      exact absurd he.1.1 h
    · rfl

theorem propsCall_strips (k : Strip) (e : Option Es) :
    isPropsCallEs (e.map (strip k)) = isPropsCallEs e := by
  cases e with
  | none => rfl
  | some e =>
    cases e
    case await => cases h : k.drops <;> simp [strip, h, isPropsCallEs]
    case call f args o sp =>
      cases f
      case await => cases h : k.drops <;> simp [strip, h, isPropsCallEs]
      case ident n s => simp only [Option.map_some, strip, propsCall_ident]
      all_goals rfl
    all_goals rfl

theorem placement_strips (k : Strip) (r : Rune) (p : SParent) :
    modPlacement r (stripPar k p) = modPlacement r p := by
  cases p <;> try rfl
  cases r <;> try rfl
  simp only [stripPar, modPlacement, propsCall_strips]

theorem callCodes_strips (k : Strip) (p : SParent) (n : String) (spr : List Bool) (st : List RefStep) :
    modCallCodes (stripPar k p) n spr st = modCallCodes p n spr st := by
  have h : ∀ (b : Bool) (r : Rune), modPlacement r (if b = true then stripPar k p else .other) =
      modPlacement r (if b = true then p else .other) := by
    intro b r; cases b
    · rfl
    · exact placement_strips k r p
  unfold modCallCodes
  simp only [h]

theorem keypath_strips (k : Strip) (p : SParent) : ∀ (st : List RefStep) (n : String),
    modKeypathCodes (stripPar k p) n st = modKeypathCodes p n st
  | [], _ => rfl
  | .computed :: _, _ => rfl
  | .callee .. :: st, n => by simp only [modKeypathCodes, callCodes_strips]
  | .member q :: st, n => by simp only [modKeypathCodes, keypath_strips k p st]

/-- **The diagnostics of the runes are the same** (source.module.top-level-await). -/
theorem runeDiags_strip {k : Strip} (hk : Whole k) (roots : List Es) :
    moduleRuneDiags (stripL k roots) = moduleRuneDiags roots := by
  unfold moduleRuneDiags
  simp only [siteRefs_strips hk, decls_strips hk, List.flatMap_map]
  congr 1
  funext r
  unfold isModRuneRef modRuneDiags modKeypath
  simp only [stripSite, keypath_strips, resolveIn_strips, Option.isNone_map]

/-! ## The nodes of the rewritten tree -/

theorem children_strips {k : Strip} (hk : Whole k) (e : Es) :
    children (strip k e) = stripL k (children e) := by
  have ha : ∀ a b : List Es, stripL k (a ++ b) = stripL k a ++ stripL k b := by
    intro a b; simp [stripL_eq]
  cases e
  case await => cases h : k.drops <;> simp [strip, h, children, stripL]
  all_goals simp only [strip, children, stripL, ha, hk.enter]

theorem nodes_strips {k : Strip} (hk : Whole k) (e : Es) :
    nodes (strip k e) = (nodes e).map (strip k) := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    rw [nodes_eq, nodes_eq e, children_strips hk, List.map_cons]
    congr 1
    have : ∀ l : List Es, (∀ c ∈ l, nodes (strip k c) = (nodes c).map (strip k)) →
        nodesL (stripL k l) = (nodesL l).map (strip k) := by
      intro l h
      induction l with
      | nil => rfl
      | cons c l ih' =>
        simp only [stripL, nodesL, List.map_append, h c List.mem_cons_self,
          ih' (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    exact this _ fun c hc => ih c (sizeOf_lt_of_mem_children hc)

theorem nodesL_strips {k : Strip} (hk : Whole k) (l : List Es) :
    nodesL (stripL k l) = (nodesL l).map (strip k) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp only [stripL, nodesL, List.map_append, nodes_strips hk, ih]

theorem traceCall_strips (k : Strip) (e : Es) : traceCall (strip k e) = traceCall e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, traceCall]
  case node t ks sp =>
    match ks with
    | [] => rfl
    | a :: b :: l => simp [strip, stripL, traceCall]
    | [a] =>
      cases a
      case await => cases h : k.drops <;> simp [strip, stripL, h, traceCall]
      case call f args o s =>
        cases f
        case await => cases h : k.drops <;> simp [strip, stripL, h, traceCall]
        case member ob p key s' =>
          cases ob
          case await => cases h : k.drops <;> simp [strip, stripL, h, traceCall]
          case ident n s'' =>
            cases p with
            | cons a p => simp [strip, stripL, traceCall]
            | nil =>
              simp only [strip, stripL]
              unfold traceCall
              split
              · rename_i he; simp only [Es.node.injEq, List.cons.injEq, Es.call.injEq, Es.member.injEq,
                  Es.ident.injEq, and_true, true_and] at he
                obtain ⟨rfl, ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩ := he
                rfl
              · rename_i hn
                split
                · rename_i he; simp only [Es.node.injEq, List.cons.injEq, Es.call.injEq, Es.member.injEq,
                    Es.ident.injEq, and_true, true_and] at he
                  obtain ⟨rfl, ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩ := he
                  exact absurd rfl (hn _ _ _ _ _ _)
                · rfl
          all_goals simp [strip, stripL, traceCall]
        all_goals simp [strip, stripL, traceCall]
      all_goals simp [strip, stripL, traceCall]
  all_goals rfl

theorem traceGen_strip {k : Strip} (hk : Whole k) (gens : List Span) (roots : List Es) :
    traceGenSpans gens (stripL k roots) = traceGenSpans gens roots := by
  unfold traceGenSpans
  rw [nodesL_strips hk, List.filterMap_map]
  refine congrArg (fun g => (nodesL roots).filterMap g) (funext fun e => ?_)
  show traceGenOf gens (strip k e) = traceGenOf gens e
  cases e
  case await => cases h : k.drops <;> simp [strip, h, traceGenOf]
  case func fk nm ps body eb sp =>
    cases body with
    | nil => rfl
    | cons s l => cases eb <;> simp only [strip, stripL, hk.enter, traceGenOf, traceCall_strips]
  all_goals rfl

theorem targetKey_strips (k : Strip) (objs : List ObjKeys) (l : List Es) :
    hasTargetKey objs (stripL k l) = hasTargetKey objs l := by
  match l with
  | [] => rfl
  | a :: b :: l => simp [stripL, hasTargetKey]
  | [a] =>
    cases a
    case await => cases h : k.drops <;> simp [strip, stripL, h, hasTargetKey]
    case node t ks sp => simp only [strip, stripL]; unfold hasTargetKey; split <;> split <;> simp_all
    all_goals rfl

/-- A `new` expression statement with its arguments rewritten. -/
def stripNew (k : Strip) (x : String × Span × List Es × Span) : String × Span × List Es × Span :=
  (x.1, x.2.1, stripL k x.2.2.1, x.2.2.2)

theorem newStmt_strips (k : Strip) (e : Es) : newStmt (strip k e) = (newStmt e).map (stripNew k) := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, newStmt]
  case node t ks sp =>
    match ks with
    | [] => simp [strip, stripL, newStmt]
    | a :: b :: l => simp [strip, stripL, newStmt]
    | [a] =>
      cases a
      case await => cases h : k.drops <;> simp [strip, stripL, h, newStmt]
      case new f args s =>
        cases f
        case await => cases h : k.drops <;> simp [strip, stripL, h, newStmt]
        case ident n s' =>
          by_cases ht : t = "ExpressionStatement"
          · subst ht; rfl
          · simp [strip, stripL, newStmt, ht]
        all_goals simp [strip, stripL, newStmt]
      all_goals simp [strip, stripL, newStmt]
  all_goals rfl

theorem importSource_strips (k : Strip) (roots : List Es) (sp : Span) :
    importSource (stripL k roots) sp = importSource roots sp := by
  unfold importSource
  induction roots with
  | nil => rfl
  | cons e l ih =>
    simp only [stripL, List.findSome?_cons, ih]
    cases e
    case await => cases h : k.drops <;> simp [strip, h]
    all_goals rfl

theorem importDiags_strips (k : Strip) (roots : List Es) :
    importDiags (stripL k roots) = importDiags roots := by
  unfold importDiags
  rw [stripL_eq, List.flatMap_map]
  congr 1
  funext e
  cases e
  case await => cases h : k.drops <;> simp [strip, h]
  all_goals rfl

/-- **The rule about `new` on a component is the same** (source.module.top-level-await). -/
theorem creation_strip {k : Strip} (hk : Whole k) (side : SideTable) (roots : List Es) :
    moduleCreationSpans side (stripL k roots) = moduleCreationSpans side roots := by
  unfold moduleCreationSpans
  rw [nodesL_strips hk, List.filterMap_map]
  refine congrArg (fun g => (nodesL roots).filterMap g) (funext fun e => ?_)
  show creationOf side _ _ (strip k e) = _
  unfold creationOf
  rw [newStmt_strips]
  cases newStmt e with
  | none => rfl
  | some x =>
    obtain ⟨n, isp, args, nsp⟩ := x
    simp only [Option.map_some, stripNew]
    have : creationOk side (stripL k roots) (analyze (stripL k roots)) isp (stripL k args) =
        creationOk side roots (analyze roots) isp args := by
      unfold creationOk
      rw [targetKey_strips, refs_strips hk, decls_strips hk]
      congr 1
      split
      · rename_i x _
        rw [resolved_strips]
        cases x.resolved (decls (analyze roots)) with
        | none => rfl
        | some d =>
          simp only [Option.map_some]
          unfold isDefaultSvelteImport
          rw [importSource_strips]
          rfl
      · rfl
    rw [this]

mutual

theorem targetIdents_strips (k : Strip) : ∀ e : Es, targetIdents (strip k e) = targetIdents e
  | .ident .. => rfl
  | .objectPat ps _ => by simp only [strip, targetIdents, targetIdentsL_strips k ps]
  | .arrayPat ps _ => by simp only [strip, targetIdents, targetIdentsL_strips k ps]
  | .property _ v _ => by simp only [strip, targetIdents, targetIdents_strips k v]
  | .defaultVal t _ _ => by simp only [strip, targetIdents, targetIdents_strips k t]
  | .rest a _ => by simp only [strip, targetIdents, targetIdents_strips k a]
  | .await .. => by cases h : k.drops <;> simp [strip, h, targetIdents]
  | .leaf .. | .lit .. | .node .. | .call .. | .new .. | .member .. | .assign .. | .update ..
  | .func .. | .cls .. | .field .. | .method .. | .staticBlock .. | .varDecl .. | .declarator ..
  | .block .. | .forStmt .. | .forInOf .. | .catchClause .. | .switchStmt .. | .labeled ..
  | .importDecl .. | .exportNamed .. => rfl

theorem targetIdentsL_strips (k : Strip) : ∀ l : List Es, targetIdentsL (stripL k l) = targetIdentsL l
  | [] => rfl
  | e :: es => by simp only [stripL, targetIdentsL, targetIdents_strips k e, targetIdentsL_strips k es]

end

/-- **The rule about assignments to constants is the same** (source.module.top-level-await). -/
theorem const_strip {k : Strip} (hk : Whole k) (roots : List Es) :
    moduleConstSpans (stripL k roots) = moduleConstSpans roots := by
  have h : restOrDefaultIdents (stripL k roots) = restOrDefaultIdents roots := by
    unfold restOrDefaultIdents
    rw [nodesL_strips hk, List.flatMap_map]
    refine congrArg (fun g => (nodesL roots).flatMap g) (funext fun e => ?_)
    cases e
    case await => cases h : k.drops <;> simp [strip, h]
    case rest => simp only [strip, targetIdents_strips]
    case defaultVal => simp only [strip, targetIdents_strips]
    all_goals rfl
  unfold moduleConstSpans
  simp only [h, refs_strips hk, decls_strips hk, resolved_strips]
  congr 1
  funext r
  have : (Option.map (stripDecl k) (r.resolved (decls (analyze roots)))).any isConstDecl =
      (r.resolved (decls (analyze roots))).any isConstDecl := by
    cases r.resolved (decls (analyze roots)) <;> rfl
  rw [this]

/-! ## `moduleDiags` and the scopes -/

theorem map_any {α : Type} (o : Option α) (f : α → α) (p : α → Bool) (h : ∀ a, p (f a) = p a) :
    (o.map f).any p = o.any p := by cases o <;> simp [h]

theorem flatMap_strips {α : Type} {k : Strip} (hk : Whole k) (f g : Item → List α)
    (h1 : ∀ it, f (stripItem k it) = g it) (h2 : ∀ it, keepItem k it = false → g it = [])
    (roots : List Es) : (analyze (stripL k roots)).flatMap f = (analyze roots).flatMap g := by
  rw [analyze_strips hk]
  unfold keptI
  induction analyze roots with
  | nil => rfl
  | cons it l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.flatMap_cons, h1, ih]
    · rename_i h
      simp only [List.flatMap_cons, h2 it (by simpa using h), ih, List.nil_append]

/-- **The diagnostics of `moduleDiags` are the same** (source.module.top-level-await). -/
theorem moduleDiags_strip {k : Strip} (hk : Whole k) (roots : List Es) (sp : Span) (ex : List Ident) :
    moduleDiags ⟨stripL k roots, sp, ex⟩ = moduleDiags ⟨roots, sp, ex⟩ := by
  have hre : ∀ d : Decl, ((refs (analyze roots)).any fun r => (r.role == .assign || r.role == .update) &&
        (r.resolved ((decls (analyze roots)).map (stripDecl k))).any
          (fun d' => d'.sp == (stripDecl k d).sp)) =
      (refs (analyze roots)).any fun r => (r.role == .assign || r.role == .update) &&
        (r.resolved (decls (analyze roots))).any (fun d' => d'.sp == d.sp) := by
    intro d
    congr 1
    funext r
    rw [resolved_strips, map_any _ (stripDecl k) _ (fun _ => rfl)]
    rfl
  have htop : ∀ n : String, ((decls (analyze roots)).map (stripDecl k)).any
      (fun d => d.name == n && d.scope.tag == .outer) =
      (decls (analyze roots)).any (fun d => d.name == n && d.scope.tag == .outer) := by
    intro n; rw [List.any_map]; rfl
  unfold moduleDiags
  simp only [refs_strips hk, decls_strips hk, importDiags_strips, htop]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · congr 1
              · congr 1
                funext r
                rw [resolved_strips, Option.isSome_map]
              · refine filterMap_strips hk _ _ (fun it => ?_) (fun it h => ?_) roots
                · cases it <;> try rfl
                  simp only [stripItem, resolveIn_strips, Option.isSome_map]
                · cases it <;> first | rfl | (simp [keepItem] at h)
            · congr 1
              funext i
              rw [List.find?_map]
              show (match ((decls (analyze roots)).find?
                (fun d => d.name == i.name && d.scope.tag == .outer)).map (stripDecl k) with
                | some d => _ | none => _) = _
              cases (decls (analyze roots)).find? (fun d => d.name == i.name && d.scope.tag == .outer) with
              | none => rfl
              | some d =>
                simp only [Option.map_some]
                rw [show (stripDecl k d).init = stripL k d.init from rfl, initRune_strips]
                cases initRune d.init with
                | none => rfl
                | some x =>
                  obtain ⟨r, a⟩ := x
                  cases r <;> simp only [Option.map_some, stripCall, hre]
        · rw [List.filterMap_map]; rfl
      · unfold classRules
        refine flatMap_strips hk _ _ (fun it => ?_) (fun it h => ?_) roots
        · cases it <;> try rfl
          exact classDiags_strips hk _ _
        · cases it <;> first | rfl | (simp [keepItem] at h)
    · unfold perfDiags
      refine filterMap_strips hk _ _ (fun it => ?_) (fun it h => ?_) roots
      · cases it <;> try rfl
        rename_i d _ _ _
        cases d <;> rfl
      · cases it <;> first | rfl | (simp [keepItem] at h)
  · unfold referencedLocally
    simp only [refs_strips hk, decls_strips hk]
    congr 2
    funext r
    exact refWarns_strips k _ _ _ hre r

theorem laterDups_strips (k : Strip) (R : Decl → Decl → Bool)
    (hR : ∀ a b, R (stripDecl k a) (stripDecl k b) = R a b) : ∀ l seen : List Decl,
    SvelteStatic.Ctx.laterDups R (seen.map (stripDecl k)) (l.map (stripDecl k)) =
      (SvelteStatic.Ctx.laterDups R seen l).map (stripDecl k)
  | [], _ => rfl
  | b :: bs, seen => by
    have ih := laterDups_strips k R hR bs (seen ++ [b])
    simp only [List.map_append, List.map_cons, List.map_nil] at ih
    simp only [List.map_cons, SvelteStatic.Ctx.laterDups, List.map_append, ih]
    congr 1
    have : (seen.map (stripDecl k)).any (fun a => R a (stripDecl k b)) = seen.any (fun a => R a b) := by
      rw [List.any_map]; congr 1; funext a; exact hR a b
    rw [this]
    split <;> rfl

/-- **The rules about duplicates and class expressions are the same**
    (source.module.top-level-await). -/
theorem scopeDiags_strip {k : Strip} (hk : Whole k) (roots : List Es) (sp : Span) (ex : List Ident) :
    Pkg03Scoping02.moduleScopeDiags ⟨stripL k roots, sp, ex⟩ =
      Pkg03Scoping02.moduleScopeDiags ⟨roots, sp, ex⟩ := by
  unfold Pkg03Scoping02.moduleScopeDiags
  congr 1
  · unfold Pkg03Scoping02.moduleDuplicates Pkg03Scoping02.lexicalDecls
    rw [decls_strips hk, List.filter_map]
    have := laterDups_strips k (fun a b : Decl => a.name == b.name && decide (a.scope = b.scope))
      (fun _ _ => rfl) ((decls (analyze roots)).filter
        (fun d => d.form != .var_ && d.form != .typeImport)) []
    refine (congrArg (List.map _) this).trans ?_
    rw [List.map_map]; rfl
  · unfold Pkg03Scoping02.moduleClassRunes
    refine flatMap_strips hk _ _ (fun it => ?_) (fun it h => ?_) roots
    · cases it <;> try rfl
      simp only [stripItem, decls_strips hk, isModRuneRef, resolveIn_strips, Option.isNone_map]
      rfl
    · cases it <;> first | rfl | (simp [keepItem] at h)

/-! ## `await` in the argument of `$derived` -/

theorem isFunc_strips (k : Strip) (e : Es) : isFunc (strip k e) = isFunc e := by
  cases e
  case await => cases h : k.drops <;> simp [strip, h, isFunc]
  all_goals rfl

theorem awaitIn_strips {k : Strip} (hk : Whole k) (e : Es) : ∀ s, AwaitIn (strip k e) s → AwaitIn e s := by
  induction e using (measure (fun e : Es => sizeOf e)).wf.induction with
  | h e ih =>
    intro s h
    generalize he : strip k e = e' at h
    cases h with
    | here =>
      cases e
      case await a s' =>
        cases hd : k.drops <;> simp [strip, hd] at he
        rw [he.2]; exact .here
      all_goals simp [strip] at he
    | child hf hc hs =>
      subst he
      rw [isFunc_strips] at hf
      rw [children_strips hk, stripL_eq] at hc
      obtain ⟨c, hm, rfl⟩ := List.mem_map.mp hc
      exact .child hf hm (ih c (sizeOf_lt_of_mem_children hm) s hs)

theorem derivedFree_strips {k : Strip} (hk : Whole k) (roots : List Es) :
    derivedFree (analyze (stripL k roots)) = derivedFree (analyze roots) := by
  funext sp
  unfold derivedFree
  simp only [refs_strips hk, decls_strips hk, resolved_strips, Option.isNone_map]

/-- **The rewriting adds no `$derived` call with an `await`** (source.module.top-level-await). -/
theorem derivedAwait_strip {k : Strip} (hk : Whole k) (roots : List Es) {s : Span}
    (h : s ∈ derivedAwaitSpans (stripL k roots)) : s ∈ derivedAwaitSpans roots := by
  unfold derivedAwaitSpans at *
  obtain ⟨e', he', hs⟩ := List.mem_filterMap.mp h
  rw [nodesL_strips hk] at he'
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  obtain ⟨isp, args, o, heq, hf, a, ha, w, hw⟩ := derivedAwaitOf_some.mp hs
  rw [derivedFree_strips hk] at hf
  refine List.mem_filterMap.mpr ⟨e, he, derivedAwaitOf_some.mpr ?_⟩
  cases e
  case await => cases hd : k.drops <;> simp [strip, hd] at heq
  case call f args' o' sp' =>
    simp only [strip, Es.call.injEq] at heq
    obtain ⟨hc, rfl, rfl, rfl⟩ := heq
    cases f
    case ident n s' =>
      simp only [strip, Es.ident.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      rw [stripL_eq] at ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
      exact ⟨_, _, _, rfl, hf, b, hb, w, awaitIn_strips hk b w hw⟩
    case await => cases hd : k.drops <;> simp [strip, hd] at hc
    all_goals simp [strip] at hc
  all_goals simp [strip] at heq

/-- **The check of a module does not depend on its `await`s** (source.module.top-level-await), for
    every compile options object: if no `$derived(...)` call of the module has a suspending `await`
    in its argument, or `experimental.async` is set, the module with its `await`s rewritten has the
    same diagnostics. -/
theorem checkModuleFull_strip {k : Strip} (hk : Whole k) (roots : List Es) (sp : Span)
    (ex : List Ident) (side : SideTable) (co : OptValue) (filtered : List String)
    (h : ((co.get "experimental").get "async" == .bool true) = true ∨ derivedAwaitSpans roots = []) :
    checkModuleFull ⟨stripL k roots, sp, ex⟩ side co filtered =
      checkModuleFull ⟨roots, sp, ex⟩ side co filtered := by
  unfold checkModuleFull
  split
  · rfl
  · dsimp only
    rw [const_strip hk]
    congr 3
    unfold checkModuleU
    dsimp only
    rw [moduleDiags_strip hk, runeDiags_strip hk, scopeDiags_strip hk, traceGen_strip hk,
      creation_strip hk]
    congr 2
    rcases h with h | h
    · rw [h]; rfl
    · have h' : derivedAwaitSpans (stripL k roots) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro s hs
        have := derivedAwait_strip hk roots hs
        rw [h] at this; cases this
      rw [h, h']

end SvelteStatic.Pkg01SourceText04
