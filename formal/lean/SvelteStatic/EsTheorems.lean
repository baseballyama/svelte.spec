/-
  Annex D.5 (SvelteStatic): theorems about the scope analysis of JavaScript fragments
  (`SvelteStatic/EsScope.lean`, sec-annex-d-static-es). They hold for every syntax tree that the
  ECMAScript oracle may give (`Es` is a parameter, never an axiom).

  The analysis records every occurrence with its context (scope chain and enclosing function
  bodies). `walk_ok` shows, by structural recursion over the tree, that every context of an
  occurrence is reached from the context of the root by the steps of `Step` (entering a scope,
  entering a function body, setting a flag), and that every declaration is declared where
  ECMA-262 and sec-scope-tree say: the parameters of a function in the scope of its parameters,
  a `catch` parameter in the scope of its `catch` clause, the name of a class expression in its
  class scope and the name of a function expression in a scope of its own; no other declaration
  is in a class scope. From these:

  * `analyze_functionDepth` (sec-functiondepth step 5 and its NOTE): the function bodies that
    enclose an occurrence are exactly the function-body and static-block scopes of its scope
    chain, in order; blocks, `for`, `switch`, `catch`, class and parameter scopes do not count;
  * `analyze_chain_outer`: every scope chain ends with the scope in which the fragments occur;
  * `decl_scope_param`, `decl_scope_catch`, `decl_scope_fnName`, `decl_scope_class_only`,
    `decl_scope_var` (sec-scope-tree items 4 and 6, scope.duplicate, scope.class-expression,
    ECMA-262 VarScopedDeclarations);
  * `resolveIn_innermost` (sec-resolvebinding): resolution finds the innermost scope of the chain
    that declares the name.
-/
import SvelteStatic.EsScope

namespace SvelteStatic

open SvelteCore

namespace Es

/-! ## Contexts and steps -/

/-- The context of an occurrence, if it has one (sec-scope-tree item 4). -/
def Item.ctx? : Item → Option Ctx
  | .decl _ _ _ c _ | .ref _ _ _ c _ _ _ | .await _ c _ | .classExpr _ _ c | .classNode _ _ _ c
  | .newClass _ c => some c
  | .arrowAwait _ | .label _ => none

/-- One step from the context of a node to the context of a node inside it (sec-scope-tree item
    4, sec-functiondepth): entering a scope that is not a function body, entering a function
    body or static block (which is also an enclosing function body), entering a function node
    (its parameters and body are contained in it, state.warn.referenced-locally,
    scope.arguments), or changing the flags (`c'` differs from `c` only in its flags). -/
inductive Step : Ctx → Ctx → Prop where
  | push (c : Ctx) (s : ScopeId) (hb : s.isBody = false) (ho : s.tag ≠ .outer) : Step c (c.push s)
  | enter (c : Ctx) (s : ScopeId) (a e : Bool) (hb : s.isBody = true) : Step c (c.enter s a e)
  | fn (c : Ctx) (sp : Span) (a : Bool) : Step c (c.enterFn sp a)
  | flags (c c' : Ctx) (h1 : c'.chain = c.chain) (h2 : c'.fns = c.fns) (h3 : c'.encl = c.encl) :
      Step c c'

/-- The contexts reachable by steps (reflexive-transitive closure of `Step`, sec-scope-tree
    item 4, sec-functiondepth). -/
inductive Reach : Ctx → Ctx → Prop where
  | refl (c : Ctx) : Reach c c
  | head {a b c : Ctx} : Step a b → Reach b c → Reach a c

/-- The innermost scope of a context (sec-scope-tree item 4). -/
def Ctx.headTag (c : Ctx) : ScopeTag := (headScope c.chain).tag

/-- The contexts in which the analysis is not directly in a class scope (only the name of the
    class expression is declared there, sec-scope-tree item 6). -/
def HeadOk (c : Ctx) : Prop := c.headTag ≠ .classScope

/-- The contexts in which a node is walked in mode `m`: the bindings of the parameters of a
    function are walked in the scope of the parameters, those of a `catch` clause in the scope of
    the clause; the names of class and function expressions are not walked as patterns
    (sec-scope-tree item 4, scope.duplicate). -/
def ModeOk : Mode → Ctx → Prop
  | .decl .parameter _, c => c.headTag = .fnParams
  | .decl .catchParameter _, c => c.headTag = .catchScope
  | .decl .className _, _ => False
  | .decl .functionName _, _ => False
  | _, _ => True

/-- Where a declaration of form `f` in context `c` is declared (sec-scope-tree items 4 and 6). -/
def DeclOk : DeclForm → Ctx → Prop
  | .parameter, c => c.headTag = .fnParams
  | .catchParameter, c => c.headTag = .catchScope
  | .className, c => c.headTag = .classScope
  | .functionName, c => c.headTag = .fnName
  | _, c => c.headTag ≠ .classScope

/-- What `walk_ok` states of an occurrence of a walk from context `c` (sec-scope-tree items 4
    and 6). -/
def Ok (c : Ctx) (it : Item) : Prop :=
  (∀ c', it.ctx? = some c' → Reach c c') ∧
  (∀ n sp f c' i, it = .decl n sp f c' i → DeclOk f c')

theorem Ok.lift {c c2 : Ctx} {it : Item} (hs : Step c c2) (h : Ok c2 it) : Ok c it :=
  ⟨fun c' h' => Reach.head hs (h.1 c' h'), h.2⟩

theorem okAll_lift {c c2 : Ctx} {l : List Item} (hs : Step c c2) (h : ∀ it ∈ l, Ok c2 it) :
    ∀ it ∈ l, Ok c it := fun it hm => (h it hm).lift hs

theorem okAll_append {c : Ctx} {l₁ l₂ : List Item} (h₁ : ∀ it ∈ l₁, Ok c it)
    (h₂ : ∀ it ∈ l₂, Ok c it) : ∀ it ∈ l₁ ++ l₂, Ok c it := by
  intro it hm
  rcases List.mem_append.mp hm with h | h
  · exact h₁ it h
  · exact h₂ it h

theorem okAll_nil {c : Ctx} : ∀ it ∈ ([] : List Item), Ok c it := by simp

/-- An occurrence in the context itself that is not a declaration. -/
theorem ok_here {c : Ctx} {it : Item} (h1 : it.ctx? = some c ∨ it.ctx? = none)
    (h2 : ∀ n sp f c' i, it ≠ .decl n sp f c' i) : Ok c it := by
  refine ⟨fun c' h' => ?_, fun n sp f c' i h => absurd h (h2 n sp f c' i)⟩
  rcases h1 with h1 | h1
  · rw [h1] at h'; cases h'; exact Reach.refl _
  · rw [h1] at h'; cases h'

theorem ok_ref {c : Ctx} {n : String} {sp : Span} {r : RefRole} {h u p : Bool} :
    Ok c (.ref n sp r c h u p) := ok_here (.inl rfl) (by intros; simp)

theorem ok_decl {c : Ctx} {n : String} {sp : Span} {f : DeclForm} {i : List Es}
    (h : DeclOk f c) : Ok c (.decl n sp f c i) := by
  refine ⟨fun c' h' => ?_, fun n' sp' f' c' i' he => ?_⟩
  · simp [Item.ctx?] at h'; subst h'; exact Reach.refl _
  · cases he; exact h

theorem headOk_push {c : Ctx} {s : ScopeId} (h : s.tag ≠ .classScope) : HeadOk (c.push s) := by
  simpa [HeadOk, Ctx.headTag, Ctx.push, headScope] using h

theorem headOk_enter {c : Ctx} {s : ScopeId} {a e : Bool} (h : s.tag ≠ .classScope) :
    HeadOk (c.enter s a e) := by
  simpa [HeadOk, Ctx.headTag, Ctx.enter, headScope] using h


theorem step_push {c : Ctx} {sp : Span} {t : ScopeTag} (hb : t ≠ .fnBody ∧ t ≠ .staticBlock)
    (ho : t ≠ .outer) : Step c (c.push ⟨sp, t⟩) :=
  Step.push c ⟨sp, t⟩ (by cases t <;> simp_all [ScopeId.isBody] <;> decide) ho

/-- Entering a scope of tag `t` other than a function body, static block or the outer scope. -/
theorem step_tag (c : Ctx) (sp : Span) (t : ScopeTag)
    (h : (t == .fnBody || t == .staticBlock || t == .outer) = false) : Step c (c.push ⟨sp, t⟩) := by
  refine Step.push c ⟨sp, t⟩ ?_ ?_
  · cases t <;> simp_all [ScopeId.isBody]
  · intro ho; subst ho; exact absurd h (by decide)

theorem headOk_tag (c : Ctx) (sp : Span) (t : ScopeTag) (h : (t == .classScope) = false) :
    HeadOk (c.push ⟨sp, t⟩) := by
  show t ≠ .classScope
  intro he; subst he; exact absurd h (by decide)

theorem headOk_enter_tag (c : Ctx) (sp : Span) (t : ScopeTag) (a e : Bool)
    (h : (t == .classScope) = false) : HeadOk (c.enter ⟨sp, t⟩ a e) := by
  show t ≠ .classScope
  intro he; subst he; exact absurd h (by decide)

theorem step_enter_body {c : Ctx} {sp : Span} {a e : Bool} :
    Step c (c.enter ⟨sp, .fnBody⟩ a e) := Step.enter c _ a e (by simp only [ScopeId.isBody]; decide)

/-- The arguments of `$derived` and `$inspect`. -/
theorem step_tracked {c : Ctx} {e : Es} : Step c (c.tracked e) := Step.flags _ _ rfl rfl rfl

theorem step_default {c : Ctx} {b : Bool} : Step c { c with propsDefault := b } :=
  Step.flags _ _ rfl rfl rfl

theorem step_bindable {c : Ctx} {b : Bool} : Step c { c with bindable := b } :=
  Step.flags _ _ rfl rfl rfl

theorem modeOk_base {m : Mode} {c : Ctx} (h : ModeOk m c) : ModeOk m.base c := by
  cases m <;> simp_all [Mode.base, ModeOk]

theorem modeOk_chain {m : Mode} {c c' : Ctx} (he : c'.chain = c.chain) (h : ModeOk m c) :
    ModeOk m c' := by
  cases m with
  | decl f i => cases f <;> simp_all [ModeOk, Ctx.headTag]
  | _ => trivial

theorem headOk_chain {c c' : Ctx} (he : c'.chain = c.chain) (h : HeadOk c) : HeadOk c' := by
  simpa [HeadOk, Ctx.headTag, he] using h

theorem declOk_of {c : Ctx} {f : DeclForm} {i : List Es} (hc : HeadOk c)
    (hm : ModeOk (.decl f i) c) : DeclOk f c := by
  cases f <;> simp_all [ModeOk, DeclOk, HeadOk]

theorem ok_awaitItems {c : Ctx} {sp : Span} : ∀ it ∈ awaitItems sp c, Ok c it := by
  intro it h
  simp only [awaitItems, List.mem_cons] at h
  rcases h with h | h
  · subst h; exact ok_here (.inl rfl) (by intros; simp)
  · split at h
    · split at h
      · simp at h; subst h; exact ok_here (.inr rfl) (by intros; simp)
      · simp at h
    · simp at h

theorem reach_push_if {c : Ctx} {b : Bool} {s : ScopeId} (hs : Step c (c.push s)) :
    Reach c (if b then c.push s else c) := by
  split
  · exact Reach.head hs (Reach.refl _)
  · exact Reach.refl _

theorem Reach.trans {a b c : Ctx} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  induction h₁ with
  | refl => exact h₂
  | head s _ ih => exact Reach.head s (ih h₂)

theorem okAll_reach {c c2 : Ctx} {l : List Item} (hr : Reach c c2) (h : ∀ it ∈ l, Ok c2 it) :
    ∀ it ∈ l, Ok c it :=
  fun it hm => ⟨fun c' h' => hr.trans ((h it hm).1 c' h'), (h it hm).2⟩

/-- The body of a labelled statement: the same scope, or that of a reactive statement. -/
theorem reach_label {c : Ctx} {d : Bool} {sp : Span} : Reach c (c.label d sp) := by
  unfold Ctx.label; exact reach_push_if (step_tag _ _ _ rfl)

theorem headOk_label {c : Ctx} {d : Bool} {sp : Span} (h : HeadOk c) : HeadOk (c.label d sp) := by
  unfold Ctx.label
  split
  · exact headOk_push (by simp)
  · exact h

theorem headOk_if_push {c : Ctx} {b : Bool} {sp : Span} {t : ScopeTag} (hc : HeadOk c)
    (ht : t ≠ .classScope) : HeadOk (if b then c.push ⟨sp, t⟩ else c) := by
  split
  · exact headOk_push ht
  · exact hc

mutual

/-- Every occurrence of the analysis of a node is in a context reached from the context of the
    node, and every declaration is declared where `DeclOk` says (sec-scope-tree items 4 and 6). -/
theorem walk_ok : ∀ (m : Mode) (c : Ctx) (e : Es), HeadOk c → ModeOk m c →
    ∀ it ∈ walk m c e, Ok c it
  | m, c, .ident n sp, hc, hm => by
    cases m with
    | decl f i =>
      intro it h; simp only [walk, List.mem_singleton] at h; subst h
      exact ok_decl (declOk_of hc hm)
    | _ => intro it h; simp only [walk, List.mem_singleton] at h; subst h; exact ok_ref
  | m, c, .leaf _ _, _, _ => by cases m <;> simp [walk]
  | m, c, .lit _ _, _, _ => by cases m <;> simp [walk]
  | m, c, .node _ ks _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact walkList_ok .expr c ks hc trivial
  | m, c, .call callee args _ _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | refine okAll_append (walk_ok .expr c callee hc trivial) ?_
        split
        · exact okAll_lift step_tracked (walkList_ok .expr _ args (headOk_chain (c := c) rfl hc) trivial)
        · exact walkList_ok .expr c args hc trivial
  | m, c, .new callee args sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | refine okAll_append (okAll_append ?_ (walk_ok .expr c callee hc trivial))
          (walkList_ok .expr c args hc trivial)
        split
        · intro it h; simp at h; subst h; exact ok_here (.inl rfl) (by intros; simp)
        · exact okAll_nil
  | m, c, .member o p _ _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append (walk_ok _ c o hc trivial) (walkList_ok .expr c p hc trivial)
  | m, c, .assign op t v _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | refine okAll_append ?_ (walk_ok .expr c v hc trivial)
        split
        · exact walk_ok _ c t hc trivial
        · exact walk_ok _ c t hc trivial
  | m, c, .update t _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact walk_ok _ c t hc trivial
  | m, c, .await a sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append ok_awaitItems (walk_ok .expr c a hc trivial)
  | m, c, .func k name params body exprBody sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | have hr1 : Reach c (if (k == .expression && !name.isEmpty) = true then
            c.push ⟨sp, .fnName⟩ else c) :=
          reach_push_if (step_tag _ sp .fnName rfl)
        have hh1 : HeadOk (if (k == .expression && !name.isEmpty) = true then
            c.push ⟨sp, .fnName⟩ else c) := headOk_if_push hc (by simp)
        refine okAll_append (okAll_append ?_ ?_) ?_
        · intro it h
          simp only [List.mem_flatMap] at h
          obtain ⟨i, _, h⟩ := h
          split at h
          · simp at h; subst h; exact ok_decl hc
          · split at h
            · simp at h; subst h
              exact Ok.lift (step_tag _ sp .fnName rfl)
                (ok_decl (by simp [DeclOk, Ctx.headTag, Ctx.push, headScope]))
            · simp at h
        · refine okAll_reach hr1 (okAll_lift (Step.fn _ sp (k == .arrow))
            (okAll_lift (step_tag _ sp .fnParams rfl) ?_))
          exact walkList_ok _ _ params (headOk_tag _ sp .fnParams rfl)
            (by simp [ModeOk, Ctx.headTag, Ctx.push, headScope])
        · refine okAll_reach hr1 (okAll_lift (Step.fn _ sp (k == .arrow)) (okAll_lift (step_tag _ sp .fnParams rfl)
            (okAll_lift (step_enter_body (sp := sp) (a := k == .arrow) (e := exprBody)) ?_)))
          exact walkList_ok .expr _ body (headOk_enter_tag _ sp .fnBody _ _ rfl) trivial
  | m, c, .cls decl name sup members sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | have hr1 : Reach c (if (!decl && !name.isEmpty) = true then
            c.push ⟨sp, .classScope⟩ else c) :=
          reach_push_if (step_tag _ sp .classScope rfl)
        refine okAll_append (okAll_append (okAll_append ?_ ?_) ?_) ?_
        · intro it h
          simp only [List.mem_flatMap] at h
          obtain ⟨i, _, h⟩ := h
          split at h
          · simp at h; subst h; exact ok_decl hc
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            rcases h with h | h
            · subst h; exact ok_here (.inl rfl) (by intros; simp)
            · subst h
              exact Ok.lift (step_tag _ sp .classScope rfl)
                (ok_decl (by simp [DeclOk, Ctx.headTag, Ctx.push, headScope]))
        · intro it h; simp at h; subst h; exact ok_here (.inl rfl) (by intros; simp)
        · exact okAll_reach hr1 (okAll_lift (step_tag _ sp .classBody rfl)
            (walkList_ok .expr _ sup (headOk_tag _ sp .classBody rfl) trivial))
        · exact okAll_reach hr1 (okAll_lift (step_tag _ sp .classBody rfl)
            (walkList_ok .expr _ members (headOk_tag _ sp .classBody rfl) trivial))
  | m, c, .field _ _ ke v _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append (walkList_ok .expr c ke hc trivial) (walkList_ok .expr c v hc trivial)
  | m, c, .method _ _ _ ke f _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append (walkList_ok .expr c ke hc trivial) (walk_ok .expr c f hc trivial)
  | m, c, .staticBlock body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_lift (Step.enter c ⟨sp, .staticBlock⟩ false false
          (by simp only [ScopeId.isBody]; decide))
          (walkList_ok .expr _ body (headOk_enter_tag _ sp .staticBlock _ _ rfl) trivial)
  | m, c, .objectPat ps _, hc, hm => by
    simp only [walk]
    have hb := modeOk_base hm
    split
    · exact walkList_ok _ c ps hc trivial
    · exact walkList_ok _ c ps hc trivial
    · exact walkList_ok _ c ps hc (by simp_all)
  | m, c, .arrayPat es _, hc, hm => by
    simp only [walk]
    have hb := modeOk_base hm
    split
    · exact walkList_ok _ c es hc trivial
    · exact walkList_ok _ c es hc trivial
    · exact walkList_ok _ c es hc (by simp_all)
  | m, c, .property ke v _, hc, hm => by
    simp only [walk]
    exact okAll_append (walkList_ok .expr c ke hc trivial) (walk_ok _ c v hc (modeOk_base hm))
  | m, c, .defaultVal t v _, hc, hm => by
    cases m with
    | decl f i =>
      simp only [walk]
      exact okAll_append (okAll_lift step_bindable (walk_ok _ _ t (headOk_chain (c := c) rfl hc)
          (modeOk_chain (c := c) rfl hm)))
        (okAll_lift step_default (walk_ok .expr _ v (headOk_chain (c := c) rfl hc) trivial))
    | _ =>
      simp only [walk]
      exact okAll_append (walk_ok _ c t hc trivial) (walk_ok .expr c v hc trivial)
  | m, c, .rest a _, hc, hm => by
    simp only [walk]
    exact walk_ok _ c a hc (modeOk_base hm)
  | m, c, .varDecl k ds _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact walkDecls_ok k c ds hc
  | m, c, .declarator t i _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append (walk_ok _ c t hc trivial) (walkList_ok .expr c i hc trivial)
  | m, c, .block body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_lift (step_tag _ sp .block rfl)
          (walkList_ok .expr _ body (headOk_tag _ sp .block rfl) trivial)
  | m, c, .forStmt head body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_lift (step_tag _ sp .forScope rfl)
          (okAll_append (walkList_ok .expr _ head (headOk_tag _ sp .forScope rfl) trivial)
            (walk_ok .expr _ body (headOk_tag _ sp .forScope rfl) trivial))
  | m, c, .forInOf isAwait l r body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | refine okAll_append (okAll_append (okAll_append ?_ ?_) ?_) ?_
        · split
          · intro it h; simp at h; subst h; exact ok_here (.inl rfl) (by intros; simp)
          · exact okAll_nil
        · exact okAll_lift (step_tag _ sp .forScope rfl)
            (walk_ok _ _ l (headOk_tag _ sp .forScope rfl) trivial)
        · exact okAll_lift (step_tag _ sp .forScope rfl)
            (walk_ok .expr _ r (headOk_tag _ sp .forScope rfl) trivial)
        · exact okAll_lift (step_tag _ sp .forScope rfl)
            (walk_ok .expr _ body (headOk_tag _ sp .forScope rfl) trivial)
  | m, c, .catchClause ps body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_lift (step_tag _ sp .catchScope rfl)
          (okAll_append (walkList_ok _ _ ps (headOk_tag _ sp .catchScope rfl)
              (by simp [ModeOk, Ctx.headTag, Ctx.push, headScope]))
            (walkList_ok .expr _ body (headOk_tag _ sp .catchScope rfl) trivial))
  | m, c, .switchStmt d cs sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | exact okAll_append (walk_ok .expr c d hc trivial)
          (okAll_lift (step_tag _ sp .switchScope rfl)
            (walkList_ok .expr _ cs (headOk_tag _ sp .switchScope rfl) trivial))
  | m, c, .labeled dollar body sp, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | refine okAll_append ?_ (okAll_reach reach_label (walk_ok .expr _ body (headOk_label hc) trivial))
        split
        · intro it h; simp at h; subst h; exact ok_here (.inr rfl) (by intros; simp)
        · exact okAll_nil
  | m, c, .importDecl _ specs _ _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | intro it h
        simp only [List.mem_map] at h
        obtain ⟨⟨i, t⟩, _, h⟩ := h
        subst h
        exact ok_decl (by cases t <;> exact hc)
  | m, c, .exportNamed ls _, hc, _ => by
    cases m <;> simp only [walk] <;> first
      | exact okAll_nil
      | intro it h
        simp only [List.mem_flatMap] at h
        obtain ⟨x, _, h⟩ := h
        split at h
        · simp at h; subst h; exact ok_ref
        · simp at h

/-- `walk_ok` for a list of nodes. -/
theorem walkList_ok : ∀ (m : Mode) (c : Ctx) (es : List Es), HeadOk c → ModeOk m c →
    ∀ it ∈ walkList m c es, Ok c it
  | _, _, [], _, _ => by simp [walkList]
  | m, c, e :: es, hc, hm => by
    simp only [walkList]
    exact okAll_append (walk_ok m c e hc hm) (walkList_ok m c es hc hm)

/-- `walk_ok` for the declarators of a variable declaration. -/
theorem walkDecls_ok : ∀ (k : VarKind) (c : Ctx) (ds : List Es), HeadOk c →
    ∀ it ∈ walkDecls k c ds, Ok c it
  | _, _, [], _ => by simp [walkDecls]
  | k, c, e :: ds, hc => by
    cases e with
    | declarator t i _ =>
      simp only [walkDecls]
      exact okAll_append (okAll_append (walk_ok _ c t hc (by cases k <;> trivial))
        (walkList_ok .expr c i hc trivial)) (walkDecls_ok k c ds hc)
    | _ =>
      simp only [walkDecls]
      exact okAll_append (walk_ok .expr c _ hc trivial) (walkDecls_ok k c ds hc)

end

/-! ## Well-formed contexts -/

/-- The invariant of the contexts of the analysis: the scope chain ends with the scope in which
    the fragments occur, which occurs only there, and the enclosing function bodies are the
    function-body and static-block scopes of the chain, in order (sec-functiondepth). -/
def Wf (c : Ctx) : Prop :=
  (∃ l, c.chain = l ++ [outerScope] ∧ ∀ s ∈ l, s.tag ≠ .outer) ∧
  c.fns.map FnInfo.sp = (c.chain.filter ScopeId.isBody).map ScopeId.sp

theorem wf_root : Wf Ctx.root :=
  ⟨⟨[], rfl, by simp⟩, rfl⟩

theorem isBody_tag {s : ScopeId} (h : s.isBody = true) : s.tag ≠ .outer := by
  obtain ⟨sp, t⟩ := s
  cases t <;> simp only [ScopeId.isBody] at h ⊢ <;> revert h <;> decide

theorem Step.wf {a b : Ctx} (st : Step a b) (h : Wf a) : Wf b := by
  obtain ⟨⟨l, hl, hl2⟩, hf⟩ := h
  cases st with
  | push s hb ho =>
    refine ⟨⟨s :: l, by simp [Ctx.push, hl], ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx; exact ho
      · exact hl2 x hx
    · simp [Ctx.push, hb, hf]
  | enter s a e hb =>
    refine ⟨⟨s :: l, by simp [Ctx.enter, hl], ?_⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst hx; exact isBody_tag hb
      · exact hl2 x hx
    · simp [Ctx.enter, hb, hf]
  | fn sp a => exact ⟨⟨l, by simpa [Ctx.enterFn] using hl, by simpa [Ctx.enterFn] using hl2⟩,
      by simpa [Ctx.enterFn] using hf⟩
  | flags c' h1 h2 _ => exact ⟨⟨l, h1 ▸ hl, hl2⟩, h2 ▸ h1 ▸ hf⟩

theorem Reach.wf {a b : Ctx} (r : Reach a b) (h : Wf a) : Wf b := by
  induction r with
  | refl => exact h
  | head st _ ih => exact ih (st.wf h)

theorem headOk_root : HeadOk Ctx.root := by
  simp [HeadOk, Ctx.headTag, Ctx.root, headScope, outerScope]

/-- Every occurrence of the analysis is `Ok` from the root context. -/
theorem analyze_ok (roots : List Es) : ∀ it ∈ analyze roots, Ok Ctx.root it :=
  walkList_ok .expr Ctx.root roots headOk_root trivial

theorem analyze_wf {roots : List Es} {it : Item} (h : it ∈ analyze roots) {c : Ctx}
    (hc : it.ctx? = some c) : Wf c :=
  ((analyze_ok roots it h).1 c hc).wf wf_root

/-! ## Main theorems -/

/-- sec-functiondepth step 5 and its NOTE: the function bodies that enclose an occurrence of the
    analysis (the bodies of function declarations, function expressions, methods, accessors,
    arrow functions, and class static blocks) are exactly the function-body and static-block
    scopes of its scope chain, innermost first; blocks, `for`, `switch`, `catch`, class and
    parameter scopes do not count. So the FunctionDepth of an occurrence inside the fragments
    is the number of those scopes. -/
theorem analyze_functionDepth (roots : List Es) (it : Item) (h : it ∈ analyze roots) (c : Ctx)
    (hc : it.ctx? = some c) :
    c.fns.map FnInfo.sp = (c.chain.filter ScopeId.isBody).map ScopeId.sp ∧
    c.fns.length = (c.chain.filter ScopeId.isBody).length := by
  have hw := (analyze_wf h hc).2
  refine ⟨hw, ?_⟩
  have := congrArg List.length hw
  simpa using this

/-- sec-scope-tree item 4, sec-resolvebinding: every scope chain of the analysis ends with the
    scope in which the fragments occur (whose parent is the scope chain of the component), and
    no scope created inside the fragments is that scope. -/
theorem analyze_chain_outer (roots : List Es) (it : Item) (h : it ∈ analyze roots) (c : Ctx)
    (hc : it.ctx? = some c) :
    ∃ l, c.chain = l ++ [outerScope] ∧ ∀ s ∈ l, s.tag ≠ .outer :=
  (analyze_wf h hc).1

theorem analyze_declOk {roots : List Es} {n : String} {sp : Span} {f : DeclForm} {c : Ctx}
    {i : List Es} (h : Item.decl n sp f c i ∈ analyze roots) : DeclOk f c :=
  (analyze_ok roots _ h).2 n sp f c i rfl

theorem declScopeOf_lex {f : DeclForm} (c : Ctx) (h : f ≠ .var_) :
    declScopeOf f c = headScope c.chain := by
  unfold declScopeOf
  cases f <;> first | exact absurd rfl h | rfl

/-- sec-scope-tree item 4 (the scope of the parameters, NOTE of sec-functiondepth): a parameter
    of a function is declared in the scope of the parameters of the function. -/
theorem decl_scope_param {roots : List Es} {n : String} {sp : Span} {c : Ctx} {i : List Es}
    (h : Item.decl n sp .parameter c i ∈ analyze roots) :
    (declScopeOf .parameter c).tag = .fnParams := by
  rw [declScopeOf_lex c (by decide)]; exact analyze_declOk h

/-- ECMA-262 CatchClause (sec-scope-tree item 4): the parameter of a `catch` clause is declared
    in the scope of the clause. -/
theorem decl_scope_catch {roots : List Es} {n : String} {sp : Span} {c : Ctx} {i : List Es}
    (h : Item.decl n sp .catchParameter c i ∈ analyze roots) :
    (declScopeOf .catchParameter c).tag = .catchScope := by
  rw [declScopeOf_lex c (by decide)]; exact analyze_declOk h

/-- ECMA-262 InstantiateOrdinaryFunctionExpression (sec-scope-tree item 4): the name of a named
    function expression is declared in a scope of its own, between the enclosing scope and the
    scope of the parameters. -/
theorem decl_scope_fnName {roots : List Es} {n : String} {sp : Span} {c : Ctx} {i : List Es}
    (h : Item.decl n sp .functionName c i ∈ analyze roots) :
    (declScopeOf .functionName c).tag = .fnName := by
  rw [declScopeOf_lex c (by decide)]; exact analyze_declOk h

theorem varScope_isVar (ch : List ScopeId) : (varScope ch).isVarScope = true := by
  unfold varScope
  cases hf : ch.find? ScopeId.isVarScope with
  | none => rfl
  | some x => exact List.find?_some hf

theorem isVar_not_class {s : ScopeId} (h : s.isVarScope = true) : s.tag ≠ .classScope := by
  obtain ⟨sp, t⟩ := s
  cases t <;> simp only [ScopeId.isVarScope] at h ⊢ <;> revert h <;> decide

/-- sec-scope-tree item 6 and scope.class-expression: the class scope of a named class
    expression declares the name of the class and nothing else. -/
theorem decl_scope_class_only {roots : List Es} {n : String} {sp : Span} {f : DeclForm}
    {c : Ctx} {i : List Es} (h : Item.decl n sp f c i ∈ analyze roots) :
    (declScopeOf f c).tag = .classScope ↔ f = .className := by
  have hd := analyze_declOk h
  constructor
  · intro ht
    cases f with
    | var_ => exact absurd ht (isVar_not_class (varScope_isVar _))
    | className => rfl
    | parameter => rw [declScopeOf_lex c (by decide)] at ht; simp_all [DeclOk, Ctx.headTag]
    | catchParameter => rw [declScopeOf_lex c (by decide)] at ht; simp_all [DeclOk, Ctx.headTag]
    | functionName => rw [declScopeOf_lex c (by decide)] at ht; simp_all [DeclOk, Ctx.headTag]
    | _ => rw [declScopeOf_lex c (by decide)] at ht; exact absurd ht hd
  · intro hf; subst hf; rw [declScopeOf_lex c (by decide)]; exact hd

theorem find_split (ch : List ScopeId) (hx : ∃ x ∈ ch, x.isVarScope = true) :
    ∃ l r, ch = l ++ varScope ch :: r ∧ ∀ s ∈ l, s.isVarScope = false := by
  induction ch with
  | nil => simp at hx
  | cons a ch ih =>
    by_cases ha : a.isVarScope = true
    · refine ⟨[], ch, ?_, by simp⟩
      simp [varScope, ha]
    · have ha' : a.isVarScope = false := by simpa using ha
      obtain ⟨x, hxm, hxv⟩ := hx
      have hx' : ∃ x ∈ ch, x.isVarScope = true := by
        rcases List.mem_cons.mp hxm with e | e
        · subst e; exact absurd hxv ha
        · exact ⟨x, e, hxv⟩
      obtain ⟨l, r, he, hl⟩ := ih hx'
      have hv : varScope (a :: ch) = varScope ch := by
        simp [varScope, ha']
      refine ⟨a :: l, r, ?_, ?_⟩
      · rw [hv]; simp [← he]
      · intro s hs
        rcases List.mem_cons.mp hs with e | e
        · subst e; exact ha'
        · exact hl s e

theorem not_var_not_body {s : ScopeId} (h : s.isVarScope = false) : s.isBody = false := by
  obtain ⟨sp, t⟩ := s
  cases t <;> simp only [ScopeId.isBody, ScopeId.isVarScope] at h ⊢ <;> revert h <;> decide

/-- ECMA-262 VarScopedDeclarations (sec-scope-tree item 4): a `var` declaration is declared in
    the nearest function body, class static block or scope of the fragment that encloses it; the
    scopes between the declaration and that scope are not function bodies, so the declaration has
    the FunctionDepth of the place where it is written (sec-functiondepth). -/
theorem decl_scope_var {roots : List Es} {n : String} {sp : Span} {c : Ctx} {i : List Es}
    (h : Item.decl n sp .var_ c i ∈ analyze roots) :
    ∃ l r, c.chain = l ++ declScopeOf .var_ c :: r ∧ (declScopeOf .var_ c).isVarScope = true ∧
      ∀ s ∈ l, s.isVarScope = false ∧ s.isBody = false := by
  obtain ⟨⟨l0, hl0, _⟩, _⟩ := analyze_wf h rfl
  have hx : ∃ x ∈ c.chain, x.isVarScope = true := ⟨outerScope, by simp [hl0], rfl⟩
  obtain ⟨l, r, he, hl⟩ := find_split c.chain hx
  have hd : declScopeOf .var_ c = varScope c.chain := rfl
  refine ⟨l, r, hd ▸ he, hd ▸ varScope_isVar _, fun s hs => ⟨hl s hs, not_var_not_body (hl s hs)⟩⟩

/-- sec-resolvebinding: resolution inside the fragments finds a declaration of the name in the
    innermost scope of the chain that declares it; no scope inside that one declares the name. -/
theorem resolveIn_innermost (ds : List Decl) (n : String) :
    ∀ (ch : List ScopeId) (d : Decl), resolveIn ds ch n = some d →
      ∃ l r, ch = l ++ d.scope :: r ∧ d ∈ ds ∧ d.name = n ∧
        ∀ s ∈ l, ∀ d' ∈ ds, d'.scope = s → d'.name ≠ n
  | [], d, h => by simp [resolveIn] at h
  | s :: ch, d, h => by
    simp only [resolveIn] at h
    split at h
    · rename_i d0 hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [frameOf, List.mem_filter, decide_eq_true_eq] at hm
      refine ⟨[], ch, by simp [hm.2], hm.1, by simpa using hp, by simp⟩
    · rename_i hf
      obtain ⟨l, r, he, hd, hn, hl⟩ := resolveIn_innermost ds n ch d h
      refine ⟨s :: l, r, by simp [he], hd, hn, ?_⟩
      intro s' hs' d' hd' hsc
      rcases List.mem_cons.mp hs' with e | e
      · subst e
        have := List.find?_eq_none.mp hf d'
          (by simp only [frameOf, List.mem_filter, decide_eq_true_eq]; exact ⟨hd', hsc⟩)
        simpa using this
      · exact hl s' e d' hd' hsc

/-- sec-resolvebinding: when resolution inside the fragments finds nothing, no scope of the chain
    declares the name (the reference is resolved in the scopes of the component). -/
theorem resolveIn_none (ds : List Decl) (n : String) :
    ∀ (ch : List ScopeId), resolveIn ds ch n = none →
      ∀ s ∈ ch, ∀ d ∈ ds, d.scope = s → d.name ≠ n
  | [], _ => by simp
  | s :: ch, h => by
    simp only [resolveIn] at h
    split at h
    · cases h
    · rename_i hf
      intro s' hs' d hd hsc
      rcases List.mem_cons.mp hs' with e | e
      · subst e
        have := List.find?_eq_none.mp hf d
          (by simp only [frameOf, List.mem_filter, decide_eq_true_eq]; exact ⟨hd, hsc⟩)
        simpa using this
      · exact resolveIn_none ds n ch h s' e d hd hsc

end Es

end SvelteStatic
