/-
  Annex D.3 (SvelteStatic), package 11-bindings-02: the early errors of the `bind:` directive
  (sec-bind-directive-early-errors) as a relation on the directives of a component, and the proof
  that `check` reports exactly them. The requirements, one by one, are in
  `Pkg11Bindings02Rules.lean`.

  * The notions of the clause, on the shapes of the binding expression and not on the functions of
    the model: `Bare`, `InnermostObject`, `InParens`, `Reference`, `Member`, `Sequence`,
    `Parenthesized`, `ConstantBinding`, `AssignError`.
  * `target_reference`, `target_member`, `target_sequence`, `target_invalid`: `Ctx.bindTarget`
    computes them, for every answer of the syntax oracle.
  * `Reported`: which directive gives which error; `mem_checkBinds_iff` for the rule, and
    `mem_check_iff`, `only_binds_iff` for the whole of `check`, in both directions.
-/
import SvelteStatic.Pkg14ElementDirectives01Scope
import SvelteStatic.Pkg14ElementDirectives01Rules
import SvelteStatic.Pkg11Bindings02Clean

namespace SvelteStatic.Pkg11Bindings02

open SvelteCore
open SvelteStatic.Pkg14ElementDirectives01 (ElementScope elementScope_iff singleExpression_iff kind_beq)

/-! ## The notions of the clause -/

/-- `Bare syn e f`: `f` is the expression `e` without the TypeScript-only wrappers
    (bind.syntax.ts-erasure) and the parentheses around it, at any depth. The operand of each is a
    proper part of the source text, as in every answer of a parser. -/
inductive Bare (syn : JsSyntax) : Js → Js → Prop where
  | here {e : Js} : (∀ e', syn.shape e ≠ .tsWrapper e') → (∀ e', syn.shape e ≠ .paren e') →
      Bare syn e e
  | wrapper {e e' f : Js} : syn.shape e = .tsWrapper e' → e'.text.length < e.text.length →
      Bare syn e' f → Bare syn e f
  | paren {e e' f : Js} : syn.shape e = .paren e' → e'.text.length < e.text.length →
      Bare syn e' f → Bare syn e f

/-- `InnermostObject syn e n`: following the object of member expressions from `e` leads to the
    identifier reference `n` (bind.early.expression: "whose innermost object (following the object
    of member expressions) is an identifier reference"); parentheses and TypeScript-only wrappers
    around an object do not matter. An optional chain, a call, `this`, a literal or any other
    expression on the way ends the search. -/
inductive InnermostObject (syn : JsSyntax) : Js → String → Prop where
  | here {e : Js} {n : String} : syn.shape e = .identifier n → InnermostObject syn e n
  | member {e o : Js} {k : JsKey} {b : Bool} {n : String} : syn.shape e = .member o k b →
      o.text.length < e.text.length → InnermostObject syn o n → InnermostObject syn e n
  | wrapper {e e' : Js} {n : String} : syn.shape e = .tsWrapper e' →
      e'.text.length < e.text.length → InnermostObject syn e' n → InnermostObject syn e n
  | paren {e e' : Js} {n : String} : syn.shape e = .paren e' →
      e'.text.length < e.text.length → InnermostObject syn e' n → InnermostObject syn e n

/-- The expression is enclosed in parentheses, after the removal of the TypeScript-only wrappers
    around them (bind.early.parens). -/
inductive InParens (syn : JsSyntax) : Js → Prop where
  | here {e e' : Js} : syn.shape e = .paren e' → InParens syn e
  | wrapper {e e' : Js} : syn.shape e = .tsWrapper e' → e'.text.length < e.text.length →
      InParens syn e' → InParens syn e

/-- `e` is the expression of the value of the directive (sec-bind-directive-syntax): the value is
    `{e}` or a quoted value with the expression tag `{e}` and nothing else. -/
def ValueExpression (d : Directive) (e : Js) : Prop :=
  ∃ v sp, d.value = some v ∧ v.chunkList = [.expression e sp]

/-- The directive has a binding expression (sec-bind-directive-syntax): it is a shorthand, or its
    value is one expression. Otherwise bind.early.text-value applies. -/
def HasExpression (d : Directive) : Prop := d.value = none ∨ ∃ e, ValueExpression d e

/-- The binding expression is an identifier reference named `n`, and the identifier is at `sp`
    (bind.early.expression): the name of a shorthand other than `bind:this`, or a value that is the
    identifier, in parentheses or not. -/
def Reference (syn : JsSyntax) (d : Directive) (n : String) (sp : Span) : Prop :=
  (d.value = none ∧ d.name ≠ "this" ∧ n = d.name ∧ sp = d.nameSpan) ∨
    ∃ e f, ValueExpression d e ∧ Bare syn e f ∧ syn.shape f = .identifier n ∧ sp = f.span

/-- The binding expression is a member expression whose innermost object is the identifier
    reference `n` (bind.early.expression, bind.early.group-snippet). -/
def Member (syn : JsSyntax) (d : Directive) (n : String) : Prop :=
  ∃ e f o k b, ValueExpression d e ∧ Bare syn e f ∧ syn.shape f = .member o k b ∧
    InnermostObject syn f n

/-- The binding expression is a sequence expression with the operands `ops`, in parentheses or not
    (bind.early.function-arity, bind.early.group-function). -/
def Sequence (syn : JsSyntax) (d : Directive) (ops : List Js) : Prop :=
  ∃ e f, ValueExpression d e ∧ Bare syn e f ∧ syn.shape f = .sequence ops

/-- The binding expression is enclosed in parentheses (bind.early.parens). -/
def Parenthesized (syn : JsSyntax) (d : Directive) : Prop :=
  ∃ e, ValueExpression d e ∧ InParens syn e

/-- The bindings that scope.assign.const and scope.assign.import describe: declared by `const` (in a
    script, a declaration tag or a `{@const}` tag), an each block index, the value of a `{:then}`
    or the error of a `{:catch}` clause, declared by a `let:` directive, or an import. -/
def ConstantBinding (b : Binding) : Prop :=
  b.form = .const_ ∨ b.form = .declConst ∨ b.form = .constTag ∨ b.form = .eachIndex ∨
    b.form = .thenValue ∨ b.form = .catchError ∨ b.form = .letDirective ∨ b.form = .import_

/-- **The early errors of sec-assignments-early-errors for a `bind:` directive** that assigns the
    binding `b` (bind.early.assignment). -/
inductive AssignError (syn : JsSyntax) (c : Component) (runes : Bool) (b : Binding) : Code → Prop
    where
  /-- scope.assign.props-id -/
  | propsId : runes = true → b.form = .let_ ∨ b.form = .var_ →
      bindingRune syn c b = some .propsId → AssignError syn c runes b .constant_assignment
  /-- scope.assign.binding-const -/
  | constant : ConstantBinding b → AssignError syn c runes b .constant_binding
  /-- scope.assign.each-item -/
  | eachItem : runes = true → b.form = .eachItem →
      AssignError syn c runes b .each_item_invalid_assignment
  /-- scope.assign.snippet-param -/
  | snippetParam : b.form = .snippetParam →
      AssignError syn c runes b .snippet_parameter_assignment

/-- The name is a store subscription `$s` (sec-isstoresubscription), which is a binding
    (bind.early.unresolved, sec-store-subscription-classification): a name that starts with `$`,
    other than `$` and the names that start with `$$`, and that IsStoreSubscription accepts. -/
def StoreSubscription (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (n : String) : Prop :=
  n.startsWith "$" = true ∧ n ≠ "$" ∧ n.startsWith "$$" = false ∧
    isStoreSubscription syn st o c n = true

/-- `d` is a `bind:` directive in the start tag of the element `e`, which occurs at any depth of the
    template in a fragment with the scope `env` (sec-bind-directive). -/
structure BindAt (st : JsStatic) (c : Component) (e : Element) (env : Env) (d : Directive) :
    Prop where
  scope : ElementScope st c e env
  item : .directive d ∈ e.attributes
  kind : d.kind = .bind

/-- **The early errors of a binding expression** (sec-bind-directive-early-errors): the errors that
    the `bind:` directive `d` in the scope `env` gives. -/
inductive Reported (syn : JsSyntax) (st : JsStatic) (o : CheckOptions) (c : Component)
    (runes : Bool) (env : Env) (d : Directive) : Diagnostic → Prop where
  /-- bind.early.expression -/
  | expression : HasExpression d → (∀ ops, ¬ Sequence syn d ops) → (∀ n sp, ¬ Reference syn d n sp) →
      (∀ n, ¬ Member syn d n) → Reported syn st o c runes env d (diag .bind_invalid_expression d.span)
  /-- bind.early.function-arity -/
  | arity {ops : List Js} : Sequence syn d ops → ops.length ≠ 2 →
      Reported syn st o c runes env d (diag .bind_invalid_expression d.span)
  /-- bind.early.parens -/
  | parens {ops : List Js} : Sequence syn d ops → Parenthesized syn d →
      Reported syn st o c runes env d (diag .bind_invalid_parens d.span)
  /-- bind.early.group-function -/
  | groupFunction {ops : List Js} : d.name = "group" → Sequence syn d ops →
      Reported syn st o c runes env d (diag .bind_group_invalid_expression d.span)
  /-- bind.early.group-snippet -/
  | groupSnippet {n : String} {b : Binding} : d.name = "group" → Member syn d n →
      resolve env n = some b → b.form = .snippetParam →
      Reported syn st o c runes env d (diag .bind_group_invalid_snippet_parameter d.span)
  /-- bind.early.unresolved -/
  | unresolved {n : String} {sp : Span} : d.name ≠ "this" → Reference syn d n sp →
      resolve env n = none → ¬ StoreSubscription syn st o c n →
      Reported syn st o c runes env d (diag .bind_invalid_value d.span)
  /-- bind.early.assignment -/
  | assignment {n : String} {sp : Span} {b : Binding} {code : Code} : Reference syn d n sp →
      resolve env n = some b → AssignError syn c runes b code →
      Reported syn st o c runes env d (diag code sp)

/-! ## The functions of the model compute the notions -/

section
variable {syn : JsSyntax}

theorem bare_iff (e f : Js) : Bare syn e f ↔ Ctx.bareExpr syn e = f ∧
    (∀ e', syn.shape f ≠ .tsWrapper e') ∧ ∀ e', syn.shape f ≠ .paren e' := by
  constructor
  · intro h
    induction h with
    | @here e h1 h2 =>
      refine ⟨?_, h1, h2⟩
      unfold Ctx.bareExpr
      split
      · rename_i h; exact absurd h (h1 _)
      · rename_i h; exact absurd h (h2 _)
      · rfl
    | wrapper hs hl _ ih | paren hs hl _ ih =>
      refine ⟨?_, ih.2⟩
      unfold Ctx.bareExpr
      rw [hs]; simp only [hl, ite_true]; exact ih.1
  · induction e using (measure (fun e : Js => e.text.length)).wf.induction with
    | h e ih =>
      rintro ⟨h, h1, h2⟩
      unfold Ctx.bareExpr at h
      split at h
      · rename_i e' hs
        split at h
        · rename_i hl; exact .wrapper hs hl (ih e' hl ⟨h, h1, h2⟩)
        · subst h; exact absurd hs (h1 _)
      · rename_i e' hs
        split at h
        · rename_i hl; exact .paren hs hl (ih e' hl ⟨h, h1, h2⟩)
        · subst h; exact absurd hs (h2 _)
      · subst h; exact .here h1 h2

theorem innermost_iff (x : Ctx) (e : Js) (n : String) :
    InnermostObject x.syn e n ↔ ∃ sp, x.memberRoot e = some (n, sp) := by
  constructor
  · intro h
    induction h with
    | here hs => unfold Ctx.memberRoot; rw [hs]; exact ⟨_, rfl⟩
    | member hs hl _ ih | wrapper hs hl _ ih | paren hs hl _ ih =>
      unfold Ctx.memberRoot; rw [hs]; simp only [hl, ite_true]; exact ih
  · induction e using (measure (fun e : Js => e.text.length)).wf.induction with
    | h e ih =>
      rintro ⟨sp, h⟩
      unfold Ctx.memberRoot at h
      split at h
      · rename_i hs; cases h; exact .here hs
      · rename_i hs
        split at h
        · rename_i hl; exact .member hs hl (ih _ hl ⟨sp, h⟩)
        · cases h
      · rename_i hs
        split at h
        · rename_i hl; exact .wrapper hs hl (ih _ hl ⟨sp, h⟩)
        · cases h
      · rename_i hs
        split at h
        · rename_i hl; exact .paren hs hl (ih _ hl ⟨sp, h⟩)
        · cases h
      · cases h

/-- The innermost object of an expression is that of the expression without the parentheses and
    wrappers around it. -/
theorem innermost_bare {e f : Js} (h : Bare syn e f) (n : String) :
    InnermostObject syn f n ↔ InnermostObject syn e n := by
  induction h with
  | here => exact Iff.rfl
  | wrapper hs hl _ ih =>
    rw [ih]
    refine ⟨.wrapper hs hl, fun h => ?_⟩
    cases h with
    | wrapper hs' _ h => rw [hs] at hs'; cases hs'; exact h
    | here hs' | member hs' | paren hs' => rw [hs] at hs'; cases hs'
  | paren hs hl _ ih =>
    rw [ih]
    refine ⟨.paren hs hl, fun h => ?_⟩
    cases h with
    | paren hs' _ h => rw [hs] at hs'; cases hs'; exact h
    | here hs' | member hs' | wrapper hs' => rw [hs] at hs'; cases hs'

theorem inParens_iff (e : Js) :
    InParens syn e ↔ ∃ e', syn.shape (eraseTs syn e) = .paren e' := by
  constructor
  · intro h
    induction h with
    | here hs => unfold eraseTs; rw [hs]; exact ⟨_, hs⟩
    | wrapper hs hl _ ih => unfold eraseTs; rw [hs]; simp only [hl, ite_true]; exact ih
  · induction e using (measure (fun e : Js => e.text.length)).wf.induction with
    | h e ih =>
      rintro ⟨e', h⟩
      unfold eraseTs at h
      split at h
      · rename_i e2 hs
        split at h
        · rename_i hl; exact .wrapper hs hl (ih e2 hl ⟨e', h⟩)
        · rw [hs] at h; cases h
      · exact .here h

/-- An expression that is no wrapper after TypeScript erasure and not in parentheses is bare. -/
theorem bareExpr_eraseTs (e : Js) : Ctx.bareExpr syn (eraseTs syn e) = Ctx.bareExpr syn e := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    conv => lhs; arg 2; unfold eraseTs
    split
    · rename_i e' hs
      split
      · rename_i hl
        rw [ih e' hl]
        conv => rhs; unfold Ctx.bareExpr
        rw [hs]; simp only [hl, ite_true]
      · rfl
    · rfl

/-- TypeScript erasure leaves no wrapper whose operand is a proper part. -/
theorem eraseTs_wrapper (e : Js) : ∀ e', syn.shape (eraseTs syn e) = .tsWrapper e' →
    ¬ e'.text.length < (eraseTs syn e).text.length := by
  induction e using (measure (fun e : Js => e.text.length)).wf.induction with
  | h e ih =>
    unfold eraseTs
    split
    · rename_i e2 hs
      split
      · rename_i hl; exact ih e2 hl
      · rename_i hl
        intro e' h; rw [hs] at h; cases h; exact hl
    · rename_i hn
      intro e' h; exact absurd h (hn _)

theorem bareExpr_self {e : Js} (h1 : ∀ e', syn.shape e ≠ .tsWrapper e')
    (h2 : ∀ e', syn.shape e ≠ .paren e') : Ctx.bareExpr syn e = e :=
  ((bare_iff e e).mp (.here h1 h2)).1

end

theorem valueExpression_iff (d : Directive) (e : Js) :
    ValueExpression d e ↔ d.value.bind (·.singleExpression?) = some e := by
  unfold ValueExpression
  cases hv : d.value with
  | none => simp
  | some v =>
    simp only [Option.bind_some, singleExpression_iff, Option.some.injEq]
    constructor
    · rintro ⟨_, sp, rfl, h⟩; exact ⟨sp, h⟩
    · rintro ⟨sp, h⟩; exact ⟨v, sp, rfl, h⟩

theorem valueExpression_unique {d : Directive} {e e' : Js} (h : ValueExpression d e)
    (h' : ValueExpression d e') : e = e' := by
  rw [valueExpression_iff] at h h'
  rw [h] at h'; cases h'; rfl

/-- `Ctx.bindTarget` of a directive with a value that is one expression, by the shape of the
    expression without the parentheses and wrappers around it. -/
theorem bindTarget_value (x : Ctx) {d : Directive} {e : Js} (hv : ValueExpression d e) :
    x.bindTarget d = match x.syn.shape (Ctx.bareExpr x.syn e) with
      | .identifier n => .ident n (Ctx.bareExpr x.syn e).span
      | .member _ _ _ => .member (x.memberRoot (eraseTs x.syn e))
      | .sequence ops =>
        match x.syn.shape (eraseTs x.syn e) with
        | .paren _ => .parenSequence ops.length
        | _ => .sequence ops.length
      | _ => .invalid := by
  unfold Ctx.bindTarget
  rw [(valueExpression_iff d e).mp hv]
  dsimp only
  rw [← bareExpr_eraseTs e]
  have hw := eraseTs_wrapper (syn := x.syn) e
  revert hw
  generalize eraseTs x.syn e = e1
  intro hw
  by_cases h : ∃ e', x.syn.shape e1 = .paren e'
  · obtain ⟨e', hs⟩ := h
    simp only [hs]
    cases x.syn.shape (Ctx.bareExpr x.syn e1) <;> rfl
  · have hb : Ctx.bareExpr x.syn e1 = e1 := by
      unfold Ctx.bareExpr
      split
      · rename_i e' hs; simp only [hw e' hs, ite_false]
      · rename_i e' hs; exact absurd ⟨e', hs⟩ h
      · rfl
    rw [hb]
    cases hs : x.syn.shape e1 <;> first | rfl | exact absurd ⟨_, hs⟩ h

/-! ### The notions, for a directive with a value -/

section
variable {syn : JsSyntax} {d : Directive} {e : Js} (hv : ValueExpression d e)
include hv

theorem reference_value (n : String) (sp : Span) : Reference syn d n sp ↔
    syn.shape (Ctx.bareExpr syn e) = .identifier n ∧ sp = (Ctx.bareExpr syn e).span := by
  constructor
  · rintro (⟨h, _⟩ | ⟨e', f, he, hb, hs, rfl⟩)
    · obtain ⟨_, _, h', _⟩ := hv; rw [h] at h'; cases h'
    · cases valueExpression_unique hv he
      obtain ⟨rfl, -⟩ := (bare_iff _ _).mp hb
      exact ⟨hs, rfl⟩
  · rintro ⟨hs, rfl⟩
    exact .inr ⟨e, _, hv, (bare_iff _ _).mpr ⟨rfl, by simp [hs], by simp [hs]⟩, hs, rfl⟩

theorem sequence_value (ops : List Js) : Sequence syn d ops ↔
    syn.shape (Ctx.bareExpr syn e) = .sequence ops := by
  constructor
  · rintro ⟨e', f, he, hb, hs⟩
    cases valueExpression_unique hv he
    obtain ⟨rfl, -⟩ := (bare_iff _ _).mp hb
    exact hs
  · intro hs
    exact ⟨e, _, hv, (bare_iff _ _).mpr ⟨rfl, by simp [hs], by simp [hs]⟩, hs⟩

theorem member_value (n : String) : Member syn d n ↔
    (∃ o k b, syn.shape (Ctx.bareExpr syn e) = .member o k b) ∧
      InnermostObject syn (eraseTs syn e) n := by
  have key : ∀ f, Bare syn e f → (InnermostObject syn f n ↔ InnermostObject syn (eraseTs syn e) n) := by
    intro f hb
    obtain ⟨h, h'⟩ := (bare_iff _ _).mp hb
    exact innermost_bare ((bare_iff _ _).mpr ⟨(bareExpr_eraseTs e).trans h, h'⟩) n
  constructor
  · rintro ⟨e', f, o, k, b, he, hb, hs, hi⟩
    cases valueExpression_unique hv he
    have hi' := (key f hb).mp hi
    obtain ⟨rfl, -⟩ := (bare_iff _ _).mp hb
    exact ⟨⟨o, k, b, hs⟩, hi'⟩
  · rintro ⟨⟨o, k, b, hs⟩, hi⟩
    have hb : Bare syn e (Ctx.bareExpr syn e) := (bare_iff _ _).mpr ⟨rfl, by simp [hs], by simp [hs]⟩
    exact ⟨e, _, o, k, b, hv, hb, hs, (key _ hb).mpr hi⟩

theorem parenthesized_value : Parenthesized syn d ↔ ∃ e', syn.shape (eraseTs syn e) = .paren e' := by
  rw [← inParens_iff]
  exact ⟨fun ⟨e', he, h⟩ => valueExpression_unique hv he ▸ h, fun h => ⟨e, hv, h⟩⟩

end

/-- A shorthand has no value expression, so it is no member expression and no sequence expression
    (sec-bind-directive-syntax). -/
theorem shorthand_none {d : Directive} (hv : d.value = none) :
    (∀ e, ¬ ValueExpression d e) := by
  rintro e ⟨v, _, h, _⟩; rw [hv] at h; cases h

/-! ## The early errors of assignments -/

theorem optRune_beq (r : Option Rune) : (r == some .propsId) = true ↔ r = some .propsId := by
  cases r with
  | none => simp
  | some r => cases r <;> decide

/-- `Ctx.assignCode` gives a `bind:` directive the errors of bind.early.assignment and no
    others. -/
theorem assignCode_iff (x : Ctx) (b : Binding) (code : Code) :
    x.assignCode true b = some code ↔ AssignError x.syn x.c x.runes b code := by
  constructor
  · intro h
    unfold Ctx.assignCode at h
    split at h
    · rename_i hp
      cases h
      rw [Bool.and_eq_true] at hp
      unfold Ctx.isLetPropsId at hp
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, optRune_beq] at hp
      exact .propsId hp.1 hp.2.1 hp.2.2
    · split at h
      · rename_i hc
        cases h
        refine .constant ?_
        unfold Ctx.constantForm at hc
        unfold ConstantBinding
        cases hf : b.form <;> first | (rw [hf] at hc; revert hc; decide) | simp
      · split at h
        · rename_i he
          cases h
          simp only [Bool.and_eq_true, beq_iff_eq] at he
          exact .eachItem he.2 he.1
        · split at h
          · rename_i hs
            cases h
            exact .snippetParam (beq_iff_eq.mp hs)
          · cases h
  · intro h
    unfold Ctx.assignCode Ctx.isLetPropsId
    cases h with
    | propsId hr hf hp =>
      rcases hf with hf | hf <;> simp [hr, hf, (optRune_beq _).mpr hp]
    | constant hc =>
      rcases hc with h | h | h | h | h | h | h | h <;> simp [h, Ctx.constantForm]
    | eachItem hr hf => simp [hr, hf, Ctx.constantForm]
    | snippetParam hf => simp [hf, Ctx.constantForm]

/-! ## The rule -/

/-- **The rule for one directive**: what `Ctx.checkBinds` reports for the directive `d` in the scope
    `env` is what `Reported` says (sec-bind-directive-early-errors). -/
theorem mem_checkBinds_iff (x : Ctx) (dg : Diagnostic) :
    dg ∈ x.checkBinds ↔ ∃ b ∈ x.binds, Reported x.syn x.st x.opts x.c x.runes b.env b.d dg := by
  unfold Ctx.checkBinds
  rw [List.mem_flatMap]
  refine exists_congr fun b => and_congr Iff.rfl ?_
  obtain ⟨d, env, anc, el⟩ := b
  dsimp only
  have store : ∀ n, (n.startsWith "$" && n != "$" && !n.startsWith "$$" &&
      isStoreSubscription x.syn x.st x.opts x.c n) = true ↔
        StoreSubscription x.syn x.st x.opts x.c n := by
    intro n; simp [StoreSubscription, and_assoc]
  -- the errors of an identifier reference
  have ident : ∀ n sp, (∀ n' sp', Reference x.syn d n' sp' ↔ n' = n ∧ sp' = sp) →
      (∀ ops, ¬ Sequence x.syn d ops) → (∀ n, ¬ Member x.syn d n) →
      (dg ∈ (match resolve env n with
        | some bd => (x.assignCode true bd).toList.map (fun c => diag c sp)
        | none =>
          let store := n.startsWith "$" && n != "$" && !n.startsWith "$$" &&
            isStoreSubscription x.syn x.st x.opts x.c n
          if d.name != "this" && !store then [diag .bind_invalid_value d.span] else []) ↔
        Reported x.syn x.st x.opts x.c x.runes env d dg) := by
    intro n sp hr hs hm
    constructor
    · intro h
      split at h
      · rename_i bd hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
        rw [Option.mem_toList] at hc
        exact .assignment ((hr n sp).mpr ⟨rfl, rfl⟩) hb ((assignCode_iff x bd c).mp hc)
      · rename_i hb
        dsimp only at h
        split at h
        · rename_i hc
          rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, store] at hc
          rw [List.mem_singleton] at h; subst h
          exact .unresolved hc.1 ((hr n sp).mpr ⟨rfl, rfl⟩) hb hc.2
        · cases h
    · intro h
      cases h with
      | expression _ _ h _ => exact absurd ((hr n sp).mpr ⟨rfl, rfl⟩) (h n sp)
      | arity h _ | parens h _ | groupFunction _ h => exact absurd h (hs _)
      | groupSnippet _ h => exact absurd h (hm _)
      | unresolved hn h hb hst =>
        obtain ⟨rfl, rfl⟩ := (hr _ _).mp h
        rw [hb]
        dsimp only
        rw [ite_eq_left]
        · exact List.mem_singleton.mpr rfl
        · rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, store]
          exact ⟨hn, hst⟩
      | assignment h hb hc =>
        obtain ⟨rfl, rfl⟩ := (hr _ _).mp h
        rw [hb]
        exact List.mem_map.mpr ⟨_, Option.mem_toList.mpr ((assignCode_iff x _ _).mpr hc), rfl⟩
  have invalid : HasExpression d → (∀ n sp, ¬ Reference x.syn d n sp) →
      (∀ ops, ¬ Sequence x.syn d ops) → (∀ n, ¬ Member x.syn d n) →
      (dg ∈ [diag .bind_invalid_expression d.span] ↔
        Reported x.syn x.st x.opts x.c x.runes env d dg) := by
    intro he hr hs hm
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact .expression he hs hr hm
    · intro h
      cases h with
      | expression => rfl
      | arity h _ | parens h _ | groupFunction _ h => exact absurd h (hs _)
      | groupSnippet _ h => exact absurd h (hm _)
      | unresolved _ h | assignment h => exact absurd h (hr _ _)
  by_cases hval : ∃ e, ValueExpression d e
  · obtain ⟨e, hv⟩ := hval
    rw [bindTarget_value x hv]
    have hr := reference_value (syn := x.syn) hv
    have hs := sequence_value (syn := x.syn) hv
    have hm := member_value (syn := x.syn) hv
    have hp := parenthesized_value (syn := x.syn) hv
    have he : HasExpression d := .inr ⟨e, hv⟩
    have hroot := innermost_iff x (eraseTs x.syn e)
    generalize hsh : x.syn.shape (Ctx.bareExpr x.syn e) = sh at hr hs hm
    cases sh with
    | identifier n =>
      refine ident n (Ctx.bareExpr x.syn e).span ?_ ?_ ?_
      · intro n' sp'; rw [hr]; simp [eq_comm]
      · intro ops h; rw [hs] at h; cases h
      · intro n h; rw [hm] at h; obtain ⟨⟨_, _, _, h⟩, _⟩ := h; cases h
    | member o k bb =>
      have hr' : ∀ n sp, ¬ Reference x.syn d n sp := by intro n sp h; rw [hr] at h; cases h.1
      have hs' : ∀ ops, ¬ Sequence x.syn d ops := by intro ops h; rw [hs] at h; cases h
      have hm' : ∀ n, Member x.syn d n ↔ ∃ sp, x.memberRoot (eraseTs x.syn e) = some (n, sp) := by
        intro n; rw [hm, hroot]; exact ⟨fun h => h.2, fun h => ⟨⟨_, _, _, rfl⟩, h⟩⟩
      dsimp only
      cases hmr : x.memberRoot (eraseTs x.syn e) with
      | none =>
        exact invalid he hr' hs' (by intro n h; rw [hm', hmr] at h; obtain ⟨_, h⟩ := h; cases h)
      | some r =>
        obtain ⟨n, rsp⟩ := r
        dsimp only
        have hm2 : ∀ n', Member x.syn d n' ↔ n' = n := by
          intro n'; rw [hm', hmr]; simp [eq_comm]
        constructor
        · intro h
          split at h
          · rename_i hc
            rw [List.mem_singleton] at h; subst h
            rw [Bool.and_eq_true, beq_iff_eq, Option.any_eq_true] at hc
            obtain ⟨hg, bd, hb, hf⟩ := hc
            exact .groupSnippet hg ((hm2 n).mpr rfl) hb (beq_iff_eq.mp hf)
          · cases h
        · intro h
          cases h with
          | expression _ _ _ h => exact absurd ((hm2 n).mpr rfl) (h n)
          | arity h _ | parens h _ | groupFunction _ h => exact absurd h (hs' _)
          | groupSnippet hg h hb hf =>
            cases (hm2 _).mp h
            rw [ite_eq_left]
            · exact List.mem_singleton.mpr rfl
            · rw [hb]; simp [hg, hf]
          | unresolved _ h | assignment h => exact absurd h (hr' _ _)
    | sequence ops =>
      have hr' : ∀ n sp, ¬ Reference x.syn d n sp := by intro n sp h; rw [hr] at h; cases h.1
      have hm' : ∀ n, ¬ Member x.syn d n := by
        intro n h; rw [hm] at h; obtain ⟨⟨_, _, _, h⟩, _⟩ := h; cases h
      have hs' : ∀ ops', Sequence x.syn d ops' ↔ ops' = ops := by
        intro ops'; rw [hs]; simp [eq_comm]
      have hseq := (hs' ops).mpr rfl
      -- the errors, with those for parentheses
      have main : ∀ l : List Diagnostic, (dg ∈ l ↔ Parenthesized x.syn d ∧
            dg = diag .bind_invalid_parens d.span) →
          (dg ∈ l ++ (if ops.length != 2 then [diag .bind_invalid_expression d.span] else []) ++
            (if d.name == "group" then [diag .bind_group_invalid_expression d.span] else []) ↔
            Reported x.syn x.st x.opts x.c x.runes env d dg) := by
        intro l hl
        rw [List.mem_append, List.mem_append, hl, Pkg15Components02.mem_ite,
          Pkg15Components02.mem_ite, bne_iff_ne, beq_iff_eq]
        constructor
        · rintro ((⟨h, rfl⟩ | ⟨h, rfl⟩) | ⟨h, rfl⟩)
          · exact .parens hseq h
          · exact .arity hseq h
          · exact .groupFunction h hseq
        · intro h
          cases h with
          | expression _ h => exact absurd hseq (h _)
          | arity h hl => cases (hs' _).mp h; exact .inl (.inr ⟨hl, rfl⟩)
          | parens _ h => exact .inl (.inl ⟨h, rfl⟩)
          | groupFunction h _ => exact .inr ⟨h, rfl⟩
          | groupSnippet _ h => exact absurd h (hm' _)
          | unresolved _ h | assignment h => exact absurd h (hr' _ _)
      dsimp only
      by_cases hpar : ∃ e', x.syn.shape (eraseTs x.syn e) = .paren e'
      · obtain ⟨e', h'⟩ := hpar
        simp only [h']
        refine main _ ?_
        rw [List.mem_singleton, hp]
        exact ⟨fun h => ⟨⟨e', h'⟩, h⟩, fun h => h.2⟩
      · have hseqt : (match x.syn.shape (eraseTs x.syn e) with
            | .paren _ => Ctx.BindTarget.parenSequence ops.length
            | _ => Ctx.BindTarget.sequence ops.length) = .sequence ops.length := by
          split
          · rename_i e' h'; exact absurd ⟨e', h'⟩ hpar
          · rfl
        rw [hseqt]
        refine main [] ?_
        rw [hp]
        exact ⟨fun h => (by cases h), fun h => absurd h.1 hpar⟩
    | _ =>
      refine invalid he ?_ ?_ ?_
      · intro n sp h; rw [hr] at h; cases h.1
      · intro ops h; rw [hs] at h; cases h
      · intro n h; rw [hm] at h; obtain ⟨⟨_, _, _, h⟩, _⟩ := h; cases h
  · have hno : ∀ e, ¬ ValueExpression d e := fun e he => hval ⟨e, he⟩
    have hs : ∀ ops, ¬ Sequence x.syn d ops := by rintro ops ⟨e, _, he, _⟩; exact hno e he
    have hm : ∀ n, ¬ Member x.syn d n := by rintro n ⟨e, _, _, _, _, he, _⟩; exact hno e he
    have hsx : d.value.bind (·.singleExpression?) = none := by
      cases h : d.value.bind (·.singleExpression?) with
      | none => rfl
      | some e => exact absurd ((valueExpression_iff d e).mpr h) (hno e)
    unfold Ctx.bindTarget
    rw [hsx]
    dsimp only
    cases hv : d.value with
    | none =>
      dsimp only [Option.isNone_none, ite_true]
      by_cases ht : d.name = "this"
      · rw [ite_eq_left (by simp [ht])]
        refine invalid (.inl hv) ?_ hs hm
        rintro n sp (⟨_, h, _⟩ | ⟨e, _, he, _⟩)
        · exact h ht
        · exact hno e he
      · rw [ite_eq_right (by simp [ht])]
        refine ident d.name d.nameSpan ?_ hs hm
        intro n sp
        constructor
        · rintro (⟨_, _, h⟩ | ⟨e, _, he, _⟩)
          · exact h
          · exact absurd he (hno e)
        · intro h; exact .inl ⟨hv, ht, h⟩
    | some v =>
      dsimp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      have hr : ∀ n sp, ¬ Reference x.syn d n sp := by
        rintro n sp (⟨h, _⟩ | ⟨e, _, he, _⟩)
        · rw [hv] at h; cases h
        · exact hno e he
      constructor
      · intro h; cases h
      · intro h
        cases h with
        | expression h =>
          rcases h with h | ⟨e, he⟩
          · rw [hv] at h; cases h
          · exact absurd he (hno e)
        | arity h _ | parens h _ | groupFunction _ h => exact absurd h (hs _)
        | groupSnippet _ h => exact absurd h (hm _)
        | unresolved _ h | assignment h => exact absurd h (hr _ _)

end SvelteStatic.Pkg11Bindings02
