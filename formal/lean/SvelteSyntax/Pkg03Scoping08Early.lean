/-
  Annex D.4 (SvelteSyntax), work package 03-scoping-08: the early errors of ECMA-262 in the JavaScript of a
  component (scope.expr.strict, scope.assign.invalid-target; sec-external-nonterminals-ecmascript-parser).

  The ECMAScript parser is an oracle. Here its answer is taken apart: the oracle reads the text by the
  grammar alone, and reports what it found that the early errors of ECMA-262 speak about (`Found`): a construct
  that a rule forbids, or an assignment with its target. Whether that is an error is decided here:

  - `Rule.applies`: a rule for strict mode code applies when the code is strict, one for module code when it is
    a module; `moduleCode` is the code of a component, in the scripts and in the template;
  - `Assignment.ok`: the target of an assignment is one that ECMA-262 allows (AssignmentTargetType, and the
    patterns of a plain assignment), `ok_iff`.

  `applyEarly` and `parserEarly` are the external nonterminals and the parser with these errors: a text with an error
  is not matched. The command `typescript-source` runs them.
-/
import SvelteSyntax.Pkg00Front04Command
import Lean.Data.Json.FromToJson

namespace SvelteSyntax.Pkg03Scoping08

open SvelteCore SvelteSyntax Lean
open SvelteSyntax.Pkg10TemplateTags01 (Parser)

/-! ## The rules -/

/-- What an early error of ECMA-262 depends on: whether the code is strict mode code, and whether it is parsed with
    the goal symbol *Module* (scope.expr.strict). -/
structure CodeKind where
  strict : Bool
  module : Bool
deriving Repr, DecidableEq

/-- **The code of a component** (scope.expr.strict, sec-external-nonterminals-ecmascript-parser): template
    expressions and scripts are strict mode code and module code. -/
def moduleCode : CodeKind := ⟨true, true⟩

/-- The constructs in an expression that an early error forbids (ECMA-262, Annex C and the Static Semantics: Early
    Errors of the productions). -/
inductive Rule where
  /-- a `with` statement -/
  | withStatement
  /-- a number or a string with a legacy octal literal or escape -/
  | legacyOctal
  /-- `delete` with an identifier as its operand -/
  | deleteIdentifier
  /-- two parameters with the same name, in a function that allows them outside strict mode code -/
  | duplicateParameter
  /-- a binding with the name `eval` or `arguments` -/
  | restrictedBinding
  /-- `implements`, `interface`, `let`, `package`, `private`, `protected`, `public`, `static` or `yield` as an identifier -/
  | reservedWord
  /-- `await` as an identifier -/
  | awaitIdentifier
  /-- a construct that is an early error in all code -/
  | always
deriving Repr, DecidableEq, FromJson, ToJson

/-- Whether the rule applies to code of the kind `k` (scope.expr.strict). -/
def Rule.applies (k : CodeKind) : Rule → Bool
  | .withStatement | .legacyOctal | .deleteIdentifier | .duplicateParameter | .restrictedBinding | .reservedWord => k.strict
  | .awaitIdentifier => k.module
  | .always => true

/-! ## Assignment targets -/

/-- The target of an assignment (scope.assign.invalid-target), without the TypeScript wrappers of sec-assignednames
    step 2: an identifier, a member expression that is not in an optional chain, a target in parentheses, an
    object or array pattern with the targets in it, or any other expression, such as a call, a literal, an
    operator expression or an optional chain. -/
inductive Target where
  | identifier (name : String)
  | member
  | paren (target : Target)
  | pattern (elements : List Target)
  | other
deriving Repr, FromJson

/-- The operator of an assignment (sec-assignments): `=`, a compound assignment such as `+=` or `??=`, `++` or `--`, and the
    head of a `for-in` or `for-of` statement. -/
inductive AssignOp where
  | assign
  | compound
  | update
  | forHead
deriving Repr, DecidableEq, FromJson

/-- AssignmentTargetType is ~simple~ (ECMA-262, 13.1.3 and the same clause of the other productions). -/
def Target.simple (k : CodeKind) : Target → Bool
  | .identifier n => !(k.strict && (n == "eval" || n == "arguments"))
  | .member => true
  | .paren t => t.simple k
  | .pattern _ | .other => false

mutual
/-- A target of `=` and of the head of a `for-in` or `for-of` statement: a simple target, or a pattern of such
    targets, which is not in parentheses. -/
def Target.assignable (k : CodeKind) : Target → Bool
  | .pattern es => allAssignable k es
  | .identifier n => (Target.identifier n).simple k
  | .member => true
  | .paren t => t.simple k
  | .other => false
/-- `Target.assignable` for every element of a pattern. -/
def allAssignable (k : CodeKind) : List Target → Bool
  | [] => true
  | t :: ts => t.assignable k && allAssignable k ts
end

/-- **ECMA-262 allows the assignment** (scope.assign.invalid-target). -/
def AssignOp.ok (k : CodeKind) : AssignOp → Target → Bool
  | .assign, t | .forHead, t => t.assignable k
  | .compound, t | .update, t => t.simple k

/-- The targets that ECMA-262 allows as a *LeftHandSideExpression* on which every assignment operator works: an
    identifier (in strict mode code neither `eval` nor `arguments`), a member expression, and either in
    parentheses. -/
inductive Simple (k : CodeKind) : Target → Prop
  | identifier {n : String} : (k.strict = true → n ≠ "eval" ∧ n ≠ "arguments") → Simple k (.identifier n)
  | member : Simple k .member
  | paren {t : Target} : Simple k t → Simple k (.paren t)

/-- The targets that ECMA-262 allows for an operator (scope.assign.invalid-target): a simple one for every operator,
    and for `=` and the head of `for-in` and `for-of` also a pattern, all of whose elements are allowed. -/
inductive Allowed (k : CodeKind) (op : AssignOp) : Target → Prop
  | simple {t : Target} : Simple k t → Allowed k op t
  | pattern {es : List Target} : op = .assign ∨ op = .forHead → (∀ e ∈ es, Allowed k op e) → Allowed k op (.pattern es)

variable {k : CodeKind} {op : AssignOp}

theorem simple_iff : ∀ {t : Target}, t.simple k = true ↔ Simple k t
  | .identifier n => by
    constructor
    · intro h
      refine .identifier fun hs => ?_
      simp only [Target.simple, hs, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne] at h
      exact h
    · rintro ⟨h⟩
      cases hs : k.strict with
      | false => simp [Target.simple, hs]
      | true => simp [Target.simple, hs, h hs]
  | .member => ⟨fun _ => .member, fun _ => rfl⟩
  | .paren t => by
    have ih := simple_iff (t := t)
    exact ⟨fun h => .paren (ih.mp h), fun h => by cases h with | paren h => exact ih.mpr h⟩
  | .pattern es => ⟨fun h => by simp [Target.simple] at h, fun h => by cases h⟩
  | .other => ⟨fun h => by simp [Target.simple] at h, fun h => by cases h⟩

mutual
theorem assignable_iff (hop : op = .assign ∨ op = .forHead) : ∀ t : Target, t.assignable k = true ↔ Allowed k op t
  | .identifier n => by
    unfold Target.assignable
    rw [simple_iff]
    exact ⟨.simple, fun h => by cases h with | simple h => exact h⟩
  | .member => ⟨fun _ => .simple .member, fun _ => by simp [Target.assignable]⟩
  | .paren t => by
    unfold Target.assignable
    rw [simple_iff]
    exact ⟨fun h => .simple (.paren h), fun h => by cases h with | simple h => cases h with | paren h => exact h⟩
  | .pattern es => by
    unfold Target.assignable
    rw [allAssignable_iff hop es]
    exact ⟨.pattern hop, fun h => by
      cases h with
      | simple h => cases h
      | pattern _ h => exact h⟩
  | .other => ⟨fun h => by simp [Target.assignable] at h, fun h => by cases h with | simple h => cases h⟩
theorem allAssignable_iff (hop : op = .assign ∨ op = .forHead) :
    ∀ es : List Target, allAssignable k es = true ↔ ∀ e ∈ es, Allowed k op e
  | [] => by simp [allAssignable]
  | t :: ts => by
    unfold allAssignable
    rw [Bool.and_eq_true, assignable_iff hop t, allAssignable_iff hop ts]
    simp
end

/-- **What the model accepts as an assignment target is what ECMA-262 allows** (scope.assign.invalid-target). -/
theorem ok_iff {t : Target} : op.ok k t = true ↔ Allowed k op t := by
  cases op with
  | assign => exact assignable_iff (.inl rfl) t
  | forHead => exact assignable_iff (.inr rfl) t
  | compound | update =>
    unfold AssignOp.ok
    simp only
    rw [simple_iff]
    exact ⟨.simple, fun h => by
      cases h with
      | simple h => exact h
      | pattern h => rcases h with h | h <;> cases h⟩

/-! ## The answers of the parser with the early errors -/

/-- What the parser found (sec-external-nonterminals-ecmascript-parser): a construct that a rule speaks about, or an
    assignment, valid or not. -/
inductive Finding where
  | rule (rule : Rule)
  | assignment (op : AssignOp) (target : Target)
deriving Repr, FromJson

/-- A finding at a position of the source text. -/
structure Found where
  pos : Nat
  finding : Finding
deriving Repr, FromJson

/-- The finding is an early error in code of the kind `k` (scope.expr.strict, scope.assign.invalid-target). -/
def Found.isError (k : CodeKind) (f : Found) : Bool :=
  match f.finding with
  | .rule r => r.applies k
  | .assignment op t => !op.ok k t

/-- What the parser found in the text that an external nonterminal matches by the grammar alone, from its start to its
    end: a parameter of the model. -/
def Findings := External → Nat → Nat → List Found

/-- **The external nonterminals with the early errors** (sec-external-nonterminals-ecmascript-parser): a text that `X` matches by the
    grammar alone, and in which there is an early error, is not matched. -/
def applyEarly (k : CodeKind) (F : Findings) (X : Ext) : Ext := fun x i =>
  match X x i with
  | some e => if (F x i e).any (·.isError k) then none else some e
  | none => none

/-- The parser of declarations and parameter lists with the early errors (sec-externallexicaldeclaration,
    sec-externalsnippetparameters): a declaration fails at the first error, and a parameter list with one is none. -/
def parserEarly (k : CodeKind) (F : Findings) (P : Parser) : Parser where
  statement i := match P.statement i with
    | .declaration e => match (F .lexicalDeclaration i e).find? (·.isError k) with
      | some f => .fails f.pos
      | none => .declaration e
    | s => s
  typeParameters := P.typeParameters
  parameters i := match P.parameters i with
    | some e => if (F .snippetParameters i e).any (·.isError k) then none else some e
    | none => none

variable {F : Findings} {X : Ext} {x : External} {i e : Nat}

/-- **A text is matched exactly if the grammar matches it and it has no early error** (scope.expr.strict,
    scope.assign.invalid-target): no forbidden construct of a rule that applies to the code, and only assignments
    that ECMA-262 allows. -/
theorem applyEarly_iff : applyEarly k F X x i = some e ↔ X x i = some e ∧ ∀ f ∈ F x i e,
    (∀ r, f.finding = .rule r → r.applies k = false) ∧ ∀ op t, f.finding = .assignment op t → Allowed k op t := by
  have key : ∀ f : Found, f.isError k = false ↔
      (∀ r, f.finding = .rule r → r.applies k = false) ∧ ∀ op t, f.finding = .assignment op t → Allowed k op t := by
    rintro ⟨p, r | ⟨op, t⟩⟩
    · simp [Found.isError]
    · simp only [Found.isError, Bool.not_eq_eq_eq_not, Bool.not_false, reduceCtorEq, false_implies, implies_true, true_and,
        Finding.assignment.injEq, and_imp]
      rw [ok_iff]
      exact ⟨fun h _ _ h1 h2 => h1 ▸ h2 ▸ h, fun h => h _ _ rfl rfl⟩
  unfold applyEarly
  cases hx : X x i with
  | none => simp
  | some d =>
    simp only [Option.some.injEq]
    split
    · rename_i h
      obtain ⟨f, hf, hf'⟩ := List.any_eq_true.mp h
      constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩
        have := (key f).mpr (h f hf)
        rw [this] at hf'; cases hf'
    · rename_i h
      have h : ∀ f ∈ F x i d, f.isError k = false := by simpa using h
      constructor
      · intro h1; cases h1; exact ⟨rfl, fun f hf => (key f).mp (h f hf)⟩
      · rintro ⟨rfl, -⟩; rfl

/-- **An early error of a component** (scope.expr.strict, scope.assign.invalid-target) in the text from `i` to `e`: a
    construct that is forbidden in strict mode code, in module code or in all code, or an assignment whose target
    ECMA-262 does not allow. -/
def Violation (F : Findings) (x : External) (i e : Nat) : Prop :=
  ∃ f ∈ F x i e, (∃ r, f.finding = .rule r) ∨ ∃ op t, f.finding = .assignment op t ∧ ¬ Allowed moduleCode op t

theorem Violation.isError (h : Violation F x i e) : ∃ f ∈ F x i e, f.isError moduleCode = true := by
  obtain ⟨f, hf, ⟨r, h⟩ | ⟨op, t, h, h'⟩⟩ := h
  · refine ⟨f, hf, ?_⟩
    unfold Found.isError
    rw [h]
    cases r <;> rfl
  · refine ⟨f, hf, ?_⟩
    unfold Found.isError
    rw [h]
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
    exact Bool.eq_false_iff.mpr fun h1 => h' (ok_iff.mp h1)

/-- **The JavaScript of a component is strict mode code and module code** (scope.expr.strict): every rule of strict mode
    code, of module code and of all code applies, so a text with an early error is not matched, even
    if it is valid in a script that is not strict. -/
theorem violation_none (hx : X x i = some e) (h : Violation F x i e) : applyEarly moduleCode F X x i = none := by
  obtain ⟨f, hf, hf'⟩ := h.isError
  unfold applyEarly
  rw [hx]
  simp only
  rw [ite_eq_left (List.any_eq_true.mpr ⟨f, hf, hf'⟩)]

theorem violation_parameters {P : Parser} (hx : P.parameters i = some e) (h : Violation F .snippetParameters i e) :
    (parserEarly moduleCode F P).parameters i = none := by
  obtain ⟨f, hf, hf'⟩ := h.isError
  unfold parserEarly
  simp only [hx]
  rw [ite_eq_left (List.any_eq_true.mpr ⟨f, hf, hf'⟩)]

theorem violation_declaration {P : Parser} (hx : P.statement i = .declaration e) (h : Violation F .lexicalDeclaration i e) :
    ∃ f ∈ F .lexicalDeclaration i e, (parserEarly moduleCode F P).statement i = .fails f.pos := by
  obtain ⟨f, hf, hf'⟩ := h.isError
  unfold parserEarly
  simp only [hx]
  cases hg : (F .lexicalDeclaration i e).find? (·.isError moduleCode) with
  | none => rw [List.find?_eq_none] at hg; exact absurd hf' (hg f hf)
  | some g => exact ⟨g, List.mem_of_find?_eq_some hg, rfl⟩

/-- **scope.assign.invalid-target**: a call, a literal, an operator expression or an optional chain is no target of any
    operator; a pattern is one only of `=` and of a `for` head; and parentheses change nothing, except that a pattern in
    them is no target. -/
theorem invalid_targets (k : CodeKind) (op : AssignOp) :
    ¬ Allowed k op .other ∧ (∀ es, op = .compound ∨ op = .update → ¬ Allowed k op (.pattern es)) ∧
      (∀ es, ¬ Allowed k op (.paren (.pattern es))) ∧ (∀ es, .other ∈ es → ¬ Allowed k op (.pattern es)) := by
  have h0 : ¬ Allowed k op .other := by intro h; cases h with | simple h => cases h
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro es h h'
    cases h' with
    | simple h => cases h
    | pattern h' => rcases h with rfl | rfl <;> rcases h' with h' | h' <;> cases h'
  · intro es h; cases h with | simple h => cases h with | paren h => cases h
  · intro es he h
    cases h with
    | simple h => cases h
    | pattern _ h => exact h0 (h _ he)

end SvelteSyntax.Pkg03Scoping08
