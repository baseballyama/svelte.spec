/-
  Annex D.6 (SvelteRender), package 00-front-14: the semantics of an accepted Svelte module
  (conformance.compiler.module: "giving it the semantics this document defines"), for a fragment of
  ECMAScript, on the syntax trees that the acceptance check reads.

  `Evals` is the value of an expression tree (ECMA-262 13, sec-get for the reads of signals), defined on
  the tree alone. `lowerE` and `lowerItems` translate the trees to the programs of package 01-source-text-05,
  whose machine runs on Annex D.1. The theorems say that the translation keeps the meaning:
  `lowerE_evals` (every expression with a value is translated, to one with this value), and
  `Pkg00Front14Theorems.lean` for the statements, the runes, the exports and the imports.

  The fragment: the module items are declarations of one name with `const`, `let` or `var`, function
  declarations, imports, exports of every form, expression statements that assign or call, and
  `$effect.root(() => { $effect(() => { log(e); }); })`; the runes are `$state`, `$state.raw`,
  `$derived`, `$derived.by` of an arrow function with an expression body, `$effect` and
  `$effect.root`; an expression is a literal, `undefined`, a name, a property read, `+` or `===`;
  an object literal can be an initial or an assigned value. The value of a property read is given for objects, state
  proxies and namespaces and names that no object inherits (`owns`), that of `+` for the operands of `adds`. `lowerItems` gives `none` for any other construct.
-/
import SvelteRender.Pkg01SourceText05Theorems
import SvelteStatic.Pkg00Front14Source

namespace SvelteRender.Pkg00Front14

open SvelteCore (Span JsLiteral Ident VarKind)
open SvelteRender.Pkg15Components03 (RP)
open SvelteStatic.Es (Es Key FnKind)
open SvelteStatic.Pkg00Front14 (Stm Imported Source TStm TSource)
open SvelteStatic.Pkg03Scoping09 (Ts)
open SvelteRender.Pkg01SourceText05

/-! ## The operators of the machine and of ECMAScript -/

/-- The properties that every ordinary object inherits (ECMA-262 20.1.3, B.2.2). A read of one of them gives a
    value that the machine does not have, so they are no property names of the fragment. -/
def inherited : List String := ["constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
  "toLocaleString", "toString", "valueOf", "__proto__", "__defineGetter__", "__defineSetter__",
  "__lookupGetter__", "__lookupSetter__"]

/-- Whether `Run.readMem` gives the value of the property `k` of `v` (ECMA-262 13.3.2, 10.1.8): `v` is an
    object, a state proxy or a namespace object, and `k` is no inherited property. The properties of strings
    and functions are not in the machine, and a property of `undefined` is a TypeError. -/
def owns (k : String) : Val → Bool
  | .obj _ _ | .prx _ _ | .ns _ => !inherited.contains k
  | _ => false

/-- Whether ToPrimitive of a value is a String (ECMA-262 7.1.1): of a string, and of an object whose
    `toString` and `valueOf` are those of %Object.prototype%. -/
def texty : Val → Bool
  | .str _ => true
  | .obj _ ps => ps.all fun p => p.1 != "toString" && p.1 != "valueOf"
  | .prx _ ps => ps.all fun p => p.1 != "toString" && p.1 != "valueOf"
  | _ => false

/-- Whether a value is `undefined`, a boolean or an integer. -/
def simple : Val → Bool
  | .undef | .bool _ | .int _ => true
  | _ => false

/-- Whether `Val.plus` is the operator `+` of ECMA-262 (13.15.3) for two values: the sum of two integers that a
    Number represents exactly, or a concatenation, for which one operand converts to a String. Not so for
    `undefined + 1` (NaN), `true + 1` (2), the text of a function, and a namespace object (a TypeError). -/
def adds : Val → Val → Bool
  | .int a, .int b => decide ((a + b).natAbs ≤ 2 ^ 53)
  | a, b => (texty a && (texty b || simple b)) || (simple a && texty b)

/-! ## The value of an expression -/

/-- `Evals R w s loc e v`: in the state `w`, the expression `e` in the scope `s`, inside a function with the
    parameters `loc`, has the value `v`. A name denotes a parameter or the binding that ResolveBinding
    gives (`Run.bnd`), and has its current value: for a state or a derived that of Get (sec-get).
    `BinaryExpression:+` is a node of the type `BinaryExpression` with the operator `+`, as in package 03-scoping-09.
    Numbers are integers that a Number represents exactly. A property read and a `+` have a value only where the
    machine has that of ECMA-262 (`owns`, `adds`). -/
inductive Evals (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : Es → Val → Prop
  | undefined (sp : Span) : Evals R w s loc (.ident "undefined" sp) .undef
  | param {n : String} {v : Val} (sp : Span) : n ≠ "undefined" → loc.lookup n = some v →
      Evals R w s loc (.ident n sp) v
  | binding {n : String} {b : Bnd} (sp : Span) : n ≠ "undefined" → loc.lookup n = none →
      R.bnd s n = some b → Evals R w s loc (.ident n sp) (cur R w b)
  | string (x : String) (sp : Span) : Evals R w s loc (.lit (.string x) sp) (.str x)
  | boolean (b : Bool) (sp : Span) : Evals R w s loc (.lit (.boolean b) sp) (.bool b)
  | number {t : String} {n : Int} (sp : Span) : t.toInt? = some n → n.natAbs ≤ 2 ^ 53 →
      Evals R w s loc (.lit (.number t) sp) (.int n)
  | member {o : Es} {v : Val} (k : String) (sp : Span) : Evals R w s loc o v → owns k v = true →
      Evals R w s loc (.member o [] (.name k) sp) (now R w (R.readMem k v))
  | index {o : Es} {v : Val} (l : JsLiteral) (lsp : Span) (k : String) (sp : Span) : Evals R w s loc o v → owns k v = true →
      Evals R w s loc (.member o [.lit l lsp] (.literal k) sp) (now R w (R.readMem k v))
  | plus {a b : Es} {x y : Val} (sp : Span) : Evals R w s loc a x → Evals R w s loc b y → adds x y = true →
      Evals R w s loc (.node "BinaryExpression:+" [a, b] sp) (x.plus y)
  | same {a b : Es} {x y : Val} (sp : Span) : Evals R w s loc a x → Evals R w s loc b y →
      Evals R w s loc (.node "BinaryExpression:===" [a, b] sp) (.bool (decide (x = y)))

/-- The translation of an expression. -/
def lowerE : Es → Option Expr
  | .ident n _ => some (if n = "undefined" then .undef else .var n)
  | .lit (.string s) _ => some (.str s)
  | .lit (.boolean b) _ => some (.bool b)
  | .lit (.number t) _ => match t.toInt? with
    | some n => if n.natAbs ≤ 2 ^ 53 then some (.int n) else none
    | none => none
  | .member o [] (.name k) _ => if inherited.contains k then none else (lowerE o).map (.mem · k)
  | .member o [.lit _ _] (.literal k) _ => if inherited.contains k then none else (lowerE o).map (.mem · k)
  | .node t [a, b] _ =>
    if t = "BinaryExpression:+" then (lowerE a).bind fun x => (lowerE b).map (.add x)
    else if t = "BinaryExpression:===" then (lowerE a).bind fun x => (lowerE b).map (.eq x)
    else none
  | _ => none

section
variable {R : Run} {w : World} {s : Scope} {loc : List (String × Val)}

theorem now_plus (a b : Expr) : now R w (R.evalE s loc (.add a b)) =
    (now R w (R.evalE s loc a)).plus (now R w (R.evalE s loc b)) := by
  unfold now
  simp only [Run.evalE, RP.run_bind]
  rfl

theorem now_same (a b : Expr) : now R w (R.evalE s loc (.eq a b)) =
    .bool (decide (now R w (R.evalE s loc a) = now R w (R.evalE s loc b))) := by
  unfold now
  simp only [Run.evalE, RP.run_bind]
  rfl

theorem owns_name {k : String} {v : Val} (h : owns k v = true) : inherited.contains k = false := by
  cases v <;> first | (cases h; done) | simpa [owns] using h

/-- **Every expression with a value is translated, to an expression of the machine with this value**
    (conformance.compiler.module), in every state of every program. -/
theorem lowerE_evals {e : Es} {v : Val} (h : Evals R w s loc e v) :
    ∃ x, lowerE e = some x ∧ now R w (R.evalE s loc x) = v := by
  induction h with
  | undefined => exact ⟨.undef, rfl, rfl⟩
  | @param n v sp hn hl =>
    refine ⟨.var n, by simp [lowerE, hn], ?_⟩
    unfold now Run.evalE; rw [hl]; rfl
  | @binding n b sp hn hl hb => exact ⟨.var n, by simp [lowerE, hn], now_var hl hb⟩
  | string => exact ⟨_, rfl, rfl⟩
  | boolean => exact ⟨_, rfl, rfl⟩
  | number sp h1 h2 => exact ⟨_, by unfold lowerE; rw [h1]; exact ite_eq_left h2, rfl⟩
  | member k sp _ ho ih | index l lsp k sp _ ho ih =>
    obtain ⟨x, h1, rfl⟩ := ih
    refine ⟨.mem x k, ?_, now_mem⟩
    unfold lowerE
    rw [owns_name ho, h1]; rfl
  | plus sp _ _ _ iha ihb =>
    obtain ⟨x, h1, rfl⟩ := iha
    obtain ⟨y, h2, rfl⟩ := ihb
    exact ⟨.add x y, by simp [lowerE, h1, h2], now_plus x y⟩
  | same sp _ _ iha ihb =>
    obtain ⟨x, h1, rfl⟩ := iha
    obtain ⟨y, h2, rfl⟩ := ihb
    exact ⟨.eq x y, by simp [lowerE, h1, h2], now_same x y⟩

/-- The names of an expression, all of which denote a parameter or a binding. -/
def Bound (R : Run) (s : Scope) (loc : List (String × Val)) : Expr → Prop
  | .var x => (loc.lookup x).isSome ∨ (R.bnd s x).isSome
  | .mem e _ => Bound R s loc e
  | .add a b | .eq a b => Bound R s loc a ∧ Bound R s loc b
  | _ => True

/-- Every property read and every `+` of an expression is one for which the machine has the value of ECMA-262 in
    the state `w` (`owns`, `adds`). It is a condition on the values, so on the run, not on the text. -/
def fine (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : Expr → Bool
  | .mem e k => fine R w s loc e && owns k (now R w (R.evalE s loc e))
  | .add a b => fine R w s loc a && fine R w s loc b && adds (now R w (R.evalE s loc a)) (now R w (R.evalE s loc b))
  | .eq a b => fine R w s loc a && fine R w s loc b
  | _ => true

/-- **Nothing else is translated**: an expression that is translated, all of whose names are bound and whose
    operators have the operands that `fine` tells, has a value, that of its translation. -/
theorem evals_lowerE : ∀ {e : Es} {x : Expr}, lowerE e = some x → Bound R s loc x → fine R w s loc x = true →
    Evals R w s loc e (now R w (R.evalE s loc x)) := by
  intro e
  induction e using lowerE.induct with
  | case1 n sp =>
    intro x h hb _
    simp only [lowerE, Option.some.injEq] at h
    subst h
    split
    · rename_i hn; subst hn; exact .undefined sp
    · rename_i hn
      rw [ite_eq_right hn] at hb
      cases hl : loc.lookup n with
      | some v =>
        have : now R w (R.evalE s loc (.var n)) = v := by unfold now Run.evalE; rw [hl]; rfl
        rw [this]; exact .param sp hn hl
      | none =>
        rcases hb with hb | hb
        · rw [hl] at hb; cases hb
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
          rw [now_var hl hb]; exact .binding sp hn hl hb
  | case2 => intro x h _ _; cases h; exact .string _ _
  | case3 => intro x h _ _; cases h; exact .boolean _ _
  | case4 t sp n h1 h2 =>
    intro x h _ _
    unfold lowerE at h
    rw [h1] at h
    dsimp only at h
    rw [ite_eq_left h2] at h
    cases h; exact .number sp h1 h2
  | case5 t sp n h1 h2 =>
    intro x h _ _
    unfold lowerE at h
    rw [h1] at h
    dsimp only at h
    rw [ite_eq_right h2] at h
    cases h
  | case6 t sp h1 => intro x h _ _; unfold lowerE at h; rw [h1] at h; cases h
  | case7 o k sp hk => intro x h _ _; unfold lowerE at h; rw [ite_eq_left hk] at h; cases h
  | case8 o k sp hk ih =>
    intro x h hb hf
    unfold lowerE at h
    rw [ite_eq_right hk, Option.map_eq_some_iff] at h
    obtain ⟨y, h1, rfl⟩ := h
    simp only [fine, Bool.and_eq_true] at hf
    rw [now_mem]; exact .member k sp (ih h1 hb hf.1) hf.2
  | case9 o l lsp k sp hk => intro x h _ _; unfold lowerE at h; rw [ite_eq_left hk] at h; cases h
  | case10 o l lsp k sp hk ih =>
    intro x h hb hf
    unfold lowerE at h
    rw [ite_eq_right hk, Option.map_eq_some_iff] at h
    obtain ⟨y, h1, rfl⟩ := h
    simp only [fine, Bool.and_eq_true] at hf
    rw [now_mem]; exact .index l lsp k sp (ih h1 hb hf.1) hf.2
  | case11 a b sp iha ihb =>
    intro x h hb hf
    simp only [lowerE, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    simp only [fine, Bool.and_eq_true] at hf
    rw [now_plus]; exact .plus sp (iha h1 hb.1 hf.1.1) (ihb h2 hb.2 hf.1.2) hf.2
  | case12 a b sp _ iha ihb =>
    intro x h hb hf
    simp only [lowerE, String.reduceEq, ↓reduceIte, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨p, h1, q, h2, rfl⟩ := h
    simp only [fine, Bool.and_eq_true] at hf
    rw [now_same]; exact .same sp (iha h1 hb.1 hf.1) (ihb h2 hb.2 hf.2)
  | case13 t a b sp h1 h2 => intro x h _ _; simp [lowerE, h1, h2] at h
  | case14 => intro x h _ _; simp_all [lowerE]

/-- An expression has at most one value. -/
theorem Evals.unique {e : Es} {v v' : Val} (h : Evals R w s loc e v) (h' : Evals R w s loc e v') :
    v = v' := by
  obtain ⟨x, h1, rfl⟩ := lowerE_evals h
  obtain ⟨y, h2, rfl⟩ := lowerE_evals h'
  rw [h1] at h2; cases h2; rfl

/-! ## The value of an expression with TypeScript syntax -/

/-- `EvalsTs R w s loc e v`: the value of an expression with TypeScript syntax (ts.erase.expressions: `x as T`,
    `x satisfies T`, `x!`, `<T>x` and `f<T>` "MUST evaluate to the value of their operand"). -/
inductive EvalsTs (R : Run) (w : World) (s : Scope) (loc : List (String × Val)) : Ts → Val → Prop
  | name {n : String} {v : Val} (sp : Span) : Evals R w s loc (.ident n sp) v → EvalsTs R w s loc (.ident n sp) v
  | lit {l : JsLiteral} {v : Val} (sp : Span) : Evals R w s loc (.lit l sp) v → EvalsTs R w s loc (.lit l sp) v
  | wrap {k : SvelteStatic.Pkg03Scoping09.WrapKind} {e : Ts} {tys : List SvelteStatic.Pkg03Scoping09.Ty}
      {v : Val} (sp : Span) : EvalsTs R w s loc e v → EvalsTs R w s loc (.wrap k e tys sp) v
  | member {o : Ts} {v : Val} (k : String) (sp : Span) : EvalsTs R w s loc o v → owns k v = true →
      EvalsTs R w s loc (.member o [] (.name k) sp) (now R w (R.readMem k v))
  | index {o : Ts} {v : Val} (l : JsLiteral) (lsp : Span) (k : String) (sp : Span) : EvalsTs R w s loc o v → owns k v = true →
      EvalsTs R w s loc (.member o [.lit l lsp] (.literal k) sp) (now R w (R.readMem k v))
  | plus {a b : Ts} {x y : Val} {tys : List SvelteStatic.Pkg03Scoping09.Ty} (sp : Span) :
      EvalsTs R w s loc a x → EvalsTs R w s loc b y → adds x y = true →
      EvalsTs R w s loc (.node "BinaryExpression:+" [a, b] tys sp) (x.plus y)
  | same {a b : Ts} {x y : Val} {tys : List SvelteStatic.Pkg03Scoping09.Ty} (sp : Span) :
      EvalsTs R w s loc a x → EvalsTs R w s loc b y →
      EvalsTs R w s loc (.node "BinaryExpression:===" [a, b] tys sp) (.bool (decide (x = y)))

theorem EvalsTs.kept {e : Ts} {v : Val} (h : EvalsTs R w s loc e v) :
    SvelteStatic.Pkg03Scoping09.removed e = false := by cases h <;> rfl

/-- **The erasure keeps the value of an expression** (conformance.compiler.module, ts.erase.expressions):
    the erased expression, which the compiled module evaluates, has the value of the expression with
    TypeScript syntax. -/
theorem erase_evals {e : Ts} {v : Val} (h : EvalsTs R w s loc e v) :
    Evals R w s loc (SvelteStatic.Pkg03Scoping09.erase e) v := by
  induction h with
  | name _ h => exact h
  | lit _ h => exact h
  | wrap _ _ ih => exact ih
  | member k sp _ ho ih => exact .member k sp ih ho
  | index l lsp k sp _ ho ih => exact .index l lsp k sp ih ho
  | plus sp h1 h2 ha ih1 ih2 =>
    simp only [SvelteStatic.Pkg03Scoping09.erase, SvelteStatic.Pkg03Scoping09.eraseL, h1.kept, h2.kept]
    exact .plus sp ih1 ih2 ha
  | same sp h1 h2 ih1 ih2 =>
    simp only [SvelteStatic.Pkg03Scoping09.erase, SvelteStatic.Pkg03Scoping09.eraseL, h1.kept, h2.kept]
    exact .same sp ih1 ih2

end

end SvelteRender.Pkg00Front14
