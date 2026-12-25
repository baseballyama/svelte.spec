/-
  Annex D.5 (SvelteStatic), package 05-derived-effects-01: programs that satisfy the hypotheses of
  the theorems of the package, with the result of `check` (sec-derived-early-errors,
  sec-derived-warnings, sec-effects-early-errors, sec-effect-root). The spans are those of the
  source texts in the comments.
-/
import SvelteStatic.Pkg05DerivedEffects01Component

namespace SvelteStatic.Pkg05DerivedEffects01

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

section Examples

/-- An identifier. -/
def exI (n : String) (a b : Nat) : Es := .ident n ⟨a, b⟩
/-- The literal 1. -/
def exOne (a : Nat) : Es := .lit (.number "1") ⟨a, a + 1⟩
/-- An expression statement. -/
def exStmt (e : Es) (a b : Nat) : Es := .node "ExpressionStatement" [e] ⟨a, b⟩

/-- The call `$derived(1)` at the position `a`. -/
def exDerived (a : Nat) : Es := .call (exI "$derived" a (a + 8)) [exOne (a + 9)] false ⟨a, a + 11⟩

/-- `const d = $derived(1); d = 1; f(d);` (derived.override.const,
    derived.referenced-locally). -/
def exConst (k : VarKind) : Es := .varDecl k [.declarator (exI "d" 6 7) [exDerived 10] ⟨6, 21⟩] ⟨0, 22⟩
/-- The program of the example, in a Svelte module. -/
def exProg (k : VarKind) : Prog := moduleProg [exConst k,
  exStmt (.assign "=" (exI "d" 23 24) (exOne 27) ⟨23, 28⟩) 23 29,
  exStmt (.call (exI "f" 30 31) [exI "d" 32 33] false ⟨30, 34⟩) 30 35]

theorem ex_const : check (exProg .const_) = .ok [⟨.base .constant_assignment, ⟨23, 24⟩⟩,
    ⟨.es .state_referenced_locally, ⟨32, 33⟩⟩] := by rfl

theorem ex_let : check (exProg .let_) = .ok [⟨.es .state_referenced_locally, ⟨32, 33⟩⟩] := by rfl

/-- The hypotheses `DerivedVar` and `Denotes` (derived.override.const). -/
example (k : VarKind) : DerivedVar (exProg k)
    ⟨exConst k, .stmt, .svelteModule, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩ "d" ⟨6, 7⟩
    k [exConst k] :=
  ⟨_, ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩,
    ⟨.derived, ⟨10, 18⟩, _, _, _, _, .inl rfl, rfl, rfl, by cases k <;> rfl⟩⟩
example : Denotes (exProg .const_) ⟨23, 24⟩ ⟨6, 7⟩ :=
  ⟨⟨"d", ⟨23, 24⟩, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }, [], .other⟩,
    .tail _ (.head _), rfl, _, rfl, rfl⟩
example : Assigned (exProg .const_) "d" ⟨23, 24⟩ :=
  ⟨_, _, _, _, ⟨.tail _ (.head _), .kid (.head _) (.refl _ _)⟩, .head _, .inl ⟨_, _, _, rfl⟩⟩

/-- `$derived(1);` and `$derived(1, 1);` with a wrong placement, and `$effect(f);`, `$effect();`
    (derived.arguments, derived.placement.invalid, effect.arguments, effect.placement). -/
def exCalls : Prog := moduleProg [
  exStmt (exDerived 0) 0 12,
  exStmt (.call (exI "$effect" 13 20) [exI "f" 21 22] false ⟨13, 23⟩) 13 24,
  exStmt (.call (exI "$effect" 25 32) [] false ⟨25, 34⟩) 25 35,
  exStmt (.call (.member (exI "$effect" 36 43) [] (.name "root") ⟨36, 48⟩)
    [exI "f" 49 50, exI "f" 52 53] false ⟨36, 54⟩) 36 55]

theorem ex_calls : check exCalls = .ok [⟨.base .state_invalid_placement, ⟨0, 8⟩⟩,
    ⟨.base .rune_invalid_arguments_length, ⟨25, 32⟩⟩,
    ⟨.base .rune_invalid_arguments_length, ⟨36, 43⟩⟩] := by rfl

/-- The hypothesis `RuneCall` for `$effect.root(f, f)` (effect.root.arguments). -/
example : ∃ f anc, RuneCall exCalls f .effectRoot ⟨36, 43⟩
    (.call (.member (exI "$effect" 36 43) [] (.name "root") ⟨36, 48⟩)
      [exI "f" 49 50, exI "f" 52 53] false ⟨36, 54⟩) [exI "f" 49 50, exI "f" 52 53] anc :=
  ⟨_, _, ⟨⟨.tail _ (.tail _ (.tail _ (.head _))), .kid (.head _) (.refl _ _)⟩,
    ⟨_, _, _, rfl, ⟨_, rfl⟩⟩, rfl⟩⟩

/-- `ValidStatePlacement` for `const d = $derived(1)` (derived.placement.valid). -/
example : ValidStatePlacement (exDerived 10)
    [.declarator (exI "d" 6 7) [exDerived 10] ⟨6, 21⟩, exConst .const_] := .head _

/-- `class C { constructor() { this.x = $derived(1); } }`: the constructor form
    (derived.placement.valid). -/
def exCtor : Prog := moduleProg [.cls true [⟨"C", ⟨6, 7⟩⟩] [] [.method .constructor false
  (.name "constructor") [] (.func .expression [] [] [exStmt (.assign "="
    (.member (.leaf "ThisExpression" ⟨26, 30⟩) [] (.name "x") ⟨26, 32⟩) (exDerived 35) ⟨26, 46⟩) 26 47]
    false ⟨21, 49⟩) ⟨10, 49⟩] ⟨0, 51⟩]
theorem ex_ctor : check exCtor = .ok [] := by rfl

/-- `$effect(f)!;` and `const x = $effect(f) as any;` (effect.placement.ts). -/
def exTs : Prog := moduleProg [
  exStmt (.node "TSNonNullExpression" [.call (exI "$effect" 0 7) [exI "f" 8 9] false ⟨0, 10⟩] ⟨0, 11⟩)
    0 12,
  .varDecl .const_ [.declarator (exI "x" 19 20) [.node "TSAsExpression"
    [.call (exI "$effect" 23 30) [exI "f" 31 32] false ⟨23, 33⟩] ⟨23, 40⟩] ⟨19, 40⟩] ⟨13, 41⟩]
theorem ex_ts : checkTs exTs = .ok [⟨.base .effect_invalid_placement, ⟨23, 30⟩⟩] := by rfl
example : ∃ f, RuneCallTs exTs f .effect ⟨0, 7⟩ [exI "f" 8 9]
    [.node "TSNonNullExpression" [.call (exI "$effect" 0 7) [exI "f" 8 9] false ⟨0, 10⟩] ⟨0, 11⟩,
      exStmt (.node "TSNonNullExpression" [.call (exI "$effect" 0 7) [exI "f" 8 9] false ⟨0, 10⟩]
        ⟨0, 11⟩) 0 12] :=
  ⟨_, ⟨_, _, _, ⟨.head _, .kid (.head _) (.kid (.head _) (.refl _ _))⟩, rfl⟩, rfl⟩

/-- A script export: `export const d = $derived(1); export { d }; export default d;`, at the place
    `pl` (derived.export, derived.export.instance-specifier). -/
def exExport (pl : Es.Place) : Prog where
  frags := [.node "ExportNamedDeclaration" [exConst .const_] ⟨0, 22⟩,
    .exportNamed [exI "d" 40 41] ⟨31, 43⟩,
    .node "ExportDefaultDeclaration" [exI "d" 60 61] ⟨45, 62⟩].map
      (fun e => ⟨e, .stmt, pl, ctxOf instanceTop [instanceScope, moduleScope]⟩)
theorem ex_export_module : check (exExport .svelteModule) = .ok [
    ⟨.base .derived_invalid_export, ⟨6, 7⟩⟩, ⟨.base .derived_invalid_export, ⟨40, 41⟩⟩,
    ⟨.base .derived_invalid_export, ⟨60, 61⟩⟩, ⟨.es .state_referenced_locally, ⟨60, 61⟩⟩] := by rfl
theorem ex_export_instance : check (exExport .instanceScript) = .ok [
    ⟨.base .derived_invalid_export, ⟨6, 7⟩⟩, ⟨.es .state_referenced_locally, ⟨60, 61⟩⟩] := by rfl

/-- The expression of a `bind:` directive that is `d` (derived.override.const-binding). -/
def exBind (k : VarKind) : Prog where
  frags := [⟨exConst k, .stmt, .instanceScript, ctxOf instanceTop [instanceScope, moduleScope]⟩,
    ⟨exI "d" 70 71, .bind, .template, ctxOf templateTop [templateScope, instanceScope, moduleScope]⟩]
theorem ex_bind_const : check (exBind .const_) = .ok [⟨.base .constant_binding, ⟨70, 71⟩⟩] := by rfl
theorem ex_bind_let : check (exBind .let_) = .ok [] := by rfl

/-- The hypotheses of `runeCall_of_free` hold for `$effect(f);` of `exCalls`: a call is a rune call
    from the syntax tree and the declared names. -/
example : RuneCall exCalls ⟨exStmt (.call (exI "$effect" 13 20) [exI "f" 21 22] false ⟨13, 23⟩) 13 24,
      .stmt, .svelteModule, { Es.Ctx.root with encl := [⟨⟨0, 0⟩, false, false⟩] }⟩ .effect ⟨13, 20⟩
    (.call (exI "$effect" 13 20) [exI "f" 21 22] false ⟨13, 23⟩) [exI "f" 21 22]
    [exStmt (.call (exI "$effect" 13 20) [exI "f" 21 22] false ⟨13, 23⟩) 13 24] :=
  runeCall_of_free (by rfl) ⟨.tail _ (.head _), .kid (.head _) (.refl _ _)⟩ rfl rfl
    (by intro d hd; cases hd) (.inl rfl)

/-- `let_binding_accepted` for `let d = $derived(1)` and a `bind:` directive with `d`. -/
example (c : UCode) : (⟨c, ⟨70, 71⟩⟩ : UDiag) ∉ ([] : List UDiag) :=
  let_binding_accepted (p := exBind .let_) (n := "d") (m := "d") (b := ⟨6, 7⟩) (k := .let_)
    ex_bind_let (.tail _ (.head _)) rfl rfl rfl
    ⟨_, ⟨_, _, _, _, _, rfl, ⟨.head _, .kid (.head _) (.refl _ _)⟩, .head _⟩,
      ⟨.derived, ⟨10, 18⟩, _, _, _, _, .inl rfl, rfl, rfl, rfl⟩⟩
    ⟨⟨"d", ⟨70, 71⟩, ctxOf templateTop [templateScope, instanceScope, moduleScope], [], .other⟩,
      .tail _ (.head _), rfl, _, rfl, rfl⟩ (by decide) c

end Examples

end SvelteStatic.Pkg05DerivedEffects01
