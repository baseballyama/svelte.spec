/-
  Annex D.6 (SvelteRender), package 00-front-14: the hypotheses of the theorems can be satisfied. The program is

    a.svelte.js    import { n as m, up } from './b.svelte.js';
                   let k = $state({ v: 1 }); k = { v: 2 }; k += 1; log(m);
                   const d = $derived(m + m);
    b.svelte.js    export let n = $state(1); export function up() { n = 5; }
                   $effect.root(() => { $effect(() => { log(n); }); });
-/
import SvelteRender.Pkg00Front14Command

namespace SvelteRender.Pkg00Front14.Examples

open SvelteCore (Span Ident)
open SvelteStatic.Es (Es)
open SvelteStatic.Pkg03Scoping09 (Ts)
open SvelteStatic.Pkg00Front14 (Stm TStm TSource)
open SvelteRender.Pkg01SourceText05

/-- Different spans for the nodes. -/
def sp (n : Nat) : Span := ⟨n, n + 1⟩
/-- A name. -/
def nm (x : String) (n : Nat) : Ts := .ident x (sp n)
/-- A number. -/
def num (x : String) (n : Nat) : Ts := .lit (.number x) (sp n)
/-- `{ v: x }`. -/
def obj (x : String) (n : Nat) : Ts := .node "ObjectExpression:v" [num x n] [] (sp (n + 1))
/-- A call with one argument. -/
def call (f : String) (a : Ts) (n : Nat) : Ts := .call (nm f n) [a] false [] (sp (n + 1))
/-- A declaration with one name. -/
def var (k : SvelteCore.VarKind) (x : String) (i : Ts) (n : Nat) : Ts :=
  .varDecl k [.declarator (nm x n) [i] (sp (n + 1))] (sp (n + 2))
/-- An expression statement. -/
def expr (e : Ts) (n : Nat) : Ts := .node "ExpressionStatement" [e] [] (sp n)

/-- `a.svelte.js`. -/
def a : TSource := ⟨[
  ⟨false, [], .importDecl "./b.svelte.js" [(.name "n" false, ⟨"m", sp 10⟩), (.name "up" false, ⟨"up", sp 12⟩)] (sp 14)⟩,
  ⟨false, [], .plain (var .let_ "k" (call "$state" (obj "1" 20) 24) 30)⟩,
  ⟨false, [], .plain (expr (.assign "=" (nm "k" 40) (obj "2" 42) (sp 46)) 48)⟩,
  ⟨false, [], .plain (expr (.assign "+=" (nm "k" 50) (num "1" 52) (sp 56)) 58)⟩,
  ⟨false, [], .plain (expr (call "log" (nm "m" 60) 62) 66)⟩,
  ⟨false, [], .plain (var .const_ "d" (call "$derived" (.node "BinaryExpression:+" [nm "m" 70, nm "m" 72] [] (sp 74)) 76) 80)⟩],
  ⟨0, 100⟩, {}⟩

/-- `b.svelte.js`. -/
def b : TSource := ⟨[
  ⟨false, [], .exported (var .let_ "n" (call "$state" (num "1" 10) 12) 16)⟩,
  ⟨false, [], .plain (.func .declaration [⟨"up", sp 20⟩] [] [expr (.assign "=" (nm "n" 22) (num "5" 24) (sp 26)) 28] false [] (sp 30))⟩,
  ⟨false, [], .plain (expr (.call (.member (nm "$effect" 40) [] (.name "root") (sp 42)) [.func .arrow [] []
    [expr (.call (nm "$effect" 44) [.func .arrow [] [] [expr (call "log" (nm "n" 46) 48) 52] false [] (sp 54)] false [] (sp 56)) 58]
    false [] (sp 60)] false [] (sp 62)) 64)⟩,
  ⟨false, [], .exportList [(⟨"up", sp 70⟩, "up", sp 72)] (sp 74)⟩], ⟨0, 100⟩, {}⟩

/-- The files. The export of the reassigned state `n` is rejected (state_invalid_export). -/
def files : List (String × TSource) := [("a.svelte.js", a), ("b.svelte.js", b)]

/-- The same files, where `n` is assigned nowhere. -/
def files2 : List (String × TSource) := [("a.svelte.js", a),
  ("b.svelte.js", ⟨b.stms.set 1 ⟨false, [], .plain (.func .declaration [⟨"up", sp 20⟩] [] [] false [] (sp 30))⟩, b.span, {}⟩)]

/-- What the compilation gives: 0 for a program, 1 for a rejected file, 2 for others. -/
def kind : Compiled → Nat
  | .program _ => 0
  | .rejected _ _ => 1
  | _ => 2

/-! `compileFiles_rejected` applies to `files`, `compileFiles_ok` and `runs_once` to `files2`. -/
#guard kind (compileProgram (.object []) [] files) = 1
#guard kind (compileProgram (.object []) [] files2) = 0

/-- The translation of `files2`. -/
def items : List (List Item) := match compileProgram (.object []) [] files2 with
  | .program its => its
  | _ => []

/-- The run. -/
def R : Run := ⟨programOf items, []⟩

/-! The program is linked, so `BoundDecl` and `BoundSet` hold (`linked_decl`, `linked_set`). -/
#guard linked R.p

/-! The positions of `declared_value`, `assigned_value`, `added_value` and `derived_value`. -/
#guard locate "k" (R.items (.mod 0)) 0 = some (1, .var false .state)
#guard locate "d" (R.items (.mod 0)) 0 = some (5, .var true .derived)

/-! The module `b` is evaluated, and its first effect is that of `effect_value`. -/
#guard (start R 0).evald.contains 1 ∧ R.p.server = false
#guard (modEffects (R.p.items 1)).length = 1

/-- The states after a start are `Good`, so calm: the hypotheses about the state hold. -/
example : Good R (start R 0) ∧ Calm R.graph (start R 0).st :=
  ⟨(good_run R 0 []).1, (good_run R 0 []).1.calm⟩

/-- `Evals` has values for the trees of the fragment, whatever the state is. -/
example (w : World) (s : Scope) : Evals R w s [] (.node "BinaryExpression:+" [.lit (.string "a") (sp 0), .ident "undefined" (sp 2)] (sp 4))
    ((Val.str "a").plus .undef) :=
  .plus _ (.string _ _) (.undefined _) rfl

/-! The operators of the declarations and of the assignment `k = { v: 2 }` of the program, and of its derived `m + m`,
    have the operands of `fine` in the state after the start (`declared_value`, `assigned_value`, `evals_lowerE`). -/
#guard (R.items (.mod 0)).all (fineDecl R (start R 0) (.mod 0)) ∧ (R.items (.mod 1)).all (fineDecl R (start R 0) (.mod 1))
#guard (R.items (.mod 0)).all fun it => match it with | .stmt s => fineSet R (start R 0) (.mod 0) s | _ => true
#guard fine R (start R 0) (.mod 0) [] (.add (.var "m") (.var "m"))

/-! `adds` and `owns` hold for the operands for which the machine has the result of ECMA-262, and for no others:
    `undefined + 1` is NaN, `true + 1` is 2, 2^53 + 1 is no Number, a string has a `length`, an object inherits
    `toString`, `undefined.x` is a TypeError. -/
#guard adds (.int 1) (.int 2) ∧ adds (.str "a") .undef ∧ adds (.obj 0 [("v", .int 1)]) (.int 1)
#guard !adds .undef (.int 1) ∧ !adds (.bool true) (.int 1) ∧ !adds (.int (2 ^ 53)) (.int 1) ∧
  !adds (.str "") (.fn (.mod 0) "f") ∧ !adds (.str "") (.ns 0) ∧ !adds (.obj 0 [("toString", .int 1)]) (.int 1)
#guard owns "v" (.obj 0 []) ∧ owns "v" (.prx 0 []) ∧ owns "v" (.ns 0)
#guard !owns "length" (.str "abc") ∧ !owns "toString" (.obj 0 []) ∧ !owns "x" .undef ∧ !owns "name" (.fn (.mod 0) "f")

/-! So `undefined + 1` has no value in `Evals`, although it is translated, and `o.toString` is not translated. -/
example (w : World) (s : Scope) (v : Val) : ¬ Evals R w s []
    (.node "BinaryExpression:+" [.ident "undefined" (sp 0), .lit (.number "1") (sp 2)] (sp 4)) v := by
  intro h
  generalize he : Es.node "BinaryExpression:+" [.ident "undefined" (sp 0), .lit (.number "1") (sp 2)] (sp 4) = e at h
  cases h with
  | plus _ h1 h2 h3 =>
    injection he with _ he
    injection he with ha he
    injection he with hb _
    subst ha hb
    have h1 := h1.unique (.undefined _)
    subst h1
    cases h2 with
    | number _ _ _ => simp [adds, texty] at h3
  | _ => simp at he
#guard (lowerE (.member (.ident "o" (sp 0)) [] (.name "toString") (sp 2))).isNone

/-! A module that exports a derived is not linked, with the export in another module (`linked_derived`). -/
#guard !linked (programOf [[.exportFrom 1 [("d", "d")]], [.decl true .derived "d" (.e (.int 1)) false, .exportList [("d", "d")]]])
#guard !linked (programOf [[.decl true .derived "a" (.e (.var "b")) false, .decl true .derived "b" (.e (.int 1)) false]])
#guard linked (programOf [[.decl true .derived "b" (.e (.int 1)) false, .decl true .derived "a" (.e (.var "b")) false]])

/-! The hypotheses of `Evals.number`. -/
#guard "12".toInt? = some 12 ∧ (12 : Int).natAbs ≤ 2 ^ 53

/-- The hypothesis about the local names of `import_local`. -/
example : ([(SvelteStatic.Pkg00Front14.Imported.name "n" false, (⟨"m", sp 10⟩ : Ident)), (.name "up" false, ⟨"up", sp 12⟩)].map
    (·.2.name)).Nodup := by decide

end SvelteRender.Pkg00Front14.Examples
