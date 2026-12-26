/-
  Annex D.5 (SvelteStatic), package 03-scoping-09: examples that the hypotheses of the theorems of the
  package hold (sec-typescript), and that the definitions tell programs apart. The trees are those that
  tools/lean-packages/03-scoping-09.js gives for

    <script lang="ts">let x: typeof $count = 1</script>

  and for programs of a few statements.
-/
import SvelteStatic.Pkg03Scoping09Command

namespace SvelteStatic.Pkg03Scoping09.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Unified

/-- The span from `a` to `b`. -/
def at_ (a b : Nat) : Span := ⟨a, b⟩
/-- A fragment. -/
def js (k : JsKind) (a b : Nat) (t : String) : Js := ⟨k, ⟨a, b⟩, t⟩
/-- A table entry; the declarations and references come from the syntax trees. -/
def entry (k : JsKind) (a b : Nat) : FragmentEntry := ⟨k, ⟨a, b⟩, .other, [], [], false, []⟩

/-! ## A component with a type query (ts.erase.static) -/

/-- `let x: typeof $count = 1`. -/
def typeQuery : Ts := .varDecl .let_ [.declarator (.typed (.ident "x" (at_ 22 23)) {}
  [.query "$count" (at_ 32 38)] (at_ 22 38)) [.lit (.number "1") (at_ 41 42)] (at_ 22 42)] (at_ 18 42)

/-- `let x: 0 = $count + 1`, where `$count` is a value. -/
def valueUse : Ts := .varDecl .let_ [.declarator (.typed (.ident "x" (at_ 22 23)) {} [] (at_ 22 26))
  [.node "BinaryExpression" [.ident "$count" (at_ 32 38), .lit (.number "1") (at_ 41 42)] [] (at_ 32 42)]
  (at_ 22 42)] (at_ 18 42)

/-- The component. -/
def comp : Component :=
  ⟨"", true, [⟨⟨0, 51⟩, [⟨"lang", some "ts", ⟨8, 17⟩⟩], js .program 18 42 "let x: typeof $count = 1",
    [.variableDecl .let_ [⟨⟨.pattern, ⟨22, 38⟩, "x"⟩, [⟨"x", ⟨22, 23⟩⟩], some ⟨.expression, ⟨41, 42⟩, "1"⟩⟩]
      false (js .statement 18 42 "let x: typeof $count = 1")]⟩], [], [], []⟩

/-- The input with the statement `t`. -/
def input (t : Ts) : TInput :=
  { base := { «syntax» := ⟨[], [entry .program 18 42, entry .statement 18 42]⟩
              «static» := { bound := [], sites := [] }
              codes := ({} : CodesTable).toJsCodes
              compileOptions := .object [⟨"runes", .bool true⟩] }
    trees := [⟨[t], ⟨18, 42⟩, .instanceScript⟩] }

/-- The hypotheses of `reference_value`, `store_value`, `arguments_value` and `global_value`. -/
theorem covered : Covered (input typeQuery) comp := (coveredB_iff _ _).mp (by decide +kernel)

-- the hypothesis `Apart` of `type_position`, evaluated; and the name that it is about
#guard decide (Apart (input typeQuery) comp)
#guard typeNames typeQuery == [("$count", at_ 32 38)]
#guard valueNames typeQuery == [("x", at_ 22 23)]
#guard valueNames valueUse == [("x", at_ 22 23), ("$count", at_ 32 38)]

-- the hypothesis of `ts_invalid_tree_iff`
example : Placed (input typeQuery) comp := by decide +kernel

-- the type query is no store subscription; the value is one, without a declaration of `count`
#guard (checkTs (input typeQuery) comp).isEmpty
#guard (checkTs (input valueUse) comp).any (fun d => d.code.name == "global_reference_invalid")
#guard (slotCtx (input typeQuery).syn (input typeQuery).st {} comp).storeNames.isEmpty
#guard (slotCtx (input valueUse).syn (input valueUse).st {} comp).storeNames == ["$count"]

/-! ## Early errors -/

/-- `enum E {}` as the statement of the component. -/
def enumStatement : Ts := .enum ⟨"E", ⟨23, 24⟩⟩ [] (at_ 18 42)

/-- The hypothesis of `enum_rejected` (`Occurs`). -/
theorem enum_occurs : Occurs (input enumStatement) comp enumStatement := by
  have hf : ⟨js .statement 18 42 "let x: typeof $count = 1", instanceEnv (input enumStatement).st comp,
      .instanceScript, .statement, []⟩ ∈ (input enumStatement).frags comp := by
    refine List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨?_, ?_, ?_⟩))
    · exact .variableDecl .let_ [⟨⟨.pattern, ⟨22, 38⟩, "x"⟩, [⟨"x", ⟨22, 23⟩⟩],
        some ⟨.expression, ⟨41, 42⟩, "1"⟩⟩] false (js .statement 18 42 "let x: typeof $count = 1")
    · exact List.mem_singleton_self _
    · rfl
  exact ⟨_, hf, enumStatement, List.mem_filter.mpr ⟨List.mem_singleton_self _, by decide⟩, .refl _⟩

example : (⟨.ext .typescript_invalid_feature, at_ 18 42⟩ : UDiag) ∈ checkTs (input enumStatement) comp :=
  enum_rejected enum_occurs

/-- `class C { constructor(public x) {} }`. -/
def withProp : Ts := .cls true false [⟨"C", at_ 6 7⟩] [] [.method .constructor false (.name "constructor") []
  (.func .expression [] [.paramProp { access := some .public_ } (.ident "x" (at_ 29 30)) (at_ 22 30)] [] false []
    (at_ 21 34)) {} (at_ 10 34)] [] (at_ 0 36)

example : ∃ x, At x withProp ∧ Invalid x (at_ 22 30) :=
  ⟨_, .kid rfl (List.mem_singleton_self _) (.refl _),
    .paramProp _ _ _ _ _ (List.mem_singleton_self _) (.mods _ _ (.inl (by simp)))⟩

/-- A field `accessor x`, a class with a decorator, and a namespace with a variable. -/
example : Invalid (.field false (.name "x") [] [] {} true [] (at_ 0 1)) (at_ 0 1) := .accessor ..
example : Invalid (.decorated [.ident "d" (at_ 1 2)] withProp (at_ 0 9)) (at_ 1 2) :=
  .decorator _ _ rfl (List.mem_singleton_self (Ts.ident "d" (at_ 1 2)))
example : Invalid (.ns false [.varDecl .const_ [] (at_ 1 2)] (at_ 0 3)) (at_ 0 3) :=
  (namespace_invalid_iff _ _ _).mpr ⟨rfl, _, List.mem_singleton_self _, fun h => by cases h⟩
-- a namespace with types only is none, and neither is one with `declare`
example (s' : Span) : ¬ Invalid (.ns false [.typeDecl .alias "T" [] (at_ 1 2)] (at_ 0 3)) s' := by
  rw [namespace_invalid_iff]; rintro ⟨_, t, ht, h⟩
  rw [List.mem_singleton] at ht; subst ht; exact h (.type ..)

/-! ## Erasure -/

/-- `log(<number>f(1)!)` with `function f(this: any, a) { return a + 1 }`. -/
def call : List Ts :=
  [.func .declaration [⟨"f", at_ 0 1⟩] [.typed (.ident "this" (at_ 1 2)) {} [.name "any" (at_ 2 3)] (at_ 1 3),
      .ident "a" (at_ 3 4)]
    [.node "ReturnStatement" [.node "BinaryExpression:+" [.ident "a" (at_ 5 6), .lit (.number "1") (at_ 6 7)] []
      (at_ 5 7)] [] (at_ 4 7)] false [] (at_ 0 8),
   .node "ExpressionStatement" [.call (.ident "log" (at_ 9 10))
     [.wrap .assertion (.wrap .nonNull (.call (.ident "f" (at_ 11 12)) [.lit (.number "1") (at_ 12 13)] false []
       (at_ 11 13)) [] (at_ 11 14)) [.name "number" (at_ 10 11)] (at_ 10 14)] false [] (at_ 9 15)] [] (at_ 9 15)]

#guard runEs 20 (eraseL call) [] == some (["2"], [])

-- the hypotheses of `this_parameter`
example : isThis (.typed (.ident "this" (at_ 1 2)) {} [.name "any" (at_ 2 3)] (at_ 1 3)) = true ∧
    ∀ q ∈ [Ts.ident "a" (at_ 3 4)], isThis q = false := by simp [isThis]

/-- `class C { declare a; private b = 1; c }` and `new C()`. -/
def fields : List Ts :=
  [.cls true false [⟨"C", at_ 0 1⟩] [] [
    .field false (.name "a") [] [] { declare_ := true } false [] (at_ 2 3),
    .field false (.name "b") [] [.lit (.number "1") (at_ 4 5)] { access := some .private_ } false [] (at_ 3 5),
    .field false (.name "c") [] [] {} false [] (at_ 5 6)] [] (at_ 0 7)]

/-- The hypotheses of `new_erase`: `new C()` gives an object with the fields `b` and `c`. -/
def instance_ : Option (Val × List String) :=
  match evalW esView (eraseL fields) 10 (erase (.new (.ident "C" (at_ 8 9)) [] [] ⟨0, 0⟩))
      (initial esView (eraseL fields)) with
  | some (.val (.obj kvs), _) => some (.obj kvs, kvs.map (·.1))
  | _ => none
#guard instance_ == some (.obj [("b", .num 1), ("c", .undef)], ["b", "c"])

/-! ## Imports -/

/-- `import type { A } from 'a'; import { type B } from 'b'; import { type C, d } from 'c';
    import 'e'; export type * from 'f'; export { g } from 'g'`. -/
def modules : List Ts :=
  [.importDecl true "a" [⟨false, some "A", ⟨"A", at_ 0 1⟩⟩] (at_ 0 2),
   .importDecl false "b" [⟨true, some "B", ⟨"B", at_ 3 4⟩⟩] (at_ 3 5),
   .importDecl false "c" [⟨true, some "C", ⟨"C", at_ 6 7⟩⟩, ⟨false, some "d", ⟨"d", at_ 8 9⟩⟩] (at_ 6 10),
   .importDecl false "e" [] (at_ 10 12), .exportAll true none "f" (at_ 12 14),
   .exportSpecs false (some "g") [⟨false, ⟨"g", at_ 14 15⟩, "g"⟩] (at_ 14 16)]

/-- The hypothesis of `requests_erase` and `requests_iff`. -/
theorem modules_statements : ∀ t ∈ modules, isStatement t = true := by decide

#guard requests (eraseL modules) == ["c", "e", "g"]

/-! ## AssignedNames -/

/-- The target `[a as any, ...(b!)]`: the hypothesis of `assigned_erase`. -/
def target : Ts := .arrayPat [.wrap .as_ (.ident "a" (at_ 1 2)) [.name "any" (at_ 6 9)] (at_ 1 9),
  .rest (.wrap .nonNull (.ident "b" (at_ 15 16)) [] (at_ 15 17)) (at_ 11 18)] (at_ 0 19)

example : IsTarget target := by
  refine .array _ fun e he => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact .wrap _ _ _ (.ident ..)
  · exact .rest _ (.wrap _ _ _ (.ident ..))

-- the wrappers of the targets of `[a as any, ...(b!)] = (c as any)` go away, that of the value stays
#guard match bareTargets (.assign "=" target (.wrap .as_ (.ident "c" (at_ 20 21)) [] (at_ 20 28)) (at_ 0 29)) with
  | .assign _ (.arrayPat [.ident "a" _, .rest (.ident "b" _) _] _) (.wrap .as_ (.ident "c" _) _ _) _ => true
  | _ => false

#guard target.assignedNames == [("a", at_ 1 2), ("b", at_ 15 16)]

end SvelteStatic.Pkg03Scoping09.Examples
