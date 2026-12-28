/-
  Annex D.6 (SvelteRender), package 00-front-21: the hypotheses of the theorems can be satisfied, and the equality of
  `module_compiles` is not one that holds for every pair of modules. The module is

    let n = $state(1); const d = $derived(n); export function up() { n = 2; }

  and a module with types is `t`.
-/
import SvelteRender.Pkg00Front21Types

namespace SvelteRender.Pkg00Front21.Examples

open SvelteCore (Span Ident)
open SvelteStatic.Pkg00Front14 (Stm)

/-- Different spans for the nodes. -/
def sp (n : Nat) : Span := ⟨n, n + 1⟩

/-- `const x = f(a);` or `let x = f(a);`, at the position `n`. -/
def var (k : SvelteCore.VarKind) (x f : String) (a : J) (n : Nat) : J :=
  .varDecl k [.declarator k (.ident x (sp n)) [.call (.ident f (sp (n + 1))) [a] false (sp (n + 2))] (sp (n + 3))] (sp (n + 4))

/-- `function up() { n = 2; }`. -/
def up : J := .func { kind := .declaration, id := some ⟨"up", sp 40⟩, name := "up" } []
  [.expr (.assign .eq false (.ident "n" (sp 41)) (.lit (.number "2") (sp 42)) (sp 43)) (sp 44)] (sp 45)

/-- The module. -/
def m : Mod := ⟨[.plain (var .let_ "n" "$state" (.lit (.number "1") (sp 0)) 10),
  .plain (var .const_ "d" "$derived" (.ident "n" (sp 20)) 30), .exported up], ⟨0, 100⟩, {}, [], [], []⟩

/-- `let n = $state(1 as number); let k: number = n + 1; type T = string;`. -/
def t : TMod := ⟨[⟨false, [], .plain (.varDecl .let_ [.declarator .let_ (.ident "n" (sp 10))
    [.call (.ident "$state" (sp 11)) [.wrap .as_ (.lit (.number "1") (sp 0)) [] (sp 1)] false [] (sp 12)] (sp 13)] (sp 14))⟩,
  ⟨false, [], .plain (.varDecl .let_ [.declarator .let_ (.typed (.ident "k" (sp 20)) {} [.name "number" (sp 21)] (sp 22))
    [.binary "+" (.ident "n" (sp 23)) (.lit (.number "1") (sp 24)) (sp 25)] (sp 26)] (sp 27))⟩,
  ⟨false, [], .plain (.typeDecl .alias "T" [.name "string" (sp 30)] (sp 31))⟩], ⟨0, 100⟩, {}, [], [], []⟩

/-- The options of an empty object. -/
def co : SvelteStatic.OptValue := .object []

/-- The code of the output. -/
def out : Option Rec := match m.compile co [] with
  | .accepted r _ => some r
  | .rejected _ => none

/-! The module is accepted, so `Acceptable` can hold, and the second part of `module_compiles` speaks about it. -/
#guard out.isSome

/-! The answers for the two references to `n` are not those of a variable without a rune. -/
#guard (m.info {}).kind "n" (sp 41) = .state ∧ (m.info {}).kind "n" (sp 20) = .state

/-- One type of values. -/
local instance : Dom Unit := ⟨(), fun _ => false, fun _ => true, fun _ => true⟩

/-- The first operations of a behavior, when each has a normal completion; the body of a function follows its creation. -/
def ops : Nat → Tr Unit → List String
  | 0, _ => []
  | _, .done _ | _, .fail _ | _, .stuck => ["end"]
  | n + 1, .op o _ k => (match o with | .rt r => reprStr r | _ => "es") :: ops n (k (.ok ()))
  | n + 1, .func _ sem k => ops n (sem ⟨(), some (), (), ()⟩) ++ ops n (k ())

/-- The number of operations of the runtime. -/
def calls (t : Tr Unit) : Nat := ((ops 40 t).filter fun s => s != "es" && s != "end").length

/-! The compiled module and its source by the rules of this document perform the same operations, the calls of the
    runtime among them; the module that is not compiled performs none, so the equality of `module_compiles` fails for a
    compiler that leaves the runes. -/
#guard (out.map fun r => ops 40 (evMod .js 5 r)) = some (ops 40 (evMod (m.info {}) 5 m.record))
#guard 0 < calls (evMod (m.info {}) 5 m.record)
#guard calls (evMod .js 5 m.record) = 0

/-! `t` has a module without types, with the operator `+` and without the type alias. -/
#guard match t.strip with
  | some ⟨[.plain (.varDecl _ [.declarator _ (.ident "n" _) [.call _ [.lit _ _] _ _] _] _),
      .plain (.varDecl _ [.declarator _ (.ident "k" _) [.binary "+" _ _ _] _] _)], _, _, _, _, _⟩ => true
  | _ => false
#guard match t.compile co [] with | some (.accepted _ _) => true | _ => false

/-- The hypothesis of `ts_module_compiles` holds for every module that `strip` accepts. -/
example (t : TMod) (h : t.strip ≠ none) : ∀ st ∈ t.source.stms, ∀ a, st.tree = some a →
    ∀ x s, SvelteStatic.Pkg03Scoping09.At x a → ¬ SvelteStatic.Pkg03Scoping09.Invalid x s :=
  fun st h1 a h2 x s h3 h4 => h ((strip_none t).mpr ⟨st, h1, a, h2, x, s, h3, h4⟩)

/-! The hypotheses on modes, kinds and patterns. -/
example : (Mode.norm : Mode Unit).simple = true := rfl
example : Kind.derived ≠ Kind.plain := by decide
example : isTarget (.ident "x" (sp 0)) = true ∧ isTarget (.hole (sp 0)) = false := ⟨rfl, rfl⟩
example : isElem (.defVal (.ident "x" (sp 0)) (.undef) (sp 1)) = true := rfl

end SvelteRender.Pkg00Front21.Examples
