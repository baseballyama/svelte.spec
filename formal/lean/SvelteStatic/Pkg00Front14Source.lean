/-
  Annex D.5 (SvelteStatic), package 00-front-14: the source of a Svelte module as the list of its
  *ModuleItem*s (ECMA-262 16.2), with TypeScript syntax (`TSource`, a `.svelte.ts` module) and without
  (`Source`, a `.svelte.js` module), and the removal of the erasable TypeScript syntax between them
  (conformance.compiler.module: "`.svelte.ts` after removal of erasable TypeScript syntax").

  `Stm` keeps what `ModuleStatement` leaves out and the semantics needs: the imported and the exported
  names, and the specifiers of a re-export. `Source.syntax` is the module that the static rules read.
  The trees in the statements are `Ts` (package 03-scoping-09) and `Es`; the erasure of a tree is
  `Pkg03Scoping09.erase`. A construct of sec-typescript-early-errors is no erasable syntax, so a module with
  one has no erasure (`erase_none`).
-/
import SvelteStatic.Pkg00Front14Check
import SvelteStatic.Pkg03Scoping09Invalid

namespace SvelteStatic.Pkg00Front14

open SvelteCore SvelteStatic.Es SvelteStatic.Unified
open Pkg01SourceText04 (ModuleSyntax ModuleStatement)
open Pkg03Scoping09 (Ts dropsAll constructs At Invalid)

/-- What a specifier of an import declaration imports (ECMA-262 16.2.2): a name, written as an
    identifier or as a string, the default export, or the namespace object. -/
inductive Imported where
  | name (n : String) (quoted : Bool)
  | default_
  | namespace_
deriving Repr, DecidableEq, Inhabited, Lean.ToJson, Lean.FromJson

/-- A *ModuleItem* of a module (ECMA-262 16.2, sec-svelte-modules-syntax) with trees of the type `α`:
    a statement or declaration, an import declaration, `export` with a declaration, `export { l as n }`
    (the local name, the exported name, the span of the specifier), `export { i as n } from m`,
    `export * from m`, `export * as n from m`, and `export default`. -/
inductive Stm (α : Type) where
  | plain (a : α)
  | importDecl (source : String) (specs : List (Imported × Ident)) (sp : Span)
  | exported (a : α)
  | exportList (specs : List (Ident × String × Span)) (sp : Span)
  | exportFrom (source : String) (specs : List (String × String)) (sp : Span)
  | exportStar (source : String) (alias : Option String) (sp : Span)
  | exportDefault (a : α)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The statement that the static rules read (sec-svelte-modules-early-errors). -/
def Stm.statement : Stm Es → ModuleStatement
  | .plain e => .plain e
  | .importDecl src specs sp => .plain (.importDecl src (specs.map fun x => (x.2, false))
      (specs.filterMap fun x => match x.1 with | .name n false => some n | _ => none) sp)
  | .exported e => .exported e
  | .exportList specs sp => .exportList (specs.map fun x => (x.1, x.2.2)) sp
  | .exportFrom _ _ sp => .reexport "ExportNamedDeclaration" sp
  | .exportStar _ _ sp => .reexport "ExportAllDeclaration" sp
  | .exportDefault e => .exportDefault e

/-- A Svelte module without TypeScript syntax: its items, its span, and the facts of `SideTable`. -/
structure Source where
  stms : List (Stm Es)
  span : Span
  side : SideTable := {}
deriving Inhabited

/-- The syntax that the static rules read. -/
def Source.syntax (s : Source) : ModuleSyntax := ⟨s.stms.map Stm.statement, s.span, s.side⟩

/-! ## TypeScript -/

/-- An item of a module with TypeScript syntax: `typeOnly` for `import type` and `export type`, and
    for each specifier whether it is marked `type` (ts.erase.imports). -/
structure TStm where
  typeOnly : Bool := false
  marks : List Bool := []
  stm : Stm Ts
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson

/-- The specifiers that are not marked `type`. -/
def unmarked {β : Type} : List β → List Bool → List β
  | [], _ => []
  | x :: xs, [] => x :: xs
  | x :: xs, m :: ms => if m then unmarked xs ms else x :: unmarked xs ms

/-- Whether an item is removed as a whole (ts.erase.declarations, ts.erase.imports): a type-only
    declaration, exported or not, an `import type` or `export type`, and an import or export declaration
    all of whose specifiers are marked `type`. -/
def TStm.removed (t : TStm) : Bool :=
  match t.stm with
  | .plain a | .exported a | .exportDefault a => Pkg03Scoping09.removed a
  | .importDecl _ _ _ | .exportList _ _ | .exportFrom _ _ _ => dropsAll t.typeOnly t.marks
  | .exportStar _ _ _ => t.typeOnly

/-- The item after the removals (sec-typescript-erasure). -/
def TStm.erase (t : TStm) : Stm Es :=
  match t.stm with
  | .plain a => .plain (Pkg03Scoping09.erase a)
  | .exported a => .exported (Pkg03Scoping09.erase a)
  | .exportDefault a => .exportDefault (Pkg03Scoping09.erase a)
  | .importDecl src specs sp => .importDecl src (unmarked specs t.marks) sp
  | .exportList specs sp => .exportList (unmarked specs t.marks) sp
  | .exportFrom src specs sp => .exportFrom src (unmarked specs t.marks) sp
  | .exportStar src a sp => .exportStar src a sp

/-- The tree of an item, if it has one. -/
def TStm.tree (t : TStm) : Option Ts :=
  match t.stm with
  | .plain a | .exported a | .exportDefault a => some a
  | _ => none

/-- A Svelte module with TypeScript syntax (`.svelte.ts`). A module without TypeScript syntax is one, too. -/
structure TSource where
  stms : List TStm
  span : Span
  side : SideTable := {}
deriving Inhabited

/-- Whether an item has a construct of sec-typescript-early-errors, which is not erasable. -/
def TStm.unerasable (t : TStm) : Bool :=
  match t.tree with
  | some a => (constructs false a).any (XCtx.tsInvalid (constructs false a))
  | none => false

/-- **The removal of the erasable TypeScript syntax** (conformance.compiler.module,
    sec-typescript-erasure): the items that are not removed, each erased; `none` when the module has
    TypeScript syntax that is not erasable. -/
def TSource.erase (t : TSource) : Option Source :=
  if t.stms.any TStm.unerasable then none
  else some ⟨(t.stms.filter (!·.removed)).map TStm.erase, t.span, t.side⟩

theorem unerasable_iff {t : TStm} : t.unerasable = true ↔
    ∃ a, t.tree = some a ∧ ∃ x s, At x a ∧ Invalid x s := by
  unfold TStm.unerasable
  cases t.tree with
  | none => simp
  | some a =>
    simp only [List.any_eq_true, Option.some.injEq, exists_eq_left']
    constructor
    · rintro ⟨k, h1, h2⟩
      obtain ⟨x, h⟩ := (Pkg03Scoping09.constructs_iff _ a k.span).mp ⟨k, h1, h2, rfl⟩
      exact ⟨x, _, h⟩
    · rintro ⟨x, s, h⟩
      obtain ⟨k, h1, h2, _⟩ := (Pkg03Scoping09.constructs_iff (constructs false a) a s).mpr ⟨x, h⟩
      exact ⟨k, h1, h2⟩

/-- **The syntax that is not erasable** is exactly that of sec-typescript-early-errors: an enum, a parameter
    property, a decorator, an accessor field or a namespace with values, at any depth of an item
    and not in an ambient declaration (ts.invalid.enum, ts.invalid.parameter-property, ts.invalid.decorator,
    ts.invalid.accessor, ts.invalid.namespace). -/
theorem erase_none {t : TSource} : t.erase = none ↔
    ∃ st ∈ t.stms, ∃ a, st.tree = some a ∧ ∃ x s, At x a ∧ Invalid x s := by
  unfold TSource.erase
  split
  · rename_i h
    simp only [true_iff]
    obtain ⟨st, h1, h2⟩ := List.any_eq_true.mp h
    exact ⟨st, h1, unerasable_iff.mp h2⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    rintro ⟨st, h1, h2⟩
    exact h (List.any_eq_true.mpr ⟨st, h1, unerasable_iff.mpr h2⟩)

theorem erase_some {t : TSource} {s : Source} (h : t.erase = some s) :
    s.stms = (t.stms.filter (!·.removed)).map TStm.erase ∧ s.span = t.span ∧ s.side = t.side := by
  unfold TSource.erase at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl, rfl⟩

/-! ## The compilation of a module from its items -/

/-- The parser that gives the syntax of `s` (the parser is an oracle, sec-svelte-modules-syntax). -/
def Source.parser (s : Source) : Pkg01SourceText04.ModuleParser := fun _ _ => some s.syntax

/-- The compilation of a `.svelte.js` module up to its acceptance: `compile`, given the answer of the
    parser. -/
def Source.compile (s : Source) (co : OptValue) (f : List String) : Outcome :=
  Pkg00Front14.compile s.parser [] co f

/-- The compilation of a `.svelte.ts` module: the module without its erasable TypeScript syntax is compiled;
    `none` when the module has other TypeScript syntax, of which conformance.compiler.module says nothing. -/
def TSource.compile (t : TSource) (co : OptValue) (f : List String) : Option (Source × Outcome) :=
  t.erase.map fun s => (s, s.compile co f)

theorem parser_wellFormed {s : Source} {x : ModuleSyntax} :
    Pkg01SourceText04.WellFormed s.parser [] x ↔
      x = s.syntax ∧ Pkg01SourceText04.exportsDeclared s.syntax = true := by
  rw [wellFormed_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1 : s.syntax = x := Option.some.inj h1
    exact ⟨h1.symm, h1 ▸ h2⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩

/-- The rules that a parsed module must meet: the options have no fault, every local name of an export
    list is declared, and no rule of `EarlyError` applies (conformance.compiler.reject). -/
def Acceptable (s : Source) (co : OptValue) : Prop :=
  (∀ k, ¬ Pkg01SourceText11.Fault Pkg01SourceText11.module co k) ∧
    (∀ ls sp, .exportList ls sp ∈ s.syntax.statements → ∀ x ∈ ls,
      Pkg03Scoping02.TopDeclared (decls (analyze s.syntax.roots)) x.1.name) ∧
    ∀ c sp, ¬ EarlyError s.syntax (asyncOn co) c sp

/-- **[conformance.compiler.module], acceptance of a parsed module.** -/
theorem compile_accepted {s : Source} {co : OptValue} {f : List String} :
    (∃ x ds, s.compile co f = .accepted x ds) ↔ Acceptable s co := by
  unfold Source.compile
  rw [accepted_iff]
  constructor
  · intro h
    have hw : Pkg01SourceText04.exportsDeclared s.syntax = true := by
      refine Classical.byContradiction fun hd => h (.text ?_)
      rintro ⟨x, hx⟩
      exact hd (parser_wellFormed.mp hx).2
    exact ⟨fun k hk => h (.options hk), (Pkg01SourceText04.exportsDeclared_iff _).mp hw,
      fun c sp he => h (.early (parser_wellFormed.mpr ⟨rfl, hw⟩) he)⟩
  · rintro ⟨h1, h2, h3⟩ h
    cases h with
    | options hk => exact h1 _ hk
    | text hn => exact hn ⟨_, parser_wellFormed.mpr ⟨rfl, (Pkg01SourceText04.exportsDeclared_iff _).mpr h2⟩⟩
    | early hw he => obtain ⟨rfl, _⟩ := parser_wellFormed.mp hw; exact h3 _ _ he

/-- **[conformance.compiler.module], acceptance of a `.svelte.ts` module**: a module all of whose
    TypeScript syntax is erasable is accepted if and only if the module without it is one that no rule
    rejects. -/
theorem ts_accepted {t : TSource} {co : OptValue} {f : List String}
    (h : ∀ st ∈ t.stms, ∀ a, st.tree = some a → ∀ x s, At x a → ¬ Invalid x s) :
    ∃ s, t.erase = some s ∧ s.stms = (t.stms.filter (!·.removed)).map TStm.erase ∧
      ((∃ x ds, t.compile co f = some (s, .accepted x ds)) ↔ Acceptable s co) := by
  cases he : t.erase with
  | none =>
    obtain ⟨st, h1, a, h2, x, s, h3, h4⟩ := erase_none.mp he
    exact absurd h4 (h st h1 a h2 x s h3)
  | some s =>
    refine ⟨s, rfl, (erase_some he).1, ?_⟩
    rw [← compile_accepted (f := f)]
    unfold TSource.compile
    rw [he]
    simp

end SvelteStatic.Pkg00Front14
