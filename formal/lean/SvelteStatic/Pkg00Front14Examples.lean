/-
  Annex D.5 (SvelteStatic), package 00-front-14: the hypotheses of the theorems can be satisfied, and the
  conditions of conformance.compiler.module hold for some modules and fail for others.

    import type { T } from './t.js';
    export const n = $state(1 as T);
    enum E {}                               (only in `bad`)
-/
import SvelteStatic.Pkg00Front14Source

namespace SvelteStatic.Pkg00Front14.Examples

open SvelteCore SvelteStatic.Es SvelteStatic.Pkg00Front14
open Pkg03Scoping09 (Ts)

/-- Different spans for the nodes. -/
def sp (n : Nat) : Span := ⟨n, n + 1⟩

/-- `import type { T } from './t.js'`. -/
def typeImport : TStm := ⟨true, [], .importDecl "./t.js" [(.name "T" false, ⟨"T", sp 1⟩)] (sp 2)⟩

/-- `export const n = r(1 as T)`. -/
def decl (r : String) : TStm := ⟨false, [], .exported (.varDecl .const_ [.declarator (.ident "n" (sp 3))
  [.call (.ident r (sp 4)) [.wrap .as_ (.lit (.number "1") (sp 5)) [.name "T" (sp 6)] (sp 7)] false [] (sp 8)] (sp 9)]
  (sp 10))⟩

/-- The module above. -/
def good : TSource := ⟨[typeImport, decl "$state"], ⟨0, 100⟩, {}⟩
/-- The module with an enum. -/
def bad : TSource := ⟨[typeImport, decl "$state", ⟨false, [], .plain (.enum ⟨"E", sp 20⟩ [] (sp 21))⟩], ⟨0, 100⟩, {}⟩
/-- An exported derived, which is rejected (derived_invalid_export). -/
def derived : TSource := ⟨[decl "$derived"], ⟨0, 100⟩, {}⟩

/-- The hypothesis of `ts_accepted` holds for `good`: no item has a construct of
    sec-typescript-early-errors. -/
theorem good_erasable : ∀ st ∈ good.stms, ∀ a, st.tree = some a → ∀ x s, Pkg03Scoping09.At x a → ¬ Pkg03Scoping09.Invalid x s := by
  intro st h a ha x s h1 h2
  have h3 := unerasable_iff.mpr ⟨a, ha, x, s, h1, h2⟩
  have h4 : good.stms.any TStm.unerasable = false := by decide
  rw [List.any_eq_false] at h4
  exact h4 st h h3

/-- So the type-only import is removed, and one item stays. -/
example : ∃ s, good.erase = some s ∧ s.stms = [(decl "$state").erase] :=
  let ⟨s, h1, h2, _⟩ := ts_accepted (co := .object []) (f := []) good_erasable
  ⟨s, h1, h2⟩

/-- `bad` has no erasure. -/
example : bad.erase = none := by decide

/-- Whether the module is accepted, and the codes. -/
def codes (t : TSource) : Option (List String) :=
  (t.compile (.object []) []).map fun x => match x.2 with
    | .accepted _ _ => []
    | .rejected cs => cs.map (·.1)

/-! `Acceptable` holds for the erasure of `good` and not for that of `derived`; the option hypothesis of
    `earlyError_iff` holds for no options and fails for an unknown one. -/
#guard codes good = some []
#guard codes derived = some ["derived_invalid_export"]
#guard codes bad = none
#guard (match (good.compile (.object [⟨"unknown", .bool true⟩]) []).map (·.2) with
  | some (Outcome.rejected _) => true | _ => false)

end SvelteStatic.Pkg00Front14.Examples
