/-
  Annex D.7 (SvelteSSR), package 00-front-30: the hypotheses of the theorems of `Pkg00Front30Old.lean` are satisfiable together.
-/
import SvelteSSR.Pkg00Front30Old

namespace SvelteSSR.Pkg00Front30.Examples

open SvelteReactivity.Pkg00Front30 (Says Still Vals)
open SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front22

/-- `let a = $state([1, 2])`, `let d = $derived(a)`, and the item 0 of `d`. -/
def a : CE := .get ([], 0)
def d : CE := .memo ([], 1) a
def e : CE := .add (.nth d 0) (.nth a 1)
def ns : List CE := [a, d]

theorem closed : Closed ns := by unfold Closed; decide
theorem inNs : ∀ c ∈ leaves e, c ∈ ns := by decide
theorem noKey : NoKey e := ⟨trivial, trivial⟩

/-- `a` was written first, and then `d` was evaluated, which gives the same array. -/
def S : Pkg00Front22.Sto := (Pkg00Front22.run d (Sto.empty.put a ⟨.list [1, 2], none⟩)).1

/-- The evaluation reads `d` and `a`, and gives 3. -/
example : Says Still (valOf ns S) (oP ns e) ⟨.num 7, none⟩ [(true, 2), (true, 1)] ⟨.num 3, none⟩ ⟨.num 7, none⟩ :=
  pv_says (shows_valOf ns S) ⟨.num 7, none⟩ noKey inNs

/-- The instance exists for these signals, and a derived that makes an array gives it the next identity. -/
example : Vals V := oldVals ns closed
example : ∃ w, Says Still (valOf ns S) ((oP ns (.lit (.list [4]))).bind nameP) ⟨.num 7, none⟩ [] ⟨.list [4], some 7⟩ w :=
  derived_says (shows_valOf ns S) 7 (e := .lit (.list [4])) trivial (by decide)

/-- A `{#key}` block: the same array keeps the content, another one with the same items does not. -/
example : (unV .key 1 ⟨.list [1], some 3⟩).v = (unV .key 2 ⟨.list [1], some 3⟩).v := (key_block (by decide) _ _).mpr rfl
example : (unV .key 1 ⟨.list [1], none⟩).v ≠ (unV .key 2 ⟨.list [1], none⟩).v := fun h => absurd ((key_block (by decide) _ _).mp h) (by decide)

end SvelteSSR.Pkg00Front30.Examples
