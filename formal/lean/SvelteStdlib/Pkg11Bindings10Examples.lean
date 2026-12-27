/-
  Annex D.10 (SvelteStdlib), work package 11-bindings-10: examples. The hypotheses of the theorems hold in the run `w1` of Pkg03Scoping06Examples.lean: the store 0 holds the array `[{ x: 1 }, 7]`.
-/
import SvelteStdlib.Pkg11Bindings10
import SvelteStdlib.Pkg03Scoping06Examples

namespace SvelteStdlib
namespace Pkg11Bindings10
namespace Examples

open Pkg03Scoping05 hiding init flush batch rounds visit visit_runs flush_runs doOp Op runs
open Pkg03Scoping06 Pkg03Scoping06.Examples

/-- `Assignment` for `$0`, with the store name a constant. -/
example : E.cfg.callable 0 = true ∧ ∃ w', Assignment E .handler 0 0 (.num (.int 3)) w1 [] (.num (.int 3)) w' := ⟨rfl, _, .value rfl⟩

/-- `Assignment` for `$0[0].x`: `set` is to be called with the array. -/
example : ∃ w', Assignment E .handler 0 0 (.num (.int 3)) w1 ["0", "x"] (.obj 100) w' :=
  ⟨_, .member (o := 101) (q := "x") rfl rfl (.step 100 101 "0" "x" "x" [] (.here 101 "x")) rfl⟩

/-- A prop of a child that is bound to it. -/
example : ∃ F : Env, F.prop 0 = ⟨.sub 0, ["0", "x"]⟩ ∧ F.cfg.callable 0 = true ∧ (∃ d w, eval F .handler (.lit (.num (.int 3))) w1 = (.ok (.num (.int 3)), d, w)) ∧
    ∃ w', Assignment F .handler 0 0 (.num (.int 3)) w1 ["0", "x"] (.obj 100) w' :=
  ⟨{ E with prop := fun _ => ⟨.sub 0, ["0", "x"]⟩ }, rfl, rfl, ⟨_, _, by rw [eval]; rfl⟩, _,
    .member (o := 101) (q := "x") rfl rfl (.step 100 101 "0" "x" "x" [] (.here 101 "x")) rfl⟩

end Examples
end Pkg11Bindings10
end SvelteStdlib
