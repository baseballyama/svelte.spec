/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-02: satisfiability of the hypotheses of the
  theorems of Pkg21StdlibMotion02Proofs.lean, and small programs that show that the definitions
  distinguish the cases (sec-annex-d-stdlib-pkg-reduced).
-/
import SvelteStdlib.Pkg21StdlibMotion02Proofs

namespace SvelteStdlib
namespace Pkg21StdlibMotion02
namespace Examples

open Subscriber

/-- A function that returns `current` of the object `i`. -/
def cur (i : Nat) (tracked : Bool := true) : Body := .cur i tracked (.ret true) (.ret false)

/-- An effect that reads `prefersReducedMotion.current`, and one that reads it through a derived. -/
def prog : List Op := [.derived (cur 0), .effect (cur 0), .effect (.der 0 (.ret true) (.ret false)), .flush]

def host (q : String) : Bool := q = "(prefers-reduced-motion: reduce)"

/-- The hypotheses of `reduced_reactive`, `reduced_reactive_now` and `change_reruns` hold in `prog`. -/
example : ∃ E, reducedMotion (reach .client host false prog) = some 0 ∧ (reach .client host false prog).effs[0]? = some E ∧
    E.alive = true ∧ (Rd.cur 0 true, some true) ∈ E.reads := by
  unfold reach; rw [init_client]; exact ⟨_, by decide, rfl, rfl, by decide⟩

example : ¬ NoList (reach .client host false prog).insts 0 := by
  unfold reach; rw [init_client]; rintro ⟨o, h, hn⟩; cases h; cases hn

/-- The hypotheses of `reduced_reactive_derived` and `reduced_reactive_through` hold in `prog`. -/
example : ∃ E D, (reach .client host false prog).effs[1]? = some E ∧ E.alive = true ∧ (Rd.der 0, some true) ∈ E.reads ∧
    (reach .client host false prog).ders[0]? = some D ∧ (Rd.cur 0 true, some true) ∈ D.reads := by
  unfold reach; rw [init_client]; exact ⟨_, _, rfl, rfl, by decide, rfl, by decide⟩

/-- The hypotheses of `Rec`, `Stale` and `Lis`: after `prog` the subscription is active, with one listener;
    after a `change` event the recorded version is stale. -/
example : Rec (reach .client host false prog).insts 0 0 ∧
    Stale (reach .client host false (prog ++ [.change 0])).insts 0 0 := by
  unfold reach; rw [init_client]
  exact ⟨⟨_, rfl, rfl, by decide, fun _ => by decide⟩, _, rfl, by decide⟩

/-- The results and the log of a program on the client. -/
def client (ops : List Op) : List (Out × List Entry) :=
  (run { v := .client, insts := [⟨("reactivity/media-query.js", "MediaQuery"), some ⟨reduceQuery, false, 0⟩, none, CS.init⟩],
         calls := [reduceQuery], env := [("prefersReducedMotion", 0)] } ops).2

example (ops : List Op) : client ops = (run (World.init .client (fun _ => false) false) ops).2 := by rw [init_client]; rfl

/-- The effect runs again after the event, not after the silent change. -/
example : client [.effect (cur 0), .flush, .host 0 true, .flush, .change 0, .flush] =
    [(.none, []), (.none, [.run 0 [(.cur 0 true, some false)] false]), (.none, []), (.none, []), (.none, []),
     (.none, [.run 0 [(.cur 0 true, some true)] true])] := by decide

/-- A read in `untrack` adds no listener, and the effect does not run again. -/
example : client [.effect (cur 0 false), .flush, .listeners 0, .change 0, .flush] =
    [(.none, []), (.none, [.run 0 [(.cur 0 false, some false)] false]), (.num 0, []), (.none, []), (.none, [])] := by decide

/-- The event of another list for the same query does not concern the effect. -/
example : client [.new reduceQuery none true, .effect (cur 0), .flush, .change 1, .flush, .listeners 0, .listeners 1, .cur 1, .calls] =
    [(.none, []), (.none, []), (.none, [.run 0 [(.cur 0 true, some false)] false]), (.none, []), (.none, []), (.num 1, []), (.num 0, []),
     (.val (some true), []), (.strs [reduceQuery, reduceQuery], [])] := by decide

/-- The listener is removed when the last effect that read `current` has been destroyed. -/
example : client [.effect (cur 0), .effect (cur 0), .flush, .destroy 0, .flush, .listeners 0, .destroy 1, .flush, .listeners 0] =
    [(.none, []), (.none, []), (.none, [.run 0 [(.cur 0 true, some false)] false, .run 1 [(.cur 0 true, some false)] false]),
     (.none, []), (.none, []), (.num 1, []), (.none, []), (.none, []), (.num 0, [])] := by decide

/-- NormalizeMediaQuery. -/
example : normalize "min-width: 1px" = "(min-width: 1px)" ∧ normalize "screen" = "screen" ∧ normalize "print,x" = "print,x" ∧
    normalize "Screen" = "(Screen)" ∧ normalize "()" = "(())" ∧ normalize "a (b) c" = "a (b) c" := by decide

/-- ResolveExport reports a name that two `export *` give with different bindings as ambiguous, and
    one binding that comes through both as found. -/
example : joinStar (.found ⟨"a", "x", .fn⟩) (.found ⟨"b", "x", .fn⟩) = .ambiguous ∧
    joinStar (.found ⟨"a", "x", .fn⟩) (.found ⟨"a", "x", .fn⟩) = .found ⟨"a", "x", .fn⟩ := by decide

end Examples
end Pkg21StdlibMotion02
end SvelteStdlib
