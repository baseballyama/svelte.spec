/-
  Annex D.10 (SvelteStdlib), work package 21-stdlib-motion-15: programs that satisfy the hypotheses of the theorems of
  Pkg21StdlibMotion15Reqs.lean, and what they do. The kernel evaluates them.
-/
import SvelteStdlib.Pkg20StdlibReactivity07Examples
import SvelteStdlib.Pkg21StdlibMotion15Reqs

set_option maxRecDepth 100000

namespace SvelteStdlib
namespace Pkg21StdlibMotion15

open Pkg20StdlibReactivity06 hiding run step
open Pkg20StdlibReactivity07 (UCode Prog tag mqRecord)

/-- Derived 0 reads `prefersReducedMotion.current`. -/
def demo : Prog where
  variant := .client
  nd := 1
  der := fun _ => (true, .current (.mq 0) fun r => .ret (match r with | .ok v => v | .error _ => .undef))
  depth := 6
  limit := 9
  props := fun _ => .num 1
  matching := []

/-- A read of `prefersReducedMotion.current`. -/
def read : UCode := .current (.mq 0) fun r => .ret (match r with | .ok v => v | .error _ => .undef)
/-- The browser: the user preference changes. -/
def change (b : Bool) : UCode := .setMatches reducedList b (.fire (.list reducedList) (.ret .undef))
/-- `b` the first time that this code runs, nothing later: the variable `x` counts. -/
def once (x : Nat) (b : UCode) : UCode := .ext x fun v => if v = .undef then .assign x (.num 1) b else .ret .undef

/-- An effect that reads `current` and then dispatches `change` itself, in its first run. -/
def selfDispatch : NCode := .seq read fun _ => .seq (once 0 (change true)) fun _ => .ret (.ok .undef)
/-- An effect that reads `current` and creates an effect that dispatches `change` when it runs for the first time. -/
def parent (sync : Bool) : NCode := .seq read fun _ => .effect sync (.seq (once 0 (change true)) .ret) (.ret (.ok .undef))
/-- An effect that creates one that reads `current`. -/
def outer : NCode := .effect false (.seq read .ret) (.ret (.ok .undef))

/-- The events with a name, after those of the evaluation of the modules: `(0, e)` the start of a run of the effect `e`, `(3, 2 * e + 1)` its read of `current`, `(5, 0)` the
    dispatch, `(4, 0)` the call of *update*, `(6, 1)` and `(7, 0)` the listener that is added and removed, `(2, _)` the end of a run. -/
def tags (p : List NStmt) : List (Nat × Nat) :=
  (((runN demo p).st.tr.drop (start demo).st.tr.length).map tag).filter (· ≠ (9, 0))

/-- `reduced_reruns_effect`: the event is dispatched outside every reaction. -/
example : tags [.effect false (.seq read .ret), .flush, .act (change true), .flush] =
    [(0, 0), (6, 1), (3, 1), (2, 0), (5, 0), (4, 0), (0, 0), (3, 1), (2, 1)] := by decide

/-- The effect itself dispatches the event in the run that read `current`: it runs again, and only once. -/
example : tags [.effect false selfDispatch, .flush] = [(0, 0), (6, 1), (3, 1), (5, 0), (4, 0), (2, 2), (0, 0), (3, 1), (2, 2)] := by decide

/-- An effect that runs when it is created dispatches the event during that run: it runs again in the next flush. -/
example : tags [.effect true selfDispatch, .flush] = [(0, 0), (6, 1), (3, 1), (5, 0), (4, 0), (2, 2), (0, 0), (3, 1), (2, 2)] := by decide

/-- A child effect dispatches the event, after the run of its parent or during it: the parent runs again (and creates another child). -/
example : tags [.effect false (parent false), .flush] =
    [(0, 0), (6, 1), (3, 1), (2, 2), (0, 1), (5, 0), (4, 0), (2, 2), (0, 0), (3, 1), (2, 2), (0, 2), (2, 2)] := by decide
example : tags [.effect false (parent true), .flush] =
    [(0, 0), (6, 1), (3, 1), (0, 1), (5, 0), (4, 0), (2, 2), (2, 2), (0, 0), (3, 1), (0, 2), (2, 2), (2, 2)] := by decide

/-- A child effect that reads `current` runs again without its parent; after the destruction of the parent nothing runs, and the listener is removed. -/
example : tags [.effect false outer, .flush, .act (change true), .flush, .destroy 0, .flush, .act (change false), .flush] =
    [(0, 0), (2, 2), (0, 1), (6, 1), (3, 3), (2, 0), (5, 0), (4, 0), (0, 1), (3, 3), (2, 1), (7, 0), (5, 0)] := by decide

/-- `FlushedN` without a stack overflow; the effect that dispatched the event is alive at the end, and so is a child effect that read `current`. -/
example : ∃ w, FlushedN demo [.effect false selfDispatch] w ∧ (∃ y, w.st.c.effs[0]? = some y ∧ y.alive = true) ∧ (w.st.tr.map tag).contains (9, 1) = false :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, ⟨_, rfl, by decide⟩, by decide⟩
example : ∃ w, FlushedN demo [.effect false outer, .flush, .act (change true)] w ∧ (∃ y, w.st.c.effs[1]? = some y ∧ y.alive = true) :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, ⟨_, rfl, by decide⟩⟩

/-- `reduced_reruns_derived`: a child effect reads derived 0, which is evaluated again after the event `(1, 0)`, and is connected at the end. -/
def viaDerived : NCode := .effect false (.seq (.derived 0 fun _ => .ret .undef) .ret) (.ret (.ok .undef))
example : tags [.effect false viaDerived, .flush, .act (change true), .flush] =
    [(0, 0), (2, 2), (0, 1), (1, 0), (6, 1), (3, 2), (2, 0), (2, 2), (5, 0), (4, 0), (1, 0), (3, 2), (2, 1), (0, 1), (2, 2)] := by decide
example : Connected (runN demo [.effect false viaDerived, .flush]).st.c 0 :=
  .eff (x := ⟨.ret .undef, true, true, [(.der 0, 1)]⟩) (v := 1) (List.mem_of_getElem? (i := 1) rfl) rfl (by decide)
/-- All its hypotheses about the end hold together, after the event: the flush ends, without a stack overflow, and the derived is connected. -/
example : ∃ w, FlushedN demo [.effect false viaDerived, .flush, .act (change true)] w ∧ (w.st.tr.map tag).contains (9, 1) = false ∧ Connected w.st.c 0 :=
  ⟨_, ⟨rfl, Prod.ext (by decide) rfl⟩, by decide, .eff (x := ⟨.ret .undef, true, true, [(.der 0, 2)]⟩) (v := 2) (List.mem_of_getElem? (i := 1) rfl) rfl (by decide)⟩

/-- `reduced_reread_derived`: an effect reads derived 0, dispatches the event, and reads it again in the same run: that read evaluates it. -/
example : tags [.effect false (.seq (.derived 0 fun _ => .ret .undef) fun _ => .seq (once 0 (change true)) fun _ => .seq (.derived 0 fun _ => .ret .undef) .ret), .flush] =
    [(0, 0), (1, 0), (6, 1), (3, 2), (2, 0), (5, 0), (4, 0), (1, 0), (3, 2), (2, 1), (2, 2), (0, 0), (2, 2)] := by decide

/-- An effect that always dispatches the event after its read never settles: the flush does not end normally (`effect_update_depth_exceeded`), which `FlushedN` excludes. -/
example : (flushSyncN demo.env (runN demo [.effect false (.seq read fun _ => .seq (change true) .ret)])).1 = false := by decide

/-- `reduced_read`: the number of the object, and the depth of the call stack. -/
example : reducedMotion demo.variant = some 0 ∧ demo.depth ≠ 0 := by decide

end Pkg21StdlibMotion15
end SvelteStdlib
