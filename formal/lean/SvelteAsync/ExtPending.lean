/-
  Annex D.9 (SvelteAsync), extensions of the extended model (sec-annex-d-async-ext): which blocked
  runs stand for an evaluation that the specification starts at once with the current value
  (async.effect-pending.count, sec-createasyncexpression, sec-annex-d-async-ext-spec).

  The extended machine (`Full*.lean`) represents an evaluation that reads an async value that is
  pending in its batch by a *blocked* run (`blk`). The specification evaluates such an expression
  at once with the current value of the async values it reads when the expression depends on
  another change of the batch, and again once the values settle (sec-createasyncexpression); when
  the expression depends only on async values that are pending in the batch, it is not evaluated
  before they settle. `extraEval` tells the first case apart; `ExtSpec.lean` adds the evaluations
  with the current value to the machine's observations.
-/
import SvelteAsync.FullTheorems

namespace SvelteAsync.Full

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- The blocked run `r` of batch `b` stands for an evaluation of the specification with the current
  value of the async signals it reads (sec-createasyncexpression): the committed value of its
  expression read a value that the batch's own view changes, other than the value of an async
  signal that is pending in the batch. (async.effect-pending.count, sec-annex-d-async-ext-spec) -/
def extraEval (A : App V) (st : St V) (b : Batch V) (r : Run V) : Bool :=
  r.blk && r.out.isNone &&
    match st.shown r.rid.expr with
    | some c => c.deps.any (fun p => match bO A st (ownView A st b) b p.1 with
      | some y => decide (y ≠ p.2)
      | none => false)
    | none => true

theorem extraEval_blk {A : App V} {st : St V} {b : Batch V} {r : Run V} (h : extraEval A st b r = true) :
    r.blk = true := by
  simp only [extraEval, Bool.and_eq_true] at h
  exact h.1.1

end SvelteAsync.Full
