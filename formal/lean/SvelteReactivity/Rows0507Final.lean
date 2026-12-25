/-
  Annex D.1, the extended machine (sec-annex-d-lean-rows-05-07): the "final values" part of
  req reactivity.inv.batching for flushes in which no effect writes.

  req reactivity.inv.batching: "All writes made between two flushes form one batch, whose affected
  effects run once, after the batch is flushed, and see the final values". `flush_batch_final` is
  only the conjunction of two existing theorems, kept as a cross-reference: `flushSync_once` (each
  effect starts at most one run during the flush, which needs `NoWrites`) and
  `flush_returns_clean` (when the flush returns normally, every live effect that was not held is
  clean and every signal that its last run read outside `untrack` is up to date with the version
  that run saw; this one does not need `NoWrites`). It adds no case to either: in particular
  `r.ran = true` says that a run of the effect has recorded its dependencies, not that it ran in this flush, and
  writes made by effects, for which more runs are allowed, are not covered. It is not counted as
  formalizing the "final values" part of the invariant.

  Clause references: sec-reactivity-invariant-batching, sec-flushbatch, sec-isdirty,
  sec-updatereaction.
-/
import SvelteReactivity.MachineUnifyOnce

namespace SvelteReactivity.XM

open SvelteReactivity

variable {V X R : Type} [Inhabited V] [DecidableEq V] (g : MG V X R)

/-- The conjunction of `flushSync_once` and `flush_returns_clean` (req reactivity.inv.batching,
  a cross-reference, not a new result). From every reachable state, when nothing writes,
  `flushSync()` starts at most one run of each effect; when it returns normally, every live effect
  that was not held before it has run (in this flush or before it), is clean, and
  every signal that its last run read is up to date with the version that run saw. -/
theorem flush_batch_final (hN : NoWrites g) (hg : g.x.Acyclic) {st : MS V X R} (h : MReach g st)
    (fuel : Nat) (hx : (go g fuel .flush st).exc = false) :
    (∃ l, ((TopOp.flush fuel).run g st).ev = st.ev ++ l ∧ ∀ x, starts x l ≤ 1) ∧
    ∀ e, ((TopOp.flush fuel).run g st).live e = true → e ∉ st.held →
      ∃ r, ((TopOp.flush fuel).run g st).effs e = some r ∧ r.forced = false ∧ r.ran = true ∧
        CleanDeps ((TopOp.flush fuel).run g st).d r.deps :=
  ⟨flushSync_once g hN hg h fuel, fun e hl hnh => flush_returns_clean g hg h fuel hx e hl hnh⟩

end SvelteReactivity.XM
