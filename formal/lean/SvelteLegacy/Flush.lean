/-
  Annex D (SvelteLegacy): the runtime semantics of reactive statements on the client
  (sec-legacy-reactive-client): the reactive statement effects, the extra effect that runs the
  dirty ones in order and resets them, writes to legacy state (sec-legacyassign, sec-internalset
  step 1) and the invalidation of the statements that depend on the written binding.
  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Reactive

namespace SvelteLegacy

/-- The environment `env` with the binding named `n` set to `v` (sec-legacy-state-runtime). -/
def upd {V : Type} (env : String → V) (n : String) (v : V) : String → V :=
  fun m => if m = n then v else env m

/-- The state of the reactive statements of one component instance
    (sec-legacy-reactive-client):

* `env`: the current value of each binding (the value of its source, sec-legacy-state-runtime);
* `dirty s`: the reactive statement effect of `s` is dirty (one of its dependencies changed
  since it last ran, sec-markreactions);
* `ran s`: `s` has already run in the current flush;
* `trace`: the runs of statement bodies so far, each with the environment that the body read. -/
structure RState (V : Type) where
  env : String → V
  dirty : RStmt → Bool
  ran : RStmt → Bool
  trace : List (RStmt × (String → V))

section
variable {V : Type} (eq : V → V → Bool) (order : List RStmt)
  (body : RStmt → (String → V) → List (String × V))

/-- A write `n = v` to legacy state (LegacyAssign, sec-legacyassign; InternalSet,
    sec-internalset): if the equality function of the source (`eq`: SafeEquals, or StrictEquals in
    an immutable component, sec-legacy-state-runtime) says the new value equals the current one,
    nothing happens (step 1); otherwise the value is stored and every reactive statement effect
    that depends on `n` is marked dirty (step 7, MarkReactions, sec-markreactions). -/
def write (st : RState V) (w : String × V) : RState V :=
  if eq w.2 (st.env w.1) then st
  else { st with
    env := upd st.env w.1 w.2
    dirty := fun s => st.dirty s || (decide (s ∈ order) && s.deps.contains w.1) }

/-- The bindings that a list of writes, made in order from the environment `env`, actually
    changes: a write that the equality function `eq` considers equal to the current value is not
    stored and invalidates nothing (InternalSet step 1, sec-internalset; sec-legacyassign,
    sec-legacy-state-runtime); every other write changes its binding (legacy.state.assignment). -/
def effWrites : (String → V) → List (String × V) → List String
  | _, [] => []
  | env, w :: t =>
    if eq w.2 (env w.1) then effWrites env t else w.1 :: effWrites (upd env w.1 w.2) t

/-- Running the reactive statement effect of `r` (sec-legacy-reactive-client step 1): the effect
    becomes clean; unless `r` has already run in the current flush, its body runs (with Untrack)
    on the current environment and makes the writes that `body` (the JavaScript oracle) gives,
    in order. -/
def runEffect (r : RStmt) (st : RState V) : RState V :=
  let st := { st with dirty := fun s => if s = r then false else st.dirty s }
  if st.ran r then st
  else (body r st.env).foldl (write eq order)
    { st with ran := fun s => if s = r then true else st.ran s, trace := st.trace ++ [(r, st.env)] }

/-- One step of a pass over the reactive statement effects: run the effect of `r` if it is
    dirty (sec-legacy-reactive-client). -/
def stepR (st : RState V) (r : RStmt) : RState V :=
  if st.dirty r then runEffect eq order body r st else st

/-- A pass over the reactive statement effects in the order of OrderReactiveStatements
    (sec-legacy-reactive-client): the dirty ones run. -/
def pass (st : RState V) : RState V := order.foldl (stepR eq order body) st

/-- A flush of the reactive statements of a component (sec-legacy-reactive-client,
    legacy.reactive.once-per-flush): the dirty reactive statement effects run in order (they
    come first in the effect tree, sec-flush); then the extra effect runs the ones that are dirty
    again in the order of OrderReactiveStatements and marks every statement as not having run in
    this flush. -/
def flush (st : RState V) : RState V :=
  { pass eq order body (pass eq order body st) with ran := fun _ => false }

/-- Writes made outside the reactive statements before a flush, for example by an event handler
    (legacy.state.assignment, sec-legacy-reactive-client, sec-legacyassign). -/
def external (ws : List (String × V)) (st : RState V) : RState V := ws.foldl (write eq order) st

/-- The state after the instance script has run with the bindings `env`: every reactive
    statement effect is created dirty, and the statements run at the initial flush
    (sec-legacy-reactive-client step 2, legacy.reactive.initial-run). -/
def initial (env : String → V) : RState V where
  env := env
  dirty := fun s => decide (s ∈ order)
  ran := fun _ => false
  trace := []

end

end SvelteLegacy
