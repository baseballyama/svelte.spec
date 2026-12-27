/-
  Annex D.9 (SvelteAsync), work package 06-props-12 (inspect.fork): `$inspect` and forks.

  The base machine of `Machine.lean` (batches, async expressions, forks) is extended with the eager
  effects of `$inspect(...).with(callback)` (sec-evaluateinspect, CreateEagerEffect). They run in the
  real world: they read the latest value of every source, ignoring pending batches, which is `eagerSrc`
  (`ExtEager.lean`). Whenever a write is made the machine compares, for each eager effect, the values
  that its last run read with the values of the real world, and runs the effect again if one differs.

  Nothing in the definitions treats a fork specially: the writes that the function of a fork makes are
  followed by the same pass over the eager effects as the writes of an update. That this pass finds
  nothing to do is a theorem (`fork_silent`, in `Pkg06Props12Thm.lean`), which depends on how the real
  world is defined.
-/
import SvelteAsync.ExtEager

namespace SvelteAsync.Pkg06Props12

open SvelteReactivity (Sig Prog)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- An `$inspect(e1, ..., en).with(callback)` that has been evaluated (sec-evaluateinspect): its
  number, the inspected expressions, and the dependencies of the last run of its eager effect, with
  the values that they had. -/
structure Insp (V : Type) where
  id : Nat
  exprs : List (Prog V)
  deps : List (Sig × V)

/-- A call of the callback of the `$inspect` with number `id` (InvokeInspector,
  sec-evaluateinspect): with `"init"` or `"update"`, followed by the values. -/
structure Call (V : Type) where
  id : Nat
  init : Bool
  vals : List V
  deriving DecidableEq, Repr

/-- The state: the batches of the base machine, the eager effects, and every call of a callback so
  far, in order. -/
structure ISt (V : Type) where
  base : St V
  ins : List (Insp V)
  calls : List (Call V)

/-- The signals that the inspected expressions read when signal `s` has the value `o s`. -/
def sigs (o : Sig → V) (es : List (Prog V)) : List Sig := es.flatMap (fun p => p.reads o)

/-- The dependencies that a run of the eager effect records. -/
def snap (o : Sig → V) (es : List (Prog V)) : List (Sig × V) := (sigs o es).map (fun s => (s, o s))

/-- The values of the inspected expressions. -/
def vals (o : Sig → V) (es : List (Prog V)) : List V := es.map (fun p => p.eval o)

/-- The values of the signals in the real world, which eager effects read (CreateEagerEffect,
  sec-evaluateinspect; sec-async-fork: outside the fork, the state keeps its previous values). -/
def world (A : App V) (st : St V) : Sig → V := ov A (eagerSrc A st)

/-- Run the eager effect `I` if a signal that its last run read has another value now
  (sec-evaluateinspect; inspect.with.update, inspect.unchanged): the expressions are evaluated again
  and the callback is called with `"update"`. -/
def runI (o : Sig → V) (I : Insp V) : Insp V × List (Call V) :=
  if cons o I.deps then (I, [])
  else ({ I with deps := snap o I.exprs }, [⟨I.id, false, vals o I.exprs⟩])

/-- The pass over all eager effects. Their order is implementation-defined
  (sec-evaluateinspect, Annex E); here it is the order of creation. -/
def pass (s : ISt V) (o : Sig → V) : ISt V :=
  { s with ins := s.ins.map (fun I => (runI o I).1), calls := s.calls ++ s.ins.flatMap (fun I => (runI o I).2) }

/-- The writes of a list that change their source, when the sources have the values `src` before the first one:
  a write of the value that the source already has does nothing, and is not a write of the batch
  (sec-internalset, step 1; inspect.unchanged, async.fork.commit-superseded). -/
def keep (src : Nat → V) : List (Nat × V) → List (Nat × V)
  | [] => []
  | (i, v) :: ws =>
    if src i = v then keep src ws else (i, v) :: keep (fun j => if j = i then v else src j) ws

/-- The input without the writes that change nothing. The function of a fork starts, like an event handler,
  with the values of the real world. -/
def drop (A : App V) (st : St V) : Event V → Event V
  | .update t ws => .update t (keep (eagerSrc A st) ws)
  | .fork t ws => .fork t (keep (eagerSrc A st) ws)
  | e => e

/-- The writes of an event handler, or of the function of a fork, are made one after the other: the
  events that stand for the first `n` writes, for every `n` smaller than their number. -/
def parts : Event V → List (Event V)
  | .update t ws => (List.range ws.length).map (fun n => .update t (ws.take n))
  | .fork t ws => (List.range ws.length).map (fun n => .fork t (ws.take n))
  | _ => []

/-- The real worlds that the eager effects see during the synchronous part of an input: after each
  write (inspect.with.update: before the statement that made the write completes), and after
  `commit()` has applied all writes of a fork, `discard()` has removed them, or a promise has settled. -/
def worlds (A : App V) (st : St V) (e : Event V) : List (Sig → V) :=
  (parts e ++ [e]).map (fun x => world A (pre st x))

/-- The inputs: those of the base machine, and the evaluation of an `$inspect` (in the instance
  script when the component mounts, or later). -/
inductive IEvent (V : Type) where
  | ev (e : Event V)
  | inspect (exprs : List (Prog V))

/-- One input. The eager effects run synchronously, after each write; then the base machine flushes
  the batches, re-evaluates and commits (sec-flushbatch, sec-settlerun). -/
def istep (A : App V) (s : ISt V) : IEvent V → ISt V
  | .ev e =>
    let e := drop A s.base e
    { (worlds A s.base e).foldl pass s with base := step A s.base e }
  | .inspect es =>
    let o := world A s.base
    { s with ins := s.ins ++ [⟨s.ins.length, es, snap o es⟩],
             calls := s.calls ++ [⟨s.ins.length, true, vals o es⟩] }

/-- The state after mounting, before any `$inspect`. -/
def iinit (A : App V) : ISt V := { base := init A, ins := [], calls := [] }

/-- A list of inputs. -/
def iexec (A : App V) (s : ISt V) : List (IEvent V) → ISt V
  | [] => s
  | e :: es => iexec A (istep A s e) es

/-- The states that some inputs reach. -/
inductive IReach (A : App V) : ISt V → Prop where
  | init : IReach A (iinit A)
  | step {s : ISt V} (e : IEvent V) : IReach A s → IReach A (istep A s e)

/-- An input that neither commits nor discards the fork created at time `t`, and that creates its own
  batch, if any, later (`Avoids`). -/
def IAvoids (t : Nat) : IEvent V → Prop
  | .ev e => Avoids t e
  | .inspect _ => True

/-- Whether a signal that `I` reads in the world `o` has another value in the world `o'`. -/
def changed (o o' : Sig → V) (I : Insp V) : Bool := (sigs o I.exprs).any (fun s => decide (o s ≠ o' s))

end SvelteAsync.Pkg06Props12
