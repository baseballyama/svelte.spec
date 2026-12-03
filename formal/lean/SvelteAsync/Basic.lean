/-
  Annex D.9 (SvelteAsync): the vocabulary of the model of asynchronous reactivity
  (sec-async, sec-annex-d-async). Programs, writes, runs, batches, the state, views and the
  rendering of the template.

  The synchronous part of the reactivity model is taken from `SvelteReactivity`: the functions
  of deriveds and of the requests of async expressions are programs `SvelteReactivity.Prog V`,
  and the value of a signal for given source values is `SvelteReactivity.trueVal`, the meaning
  that the theorems of sec-annex-d-lean prove the reactivity machine computes.
-/
import SvelteCore
import SvelteReactivity.Basic

namespace SvelteAsync

open SvelteReactivity (Sig Graph Src trueVal)

/-- The variant of the algorithms that the machine runs (sec-annex-d-async-variants). Every
  theorem assumes `model`.
  * `model`: the rules of sec-async-commit, with the two choices that the specification leaves
    open made as the reference implementation makes them: when a batch commits, every other
    batch is validated again in its new view (it re-runs the async expressions whose inputs
    changed in that view); and a batch whose work is done is merged into the nearest earlier
    batch that writes a source it writes, instead of being committed before it.
  * `literal`: step 2 of CommitBatch (sec-commitbatch) as written, with the abort rule of
    async.abort.rerun (a run of an earlier batch is obsolete as soon as a later batch runs the
    same expression), and no validation of the other batches after a commit. This variant
    exists only for the counterexample of `Examples.lean` (torn reads). -/
inductive Variant where
  | model
  | literal
  deriving DecidableEq, Repr

/-- A node of the template (sec-async-template-instantiation): an expression tag that shows the
  value of a signal (a source or a synchronous derived, sec-reactivity-signals), or an
  expression tag that shows the value of an async expression (sec-async-expressions). -/
inductive Node where
  | sig (s : Sig)
  | aexp (j : Nat)
  deriving DecidableEq, Repr

/-- A component in async mode (sec-async-terms): the deriveds of a reactivity graph
  (`g.fn`, sec-reactivity-signals), the initial values of its sources (`$state`,
  sec-state), its async expressions `0 .. nA - 1` and its template.

  An async expression `{await f(args)}` is modelled by its *request*, the program `areq j` that
  reads signals and computes the input of the asynchronous operation (sec-createasyncexpression,
  step 2.b). The reads of the request are the dependencies of the expression
  (sec-async-dependency-tracking). The outcome of the operation is not a function of the program:
  it is supplied by the environment when the promise settles (the event `resolve`). -/
structure App (V : Type) where
  g : Graph V
  init : Nat → V
  nA : Nat
  areq : Nat → SvelteReactivity.Prog V
  nodes : List Node
  variant : Variant := .model

/-- A write `Set(source, value)` (sec-set) made in batch `bid` (sec-reactivity-batches). Batch
  ids are creation times: a batch created later has a larger id. -/
structure W (V : Type) where
  src : Nat
  val : V
  bid : Nat
  deriving DecidableEq, Repr

/-- The identity of a run (sec-async-terms): the batch that started it, the async expression,
  and a sequence number within that batch. -/
structure Rid where
  bid : Nat
  expr : Nat
  seq : Nat
  deriving DecidableEq, Repr

/-- A run of an async expression (sec-async-terms, sec-createasyncexpression): the signals its
  request read with the values it read (its dependencies), its request, and its outcome
  (`none` while it is pending, sec-settlerun). -/
structure Run (V : Type) where
  rid : Rid
  deps : List (Sig × V)
  req : V
  out : Option V
  deriving DecidableEq

/-- The committed value of an async expression, with the run that produced it
  (sec-commitbatch, step 3). -/
structure Shown (V : Type) where
  rid : Rid
  req : V
  val : V
  deps : List (Sig × V)
  deriving DecidableEq

/-- A batch that has not been committed (sec-reactivity-batches, sec-async-commit):
  * `id`: its creation time;
  * `ids`: the ids of the batches merged into it, its own first (for `settled()`,
    async.settled.merged);
  * `ws`: its writes, at most one per source;
  * `fork`: whether it is a fork (sec-fork);
  * `runs`: its current run of each async expression it has run (at most one per expression;
    an earlier run of the same expression in the batch is obsolete, sec-createasyncexpression
    step 2.d, and is removed);
  * `nseq`: the next sequence number of a run. -/
structure Batch (V : Type) where
  id : Nat
  ids : List Nat
  ws : List (W V)
  fork : Bool
  runs : List (Run V)
  nseq : Nat
  deriving DecidableEq

/-- An event of the log: a batch is committed (with the ids of the batches merged into it, whose
  `settled()` promises resolve, sec-commitbatch step 5), or the abort signal of a run is aborted
  (sec-getabortsignal). -/
inductive Ev where
  | commit (ids : List Nat)
  | abort (r : Rid)
  deriving DecidableEq, Repr

/-- The state of the machine:
  * `done`: the committed writes (the real world, sec-async-commit);
  * `shown`: the committed value of each async expression;
  * `bs`: the batches that are not committed, in creation order;
  * `dom`: the values shown by the nodes of the template, `none` until the root content is
    inserted (async.initial.root-waits);
  * `log`: commits and aborts, in order;
  * `clock`: a lower bound for the id of the next batch;
  * `hist`: instrumentation, not in the specification: every write of a batch that is not a fork
    (or of a fork, once committed), in order. -/
structure St (V : Type) where
  done : List (W V)
  shown : Nat → Option (Shown V)
  bs : List (Batch V)
  dom : Option (List (Option V))
  log : List Ev
  clock : Nat
  hist : List (W V)

/-- An input of the machine:
  * `update t ws`: an event handler writes the sources `ws` (one batch, batch.coalesce), created
    at time `t`, which is then flushed (sec-flushbatch);
  * `fork t ws`: `fork(() => writes)` (sec-fork);
  * `commitFork t`, `discard t`: the methods of the fork created at time `t` (sec-async-fork);
  * `resolve r v`: the promise of run `r` fulfills with `v` (sec-settlerun). -/
inductive Event (V : Type) where
  | update (t : Nat) (ws : List (Nat × V))
  | fork (t : Nat) (ws : List (Nat × V))
  | commitFork (t : Nat)
  | discard (t : Nat)
  | resolve (r : Rid) (v : V)

variable {V : Type}

/-- The write with the largest batch id among the writes of `ws` to source `i` (the first one
  for equal ids). Writes are applied in the order of the batches that made them, whatever the
  order in which the batches commit: a fork's write to a source that a later batch also wrote is
  replaced by the later write (async.fork.commit-order), and so is the write of an earlier batch
  (sec-async-commit: a batch reads "the values written in that batch, and in batches already
  committed"). -/
def latest : List (W V) → Nat → Option (W V)
  | [], _ => none
  | w :: ws, i =>
    match latest ws i with
    | none => if w.src = i then some w else none
    | some w' => if w.src = i ∧ w'.bid ≤ w.bid then some w else some w'

/-- The source values given by a list of writes over the initial values (sec-async-commit: the
  values that a batch or the real world reads; sec-annex-d-async-model). -/
def srcVal (init : Nat → V) (ws : List (W V)) (i : Nat) : V :=
  match latest ws i with
  | some w => w.val
  | none => init i

/-- Whether two batches write a common source (sec-annex-d-async-variants). -/
def inter (a c : Batch V) : Bool := c.ws.any (fun w => a.ws.any (fun w' => decide (w'.src = w.src)))

section
variable [Inhabited V]

/-- The values of all signals for given source values: sources are read directly and deriveds
  have their meaning (`SvelteReactivity.trueVal`, sec-annex-d-lean-values). -/
def ov (A : App V) (s : Nat → V) : Sig → V := trueVal A.g ⟨s, fun _ => 0⟩

/-- The source values of the real world: the committed writes (sec-async-commit). -/
def sigma (A : App V) (st : St V) : Nat → V := srcVal A.init st.done

/-- Whether `a` is a batch that the view of `b` includes: an earlier batch, not a fork, that
  writes a source that `b` writes (sec-annex-d-async-variants). -/
def earlierInter (b a : Batch V) : Bool := !a.fork && decide (a.id < b.id) && inter a b

/-- The writes of the batches that the view of batch `b` includes besides its own
  (`earlierInter`, sec-annex-d-async-variants). -/
def folded (st : St V) (b : Batch V) : List (W V) :=
  ((st.bs.filter (earlierInter b)).map (·.ws)).flatten

/-- The view of batch `b` (sec-async-commit): its own writes, over the writes of the earlier
  batches that write a source it writes (`folded`), over the committed writes. -/
def view (A : App V) (st : St V) (b : Batch V) : Nat → V :=
  srcVal A.init (b.ws ++ folded st b ++ st.done)

/-- What the DOM shows for given committed values (sec-async-template-instantiation): each
  signal node shows its value, and each async node the committed value of its expression. -/
def renderWith (A : App V) (s : Nat → V) (shown : Nat → Option (Shown V)) : List (Option V) :=
  A.nodes.map (fun n => match n with
    | .sig x => some (ov A s x)
    | .aexp j => (shown j).map (·.val))

/-- The own view of batch `b`: its own writes over the committed writes, without the writes of
  the earlier batches that `view` includes. It decides which async expressions a batch without a
  run of them re-evaluates: only those whose committed value read a signal that the batch's own
  writes change, the reactions "that depend on the change" (sec-async-commit,
  sec-createasyncexpression). The new run is then evaluated in `view`. -/
def ownView (A : App V) (st : St V) (b : Batch V) : Nat → V :=
  srcVal A.init (b.ws ++ st.done)

/-- What the DOM must show in state `st`: the rendering of the real world
  (sec-async-template-instantiation, sec-annex-d-async-model). -/
def render (A : App V) (st : St V) : List (Option V) := renderWith A (sigma A st) st.shown

end

section
variable [DecidableEq V]

/-- Whether the values `deps` that a run read are the values that the oracle `o` gives: the run
  would read the same values, and so compute the same request, in the world of `o`
  (sec-async-dependency-tracking). -/
def cons (o : Sig → V) (deps : List (Sig × V)) : Bool := deps.all (fun p => decide (o p.1 = p.2))

end

/-- The current run of expression `j` in batch `b`, if any (sec-createasyncexpression step 2.d:
  a batch has at most one current run of an expression). -/
def ownRun (b : Batch V) (j : Nat) : Option (Run V) := b.runs.find? (fun r => decide (r.rid.expr = j))

/-- A new pending run of expression `j` in batch `b`, evaluated with the oracle `o` (the view of
  `b`): CreateAsyncExpression, steps 2.b to 2.e (sec-createasyncexpression). -/
def mkRun (A : App V) (o : Sig → V) (b : Batch V) (j : Nat) : Run V :=
  { rid := ⟨b.id, j, b.nseq⟩,
    deps := ((A.areq j).reads o).map (fun s => (s, o s)),
    req := (A.areq j).eval o,
    out := none }

/-- Whether batch `b` is ready to be committed: it is not a fork and has no pending work
  (sec-commitbatch, step 1; sec-fork, step 6). -/
def ready (b : Batch V) : Bool := !b.fork && b.runs.all (fun r => r.out.isSome)

/-- The number of batches that are not forks (sec-annex-d-async-operations: it bounds the steps of
  the settlement loop). -/
def realCount (st : St V) : Nat := (st.bs.filter (fun b => !b.fork)).length

/-- `$effect.pending()` in the root boundary (async.effect-pending.count): the number of pending
  runs of the batches that have not been committed, forks included. -/
def pendingCount (st : St V) : Nat :=
  (st.bs.map (fun b => (b.runs.filter (fun r => r.out.isNone)).length)).sum


/-- The last write to each source of a list of writes, made in batch `t` (batch.coalesce). -/
def dedup : List (Nat × V) → List (Nat × V)
  | [] => []
  | p :: ps => if ps.any (fun q => decide (q.1 = p.1)) then dedup ps else p :: dedup ps

/-- A new batch created at time `t` with the writes `ws` (EnsureBatch, sec-ensurebatch; Fork,
  sec-fork, step 4). -/
def newBatch (t : Nat) (ws : List (Nat × V)) (fork : Bool) : Batch V :=
  { id := t, ids := [t], ws := (dedup ws).map (fun p => ⟨p.1, p.2, t⟩), fork := fork, runs := [],
    nseq := 0 }

end SvelteAsync
