/-
  Annex D.9 (SvelteAsync): the operations of the machine (sec-annex-d-async-operations):
  validating a batch in its view (starting runs), committing and merging batches, the
  settlement loop, and the step function on inputs.
-/
import SvelteAsync.Basic

namespace SvelteAsync

open SvelteReactivity (Sig)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Start a run of expression `j` in batch `b`, unless the committed value of `j` read the values
  of the own view of `b` (oracle `ot`, `ownView`): the expression is re-evaluated only if it
  depends on a change made by the batch (sec-async-commit, sec-createasyncexpression step 2). The
  new run is evaluated in the view of `b` (oracle `o`). A run that a batch which is not a fork
  starts replaces the evaluation of the real world, whose abort signal is aborted
  (async.abort.rerun); a run started in a fork does not (async.abort.fork-speculative). -/
def startJ (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V) (j : Nat) :
    Batch V × List Ev :=
  match shown j with
  | some c =>
    if cons ot c.deps then (b, [])
    else ({ b with runs := b.runs ++ [mkRun A o b j], nseq := b.nseq + 1 },
          if b.fork then [] else [.abort c.rid])
  | none => ({ b with runs := b.runs ++ [mkRun A o b j], nseq := b.nseq + 1 }, [])

/-- Validate expression `j` in batch `b`: keep the current run of `j` in `b` if the values it read
  are those of the view; otherwise it is obsolete (removed, and its abort signal aborted,
  async.abort.rerun, async.abort.discard-outcome) and the expression is evaluated again in the
  view: a new run is started, even if the committed value of `j` read the values of the view (the
  async expression depends on a signal that changed in the view, sec-createasyncexpression). A
  batch without a run of `j` starts one only if the committed value of `j` read a value that the
  batch's own writes change (`startJ`, `ownView`). This is how a batch re-evaluates "deriveds and effects that depend on the change ...
  in the view of the batch" (sec-async-commit). -/
def revalJ (A : App V) (shown : Nat → Option (Shown V)) (ot o : Sig → V) (b : Batch V) (j : Nat) :
    Batch V × List Ev :=
  match ownRun b j with
  | some r =>
    if cons o r.deps then (b, [])
    else
      let bf : Batch V := { b with runs := b.runs.filter (fun x => decide (x.rid.expr ≠ j)) }
      ({ bf with runs := bf.runs ++ [mkRun A o bf j], nseq := bf.nseq + 1 }, [.abort r.rid])
  | none => startJ A shown ot o b j

/-- Validate every async expression in batch `b`, in its view (sec-async-commit). -/
def revalB (A : App V) (st : St V) (b : Batch V) : Batch V × List Ev :=
  let ot := ov A (ownView A st b)
  let o := ov A (view A st b)
  (List.range A.nA).foldl (fun acc j => let p := revalJ A st.shown ot o acc.1 j; (p.1, acc.2 ++ p.2))
    (b, [])

/-- Validate every batch in its view. After a commit, this is how the other batches take the
  committed writes into their views (sec-annex-d-async-variants). -/
def revalAll (A : App V) (st : St V) : St V :=
  let ps := st.bs.map (revalB A st)
  { st with bs := ps.map Prod.fst, log := st.log ++ (ps.map Prod.snd).flatten }

/-- The committed values after committing batch `b`: the outcome of each run of `b`, and the
  previous committed value of the other expressions (sec-commitbatch, step 3). -/
def commitShown (st : St V) (b : Batch V) (j : Nat) : Option (Shown V) :=
  match ownRun b j with
  | some r =>
    match r.out with
    | some v => some { rid := r.rid, req := r.req, val := v, deps := r.deps }
    | none => st.shown j
  | none => st.shown j

/-- CommitBatch (sec-commitbatch), steps 3 to 5, for a batch without pending work: its writes
  and the values of its runs become the real world, the DOM is updated, and the `settled()`
  promises of the batches merged into it resolve. -/
def commitB (A : App V) (st : St V) (b : Batch V) : St V :=
  let st1 : St V :=
    { st with done := b.ws ++ st.done, shown := commitShown st b,
              bs := st.bs.filter (fun a => decide (a.id ≠ b.id)), log := st.log ++ [.commit b.ids] }
  { st1 with dom := some (render A st1) }

/-- Merge batch `c` into the earlier batch `a` (sec-commitbatch, step 2, in the direction of the
  reference implementation): `a` takes the writes of `c` (which replace those of `a` to the same
  sources, since they are later, `latest`), and the runs of `c` replace those of `a` of the same
  expressions. -/
def mergeInto (a c : Batch V) : Batch V :=
  { a with ids := a.ids ++ c.ids,
           ws := c.ws ++ a.ws,
           runs := c.runs ++ a.runs.filter
             (fun r => !(c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))) }

/-- The runs of `a` that a merge with `c` makes obsolete (sec-commitbatch step 2,
  async.abort.discard-outcome). -/
def dropped (a c : Batch V) : List (Run V) :=
  a.runs.filter (fun r => c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))

/-- The state after merging `c` into `a` (sec-commitbatch, step 2); the abort signals of the
  obsolete runs are aborted (async.abort.discard-outcome). -/
def mergeSt (st : St V) (a c : Batch V) : St V :=
  { st with bs := (st.bs.filter (fun x => decide (x.id ≠ c.id))).map
                    (fun x => if x.id = a.id then mergeInto a c else x),
            log := st.log ++ (dropped a c).map (fun r => .abort r.rid) }

/-- The nearest batch before `c` that is not a fork and writes a source that `c` writes (the last
  one in creation order; sec-annex-d-async-variants). -/
def nearest (bs : List (Batch V)) (c : Batch V) : Option (Batch V) :=
  (bs.filter (earlierInter c)).getLast?

/-- Variant `literal` (sec-annex-d-async-variants): whether `c` absorbs the earlier batch `a` by
  step 2 of CommitBatch as written (sec-commitbatch): every pending run of `a` is of an expression
  that `c` ran again. -/
def absorbs (c a : Batch V) : Bool :=
  !a.fork && decide (a.id < c.id) &&
    a.runs.all (fun r => r.out.isSome || c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))

/-- Variant `literal` (sec-annex-d-async-variants): `c` takes the writes of `a` (sec-commitbatch
  step 2). -/
def absorb (c a : Batch V) : Batch V :=
  { c with ids := c.ids ++ a.ids, ws := c.ws ++ a.ws }

/-- Variant `literal` (sec-annex-d-async-variants): CommitBatch as written (sec-commitbatch), without
  validating the other batches again. -/
def advanceLit (A : App V) (st : St V) (c : Batch V) : St V :=
  let abs := st.bs.filter (fun a => absorbs c a && decide (a.id ≠ c.id))
  commitB A { st with bs := st.bs.filter (fun a => !(absorbs c a && decide (a.id ≠ c.id))),
                      log := st.log ++ ((abs.map (·.runs)).flatten.map (fun r => .abort r.rid)) }
    (abs.foldl absorb c)

/-- One step of the settlement of a batch `c` without pending work: merge it into the nearest
  earlier batch that writes a source it writes, or commit it; then validate every batch in its
  new view (sec-annex-d-async-variants). -/
def advance (A : App V) (st : St V) (c : Batch V) : St V :=
  match A.variant with
  | .model =>
    match nearest st.bs c with
    | some a => revalAll A (mergeSt st a c)
    | none => revalAll A (commitB A st c)
  | .literal => advanceLit A st c

/-- Commit (or merge) batches without pending work until none is left: SettleRun, step 5
  (sec-settlerun), async.batch.commit. `n` bounds the number of steps. -/
def stab (A : App V) : Nat → St V → St V
  | 0, st => st
  | n + 1, st =>
    match st.bs.find? ready with
    | none => st
    | some c => stab A n (advance A st c)

/-- The settlement loop, with as many steps as there are batches that are not forks (sec-settlerun
  step 5). -/
def settle (A : App V) (st : St V) : St V := stab A (realCount st) st

/-- Record the outcome `v` of the pending run `r` (sec-settlerun, steps 1 to 4). -/
def resolveIn (r : Rid) (v : V) (b : Batch V) : Batch V :=
  { b with runs := b.runs.map (fun x => if x.rid = r ∧ x.out = none then { x with out := some v } else x) }

/-- Add a new batch created at time `t` (EnsureBatch, sec-ensurebatch; Fork, sec-fork, step 4).
  The writes of a batch that is not a fork are recorded in `hist`. -/
def addBatch (st : St V) (t : Nat) (ws : List (Nat × V)) (fork : Bool) : St V :=
  let b := newBatch t ws fork
  { st with clock := t + 1, bs := st.bs ++ [b], hist := if fork then st.hist else st.hist ++ b.ws }

/-- The fork created at time `t`, if it is neither committed nor discarded (sec-async-fork). -/
def findFork (st : St V) (t : Nat) : Option (Batch V) := st.bs.find? (fun b => b.fork && decide (b.id = t))

/-- The part of an input that precedes the validation of the batches and the settlement loop:
  * `update`: a new batch (sec-async-commit);
  * `fork`: Fork(fn), steps 4 and 5 (sec-fork); a time earlier than the clock is ignored;
  * `commitFork`: `commit()` of a fork (sec-async-fork): the batch stops being a fork, and the
    real-world evaluations its runs replace are aborted (async.abort.fork-commit);
  * `discard`: `discard()` (sec-async-fork): the batch is removed and the abort signals of its
    runs are aborted (async.abort.fork-discard);
  * `resolve`: SettleRun, steps 1 to 4 (sec-settlerun); the outcome of a run that is not pending
    in a batch (obsolete, or unknown) is ignored. -/
def pre (st : St V) : Event V → St V
  | .update t ws => if st.clock ≤ t then addBatch st t ws false else st
  | .fork t ws => if st.clock ≤ t then addBatch st t ws true else st
  | .commitFork t =>
    match findFork st t with
    | some f =>
      { st with bs := st.bs.map (fun b => if b.id = t then { b with fork := false } else b),
                log := st.log ++ f.runs.filterMap
                  (fun r => (st.shown r.rid.expr).map (fun c => Ev.abort c.rid)),
                hist := st.hist ++ f.ws }
    | none => st
  | .discard t =>
    match findFork st t with
    | some f =>
      { st with bs := st.bs.filter (fun b => decide (b.id ≠ t)),
                log := st.log ++ f.runs.map (fun r => .abort r.rid) }
    | none => st
  | .resolve r v => { st with bs := st.bs.map (resolveIn r v) }

/-- The machine (sec-annex-d-async-operations): after each input, every batch is validated in its
  view, which starts the runs of the async expressions that depend on its writes
  (sec-createasyncexpression), and the batches without pending work are committed
  (sec-settlerun, step 5; a fork is committed as soon as it has no pending work after
  `commit()`, async.fork.commit). -/
def step (A : App V) (st : St V) (e : Event V) : St V := settle A (revalAll A (pre st e))

/-- The empty state, before mounting (sec-async-initial). -/
def St.empty : St V :=
  { done := [], shown := fun _ => none, bs := [], dom := none, log := [], clock := 0, hist := [] }

/-- Mounting (sec-async-initial): the batch `0` evaluates every async expression; the root
  content is inserted when it commits (async.initial.root-waits). -/
def init (A : App V) : St V := step A St.empty (.update 0 [])

/-- Run a list of inputs (sec-annex-d-async-operations). -/
def exec (A : App V) (st : St V) : List (Event V) → St V
  | [] => st
  | e :: es => exec A (step A st e) es

/-- The states reachable from mounting (sec-annex-d-async-invariants). -/
inductive Reach (A : App V) : St V → Prop where
  | init : Reach A (init A)
  | step {st : St V} (e : Event V) : Reach A st → Reach A (step A st e)

end SvelteAsync
