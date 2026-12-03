/-
  Annex D.9 (SvelteAsync), the extended model (sec-annex-d-async-full-operations): validation of
  batches and of content that does not show yet, commits, merges (step 5 of CommitBatch, and the
  immediate merge of step 3 when an evaluation that requested an abort signal is replaced),
  revealing boundaries, the settlement loop and the step function.
-/
import SvelteAsync.FullBasic

namespace SvelteAsync.Full

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- Add a run to a batch (sec-addpendingwork, step 1). -/
def addRun (b : Batch V) (r : Run V) : Batch V := { b with runs := b.runs ++ [r], nseq := b.nseq + 1 }

/-- Whether the committed value of `j` read the values that the own view `sOwn` of batch `b`
  gives: `j` does not depend on a change of the batch (sec-async-commit). -/
def cokJ (A : App V) (st : St V) (sOwn : Nat → V) (b : Batch V) (j : Nat) : Bool :=
  match st.shown j with
  | some c => cons (bO A st sOwn b) c.deps
  | none => false

/-- Batch `b` without its run of `j`.
  Its run becomes obsolete (sec-createasyncexpression step 2.d). -/
def dropJ (b : Batch V) (j : Nat) : Batch V := { b with runs := b.runs.filter (fun x => decide (x.rid.expr ≠ j)) }

/-- Validate expression `j` in batch `b` (sec-async-batch-view, sec-createasyncexpression), for an
  expression whose unit shows its content (the content of a unit that does not show yet holds up
  no batch, sec-addpendingwork):
  * an expression that does not depend on a change of the batch in its own view (`sOwn`,
    `cokJ`), including the async signals that the batch evaluated again, has no run unless it was
    started: in particular, when an async derived settles to its committed value, a reader blocked
    on it is not evaluated again (async.derived.equal);
  * a run of `j` in `b` is kept if it is still valid in the view (`s`); otherwise it is obsolete
    (its abort signal, if it requested one, is aborted, async.abort.rerun) and `j` is evaluated
    again in the view: a new run, started, or blocked if it reads an async signal that has no
    value in the view (sec-async-derived);
  * without a run, `j` is evaluated in the view if it depends on a change of the batch; the new
    evaluation replaces the committed one, whose abort signal is aborted (async.abort.rerun). -/
def revalJ (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) : Batch V × List Ev :=
  if A.pb j ∈ st.rev then
    match ownRun b.runs j with
    | some r =>
      if r.blk && cokJ A st sOwn b j then (dropJ b j, [])
      else if okRun A (bO A st s b) r then (b, [])
      else
        let nr := mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩
        (if nr.blk && cokJ A st sOwn b j then dropJ b j else addRun (dropJ b j) nr,
          if A.sig j && !r.blk then [.abort r.rid] else [])
    | none =>
      if cokJ A st sOwn b j then (b, [])
      else
        (addRun b (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩),
          match st.shown j with
          | some c => if A.sig j then [.abort c.rid] else []
          | none => [])
  else (b, [])

/-- Validate every expression of batch `b`, in the order of the expressions, so that an expression
  is validated after the async signals it can read (sec-async-batch-view). -/
def revalB (A : App V) (st : St V) (b : Batch V) : Batch V × List Ev :=
  (List.range A.nA).foldl
    (fun acc j => let p := revalJ A st (view A st b) (ownView A st b) acc.1 j; (p.1, acc.2 ++ p.2)) (b, [])

/-- Validate expression `j` of content that does not show yet (sec-createboundarycontent, step 5:
  work started later inside the content): its held run is kept if it is still valid in the real
  world; otherwise it is replaced by a new evaluation (`mkHeld`), and the abort signal of the
  replaced run is aborted. The start of a run is logged. -/
def revalHJ (A : App V) (st : St V) (acc : List (Run V) × Nat × List Ev) (j : Nat) :
    List (Run V) × Nat × List Ev :=
  if A.pb j ∈ st.rev then acc
  else
    match ownRun acc.1 j with
    | some r =>
      if okHeld A (hO A st acc.1) r then acc
      else
        let nr := mkHeld A (hO A st acc.1) ⟨0, j, acc.2.1⟩
        (acc.1.filter (fun x => decide (x.rid.expr ≠ j)) ++ [nr], acc.2.1 + 1,
          acc.2.2 ++ (if A.sig j && !r.blk then [.abort r.rid] else []) ++ (if nr.blk then [] else [.start nr.rid]))
    | none =>
      let nr := mkHeld A (hO A st acc.1) ⟨0, j, acc.2.1⟩
      (acc.1 ++ [nr], acc.2.1 + 1, acc.2.2 ++ (if nr.blk then [] else [.start nr.rid]))

/-- Validate the content that does not show yet. (sec-createboundarycontent step 5) -/
def revalH (A : App V) (st : St V) : List (Run V) × Nat × List Ev :=
  (List.range A.nA).foldl (revalHJ A st) (st.held, st.hseq, [])

/-- Validate every batch in its view and the content that does not show yet in the real world
  (sec-async-batch-view; after a commit, sec-commitbatch step 9, async.batch.rebase). -/
def revalAll (A : App V) (st : St V) : St V :=
  let ps := st.bs.map (revalB A st)
  let h := revalH A st
  { st with bs := ps.map Prod.fst, held := h.1, hseq := h.2.1,
            log := st.log ++ (ps.map Prod.snd).flatten ++ h.2.2 }

/-- The committed values after committing batch `b` (sec-commitbatch, step 6). -/
def commitShown (st : St V) (b : Batch V) (j : Nat) : Option (Shown V) :=
  match ownRun b.runs j with
  | some r =>
    match r.out with
    | some v => some { rid := r.rid, req := r.req, val := v, deps := r.deps }
    | none => st.shown j
  | none => st.shown j

/-- CommitBatch, steps 6 to 8 (sec-commitbatch). -/
def commitB (st : St V) (b : Batch V) : St V :=
  { st with done := b.ws ++ st.done, shown := commitShown st b,
            bs := st.bs.filter (fun a => decide (a.id ≠ b.id)), log := st.log ++ [.commit b.ids] }

/-- MergeBatch(c, a) (sec-mergebatch): `a` takes the writes of `c` and its runs, which replace the
  runs of `a` of the same expressions. -/
def mergeInto (a c : Batch V) : Batch V :=
  { a with ids := a.ids ++ c.ids, ws := c.ws ++ a.ws,
           runs := c.runs ++ a.runs.filter (fun r => !(c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))) }

/-- The started runs of `a` that a merge with `c` makes obsolete and that requested an abort signal
  (sec-mergebatch, step 2). -/
def dropped (A : App V) (a c : Batch V) : List (Run V) :=
  a.runs.filter (fun r => c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)) && A.sig r.rid.expr && !r.blk)

/-- The state after MergeBatch(c, a) (sec-mergebatch). -/
def mergeSt (A : App V) (st : St V) (a c : Batch V) : St V :=
  { st with bs := (st.bs.filter (fun x => decide (x.id ≠ c.id))).map (fun x => if x.id = a.id then mergeInto a c else x),
            log := st.log ++ (dropped A a c).map (fun r => .abort r.rid) }

/-- The latest batch included in the view of `c` (sec-commitbatch, step 5.a). -/
def nearest (bs : List (Batch V)) (c : Batch V) : Option (Batch V) := (bs.filter (earlier c)).getLast?

/-- The latest batch `a` with which `b` is in conflict (sec-commitbatch, step 3). -/
def conflictWith (A : App V) (st : St V) (b : Batch V) : Option (Batch V) := (st.bs.filter (conflict A b)).getLast?

/-- A batch in conflict with an earlier batch, and the latest such batch (sec-commitbatch,
  step 3). -/
def findConflict (A : App V) (st : St V) : Option (Batch V × Batch V) :=
  st.bs.findSome? (fun b => (conflictWith A st b).map (fun a => (b, a)))

/-- Every expression of unit `B` has a settled held run (sec-createboundarycontent, step 5). -/
def ownDone (A : App V) (st : St V) (B : Nat) : Bool :=
  (List.range A.nA).all (fun j => !(decide (A.pb j = B)) ||
    match ownRun st.held j with
    | some r => r.out.isSome
    | none => false)

/-- Unit `B` can show its content: it does not yet, the unit that encloses it does, and its own
  work has settled; the work of the units it encloses does not count (async.pending.nearest). -/
def readyB (A : App V) (st : St V) (B : Nat) : Bool :=
  decide (B < A.nB) && A.unit B && !(decide (B ∈ st.rev)) &&
    (decide (B = 0) || decide (A.rpar B ∈ st.rev)) && ownDone A st B

/-- The committed values after unit `B` shows its content: the outcomes of the held runs of its
  expressions (sec-createboundarycontent, step 5). -/
def revealShown (A : App V) (st : St V) (B : Nat) (j : Nat) : Option (Shown V) :=
  if A.pb j = B then
    match ownRun st.held j with
    | some r =>
      match r.out with
      | some v => some { rid := r.rid, req := r.req, val := v, deps := r.deps }
      | none => st.shown j
    | none => st.shown j
  else st.shown j

/-- Unit `B` shows its content (sec-createboundarycontent, step 5; async.initial.root-waits for the
  root). Its expressions are no longer held: their later work belongs to batches
  (async.pending.not-for-updates). -/
def revealB (A : App V) (st : St V) (B : Nat) : St V :=
  { st with rev := B :: st.rev, shown := revealShown A st B,
            held := st.held.filter (fun r => decide (A.pb r.rid.expr ≠ B)), log := st.log ++ [.reveal B] }

/-- One step of settlement: first the immediate merge of step 3 of CommitBatch; otherwise a batch
  without pending work is merged into the latest batch included in its view (step 5) or committed;
  otherwise a unit whose own work has settled shows its content. After each, everything is
  validated again (sec-commitbatch, step 9). -/
def advance (A : App V) (st : St V) : Option (St V) :=
  match findConflict A st with
  | some (b, a) => some (revalAll A (mergeSt A st a b))
  | none =>
    match st.bs.find? ready with
    | some c =>
      some (revalAll A (match nearest st.bs c with
        | some a => mergeSt A st a c
        | none => commitB st c))
    | none =>
      match (List.range A.nB).find? (readyB A st) with
      | some B => some (revalAll A (revealB A st B))
      | none => none

/-- Settlement with fuel `n` (sec-settlerun, step 5). -/
def stab (A : App V) : Nat → St V → St V
  | 0, st => st
  | n + 1, st =>
    match advance A st with
    | none => st
    | some st' => stab A n st'

/-- The number of steps that settlement can take: the open batches and the units that do not
  show their content. (sec-settlerun step 5, sec-annex-d-async-full-operations) -/
def measure (A : App V) (st : St V) : Nat :=
  st.bs.length + ((List.range A.nB).filter (fun B => A.unit B && !(decide (B ∈ st.rev)))).length

/-- Settlement (sec-settlerun, step 5). -/
def settle (A : App V) (st : St V) : St V := stab A (measure A st) st

/-- Record the outcome `v` of the pending run `r` (sec-settlerun, steps 1 to 4). -/
def resolveRun (r : Rid) (v : V) (x : Run V) : Run V :=
  if x.rid = r ∧ x.out = none ∧ x.blk = false then { x with out := some v } else x

/-- Whether `r` is a started pending run (sec-settlerun, step 2). -/
def pendingRid (st : St V) (r : Rid) : Bool :=
  st.bs.any (fun b => b.runs.any (fun x => decide (x.rid = r) && x.out.isNone && !x.blk)) ||
    st.held.any (fun x => decide (x.rid = r) && x.out.isNone && !x.blk)

/-- Add a batch created at time `t` (sec-ensurebatch). -/
def addBatch (st : St V) (t : Nat) (ws : List (Nat × V)) : St V :=
  let b := newBatch t ws
  { st with clock := t + 1, bs := st.bs ++ [b], hist := st.hist ++ b.ws }

/-- The part of an input before validation and settlement: an update creates a batch; the
  settlement of a pending run records its outcome, and the settlement of a run that is not
  pending is ignored (sec-settlerun, step 2). -/
def pre (st : St V) : Event V → St V
  | .update t ws => if st.clock ≤ t then addBatch st t ws else st
  | .resolve r v =>
    if pendingRid st r then
      { st with bs := st.bs.map (fun b => { b with runs := b.runs.map (resolveRun r v) }),
                held := st.held.map (resolveRun r v), log := st.log ++ [.settle r] }
    else st

/-- The extended machine (sec-annex-d-async-full-operations). -/
def step (A : App V) (st : St V) (e : Event V) : St V := settle A (revalAll A (pre st e))

/-- The state before mounting: no unit shows its content. Batch ids start at 1; held runs have
  batch id 0. (sec-async-initial) -/
def St.empty : St V :=
  { done := [], shown := fun _ => none, bs := [], rev := [], held := [], hseq := 0, log := [],
    clock := 1, hist := [] }

/-- Mounting (sec-async-initial): every expression is evaluated in the real world, and the units
  whose own work is done show their content (async.pending.only-if-pending). -/
def init (A : App V) : St V := settle A (revalAll A St.empty)

/-- Run a list of inputs. (sec-annex-d-async-full-operations) -/
def exec (A : App V) (st : St V) : List (Event V) → St V
  | [] => st
  | e :: es => exec A (step A st e) es

/-- The states reachable from mounting. (sec-async-initial, sec-annex-d-async-full-theorems) -/
inductive Reach (A : App V) : St V → Prop where
  | init : Reach A (init A)
  | step {st : St V} (e : Event V) : Reach A st → Reach A (step A st e)

end SvelteAsync.Full
