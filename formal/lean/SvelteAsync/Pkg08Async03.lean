/-
  Annex D.9 (SvelteAsync), work package 08-async-03: commits and merges of batches
  (async.batch.view, async.batch.wait, async.batch.commit, async.batch.independent,
  async.batch.rebase, async.batch.merge, async.batch.overlap, async.batch.supersede).

  The machine of `Basic.lean` has forks and no abort signals; the extended machine of
  `FullMachine.lean` has abort signals, async deriveds and boundaries and no forks. The
  requirements of sec-async-commit speak about both ("an earlier open batch that is not a fork",
  "an evaluation that requested an abort signal"), and about effects. This file puts forks and
  effects next to the state of the extended machine, whose operations (`pre`, `revalAll`, `advance`,
  `commitB`, `mergeSt`) are used as they are:

  * the forks are kept apart from the open batches (`FSt.forks`). A fork is validated in its view,
    which includes the earlier open batches that it overlaps; no view includes a fork. `commit()`
    makes the fork an open batch at its place in the order of creation (`insertB`) and performs
    CommitBatch for it at once (sec-async-fork-client, commit() step 3);
  * an effect of the component is a program that reads signals and async signals. It runs when the
    root content is shown, and after a commit (or a reveal) if a value that it read has changed
    (sec-commitbatch step 7). `elog` is the log of the runs, with the values that they computed.
-/
import SvelteAsync.Row08Discard

namespace SvelteAsync.Full.Pkg08Async03

open SvelteReactivity (Sig trueVal)
open SvelteAsync (W Rid latest srcVal dedup)

/-- A component of the extended machine with its effects: `ep i` is the body of effect `i`, a
  program that reads signals and async signals of the root content and computes a value
  (sec-commitbatch step 7, async.batch.independent). -/
structure Comp (V : Type) where
  A : App V
  nE : Nat := 0
  ep : Nat → KProg V

variable {V : Type}

/-- Well-formedness: that of the component (`App.WF`), and the effects read only async signals of
  the root content (sec-async-dependency-tracking). -/
structure Comp.WF (P : Comp V) : Prop where
  app : P.A.WF
  eff : ∀ i, (P.ep i).Reads (fun key => ∀ k, key = .asy k → k < P.A.nA ∧ P.A.pb k = 0)

/-- The state: the state `st` of the extended machine, whose batches `st.bs` are the open batches that
  are not forks; the forks that are neither committed nor discarded (sec-async-fork); the
  dependencies of the last run of every effect, `none` before its first run; the log of the effect
  runs; and the runs whose abort signal is aborted by the operations of forks (sec-getabortsignal). -/
structure FSt (V : Type) where
  st : St V
  forks : List (Batch V)
  eff : Nat → Option (List (Key × V))
  elog : List (Nat × V)
  flog : List Rid

/-- An input: an input of the extended machine (an update, or the settlement of a run), the call
  `fork(() => writes)` at time `t`, or the call of `commit()` or `discard()` of the fork created at
  time `t` (sec-async-fork-client). -/
inductive FEvent (V : Type) where
  | input (e : Event V)
  | fork (t : Nat) (ws : List (Nat × V))
  | commitFork (t : Nat)
  | discard (t : Nat)

section
variable [DecidableEq V] [Inhabited V]

/-- Run effect `i` if it has not run yet or if a value that it read has changed
  (sec-commitbatch step 7). -/
def runEff (P : Comp V) (st : St V) (acc : (Nat → Option (List (Key × V))) × List (Nat × V)) (i : Nat) :
    (Nat → Option (List (Key × V))) × List (Nat × V) :=
  let go := match (P.ep i).run (PK P.A st) with
    | some (d, v) => ((fun k => if k = i then some d else acc.1 k), acc.2 ++ [(i, v)])
    | none => acc
  match acc.1 i with
  | some d => if cons (PK P.A st) d then acc else go
  | none => go

/-- The effects of the component, once the root content is shown: a commit runs those that read a
  value that it changed, in the order of the component (sec-commitbatch step 7,
  async.batch.independent). -/
def effs (P : Comp V) (st : St V) (acc : (Nat → Option (List (Key × V))) × List (Nat × V)) :
    (Nat → Option (List (Key × V))) × List (Nat × V) :=
  if 0 ∈ st.rev then (List.range P.nE).foldl (runEff P st) acc else acc

/-- The aborts of the validation of a fork: those of its own runs. A run started in a fork does not
  abort the evaluation of the real world (async.abort.fork-speculative). -/
def forkAborts (f : Batch V) (evs : List Ev) : List Rid :=
  evs.filterMap (fun e => match e with
    | .abort r => if r.bid = f.id then some r else none
    | _ => none)

/-- After the open batches have reached the state `st'`: every fork is validated in its view, and the
  effects run (sec-async-batch-view, sec-commitbatch steps 7 and 9.b). -/
def follow (P : Comp V) (s : FSt V) (st' : St V) : FSt V :=
  let ps := s.forks.map (fun f => (f, revalB P.A st' f))
  let e := effs P st' (s.eff, s.elog)
  { st := st', forks := ps.map (·.2.1), eff := e.1, elog := e.2,
    flog := s.flog ++ (ps.map (fun p => forkAborts p.1 p.2.2)).flatten }

/-- One step of settlement: that of the extended machine (`advance`: step 3 of CommitBatch, then a
  batch without pending work is merged, step 5, or committed, steps 6 to 8, then a boundary shows its
  content), followed by the validation of the forks and the effects (sec-commitbatch). -/
def fadvance (P : Comp V) (s : FSt V) : Option (FSt V) := (advance P.A s.st).map (follow P s)

/-- Settlement with fuel `n` (sec-settlerun step 5). -/
def fstab (P : Comp V) : Nat → FSt V → FSt V
  | 0, s => s
  | n + 1, s =>
    match fadvance P s with
    | none => s
    | some s' => fstab P n s'

/-- The open batches with the batch `f` at its place in the order of creation (sec-async-fork-client,
  commit() step 3: the writes apply as if they had been made when the fork was created). -/
def insertB (f : Batch V) (bs : List (Batch V)) : List (Batch V) :=
  bs.filter (fun b => decide (b.id < f.id)) ++ f :: bs.filter (fun b => decide (f.id < b.id))

/-- The fork created at time `t`, if it is neither committed nor discarded (sec-async-fork). -/
def findFork (s : FSt V) (t : Nat) : Option (Batch V) := s.forks.find? (fun f => decide (f.id = t))

/-- The part of an input before validation and settlement:
  * an input of the extended machine (`pre`); a settlement is also recorded in the forks;
  * `fork`: a new fork (sec-fork steps 4 and 5);
  * `commitFork`: the fork becomes an open batch; the evaluations of the real world that its runs
    replace are aborted (async.abort.fork-commit);
  * `discard`: the fork is removed, and its runs are aborted (async.abort.fork-discard). -/
def fpre (P : Comp V) (s : FSt V) : FEvent V → FSt V
  | .input (.update t ws) => { s with st := pre s.st (.update t ws) }
  | .input (.resolve r v) =>
    { s with st := pre s.st (.resolve r v),
             forks := s.forks.map (fun f => { f with runs := f.runs.map (resolveRun r v) }) }
  | .fork t ws =>
    if s.st.clock ≤ t then { s with st := { s.st with clock := t + 1 }, forks := s.forks ++ [newBatch t ws] } else s
  | .commitFork t =>
    match findFork s t with
    | some f =>
      { s with st := { s.st with bs := insertB f s.st.bs, hist := s.st.hist ++ f.ws },
               forks := s.forks.filter (fun g => decide (g.id ≠ t)),
               flog := s.flog ++ f.runs.filterMap (fun r =>
                 if P.A.sig r.rid.expr then (s.st.shown r.rid.expr).map (·.rid) else none) }
    | none => s
  | .discard t =>
    match findFork s t with
    | some f =>
      { s with forks := s.forks.filter (fun g => decide (g.id ≠ t)),
               flog := s.flog ++ (f.runs.filter (fun r => P.A.sig r.rid.expr && !r.blk)).map (·.rid) }
    | none => s

/-- The state in which settlement starts: every batch and every fork is validated in its view
  (sec-async-batch-view). -/
def fstart (P : Comp V) (s : FSt V) (e : FEvent V) : FSt V :=
  follow P (fpre P s e) (revalAll P.A (fpre P s e).st)

/-- CommitBatch, steps 5 to 9, for the batch `c` without pending work: it is merged into the latest
  earlier open batch that it overlaps, or committed; then every batch is validated
  (sec-commitbatch). -/
def commitOrMerge (A : App V) (st : St V) (c : Batch V) : St V :=
  revalAll A (match nearest st.bs c with
    | some a => mergeSt A st a c
    | none => commitB st c)

/-- The batch of a fork that has just been committed, if it has no pending work: `commit()` performs
  CommitBatch for it before it returns (sec-async-fork-client, async.fork.commit). -/
def forkReady (s : FSt V) : FEvent V → Option (Batch V)
  | .commitFork t => s.st.bs.find? (fun b => decide (b.id = t) && ready b)
  | _ => none

/-- The first operation of the settlement of an input: CommitBatch for a committed fork without
  pending work, and otherwise nothing (sec-async-fork-client, commit() step 3). -/
def ffirst (P : Comp V) (s : FSt V) (e : FEvent V) : FSt V :=
  match forkReady (fstart P s e) e with
  | some c => follow P (fstart P s e) (commitOrMerge P.A (fstart P s e).st c)
  | none => fstart P s e

/-- The machine: the input, validation, and settlement (sec-settlerun step 5, sec-commitbatch). -/
def fstep (P : Comp V) (s : FSt V) (e : FEvent V) : FSt V :=
  fstab P (measure P.A (ffirst P s e).st) (ffirst P s e)

/-- The state before mounting (sec-async-initial). -/
def FSt.empty : FSt V := { st := St.empty, forks := [], eff := fun _ => none, elog := [], flog := [] }

/-- The state in which the settlement of the mount starts (sec-async-initial). -/
def finit0 (P : Comp V) : FSt V := follow P FSt.empty (revalAll P.A St.empty)

/-- Mounting (sec-async-initial). -/
def finit (P : Comp V) : FSt V := fstab P (measure P.A (finit0 P).st) (finit0 P)

/-- Run a list of inputs. -/
def fexec (P : Comp V) (s : FSt V) : List (FEvent V) → FSt V
  | [] => s
  | e :: es => fexec P (fstep P s e) es

/-- The states after mounting and after every list of inputs. -/
inductive FReach (P : Comp V) : FSt V → Prop where
  | init : FReach P (finit P)
  | step {s : FSt V} (e : FEvent V) : FReach P s → FReach P (fstep P s e)

/-- Every state in which the machine is between two operations: the states of the settlement of the
  mount and of every input from a reachable state (sec-settlerun step 5, sec-commitbatch). -/
inductive FLoop (P : Comp V) : FSt V → Prop where
  | init : FLoop P (finit0 P)
  | start {s : FSt V} (e : FEvent V) : FReach P s → FLoop P (fstart P s e)
  | first {s : FSt V} (e : FEvent V) : FReach P s → FLoop P (ffirst P s e)
  | next {s s' : FSt V} : FLoop P s → fadvance P s = some s' → FLoop P s'

/-- `b` is an open batch or a fork (sec-async-commit, sec-async-fork). -/
def Live (s : FSt V) (b : Batch V) : Prop := b ∈ s.st.bs ∨ b ∈ s.forks

theorem fstab_loop {P : Comp V} : ∀ (n : Nat) {s : FSt V}, FLoop P s → FLoop P (fstab P n s)
  | 0, _, h => h
  | n + 1, s, h => by
    simp only [fstab]
    split
    · exact h
    · rename_i s' he; exact fstab_loop n (.next h he)

/-- Every reachable state is a state between two operations. -/
theorem freach_loop {P : Comp V} {s : FSt V} (h : FReach P s) : FLoop P s := by
  cases h with
  | init => exact fstab_loop _ .init
  | step e hr => exact fstab_loop _ (.first e hr)

theorem fexec_reach {P : Comp V} : ∀ (es : List (FEvent V)) {s : FSt V}, FReach P s → FReach P (fexec P s es)
  | [], _, h => h
  | e :: es, _, h => fexec_reach es (.step e h)

theorem fadvance_st {P : Comp V} {s s' : FSt V} (h : fadvance P s = some s') :
    advance P.A s.st = some s'.st ∧ s' = follow P s s'.st := by
  unfold fadvance at h
  cases ha : advance P.A s.st with
  | none => rw [ha] at h; cases h
  | some st' => rw [ha] at h; cases h; exact ⟨rfl, rfl⟩

theorem fstab_st {P : Comp V} : ∀ (n : Nat) (s : FSt V), (fstab P n s).st = stab P.A n s.st
  | 0, _ => rfl
  | n + 1, s => by
    simp only [fstab, stab, fadvance]
    cases advance P.A s.st with
    | none => rfl
    | some st' => exact fstab_st n (follow P s st')

end

end SvelteAsync.Full.Pkg08Async03
