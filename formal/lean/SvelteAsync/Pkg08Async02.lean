/-
  Annex D.9 (SvelteAsync), work package 08-async-02: the values and the re-evaluation of async
  expressions and async deriveds, the order of script steps, and `$effect.pending()`.

  The extended machine (`FullMachine.lean`) applies the gates of an expression (the earlier steps of
  its script) to every evaluation made while the content does not show yet. The specification
  applies them only to the first one: once created, async deriveds are independent
  (async.derived.independent). This file defines a machine that does so, on top of the operations of
  the extended machine:

  * `ungate A crt` is the program `A` whose created expressions (`crt`) have no gates; the machine
    validates with `ungate A crt`, and an expression becomes created once its evaluation has started
    (`crtUpd`). Every operation of the extended machine is used as it is;
  * the machine keeps a *ledger* (`LEv`) of its evaluations, written where an operation starts,
    settles or replaces an evaluation (sec-addpendingwork, sec-settlerun, sec-createasyncexpression
    step 2.d, sec-mergebatch step 2), also those with the current value of a pending async value
    (`curNow`, ExtSpec.lean). The value of `$effect.pending()` is the counter that the ledger
    increments and decrements (`effectPending`), as AddPendingWork and SettleRun describe it;
  * the operand of the `await` of an evaluation is a thenable, whose outcome is an input, or another
    value, which is the outcome whatever happens (`Operand`, `awaited`: PromiseResolve of ECMA-262).
-/
import SvelteAsync.ExtSpec
import SvelteAsync.IntSettled

namespace SvelteAsync.Full.Pkg08Async02

open SvelteAsync.Full
open SvelteAsync (W Rid latest srcVal dedup)

set_option linter.unusedSectionVars false

variable {V : Type}

/-! ## Operands of `await` -/

/-- What the evaluation of an async expression awaits (async.expr.value, sec-createasyncexpression
  steps 2.b and 2.c): a value that is not a thenable, or a thenable (a promise), whose outcome is
  given by the environment. -/
inductive Operand (V : Type) where
  | value (v : V)
  | thenable
  deriving DecidableEq, Repr

/-- The fulfillment value of `PromiseResolve(%Promise%, operand)` (async.expr.value, ECMA-262):
  the operand itself if it is not a thenable, otherwise the value `w` with which the thenable
  fulfills. -/
def awaited : Operand V → V → V
  | .value v, _ => v
  | .thenable, w => w

/-! ## Expressions that have been created -/

/-- The program `A` whose expressions of `crt` have no gates: the gates of a script step hold back
  only the first evaluation of its expression (async.script.sequential,
  async.derived.independent). -/
def ungate (A : App V) (crt : List Nat) : App V :=
  { A with gate := fun j => if j ∈ crt then [] else A.gate j }

/-- The created expressions after a validation: those created before, and those whose first
  evaluation has started in content that does not show yet (sec-runscriptsteps step 3,
  async.derived.independent). -/
def crtUpd (A : App V) (crt : List Nat) (st : St V) : List Nat :=
  (List.range A.nA).filter (fun j => decide (j ∈ crt) || startedIn st.held j)

/-! ## The ledger of evaluations -/

/-- An event of the ledger:
  * `start r q cur`: evaluation `r` starts with request `q`; it is pending work of the nearest
    boundary of its expression (sec-addpendingwork, steps 1 to 3). `cur`: it is an evaluation with
    the current value of a pending async value (`curNow`, sec-createasyncexpression);
  * `settle r q v cur`: the promise of evaluation `r`, which is pending, fulfills with `v`
    (sec-settlerun, step 1);
  * `drop r q pend cur`: evaluation `r` becomes obsolete, being replaced by another evaluation or no
    longer needed; `pend`: it was pending (sec-createasyncexpression step 2.d, sec-mergebatch
    step 2). -/
inductive LEv (V : Type) where
  | start (r : Rid) (q : V) (cur : Bool)
  | settle (r : Rid) (q v : V) (cur : Bool)
  | drop (r : Rid) (q : V) (pend cur : Bool)
  deriving DecidableEq

/-- The change that an event makes to the pending count of boundary `B` (sec-addpendingwork step 3,
  sec-settlerun step 1, sec-createasyncexpression step 2.d): a start increments the count of the
  nearest boundary of the expression, a settlement and the withdrawal of a pending evaluation
  decrement it. -/
def LEv.delta (A : App V) (B : Nat) : LEv V → Int
  | .start r _ _ => if A.nb r.expr = B then 1 else 0
  | .settle r _ _ _ => if A.nb r.expr = B then -1 else 0
  | .drop r _ p _ => if p ∧ A.nb r.expr = B then -1 else 0

/-- The pending count of boundary `B` after the events of a ledger, starting from `0`
  (sec-async-effect-pending). -/
def net (A : App V) (B : Nat) : List (LEv V) → Int
  | [] => 0
  | e :: es => e.delta A B + net A B es

/-- The event of the start of a run; a blocked run has started nothing (sec-addpendingwork). -/
def startEv (r : Run V) : List (LEv V) := if r.blk then [] else [.start r.rid r.req false]

/-- The event of a run that becomes obsolete (sec-createasyncexpression step 2.d). -/
def dropEv (r : Run V) : List (LEv V) := if r.blk then [] else [.drop r.rid r.req r.out.isNone false]

section
variable [DecidableEq V] [Inhabited V]

/-- The events of the validation of expression `j` in batch `b` (`revalJ`, branch by branch):
  the run that is replaced or no longer needed becomes obsolete, and the new run starts unless it is
  blocked (sec-createasyncexpression step 2, sec-async-batch-view). -/
def jEv (A : App V) (st : St V) (s sOwn : Nat → V) (b : Batch V) (j : Nat) : List (LEv V) :=
  if A.pb j ∈ st.rev then
    match ownRun b.runs j with
    | some r =>
      if r.blk && cokJ A st sOwn b j then dropEv r
      else if okRun A (bO A st s b) r then []
      else
        let nr := mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩
        dropEv r ++ (if nr.blk && cokJ A st sOwn b j then [] else startEv nr)
    | none =>
      if cokJ A st sOwn b j then []
      else startEv (mkRun A (bO A st s b) ⟨b.id, j, b.nseq⟩)
  else []

/-- The events of the validation of batch `b` (`revalB`, sec-async-batch-view). -/
def bEv (A : App V) (st : St V) (b : Batch V) : Batch V × List (LEv V) :=
  (List.range A.nA).foldl
    (fun acc j => ((revalJ A st (view A st b) (ownView A st b) acc.1 j).1,
      acc.2 ++ jEv A st (view A st b) (ownView A st b) acc.1 j)) (b, [])

/-- The events of the validation of expression `j` of content that does not show yet (`revalHJ`,
  branch by branch, sec-createboundarycontent step 5). -/
def hjEv (A : App V) (st : St V) (acc : List (Run V) × Nat × List Ev) (j : Nat) : List (LEv V) :=
  if A.pb j ∈ st.rev then []
  else
    match ownRun acc.1 j with
    | some r =>
      if okHeld A (hO A st acc.1) r then []
      else dropEv r ++ startEv (mkHeld A (hO A st acc.1) ⟨0, j, acc.2.1⟩)
    | none => startEv (mkHeld A (hO A st acc.1) ⟨0, j, acc.2.1⟩)

/-- The events of the validation of the content that does not show yet (`revalH`,
  sec-createboundarycontent step 5). -/
def hEv (A : App V) (st : St V) : (List (Run V) × Nat × List Ev) × List (LEv V) :=
  (List.range A.nA).foldl
    (fun acc j => (revalHJ A st acc.1 j, acc.2 ++ hjEv A st acc.1 j)) ((st.held, st.hseq, []), [])

/-- The events of a validation (`revalAll`, sec-async-batch-view, sec-createboundarycontent
  step 5). -/
def allEv (A : App V) (st : St V) : List (LEv V) :=
  (st.bs.map (fun b => (bEv A st b).2)).flatten ++ (hEv A st).2

/-- The events of MergeBatch(c, a) (sec-mergebatch step 2): the runs of `a` of the expressions that
  have a run in `c` become obsolete. -/
def mergeEv (a c : Batch V) : List (LEv V) :=
  ((a.runs.filter (fun r => c.runs.any (fun r' => decide (r'.rid.expr = r.rid.expr)))).map dropEv).flatten

/-- One operation of settlement without the validation that follows it (`advance`, sec-commitbatch
  steps 3, 5 and 6, sec-createboundarycontent step 5), and its events: a commit and a reveal
  concern only settled runs. -/
def advOp (A : App V) (st : St V) : Option (St V × List (LEv V)) :=
  match findConflict A st with
  | some (b, a) => some (mergeSt A st a b, mergeEv a b)
  | none =>
    match st.bs.find? ready with
    | some c =>
      match nearest st.bs c with
      | some a => some (mergeSt A st a c, mergeEv a c)
      | none => some (commitB st c, [])
    | none =>
      match (List.range A.nB).find? (readyB A st) with
      | some B => some (revealB A st B, [])
      | none => none

/-- The machine without the evaluations with the current value: the state of the extended machine,
  the expressions that have been created, and the ledger. (sec-async-commit,
  async.derived.independent) -/
structure Core (V : Type) where
  st : St V
  crt : List Nat
  led : List (LEv V)

/-- Validation (`revalAll`) with the gates of the expressions that have not been created only
  (async.derived.independent, async.script.sequential, sec-async-batch-view). -/
def Core.reval (A : App V) (c : Core V) : Core V :=
  let st' := revalAll (ungate A c.crt) c.st
  { st := st', crt := crtUpd A c.crt st', led := c.led ++ allEv (ungate A c.crt) c.st }

/-- Settlement with fuel `n` (`stab`, sec-settlerun step 5). -/
def Core.stab (A : App V) : Nat → Core V → Core V
  | 0, c => c
  | n + 1, c =>
    match advOp A c.st with
    | none => c
    | some (st', evs) => Core.stab A n (Core.reval A { st := st', crt := c.crt, led := c.led ++ evs })

/-- Validation, then settlement (`settle`, sec-settlerun step 5). -/
def Core.settle (A : App V) (c : Core V) : Core V :=
  let c1 := c.reval A
  c1.stab A (measure A c1.st)

/-- The current runs: those of the open batches and those of the content that does not show yet
  (sec-async-terms, sec-createboundarycontent). -/
def runsOf (st : St V) : List (Run V) := (st.bs.map (·.runs)).flatten ++ st.held

/-- The run that the settlement of the promise of `r` settles: `r`, if it is a started pending run
  (sec-settlerun, step 1). -/
def hit (r : Rid) (x : Run V) : Bool := decide (x.rid = r) && !x.blk && x.out.isNone

/-- The outcome of the promise of evaluation `r` when the environment says `w`: `awaited` of the
  operand of its request, given by the oracle `op` (async.expr.value). -/
def outcome (op : Nat → V → Operand V) (st : St V) (r : Rid) (w : V) : V :=
  match (runsOf st).find? (hit r) with
  | some x => awaited (op r.expr x.req) w
  | none => w

/-- The part of an input before validation and settlement (`pre`), with its events: an update
  creates a batch, the settlement of the promise of a pending run records its outcome
  (sec-ensurebatch, sec-settlerun). -/
def Core.pre (op : Nat → V → Operand V) (c : Core V) : Event V → Core V
  | .update t ws => { c with st := Full.pre c.st (.update t ws) }
  | .resolve r w =>
    let v := outcome op c.st r w
    { c with st := Full.pre c.st (.resolve r v),
             led := c.led ++ ((runsOf c.st).filter (hit r)).map (fun x => .settle x.rid x.req v false) }

/-- The state of the machine: the core, and the evaluations with the current value of a pending
  async value, with whether each has settled (`OSt`, ExtSpec.lean, sec-createasyncexpression). -/
structure PSt (V : Type) where
  core : Core V
  cur : List (Rid × V × Bool)

/-- The state of the extended machine. (sec-annex-d-async-full-operations) -/
abbrev PSt.st (s : PSt V) : St V := s.core.st
/-- The ledger. (sec-async-effect-pending) -/
abbrev PSt.led (s : PSt V) : List (LEv V) := s.core.led

/-- The events of the update of the evaluations with the current value (`curUpd`): those that are no
  longer current become obsolete, new ones start (sec-createasyncexpression). -/
def curEv (now : List (Rid × V)) (cur : List (Rid × V × Bool)) : List (LEv V) :=
  (cur.filter (fun c => decide ((c.1, c.2.1) ∉ now))).map (fun c => .drop c.1 c.2.1 (!c.2.2) true) ++
    (now.filter (fun n => !cur.any (fun c => decide ((c.1, c.2.1) = n)))).map (fun n => .start n.1 n.2 true)

/-- The state after an input of the core: the evaluations with the current value are updated.
  (sec-createasyncexpression) -/
def finish (A : App V) (c : Core V) (cur : List (Rid × V × Bool)) : PSt V :=
  { core := { c with led := c.led ++ curEv (curNow A c.st) cur }, cur := (curUpd A c.st cur).1 }

/-- One input (sec-async-commit, sec-settlerun): an input of the extended machine, or the settlement
  of the promise of an evaluation with the current value, whose outcome is not used, since its run
  is replaced once the async value it read settles (sec-createasyncexpression). -/
def pstep (A : App V) (op : Nat → V → Operand V) (s : PSt V) : OEvent V → PSt V
  | .input e => finish A ((s.core.pre op e).settle A) s.cur
  | .settleCur x q =>
    { core := { s.core with led := s.core.led ++
        (s.cur.filter (fun c => decide (c.1 = x ∧ c.2.1 = q) && !c.2.2)).map (fun c => .settle c.1 c.2.1 c.2.1 true) },
      cur := s.cur.map (settleC x q) }

/-- Mounting (sec-async-initial). -/
def pinit (A : App V) : PSt V := finish A (Core.settle A { st := St.empty, crt := [], led := [] }) []

/-- `PReach A op es s`: the machine reaches `s` from mounting with the inputs `es`, in order
  (sec-async-initial, sec-settlerun). -/
inductive PReach (A : App V) (op : Nat → V → Operand V) : List (OEvent V) → PSt V → Prop where
  | init : PReach A op [] (pinit A)
  | step {es : List (OEvent V)} {s : PSt V} (e : OEvent V) : PReach A op es s → PReach A op (es ++ [e]) (pstep A op s e)

/-- `$effect.pending()` read in the content of boundary `B`: the pending count of `B`, incremented
  by AddPendingWork and decremented by SettleRun and when an evaluation is replaced
  (async.effect-pending.count, sec-addpendingwork step 3, sec-settlerun step 1). -/
def effectPending (A : App V) (s : PSt V) (B : Nat) : Int := net A B s.led

end

end SvelteAsync.Full.Pkg08Async02
