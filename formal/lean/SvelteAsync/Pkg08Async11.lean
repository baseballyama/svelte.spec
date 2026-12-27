/-
  Annex D.9 (SvelteAsync), work package 08-async-11: the machine of evaluations.

  The other machines of the library give runs only to async expressions; a synchronous derived that an async
  expression reads is a part of that expression there. Here every reaction (a synchronous derived, an async
  expression or async derived, a block, an effect) has its own evaluations, with the values that they read and
  their abort signals, in the real world and in the view of every open batch and fork:

  * async.derived.equal (sec-async-derived-runtime): an evaluation is replaced only in a view in which a value
    that it read is another one, and the value of an async derived in the view of a batch is its last outcome
    in that view, also when the outcome belongs to an earlier open batch;
  * async.abort.effect (sec-async-abort-signal-client): signals of all kinds of reactions, across batches and
    forks, by sec-getabortsignal.

  JavaScript enters as the bodies of the reactions, and the outcomes of async expressions are inputs.
-/
import SvelteCore

namespace SvelteAsync.Pkg08Async11

variable {V : Type}

/-! ## Programs -/

/-- What an evaluation can read: a source (`$state`), or a reaction with a value. -/
inductive Key where
  | src (i : Nat)
  | nod (k : Nat)
  deriving DecidableEq, Repr

/-- The body of a reaction (sec-reactivity-deriveds, sec-createasyncexpression): it reads sources and earlier
    reactions, and may call `getAbortSignal()` (`sig`, sec-getabortsignal). What it does next can depend on
    every value that it has read. The result of the body of an async expression is its request. -/
inductive Body (V : Type) where
  | ret (v : V)
  | src (i : Nat) (k : V → Body V)
  | nod (j : Nat) (k : V → Body V)
  | sig (k : Body V)

/-- The kinds of reactions: `sync`, a derived without `await`, which is evaluated when something reads it;
    `asy`, an async expression or async derived; `block`, the condition of a block; `eff`, an effect
    (`$effect`, `$effect.pre`, or the effect of a template expression), which runs only when a batch is
    committed (async.batch.effects). -/
inductive Kind where
  | sync
  | asy
  | block
  | eff
  deriving DecidableEq, Repr

/-- A component: `n` reactions in the order of their creation, sources `0 .. nS - 1` with their initial values,
    and, for the content of a block, the block and the value with which it shows this content. -/
structure Prog (V : Type) where
  nS : Nat
  init : Nat → V
  n : Nat
  kind : Nat → Kind
  body : Nat → Body V
  par : Nat → Option (Nat × V)

/-- The result of a body: the values that it read, whether it called `getAbortSignal()`, and its value. -/
structure Res (V : Type) where
  deps : List (Key × V)
  sig : Bool
  val : V

/-- Evaluate a body with the values `s` of the sources and `r` of the reactions. It has no result when it
    reads an async expression that has no value yet (async.script.sequential). -/
def Body.run (s : Nat → V) (r : Nat → Option V) : Body V → Option (Res V)
  | .ret v => some ⟨[], false, v⟩
  | .src i k => ((k (s i)).run s r).map fun x => ⟨(.src i, s i) :: x.deps, x.sig, x.val⟩
  | .nod j k => match r j with
    | none => none
    | some v => ((k v).run s r).map fun x => ⟨(.nod j, v) :: x.deps, x.sig, x.val⟩
  | .sig k => (k.run s r).map fun x => ⟨x.deps, true, x.val⟩

/-- The reactions that a body reads, in order, up to one that has no value. -/
def Body.reads (s : Nat → V) (r : Nat → Option V) : Body V → List Nat
  | .ret _ => []
  | .src i k => (k (s i)).reads s r
  | .nod j k => match r j with
    | none => [j]
    | some v => j :: (k v).reads s r
  | .sig k => k.reads s r

/-- What a view (sec-async-batch-view) gives: a value for every source, and for every async expression that has
    one. -/
structure View (V : Type) where
  src : Nat → V
  asy : Nat → Option V

/-- The value of reaction `j` in a view: the last outcome of an async expression, and the value of the body
    of the others. A body sees only the reactions created before it. -/
def den (P : Prog V) (v : View V) (j : Nat) : Option V :=
  if P.kind j = .asy then v.asy j
  else ((P.body j).run v.src (fun k => if _h : k < j then den P v k else none)).map Res.val
termination_by j

/-- The values that the body of `j` sees. -/
def below (P : Prog V) (v : View V) (j k : Nat) : Option V := if k < j then den P v k else none

/-- The evaluation of `j` in a view. -/
def nodeRun (P : Prog V) (v : View V) (j : Nat) : Option (Res V) := (P.body j).run v.src (below P v j)

def nodeReads (P : Prog V) (v : View V) (j : Nat) : List Nat := (P.body j).reads v.src (below P v j)

variable [DecidableEq V]

/-- Whether reaction `j` exists in a view: the blocks around it select its content (async.expr.untaken-branch). -/
def alive (P : Prog V) (v : View V) (j : Nat) : Bool :=
  match P.par j with
  | none => true
  | some (p, x) => if _h : p < j then alive P v p && decide (den P v p = some x) else false
termination_by j

/-! ## Evaluations and batches -/

/-- An evaluation of a reaction: its number, the values that it read, whether it requested an abort signal, and
    its result. -/
structure Eval (V : Type) where
  id : Nat
  deps : List (Key × V)
  sig : Bool
  val : V
  deriving DecidableEq

/-- What a batch holds, or the real world: writes with the number of the batch that made them, the last outcomes
    of async expressions, and the evaluations. -/
structure World (V : Type) where
  wr : Nat → Option (Nat × V)
  val : Nat → Option V
  ev : Nat → Option (Eval V)

/-- The later of two writes (sec-async-batch-view: writes are ordered by the creation of their batch). -/
def laterW : Option (Nat × V) → Option (Nat × V) → Option (Nat × V)
  | some a, some b => if a.1 < b.1 then some b else some a
  | some a, none => some a
  | none, b => b

/-- `a` on top of `b`: the later writes, and the outcomes and evaluations of `a` where it has some. -/
def World.over (a b : World V) : World V :=
  { wr := fun s => laterW (a.wr s) (b.wr s)
    val := fun j => (a.val j).or (b.val j)
    ev := fun j => (a.ev j).or (b.ev j) }

def World.empty : World V := { wr := fun _ => none, val := fun _ => none, ev := fun _ => none }

/-- An open batch (sec-async-commit). `mrg` lists the open batches of which it has replaced an evaluation with a
    signal, which step 3 of sec-commitbatch calls *replaced*. -/
structure Batch (V : Type) where
  id : Nat
  fork : Bool
  mrg : List Nat
  w : World V

/-- The record of the start of an evaluation: the reaction, the evaluation, whether it was made in the view of a
    fork, the committed evaluation of the reaction at that time, the view, and the evaluation that the view had
    before. The theorems use it; the machine does not read it. -/
structure Start (V : Type) where
  node : Nat
  ev : Eval V
  spec : Bool
  com : Option (Eval V)
  view : View V
  old : Option (Eval V)

/-- The state: the real world, the open batches in the order of their creation, a clock for the numbers of
    batches and evaluations, the async evaluations that have not settled, the evaluations whose signal has been
    aborted, and the evaluations started so far. -/
structure St (V : Type) where
  com : World V
  bs : List (Batch V)
  next : Nat
  pend : List Nat
  ab : List Nat
  log : List (Start V)

def World.view (P : Prog V) (w : World V) : View V :=
  { src := fun s => match w.wr s with | some (_, x) => x | none => P.init s, asy := w.val }

/-- Two batches overlap when they write a common source. That the outcome of an async expression counts as a write
    too, as in the reference implementation, is implementation-defined (sec-annex-e-async); here it does not. The batch of the mount writes none; it counts as
    overlapping every other batch, so that an update made before the content shows is merged into it (whether
    it replaces its evaluations is implementation-defined, sec-annex-e-async). -/
def overlap (P : Prog V) (a b : Batch V) : Bool :=
  a.id == 0 || (List.range P.nS).any fun s => (a.w.wr s).isSome && (b.w.wr s).isSome

/-- The batches included in the view of `b`, the latest first (sec-async-batch-view). -/
def incl (P : Prog V) (st : St V) (b : Batch V) : List (Batch V) :=
  (st.bs.filter fun a => decide (a.id < b.id) && !a.fork && overlap P a b).reverse

/-- The world below a batch: the batches included in its view, on top of the real world. -/
def baseW (P : Prog V) (st : St V) (b : Batch V) : World V :=
  (incl P st b).foldr (fun a w => a.w.over w) st.com

/-- The world in the view of a batch. -/
def viewW (P : Prog V) (st : St V) (b : Batch V) : World V := b.w.over (baseW P st b)

/-- Whether every value that an evaluation read is the one of the view. -/
def depOk (P : Prog V) (v : View V) (q : Key × V) : Bool :=
  match q.1 with
  | .src i => decide (v.src i = q.2)
  | .nod k => decide (den P v k = some q.2)

def fresh (P : Prog V) (v : View V) (e : Eval V) : Bool := e.deps.all (depOk P v)

/-! ## Evaluating reactions in a view -/

/-- Where evaluations are made: the view; whether it is that of a fork; the committed evaluations; and the
    batches included in the view, the latest first. -/
structure Ctx (V : Type) where
  view : View V
  spec : Bool
  com : Nat → Option (Eval V)
  incl : List (Batch V)

/-- What evaluations change: the evaluations of the batch, the clock, the unsettled evaluations, the aborted
    signals, the replaced batches and the log. -/
structure Acc (V : Type) where
  ev : Nat → Option (Eval V)
  next : Nat
  pend : List Nat
  ab : List Nat
  mrg : List Nat
  log : List (Start V)

/-- The evaluation of `j` below the batch: that of the latest included batch that has one, or the committed one. -/
def Ctx.base (c : Ctx V) (j : Nat) : Option (Eval V) := c.incl.foldr (fun a r => (a.w.ev j).or r) (c.com j)

/-- The evaluation of `j` that the view uses. -/
def cur (c : Ctx V) (a : Acc V) (j : Nat) : Option (Eval V) := (a.ev j).or (c.base j)

/-- Whether `j` has to be evaluated: it has no evaluation in the view, or a value that it read has changed. -/
def due (P : Prog V) (c : Ctx V) (a : Acc V) (j : Nat) : Bool :=
  match cur c a j with | none => true | some e => !fresh P c.view e

def upd {α : Type} (f : Nat → α) (j : Nat) (x : α) : Nat → α := fun k => if k = j then x else f k

/-- The numbers of the evaluations of a list that requested a signal. -/
def sigs (l : List (Eval V)) : List Nat := (l.filter (·.sig)).map (·.id)

/-- A new evaluation (sec-getabortsignal): it replaces the earlier evaluation of the same batch; outside a fork
    also the committed evaluation, and those of the included batches, which are then to be merged with this
    batch (sec-commitbatch, step 3). -/
def start (P : Prog V) (c : Ctx V) (a : Acc V) (j : Nat) (r : Res V) : Acc V :=
  let e : Eval V := ⟨a.next, r.deps, r.sig, r.val⟩
  { ev := upd a.ev j (some e)
    next := a.next + 1
    pend := if P.kind j = .asy then a.next :: a.pend else a.pend
    ab := sigs (a.ev j).toList ++
      (if c.spec then [] else sigs (c.com j).toList ++ sigs (c.incl.filterMap (·.w.ev j))) ++ a.ab
    mrg := (if c.spec then [] else (c.incl.filter fun b => (b.w.ev j).any (·.sig)).map (·.id)) ++ a.mrg
    log := ⟨j, e, c.spec, c.com j, c.view, cur c a j⟩ :: a.log }

/-- The reactions among the values that an evaluation read, up to the first that has changed. -/
def checked (P : Prog V) (v : View V) : List (Key × V) → List Nat
  | [] => []
  | (.src i, x) :: l => if v.src i = x then checked P v l else []
  | (.nod k, x) :: l => if den P v k = some x then k :: checked P v l else [k]

def visitSync (P : Prog V) (vis : Nat → Acc V → Acc V) (a : Acc V) (k : Nat) : Acc V :=
  if P.kind k = .sync ∧ k < P.n then vis k a else a

/-- Bring the synchronous deriveds up to date that the evaluation of `j` has read, as far as its check goes. -/
def checkDeps (P : Prog V) (c : Ctx V) (vis : Nat → Acc V → Acc V) (j : Nat) (a : Acc V) : Acc V :=
  match cur c a j with
  | some e => (checked P c.view e.deps).foldl (visitSync P vis) a
  | none => a

/-- Bring reaction `j` up to date in the view. The values that its evaluation read are checked in their order,
    and synchronous deriveds are brought up to date first; if one has changed, or there is no evaluation, the
    reaction is evaluated, and brings the deriveds that it reads up to date. A reaction that reads an async
    expression without a value is not evaluated yet (async.script.sequential). -/
def visit (P : Prog V) (c : Ctx V) : Nat → Nat → Acc V → Acc V
  | 0, _, a => a
  | f + 1, j, a =>
    let a1 := checkDeps P c (visit P c f) j a
    if due P c a1 j then
      match nodeRun P c.view j with
      | some r =>
        let a2 := (nodeReads P c.view j).foldl (visitSync P (visit P c f)) a1
        if due P c a2 j then start P c a2 j r else a2
      | none => a1
    else a1

/-- The reactions of the given kinds that exist in a view. -/
def nodes (P : Prog V) (ks : List Kind) (v : View V) : List Nat :=
  (List.range P.n).filter fun j => ks.contains (P.kind j) && alive P v j

def visitAll (P : Prog V) (c : Ctx V) (l : List Nat) (a : Acc V) : Acc V :=
  l.foldl (fun a j => visit P c (j + 1) j a) a

/-! ## Operations on batches -/

def ctxOf (P : Prog V) (st : St V) (b : Batch V) : Ctx V :=
  { view := (viewW P st b).view P, spec := b.fork, com := st.com.ev, incl := incl P st b }

def accOf (st : St V) (b : Batch V) : Acc V :=
  { ev := b.w.ev, next := st.next, pend := st.pend, ab := st.ab, mrg := b.mrg, log := st.log }

/-- The state with what evaluations in the view of batch `i` have changed. -/
def put (st : St V) (i : Nat) (a : Acc V) : St V :=
  { com := st.com
    bs := st.bs.map fun x => if x.id = i then { x with w := { x.w with ev := a.ev }, mrg := a.mrg } else x
    next := a.next, pend := a.pend, ab := a.ab, log := a.log }

/-- Validate a batch in its view (sec-async-batch-view): its async expressions and blocks. -/
def validate (P : Prog V) (st : St V) (i : Nat) : St V :=
  match st.bs.find? (·.id == i) with
  | none => st
  | some b =>
    let c := ctxOf P st b
    put st i (visitAll P c (nodes P [.asy, .block] c.view) (accOf st b))

def validateAll (P : Prog V) (l : List Nat) (st : St V) : St V := l.foldl (validate P) st

/-- The evaluations of `t` for all reactions that requested a signal. -/
def sigsOf (P : Prog V) (t : Nat → Option (Eval V)) : List Nat := sigs ((List.range P.n).filterMap t)

/-- MergeBatch (sec-mergebatch): the evaluations of `l` replace those of `e`. -/
def merge (P : Prog V) (st : St V) (l e : Batch V) : St V :=
  { st with
    bs := (st.bs.filter (·.id != l.id)).map fun x =>
      if x.id = e.id then { x with w := l.w.over x.w, mrg := (l.mrg ++ x.mrg).filter (· != e.id) }
      else { x with mrg := x.mrg.map fun i => if i = l.id then e.id else i }
    ab := sigsOf P (fun j => if (l.w.ev j).isSome then e.w.ev j else none) ++ st.ab }

/-- Discard a fork: the signals of its evaluations are aborted (async.abort.fork-discard). -/
def discard (P : Prog V) (st : St V) (i : Nat) : St V :=
  match st.bs.find? (fun x => x.id == i && x.fork) with
  | none => st
  | some b => { st with bs := st.bs.filter (·.id != i), ab := sigsOf P b.w.ev ++ st.ab }

/-- Steps 6 and 7 of sec-commitbatch, without the effects: the world of `b` becomes part of the real world; its
    evaluations replace the committed ones, and the reactions that no longer exist are destroyed. -/
def commitW (P : Prog V) (st : St V) (b : Batch V) : St V :=
  let w := b.w.over st.com
  let al := alive P (w.view P)
  { st with
    com := { wr := w.wr, val := fun j => if al j then w.val j else none, ev := fun j => if al j then w.ev j else none }
    bs := st.bs.filter (·.id != b.id)
    ab := sigsOf P (fun j => if (b.w.ev j).isSome then st.com.ev j else none) ++
      sigsOf P (fun j => if al j then none else w.ev j) ++ st.ab }

/-- Step 9.a of sec-commitbatch: the earlier batches of which every write is written by `b`. By step 5 such a
    batch is a fork. -/
def covered (P : Prog V) (st : St V) (b : Batch V) : List Nat :=
  (st.bs.filter fun x => x.fork && decide (x.id < b.id) &&
    ((List.range P.nS).any fun s => (x.w.wr s).isSome) &&
    (List.range P.nS).all fun s => !(x.w.wr s).isSome || (b.w.wr s).isSome).map (·.id)

def comCtx (P : Prog V) (st : St V) : Ctx V :=
  { view := st.com.view P, spec := false, com := fun _ => none, incl := [] }

def comAcc (st : St V) : Acc V :=
  { ev := st.com.ev, next := st.next, pend := st.pend, ab := st.ab, mrg := [], log := st.log }

def putCom (st : St V) (a : Acc V) : St V :=
  { com := { st.com with ev := a.ev }, bs := st.bs, next := a.next, pend := a.pend, ab := a.ab, log := a.log }

/-- The effects of the real world run (sec-commitbatch, step 7). -/
def effects (P : Prog V) (st : St V) : St V :=
  putCom st (visitAll P (comCtx P st) (nodes P [.eff] (st.com.view P)) (comAcc st))

def commit (P : Prog V) (st : St V) (b : Batch V) : St V :=
  effects P ((covered P st b).foldl (discard P) (commitW P st b))

/-- Whether a batch that is not a fork has no work left: every async expression and block of its view has an
    evaluation with the values of the view, and those of the batch itself have settled. -/
def ready (P : Prog V) (st : St V) (b : Batch V) : Bool :=
  let w := viewW P st b
  !b.fork && (nodes P [.asy, .block] (w.view P)).all fun j =>
    (match w.ev j with | none => false | some e => fresh P (w.view P) e) &&
    (match b.w.ev j with | none => true | some e => !st.pend.contains e.id)

/-- Whether a batch changes no value, so that its commit changes no view. -/
def isEmpty (P : Prog V) (b : Batch V) : Bool :=
  ((List.range P.nS).all fun s => (b.w.wr s).isNone) && (List.range P.n).all fun j => (b.w.val j).isNone

/-- The next operation of sec-commitbatch: the merge of a batch that has replaced an evaluation with a signal
    (step 3), into the latest batch concerned, or the merge (step 5) or commit of a batch without work left. The
    list has the batches to validate next: the one into which another was merged, or all (step 9.b). -/
def act (P : Prog V) (st : St V) : Option (List Nat × St V) :=
  match st.bs.find? (fun b => !b.mrg.isEmpty) with
  | some b => (st.bs.find? (·.id == b.mrg.foldl max 0)).map fun a => ([a.id], merge P st b a)
  | none => match st.bs.find? (ready P st) with
    | none => none
    | some b => match incl P st b with
      | a :: _ => some ([a.id], merge P st b a)
      | [] => let st' := commit P st b; some (if isEmpty P b then [] else st'.bs.map (·.id), st')

/-- Validate the given batches and perform operations until nothing is left to do. Each operation closes a batch. -/
def loop (P : Prog V) : Nat → List Nat → St V → St V
  | 0, _, st => st
  | f + 1, l, st =>
    let st' := validateAll P l st
    match act P st' with
    | none => st'
    | some (l', st'') => loop P f l' st''

/-- The evaluations of `j` in the real world and in the open batches. -/
def evalsOf (st : St V) (j : Nat) : List (Eval V) := (st.com.ev j).toList ++ st.bs.filterMap (·.w.ev j)

/-- Whether an evaluation of the real world or of an open batch has read `j`. -/
def isRead (P : Prog V) (st : St V) (j : Nat) : Bool :=
  (List.range P.n).any fun k => (evalsOf st k).any fun e => e.deps.any fun q => decide (q.1 = .nod j)

/-- Whether `j` goes away: it exists in no view, or it is a synchronous derived with a signal that nothing reads any
    more and that is therefore disconnected (reactivity.abort.disconnect). -/
def gone (P : Prog V) (st : St V) (j : Nat) : Bool :=
  (!alive P (st.com.view P) j && st.bs.all fun b => !alive P ((viewW P st b).view P) j) ||
  (decide (P.kind j = .sync) && !isRead P st j && (evalsOf st j).any (·.sig))

def drop (st : St V) (j : Nat) : St V :=
  { st with
    com := { st.com with ev := upd st.com.ev j none }
    bs := st.bs.map fun b => { b with w := { b.w with ev := upd b.w.ev j none } }
    ab := sigs (evalsOf st j) ++ st.ab }

/-- Destroy and disconnect reactions, the later ones first. -/
def prune (P : Prog V) (st : St V) : St V :=
  (List.range P.n).reverse.foldl (fun st j => if gone P st j then drop st j else st) st

def run (P : Prog V) (l : List Nat) (st : St V) : St V := prune P (loop P (st.bs.length + 1) l st)

/-! ## Inputs -/

/-- An input: an update (writes in one batch), `fork()`, `commit()` and `discard()` of a fork, and the
    settlement of an async evaluation. -/
inductive Input (V : Type) where
  | update (ws : List (Nat × V))
  | fork (ws : List (Nat × V))
  | commit (i : Nat)
  | discard (i : Nat)
  | settle (id : Nat) (v : V)

/-- The values that code outside batches reads: the latest writes, also those of open batches. -/
def outer (P : Prog V) (st : St V) : View V :=
  ((st.bs.filter (!·.fork)).foldr (fun b w => b.w.over w) st.com).view P

/-- A new batch with the writes that change a value. -/
def addBatch (P : Prog V) (st : St V) (f : Bool) (ws : List (Nat × V)) : St V :=
  let o := outer P st
  let wr := fun s => ((ws.filter fun q => decide (q.1 = s ∧ o.src s ≠ q.2)).getLast?).map fun q => (st.next, q.2)
  { st with
    bs := st.bs ++ [⟨st.next, f, [], { World.empty with wr := wr }⟩]
    next := st.next + 1 }

/-- Whether a write changes a value. Otherwise nothing happens (sec-set). -/
def changes (P : Prog V) (st : St V) (ws : List (Nat × V)) : Bool :=
  ws.any fun q => decide ((outer P st).src q.1 ≠ q.2)

/-- Record the outcome of an evaluation as the value of the async expression in its batch (sec-settlerun,
    step 4). -/
def record (st : St V) (i j id : Nat) (v : V) : St V :=
  { st with
    bs := st.bs.map fun x => if x.id = i then { x with w := { x.w with val := upd x.w.val j (some v) } } else x
    pend := st.pend.filter (· != id) }

/-- The batch and the async expression whose current, unsettled evaluation has the number `id`. Without one the
    evaluation is obsolete (sec-settlerun, step 2). -/
def owner (P : Prog V) (st : St V) (id : Nat) : Option (Nat × Nat) :=
  if st.pend.contains id then
    st.bs.findSome? fun b => ((List.range P.n).find? fun j => (b.w.ev j).any (·.id == id)).map fun j => (b.id, j)
  else none

/-- `commit()`: the batch is no longer a fork. -/
def unfork (st : St V) (i : Nat) : St V :=
  { st with bs := st.bs.map fun x => if x.id = i then { x with fork := false } else x }

/-- An input is recorded. -/
def begin (P : Prog V) (st : St V) : Input V → St V
  | .update ws => if changes P st ws then addBatch P st false ws else st
  | .fork ws => addBatch P st true ws
  | .commit i => unfork st i
  | .discard i => discard P st i
  | .settle id v => match owner P st id with
    | none => st
    | some o => record st o.1 o.2 id v

/-- The batch that an input concerns. -/
def target (P : Prog V) (st : St V) : Input V → List Nat
  | .update _ => [st.next]
  | .fork _ => [st.next]
  | .commit i => [i]
  | .discard _ => []
  | .settle id _ => ((owner P st id).map (·.1)).toList

def step (P : Prog V) (st : St V) (x : Input V) : St V := run P (target P st x) (begin P st x)

/-- Before the mount: one batch, which writes nothing and creates the content. -/
def start0 : St V :=
  { com := World.empty, bs := [{ id := 0, fork := false, mrg := [], w := World.empty }], next := 1, pend := [],
    ab := [], log := [] }

def mount (P : Prog V) : St V := run P [0] start0

/-- The states after the mount and any inputs. -/
inductive Reach (P : Prog V) : St V → Prop
  | mount : Reach P (mount P)
  | step {st : St V} (x : Input V) : Reach P st → Reach P (step P st x)

end SvelteAsync.Pkg08Async11
