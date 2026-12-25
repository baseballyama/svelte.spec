/-
  Annex D.9 (SvelteAsync), work package 08-async-04: batches over evaluations with suspension points
  (async.derived.rerun, async.expr.context-restored, async.expr.function-not-restored,
  sec-async-batch-view, sec-commitbatch, sec-mergebatch).

  A component (`Cmp`) has sources, synchronous deriveds, async signals whose code are programs `EP`
  (`Pkg08Async04.lean`) that can read the async deriveds declared before them, and template tags. Unlike in the machine of `FullMachine.lean`, an evaluation
  is not one step: it runs segment by segment, and every read, also after an await, sees the view of
  its batch at that moment. The inputs are updates, forks that are not committed, and settlements of
  the promises that evaluations await.
-/
import SvelteAsync.Pkg08Async04Eval

namespace SvelteAsync.Full.Pkg08Async04

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (Rid)

variable {V : Type} [DecidableEq V] [Inhabited V]

/-- A component (sec-async): synchronous deriveds `g`, initial values of the sources, `n` async
  expressions and async deriveds with their code, the synchronous template expressions, which also
  read async signals (`Key.asy`), and development mode. Async signal `j` is created when the first
  `after j` ones have a value: the async deriveds of a script are created one after the other
  (sec-async-script), and the async expressions of the template after them. -/
structure Cmp (V : Type) where
  g : Graph V
  init : Nat → V
  n : Nat
  prog : Nat → EP V
  tags : List (KProg V) := []
  after : Nat → Nat := fun _ => 0
  dev : Bool := false

/-- An open batch (sec-async-commit): the ids of the updates that are part of it, its writes (source,
  value, id of the update that wrote it), its current evaluation of each async signal, as an index of
  `St.evs`, the last of these evaluations that has finished, which gives the value of the signal in the
  batch (sec-settlerun, step 4), whether it is a fork, and whether it is the batch of the first render. -/
structure Bat (V : Type) where
  ids : List Nat
  ws : List (Nat × V × Nat)
  cur : Nat → Option Nat := fun _ => none
  last : Nat → Option Nat := fun _ => none
  fork : Bool := false
  mount : Bool := false

/-- The state (sec-async-commit): the committed value of each source, with the id of the update that
  wrote it; the last value written to each source by an update, which code without a reactive context
  reads; the committed evaluation of each async signal; the open batches, the latest first; all
  evaluations, with their async signals; and the id of the next update. -/
structure St (V : Type) where
  done : Nat → V × Nat
  glob : Nat → V
  shown : Nat → Option Nat
  bs : List (Bat V)
  evs : List (Nat × E V)
  clock : Nat

/-- The values of the signals for given values of the sources (sec-derived). -/
def vals (c : Cmp V) (σ : Nat → V) : Sig → V := trueVal c.g ⟨σ, fun _ => 0⟩

/-- Batches `a` and `b` write a common source (sec-async-commit). -/
def overlap (a b : Bat V) : Bool := b.ws.any (fun w => (a.ws.lookup w.1).isSome)

/-- The earlier batches that are included in the view of `b` (sec-async-batch-view). -/
def included (older : List (Bat V)) (b : Bat V) : List (Bat V) := older.filter (fun a => !a.fork && overlap a b)

/-- The value of a source in the view of `b` (sec-async-batch-view): that of its own write, else that
  of the latest write of an included batch, else the committed value. `older` are the earlier open
  batches, the latest first. -/
def viewSrc (done : Nat → V × Nat) (older : List (Bat V)) (b : Bat V) (s : Nat) : V :=
  match b.ws.lookup s with
  | some w => w.1
  | none => match (included older b).findSome? (fun a => a.ws.lookup s) with
    | some w => w.1
    | none => (done s).1

/-- The value of a source with only the own writes of `b` over the committed values
  (sec-async-batch-view: what depends on a change of the batch). -/
def ownSrc (done : Nat → V × Nat) (b : Bat V) (s : Nat) : V :=
  match b.ws.lookup s with
  | some w => w.1
  | none => (done s).1

/-- The outcome of evaluation `e` (sec-settlerun). -/
def outAt (evs : List (Nat × E V)) (e : Nat) : Option (Except String V) := (evs[e]?).bind (·.2.out)

/-- The outcome that async signal `k` has with only the evaluations of `b` over the committed ones
  (sec-async-batch-view). -/
def asyOwn (evs : List (Nat × E V)) (shown : Nat → Option Nat) (b : Bat V) (k : Nat) : Option (Except String V) :=
  match b.last k with
  | some e => outAt evs e
  | none => (shown k).bind (outAt evs)

/-- The outcome that async signal `k` has in the view of `b` (sec-async-batch-view): that of the last
  evaluation of `b` that has finished, else that of the latest included batch that has one, else the
  committed one. -/
def asyOut (evs : List (Nat × E V)) (shown : Nat → Option Nat) (older : List (Bat V)) (b : Bat V) (k : Nat) :
    Option (Except String V) :=
  match b.last k with
  | some e => outAt evs e
  | none => match (included older b).findSome? (fun a => a.last k) with
    | some e => outAt evs e
    | none => (shown k).bind (outAt evs)

/-- The value of an outcome (sec-async-derived). The content of a component with an async signal that
  failed is not shown, so that the value that is then read does not matter. -/
def okVal : Option (Except String V) → V
  | some (.ok v) => v
  | _ => default

/-- What the code of async signal `j` reads (sec-async-derived-runtime): sources and deriveds with the
  values `f`, and the async deriveds declared before `j` with the outcomes `g`. -/
def keyVals (f : Sig → V) (g : Nat → Option (Except String V)) (j : Nat) : Key → V
  | .sig s => f s
  | .asy k => if k < j then okVal (g k) else default

/-- The view of `b`, for the code of async signal `j` (sec-async-batch-view). -/
def viewK (done : Nat → V × Nat) (evs : List (Nat × E V)) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V))
    (b : Bat V) (j : Nat) : Key → V := keyVals (vals c (viewSrc done older b)) (asyOut evs shown older b) j

/-- The committed values with only the changes of `b`, for the code of async signal `j`
  (sec-async-batch-view). -/
def ownK (done : Nat → V × Nat) (evs : List (Nat × E V)) (shown : Nat → Option Nat) (c : Cmp V) (b : Bat V) (j : Nat) :
    Key → V := keyVals (vals c (ownSrc done b)) (asyOwn evs shown b) j

/-- The committed values, for the code of async signal `j` (sec-async-commit). -/
def realK (done : Nat → V × Nat) (evs : List (Nat × E V)) (shown : Nat → Option Nat) (c : Cmp V) (j : Nat) : Key → V :=
  keyVals (vals c (fun s => (done s).1)) (fun k => (shown k).bind (outAt evs)) j

/-- Every dependency that evaluation `e` has recorded has the value `σ` gives it
  (sec-async-batch-view). -/
def depsOk (evs : List (Nat × E V)) (e : Nat) (σ : Key → V) : Bool :=
  match evs[e]? with
  | some x => x.2.deps.all (fun d => decide (σ d.1 = d.2))
  | none => false

/-- The evaluation of async signal `j` that batch `b` uses (sec-async-batch-view, async.abort.rerun): its own,
  else that of the latest included batch that has one. -/
def used (older : List (Bat V)) (b : Bat V) (j : Nat) : Option Nat :=
  (b.cur j).or ((included older b).findSome? (fun a => a.cur j))

/-- Whether batch `b` must evaluate async signal `j` (sec-async-batch-view): the evaluation that it uses
  has read a value that its view no longer gives; or it uses none, and the committed evaluation has
  read a value that a change of the batch replaces; or, in the batch of the first render, there is
  none, and the async signals before it that it waits for have a value. An evaluation of an included
  batch that is suspended and has read none of the replaced values goes on. -/
def needs (done : Nat → V × Nat) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V)) (b : Bat V)
    (evs : List (Nat × E V)) (j : Nat) : Bool :=
  match used older b j with
  | some e => !depsOk evs e (viewK done evs shown c older b j)
  | none => match shown j with
    | some e => !depsOk evs e (ownK done evs shown c b j)
    | none => b.mount && (List.range (min (c.after j) j)).all (fun k => (asyOut evs shown older b k).isSome)

/-- The world of an evaluation in the view of `b` (sec-async-batch-view). -/
def worldOf (done : Nat → V × Nat) (glob : Nat → V) (evs : List (Nat × E V)) (shown : Nat → Option Nat) (c : Cmp V)
    (older : List (Bat V)) (b : Bat V) (j e : Nat) : World V :=
  { view := viewK done evs shown c older b j, glob := keyVals (vals c glob) (fun k => (shown k).bind (outAt evs)) j
    id := ⟨b.ids.headD 0, j, e⟩, dev := c.dev }

/-- `f` with the value `e` at `j`. -/
def put (f : Nat → Option Nat) (j e : Nat) : Nat → Option Nat := fun i => if i = j then some e else f i

/-- Validate one async signal in a batch (sec-async-batch-view, sec-createasyncexpression step 2). -/
def valJ (done : Nat → V × Nat) (glob : Nat → V) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V))
    (r : Bat V × List (Nat × E V)) (j : Nat) : Bat V × List (Nat × E V) :=
  if needs done shown c older r.1 r.2 j then
    let x := start (worldOf done glob r.2 shown c older r.1 j r.2.length) (c.prog j)
    ({ r.1 with cur := put r.1.cur j r.2.length, last := if x.out.isSome then put r.1.last j r.2.length else r.1.last },
      r.2 ++ [(j, x)])
  else r

/-- Validate every async signal of a batch, in the order of their declaration (sec-commitbatch, step 1). -/
def valB (done : Nat → V × Nat) (glob : Nat → V) (shown : Nat → Option Nat) (c : Cmp V) (older : List (Bat V))
    (b : Bat V) (evs : List (Nat × E V)) : Bat V × List (Nat × E V) :=
  (List.range c.n).foldl (valJ done glob shown c older) (b, evs)

/-- Validate every open batch, the earliest first (sec-commitbatch, step 1; async.batch.rebase). -/
def valAll (done : Nat → V × Nat) (glob : Nat → V) (shown : Nat → Option Nat) (c : Cmp V) :
    List (Bat V) → List (Nat × E V) → List (Bat V) × List (Nat × E V)
  | [], evs => ([], evs)
  | b :: older, evs =>
    let r := valAll done glob shown c older evs
    let r' := valB done glob shown c r.1 b r.2
    (r'.1 :: r.1, r'.2)

/-- Validate the open batches of a state (sec-commitbatch, step 1). -/
def validate (c : Cmp V) (S : St V) : St V :=
  let r := valAll S.done S.glob S.shown c S.bs S.evs
  { S with bs := r.1, evs := r.2 }

/-- The evaluation has finished (sec-settlerun). -/
def finished (evs : List (Nat × E V)) (e : Nat) : Bool :=
  match evs[e]? with
  | some x => x.2.out.isSome
  | none => false

/-- The batch has no pending work, and it is not a fork (sec-commitbatch, steps 2 and 4). -/
def ready (n : Nat) (evs : List (Nat × E V)) (b : Bat V) : Bool :=
  !b.fork && (List.range n).all (fun j => match b.cur j with
    | some e => finished evs e
    | none => true)

/-- MergeBatch(later, earlier) (sec-mergebatch). -/
def merge (later earlier : Bat V) : Bat V :=
  { earlier with
    ids := later.ids ++ earlier.ids
    ws := later.ws ++ earlier.ws
    cur := fun j => (later.cur j).or (earlier.cur j)
    last := fun j => (later.last j).or (earlier.last j) }

/-- Merge `b` into the latest earlier batch that it overlaps, if any (sec-commitbatch, step 5). -/
def mergeInto (b : Bat V) : List (Bat V) → Option (List (Bat V))
  | [] => none
  | a :: older => if !a.fork && overlap a b then some (merge b a :: older) else (mergeInto b older).map (a :: ·)

/-- The next batch without pending work, the earliest first (sec-commitbatch): the open batches after it
  has been merged, or after it has been taken out to be committed. -/
def next (n : Nat) (evs : List (Nat × E V)) : List (Bat V) → Option (List (Bat V) × Option (Bat V))
  | [] => none
  | b :: older =>
    match next n evs older with
    | some r => some (b :: r.1, r.2)
    | none =>
      if ready n evs b then
        match mergeInto b older with
        | some bs => some (bs, none)
        | none => some (older, some b)
      else none

/-- Step 6 of CommitBatch (sec-commitbatch): the writes and the evaluations of the batch are the
  committed ones. -/
def commit (S : St V) (bs : List (Bat V)) : Option (Bat V) → St V
  | none => { S with bs := bs }
  | some b =>
    { S with
      bs := bs
      done := fun s => (b.ws.lookup s).getD (S.done s)
      shown := fun j => (b.cur j).or (S.shown j) }

/-- Commit or merge batches until every open batch has pending work or is a fork, validating the open
  batches after each step (sec-commitbatch, async.batch.rebase). -/
def settle (c : Cmp V) : Nat → St V → St V
  | 0, S => S
  | k + 1, S =>
    match next c.n S.evs S.bs with
    | none => S
    | some r => settle c k (validate c (commit S r.1 r.2))

/-- The world in which evaluation `e` continues (sec-async-dependency-tracking): the view of the batch
  whose evaluation it is; an obsolete evaluation, whose outcome is discarded, reads the last writes. -/
def worldAt (S : St V) (c : Cmp V) (j e : Nat) : List (Bat V) → World V
  | [] =>
    let σ := keyVals (vals c S.glob) (fun k => (S.shown k).bind (outAt S.evs)) j
    { view := σ, glob := σ, id := ⟨0, j, e⟩, dev := c.dev }
  | b :: older => if b.cur j = some e then worldOf S.done S.glob S.evs S.shown c older b j e else worldAt S c j e older

/-- An input (sec-async-commit, sec-settlerun, sec-async-fork): an update that writes sources, a fork that
  writes sources and is discarded later, and the settlement of the promise that thread `i` of
  evaluation `e` awaits (for the promise of a called function, its own result is used). -/
inductive Op (V : Type) where
  | update (ws : List (Nat × V))
  | fork (ws : List (Nat × V))
  | discard (id : Nat)
  | resume (e i : Nat) (inp : Except String V)

/-- The writes of an update, the last write to a source first (sec-async-commit). -/
def stamp (t : Nat) (ws : List (Nat × V)) : List (Nat × V × Nat) := ws.reverse.map (fun w => (w.1, w.2, t))

/-- Batch `b` records that evaluation `e` of async signal `j` has finished with `x`, if it is its current
  one (sec-settlerun, steps 2 to 4). -/
def Bat.record (b : Bat V) (j e : Nat) (x : E V) : Bat V :=
  { b with last := if x.out.isSome ∧ b.cur j = some e then put b.last j e else b.last }

/-- The state right after an input, before anything is evaluated or committed (sec-async-commit). -/
def apply (c : Cmp V) (S : St V) : Op V → St V
  | .update ws =>
    { S with bs := { ids := [S.clock], ws := stamp S.clock ws } :: S.bs
             glob := fun s => ((stamp S.clock ws).lookup s).elim (S.glob s) (·.1), clock := S.clock + 1 }
  | .fork ws => { S with bs := { ids := [S.clock], ws := stamp S.clock ws, fork := true } :: S.bs, clock := S.clock + 1 }
  | .discard id => { S with bs := S.bs.filter (fun b => !(b.fork && b.ids == [id])) }
  | .resume e i inp =>
    match S.evs[e]? with
    | some (j, x) =>
      let x' := resume (worldAt S c j e S.bs) i inp x
      { S with evs := S.evs.set e (j, x'), bs := S.bs.map (·.record j e x') }
    | none => S

/-- Validate the open batches, then commit what has no pending work (sec-commitbatch). -/
def flush (c : Cmp V) (S : St V) : St V := settle c S.bs.length (validate c S)

/-- One input (sec-async-commit). -/
def step (c : Cmp V) (S : St V) (op : Op V) : St V := flush c (apply c S op)

/-- The state before the first render (sec-async-pending). -/
def blank (c : Cmp V) : St V :=
  { done := fun s => (c.init s, 0), glob := c.init, shown := fun _ => none
    bs := [{ ids := [0], ws := [], mount := true }], evs := [], clock := 1 }

/-- The state after mounting (sec-async-pending). -/
def mounted (c : Cmp V) : St V := flush c (blank c)

/-- The reachable states (sec-async-commit). -/
inductive Reach (c : Cmp V) : St V → Prop where
  | mount : Reach c (mounted c)
  | step {S : St V} (op : Op V) : Reach c S → Reach c (step c S op)

/-- `S'` is reached from `S` by further inputs (sec-async-commit). -/
inductive Later (c : Cmp V) (S : St V) : St V → Prop where
  | refl : Later c S S
  | step {S' : St V} (op : Op V) : Later c S S' → Later c S (step c S' op)

/-! ## The DOM -/

/-- The outcome of the committed evaluation of async signal `j`. -/
def shownOut (S : St V) (j : Nat) : Option (Except String V) := (S.shown j).bind (outAt S.evs)

/-- The committed values, as readers see them (async.derived.rerun). -/
def real (c : Cmp V) (S : St V) : Key → V
  | .sig s => vals c (fun s => (S.done s).1) s
  | .asy j => okVal (shownOut S j)

/-- The content of the component (sec-async-pending, async.error.boundary): nothing until every async
  signal has a value; the error of the first one that failed, for the boundary around the component;
  and otherwise the values of the template expressions. -/
def dom (c : Cmp V) (S : St V) : Option (Except String (List V)) :=
  if (List.range c.n).all (fun j => (shownOut S j).isSome) then
    match (List.range c.n).findSome? (fun j => match shownOut S j with
      | some (.error r) => some r
      | _ => none) with
    | some r => some (.error r)
    | none => some (.ok (c.tags.map (·.eval (real c S))))
  else none

end SvelteAsync.Full.Pkg08Async04
