/-
  Annex D.9 (SvelteAsync), work package 08-async-07: blocks that create and destroy async content
  (async.expr.untaken-branch, async.expr.destroyed, async.expr.await-block, async.batch.new-content,
  async.pending.destroyed-work, async.abort.destroy).

  The machines of `Machine.lean` and `FullMachine.lean` have a fixed set of async expressions. Here the template is
  a tree with `{#if}`, `{#each}` and `{#await}` blocks and boundaries, and which async expressions, boundaries and
  effects exist is a function of the values of the signals: the *instances* of the content that the blocks select
  (`walk`). An instance is identified by its place (`Path`: the position in the template with the selected branches
  and the items on the way). The real world has the instances for the committed values, a batch those for its view
  (sec-async-batch-view); nothing in the machine says when an effect is created or destroyed: it is created when an
  instance has no run yet, and destroyed when no world has the instance any more.

  Reused from the other models: writes and their order (`W`, `latest`, `srcVal`, `dedup`), and the synchronous
  reactivity (`SvelteReactivity.trueVal`) for the signals that programs read.

  Simplifications (sec-annex-d-async): conditions, collections and requests read signals and the items of the
  enclosing `{#each}` blocks, not the values of other async expressions (those are in the models of `Full*.lean`);
  an await block shows its pending, then or catch branch as one token with the value; a rejected run that is not
  obsolete makes its expression throw (`DTok.thrown`), and what a boundary does with the error is the subject of
  `Row08Fail.lean`; no transitions, forks or `$state.eager`.
-/
import SvelteAsync.FullBasic

namespace SvelteAsync.Full.Pkg08Async07

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (W srcVal dedup)

/-- What an expression of a template with blocks reads (sec-async-dependency-tracking): a signal, or the item of
  the `n`-th enclosing `{#each}` block, the innermost one being `0` (sec-each-block). -/
inductive Rd where
  | sig (s : Sig)
  | loc (n : Nat)
  deriving DecidableEq, Repr

/-- An expression: it reads and continues with the value read; the continuations are arbitrary functions
  (sec-annex-d-core-javascript). -/
inductive Prg (V : Type) where
  | pure (v : V)
  | read (k : Rd) (c : V → Prg V)

namespace Prg

variable {V : Type}

/-- The reads of an evaluation with the values read (the dependencies, sec-async-dependency-tracking), and its
  result. -/
def run (o : Rd → V) : Prg V → List (Rd × V) × V
  | pure v => ([], v)
  | read k c => ((k, o k) :: (run o (c (o k))).1, (run o (c (o k))).2)

/-- The value of an expression. (sec-async-dependency-tracking) -/
def eval (o : Rd → V) (p : Prg V) : V := (p.run o).2

end Prg

/-- A template with blocks (sec-async-template-instantiation):
  * `tag p`: `{p}`; `aexp id p s`: `{await q(id, p)}`, whose evaluation calls `getAbortSignal()` if `s`;
  * `ifb p t e`: `{#if p}t{:else}e{/if}`; `each p k t e`: `{#each p as item}t{:else}e{/each}`, keyed by the item if `k`;
  * `awb id p s`: `{#await await q(id, p)}...{/await}` (sec-async-await-block);
  * `bnd s t`: a `svelte:boundary`, with a `pending` snippet if `s` (sec-async-pending-snippet);
  * `eff id p`: a component with an `$effect` that reads `p`; `cnt`: `{$effect.pending()}`;
  * `nil`, `seq` and `el`: nothing, two parts one after the other, and an element. -/
inductive T (V : Type) where
  | nil
  | seq (a b : T V)
  | el (t : T V)
  | tag (p : Prg V)
  | aexp (id : Nat) (p : Prg V) (sig : Bool)
  | ifb (p : Prg V) (t e : T V)
  | each (p : Prg V) (keyed : Bool) (t e : T V)
  | awb (id : Nat) (p : Prg V) (sig : Bool)
  | bnd (snip : Bool) (t : T V)
  | eff (id : Nat) (p : Prg V)
  | cnt

/-- A step on the way from the root of a template to a part of it: a branch of an `{#if}` block, the item of a
  keyed `{#each}` block or the index of another one, and the `{:else}` branch of an `{#each}` block are steps
  (sec-async-template-instantiation). -/
inductive Step (V : Type) where
  | l | r | inn | tt | ff | els
  | item (v : V)
  | idx (n : Nat)
  deriving DecidableEq, Repr

/-- The place of an instance, innermost step first; `[]` is the root boundary (sec-addpendingwork, step 2). -/
abbrev Path (V : Type) := List (Step V)

/-- What an instance is: an async expression, the operand of an await block, an `$effect`, or a boundary with a
  `pending` snippet. (sec-async-template-instantiation) -/
inductive Kind where
  | expr | op | eff | unit
  deriving DecidableEq, Repr

/-- An instance of the content that the blocks select: its place, what it is, its expression, the place of the
  nearest boundary with a `pending` snippet (`unit`, sec-addpendingwork step 4) and of the nearest boundary (`nb`,
  step 2), `[]` being the root, and the items of the enclosing `{#each}` blocks. -/
structure Inst (V : Type) where
  path : Path V
  kind : Kind
  id : Nat
  p : Prg V
  sig : Bool
  unit : Path V
  nb : Path V
  loc : List V

/-- The surroundings of a part of the template. (sec-async-template-instantiation) -/
structure Ctx (V : Type) where
  path : Path V
  unit : Path V
  nb : Path V
  loc : List V

/-- A component: its deriveds and the initial values of its sources, what JavaScript does with the values of
  conditions and collections (`truthy`, `items`: parameters, sec-annex-d-core-javascript), and its template. -/
structure App (V : Type) where
  g : Graph V
  init : Nat → V
  truthy : V → Bool
  items : V → List V
  tmpl : T V

/-- The outcome of a promise (sec-settlerun). -/
inductive Out (V : Type) where
  | ok (v : V)
  | err (e : V)
  deriving DecidableEq, Repr

variable {V : Type}

/-- The surroundings one step further in. (sec-async-template-instantiation) -/
def Ctx.push (c : Ctx V) (s : Step V) : Ctx V := { c with path := s :: c.path }

/-- The surroundings of the body of an `{#each}` block for the item `v` with index `n`. (sec-each-block) -/
def Ctx.item (c : Ctx V) (keyed : Bool) (v : V) (n : Nat) : Ctx V :=
  { c with path := (if keyed then .item v else .idx n) :: c.path, loc := v :: c.loc }

/-- The surroundings of the content of a boundary (sec-addpendingwork, steps 2 and 4). -/
def Ctx.bnd (c : Ctx V) (snip : Bool) : Ctx V :=
  { c with path := .inn :: c.path, unit := if snip then c.path else c.unit, nb := c.path }

/-- An instance in the surroundings `c`. (sec-async-template-instantiation) -/
def Ctx.inst (c : Ctx V) (k : Kind) (id : Nat) (p : Prg V) (s : Bool) : Inst V :=
  { path := c.path, kind := k, id := id, p := p, sig := s, unit := c.unit, nb := c.nb, loc := c.loc }

/-- The surroundings of the template of the component: the root boundary. (async.effect-pending.root) -/
def Ctx.root : Ctx V := { path := [.inn], unit := [], nb := [], loc := [] }

section
variable [Inhabited V]

/-- What the reads of an expression give for the signal values `σ` and the items `loc`.
  (sec-async-dependency-tracking) -/
def env (σ : Sig → V) (loc : List V) : Rd → V
  | .sig s => σ s
  | .loc n => loc.getD n default

/-- The instances of the content that the blocks of a template select for the signal values `σ`, in the order of the
  template (sec-async-template-instantiation, async.expr.untaken-branch). -/
def walk (A : App V) (σ : Sig → V) : T V → Ctx V → List (Inst V)
  | .nil, _ => []
  | .seq a b, c => walk A σ a (c.push .l) ++ walk A σ b (c.push .r)
  | .el t, c => walk A σ t (c.push .inn)
  | .tag _, _ => []
  | .aexp id p s, c => [c.inst .expr id p s]
  | .ifb p t e, c => if A.truthy (p.eval (env σ c.loc)) then walk A σ t (c.push .tt) else walk A σ e (c.push .ff)
  | .each p k t e, c =>
    match A.items (p.eval (env σ c.loc)) with
    | [] => walk A σ e (c.push .els)
    | v :: vs => (v :: vs).zipIdx.flatMap (fun x => walk A σ t (c.item k x.1 x.2))
  | .awb id p s, c => [c.inst .op id p s]
  | .bnd s t, c => (if s then [c.inst .unit 0 (.pure default) false] else []) ++ walk A σ t (c.bnd s)
  | .eff id p, c => [c.inst .eff id p false]
  | .cnt, _ => []

/-- The instances of the component for the signal values `σ`. (sec-async-template-instantiation) -/
def insts (A : App V) (σ : Sig → V) : List (Inst V) := walk A σ A.tmpl Ctx.root

/-- Whether an instance is evaluated as an async expression: an await expression, or the operand of an await block
  (sec-async-await-block). -/
def Inst.isAsync (i : Inst V) : Bool := i.kind == .expr || i.kind == .op

/-- The instances that are evaluated as async expressions. (sec-createasyncexpression) -/
def asyncs (A : App V) (σ : Sig → V) : List (Inst V) := (insts A σ).filter Inst.isAsync

/-- The boundaries with a `pending` snippet. (sec-createboundarycontent) -/
def units (A : App V) (σ : Sig → V) : List (Inst V) := (insts A σ).filter (fun i => i.kind == .unit)

/-- The effects. (sec-createboundarycontent, step 4) -/
def effects (A : App V) (σ : Sig → V) : List (Inst V) := (insts A σ).filter (fun i => i.kind == .eff)

end

/-- The identity of a run: the batch that started it (`0`: the mount), the place of its expression, and the number
  of the validation that started it. (sec-async-terms) -/
structure RId (V : Type) where
  bid : Nat
  path : Path V
  seq : Nat
  deriving DecidableEq, Repr

/-- A run (sec-async-terms, sec-createasyncexpression): its identity, its expression, the reads of its request with
  their values, its request, and its outcome (`none` while it is pending). `view` is instrumentation: the signal
  values for which it was started. -/
structure Run (V : Type) where
  rid : RId V
  inst : Inst V
  deps : List (Rd × V)
  req : V
  out : Option (Out V)
  view : Sig → V

/-- An open batch: its id, the ids of the batches merged into it, its writes and its runs (sec-async-commit). -/
structure Batch (V : Type) where
  id : Nat
  ids : List Nat
  ws : List (W V)
  runs : List (Run V)

/-- An event of the log: an evaluation starts (sec-createasyncexpression, step 2), a pending run settles
  (sec-settlerun), a batch is committed (sec-commitbatch), a boundary shows its content
  (sec-createboundarycontent, step 5), an effect runs with a value. -/
inductive Ev (V : Type) where
  | start (r : Run V)
  | settle (r : RId V) (o : Out V)
  | commit (ids : List Nat)
  | reveal (u : Path V)
  | eff (id : Nat) (v : V)

/-- The last run of an effect that exists: its place and its dependencies (sec-runeffect). -/
structure ERec (V : Type) where
  path : Path V
  deps : List (Rd × V)

/-- The state:
  * `done`: the committed writes (sec-async-commit);
  * `recs`: the run of every async expression that exists in the real world: the committed one, or the pending one of
    content that is not shown yet and of the operand of an await block;
  * `aw`: the evaluations of the operands of await blocks that exist in some world, the latest first: an await block
    shows its latest evaluation, whether or not the batch that made it is committed (sec-createawaitblock steps 8.b
    and 8.c, await.latest, await.pending);
  * `rev`: the boundaries that show their content (sec-createboundarycontent), `[]` for the root;
  * `effs`: the effects that have run;
  * `bs`: the open batches, in the order of their creation;
  * `aborted`: the runs whose abort signal is aborted (sec-getabortsignal);
  * `nseq`: the number of the next validation; `clock`: a lower bound for the id of the next batch. -/
structure St (V : Type) where
  done : List (W V)
  recs : List (Run V)
  aw : List (Run V)
  rev : List (Path V)
  effs : List (ERec V)
  bs : List (Batch V)
  aborted : List (RId V)
  log : List (Ev V)
  nseq : Nat
  clock : Nat

/-- An input: an update that writes sources (one batch created at time `t`), or the settlement of a promise
  (sec-settlerun). -/
inductive Event (V : Type) where
  | update (t : Nat) (ws : List (Nat × V))
  | settle (r : RId V) (o : Out V)

/-- Whether an earlier batch with the writes `ws` and the id `a` is included in the view of the batch `b`: it
  overlaps it (sec-async-batch-view). -/
def incl (b a : Nat × List (W V)) : Bool :=
  decide (a.1 < b.1) && b.2.any (fun w => a.2.any (fun w' => decide (w'.src = w.src)))

/-- The id and the writes of a batch, all that views depend on. (sec-async-batch-view) -/
def Batch.key (b : Batch V) : Nat × List (W V) := (b.id, b.ws)

/-- Whether `a` is included in the view of `b` (sec-async-batch-view). -/
def earlier (b a : Batch V) : Bool := incl b.key a.key

section
variable [DecidableEq V] [Inhabited V]

/-- The signal values for a list of writes. (sec-async-commit) -/
def sg (A : App V) (ws : List (W V)) : Sig → V := trueVal A.g ⟨srcVal A.init ws, fun _ => 0⟩

/-- The signal values of the real world. (sec-async-commit) -/
def world (A : App V) (st : St V) : Sig → V := sg A st.done

/-- The signal values in the view of a batch: its writes, over those of the batches included in its view, over the
  committed ones (sec-async-batch-view). -/
def viewK (A : App V) (done : List (W V)) (ks : List (Nat × List (W V))) (b : Nat × List (W V)) : Sig → V :=
  sg A (b.2 ++ ((ks.filter (incl b)).map (·.2)).flatten ++ done)

/-- The view of the batch `b` in the state `st` (sec-async-batch-view, async.batch.view). -/
def view (A : App V) (st : St V) (b : Batch V) : Sig → V := viewK A st.done (st.bs.map Batch.key) b.key

/-- The run at the place `p`. (sec-createasyncexpression) -/
def look (rs : List (Run V)) (p : Path V) : Option (Run V) := rs.find? (fun r => decide (r.inst.path = p))

/-- Whether the values that an evaluation read are those of `o`. (sec-async-batch-view: validation) -/
def okD (o : Rd → V) (deps : List (Rd × V)) : Bool := deps.all (fun d => decide (o d.1 = d.2))

/-- An evaluation of the instance `i` for the signal values `σ` (sec-createasyncexpression, steps 2.b to 2.e). -/
def mkRun (σ : Sig → V) (bid seq : Nat) (i : Inst V) : Run V :=
  { rid := ⟨bid, i.path, seq⟩, inst := i, deps := (i.p.run (env σ i.loc)).1, req := (i.p.run (env σ i.loc)).2,
    out := none, view := σ }

/-- Whether `r` can stand for the instance `i` for the signal values `σ`. (sec-async-batch-view: validation) -/
def okR (σ : Sig → V) (i : Inst V) (r : Run V) : Bool := okD (env σ i.loc) r.deps

/-- The run of `i` in a batch after its validation in its view `σ` (sec-async-batch-view, sec-createasyncexpression):
  its run `own` is kept while the values it read are those of the view, and replaced otherwise; without a run of its
  own, the batch evaluates `i` if there is none that its view includes (new content, async.batch.new-content), or if
  that one read other values. `old own r` says that `r` is the run of the operand of an await block and has been
  superseded (`stale`); such a run is not used again. -/
def pick (σ : Sig → V) (old : Bool → Run V → Bool) (own base : List (Run V)) (bid seq : Nat) (i : Inst V) : Option (Run V) :=
  match look own i.path with
  | some r => if okR σ i r && !old true r then some { r with inst := i } else some (mkRun σ bid seq i)
  | none =>
    match look base i.path with
    | some r => if okR σ i r && !old false r then none else some (mkRun σ bid seq i)
    | none => some (mkRun σ bid seq i)

/-- Whether a run with the identity `x` is in a list. (sec-async-terms) -/
def hasRid (rs : List (Run V)) (x : RId V) : Bool := rs.any (fun r => decide (r.rid = x))

/-- The signals of the runs of `old` that are not in `new` (async.abort.rerun, async.abort.destroy). -/
def lost (old new : List (Run V)) : List (RId V) :=
  (old.filter (fun r => r.inst.sig && !hasRid new r.rid)).map (·.rid)

/-- The runs that the view of `b` includes, the latest first: those of the earlier batches that it includes (`acc`),
  then those of the real world (sec-getabortsignal: the evaluations that are part of the view). -/
def baseOf (recs : List (Run V)) (acc : List (Batch V)) (b : Batch V) : List (Run V) :=
  ((acc.filter (earlier b)).reverse.map (·.runs)).flatten ++ recs

/-- The runs of `new` that are not in `old`: they start. (sec-createasyncexpression) -/
def fresh (old new : List (Run V)) : List (Run V) := new.filter (fun r => !hasRid old r.rid)

/-- The signals of the runs of `base` that the runs that start replace (async.abort.rerun). -/
def replaced (base started : List (Run V)) : List (RId V) :=
  started.filterMap (fun r => if r.inst.sig then (look base r.inst.path).map (·.rid) else none)

/-- Whether the run `r` of the operand of an await block has been superseded for the batch `b`: the block has a later
  evaluation `a`, which it shows (await.latest), and `a` is not of another open batch: it is of a batch that is
  closed, of `b` itself, or, if `r` is not a run of `b` (`own`), of a batch that the view of `b` includes. The block then
  has to evaluate its operand again in `b` in order to show it. (sec-async-await-block, sec-getabortsignal) -/
def stale (st : St V) (b : Batch V) (own : Bool) (r : Run V) : Bool :=
  r.inst.kind == .op && (look st.aw r.inst.path).any (fun a => decide (a.rid ≠ r.rid) &&
    st.bs.all (fun b' => !decide (a.rid.bid ∈ b'.ids) || decide (b'.id = b.id) || (!own && earlier b b')))

/-- The runs of `b` after its validation: one for every instance of its view that needs one, and none for an instance
  that its view does not have, whose effect does not exist in it (sec-async-batch-view,
  sec-createasyncexpression step 3, async.pending.destroyed-work). -/
def valRuns (A : App V) (st : St V) (acc : List (Batch V)) (b : Batch V) : List (Run V) :=
  (asyncs A (view A st b)).filterMap (pick (view A st b) (stale st b) b.runs (baseOf st.recs acc b) b.id st.nseq)

/-- Validate the batches in their order; `acc` are those that are validated already. (sec-async-batch-view) -/
def valL (A : App V) (st : St V) : List (Batch V) → List (Batch V) → List (Batch V) × List (Run V) × List (RId V)
  | acc, [] => (acc, [], [])
  | acc, b :: bs =>
    let rs := valRuns A st acc b
    let q := valL A st (acc ++ [{ b with runs := rs }]) bs
    (q.1, fresh b.runs rs ++ q.2.1,
      lost b.runs rs ++ replaced (b.runs ++ baseOf st.recs acc b) (fresh b.runs rs) ++ q.2.2)

/-- Whether an async expression exists at the place `p`: in the real world, or in the view of an open batch.
  (sec-createasyncexpression, step 3) -/
def exists_ (A : App V) (st : St V) (p : Path V) : Bool :=
  (asyncs A (world A st)).any (fun i => decide (i.path = p)) ||
    st.bs.any (fun b => (asyncs A (view A st b)).any (fun i => decide (i.path = p)))

/-- Whether a run is that of the operand of an await block. (async.expr.await-block) -/
def isOp (r : Run V) : Bool := r.inst.kind == .op

/-- Whether `x` is the latest evaluation of the operand of an await block. The block uses its promise also when the
  batch that made it does not have the block any more, as long as the block itself exists: the evaluation is not
  replaced and its reaction is not destroyed, so its signal is not aborted (async.expr.await-block, sec-getabortsignal). -/
def latestOp (aw : List (Run V)) (x : RId V) : Bool := (look aw x.path).any (fun r => decide (r.rid = x))

/-- Validate every open batch in its view (sec-commitbatch, steps 1 and 9.b). -/
def validate (A : App V) (st : St V) : St V :=
  let q := valL A st [] st.bs
  let aw := (q.2.1.reverse.filter isOp ++ st.aw).filter (fun r => exists_ A st r.inst.path)
  { st with bs := q.1, aw := aw, log := st.log ++ q.2.1.map .start,
            aborted := st.aborted ++ (q.2.2.filter (fun x => !latestOp aw x) ++ lost st.aw aw), nseq := st.nseq + 1 }

/-- Whether a run holds up its batch, or its boundary: the run of an async expression whose nearest boundary with a
  `pending` snippet shows its content. The run of the operand of an await block never does
  (async.expr.await-block, sec-addpendingwork). -/
def blocking (rev : List (Path V)) (r : Run V) : Bool := r.inst.kind == .expr && decide (r.inst.unit ∈ rev)

/-- Whether a batch has no blocking pending work left (sec-commitbatch, step 4). -/
def ready (rev : List (Path V)) (b : Batch V) : Bool := b.runs.all (fun r => !blocking rev r || r.out.isSome)

/-- MergeBatch(c, a) (sec-mergebatch). -/
def mergeB (st : St V) (a c : Batch V) : St V :=
  let m := { a with ids := a.ids ++ c.ids, ws := c.ws ++ a.ws,
                    runs := c.runs ++ a.runs.filter (fun r => (look c.runs r.inst.path).isNone) }
  { st with bs := (st.bs.filter (fun x => decide (x.id ≠ c.id))).map (fun x => if x.id = a.id then m else x),
            aborted := st.aborted ++ (lost ((st.bs.filter (fun x => decide (x.id = a.id ∨ x.id = c.id))).map (·.runs)).flatten m.runs).filter
              (fun x => !latestOp st.aw x) }

/-- The runs of the real world for the signal values `σ`: those of `rs` at the places that exist; the others are
  destroyed with their effects (sec-createasyncexpression, step 3). -/
def keep (A : App V) (σ : Sig → V) (rs : List (Run V)) : List (Run V) :=
  (asyncs A σ).filterMap (fun i => (look rs i.path).map (fun r => { r with inst := i }))

/-- CommitBatch, steps 6 and 7 (sec-commitbatch): the writes and the runs of `c` become the current ones; the blocks
  select their branches for the new values, and the effects of the content that is removed are destroyed: their
  runs are withdrawn and their signals aborted (async.abort.destroy, async.pending.destroyed-work). -/
def commitB (A : App V) (st : St V) (c : Batch V) : St V :=
  let σ := sg A (c.ws ++ st.done)
  let rs := keep A σ (c.runs ++ st.recs)
  { st with done := c.ws ++ st.done, recs := rs,
            rev := st.rev.filter (fun u => decide (u = []) || (units A σ).any (fun i => decide (i.path = u))),
            bs := st.bs.filter (fun x => decide (x.id ≠ c.id)),
            aborted := st.aborted ++ lost ((st.bs.filter (fun x => decide (x.id = c.id))).map (·.runs)).flatten rs ++ lost st.recs rs,
            log := st.log ++ [.commit c.ids] }

/-- The boundary that `mount` creates, as an instance (sec-async-initial). -/
def rootUnit : Inst V := { path := [], kind := .unit, id := 0, p := .pure default, sig := false, unit := [], nb := [], loc := [] }

/-- Whether the work that the boundary `u` waits for has settled (sec-createboundarycontent, step 5): the runs of the
  async expressions that exist and whose nearest boundary with a `pending` snippet is `u`. -/
def ownDone (recs : List (Run V)) (u : Path V) : Bool :=
  recs.all (fun r => !(r.inst.kind == .expr && decide (r.inst.unit = u)) || r.out.isSome)

/-- Whether the boundary `u` shows its content now: it does not yet, the content around it does, and its own work has
  settled (sec-createboundarycontent, step 5, async.pending.nearest). -/
def shows (recs : List (Run V)) (rev : List (Path V)) (u : Inst V) : Bool :=
  !decide (u.path ∈ rev) && (decide (u.path = []) || decide (u.unit ∈ rev)) && ownDone recs u.path

/-- Show the content of the boundaries `us` that are ready, the outer ones first (sec-createboundarycontent). -/
def revealL (recs : List (Run V)) : List (Inst V) → List (Path V) → List (Path V)
  | [], rev => rev
  | u :: us, rev => revealL recs us (if shows recs rev u then rev ++ [u.path] else rev)

/-- The record of the effect `i`: the last run if the values that it read have not changed, and a new run otherwise
  (sec-runeffect, sec-async-order). -/
def effRec (σ : Sig → V) (es : List (ERec V)) (i : Inst V) : ERec V × Bool :=
  match es.find? (fun e => decide (e.path = i.path)) with
  | some e => if okD (env σ i.loc) e.deps then (e, false) else (⟨i.path, (i.p.run (env σ i.loc)).1⟩, true)
  | none => (⟨i.path, (i.p.run (env σ i.loc)).1⟩, true)

/-- The effects that exist and are not deferred: those of content that is shown (sec-createboundarycontent,
  steps 4 and 5). -/
def liveEffs (A : App V) (σ : Sig → V) (rev : List (Path V)) : List (Inst V) :=
  (effects A σ).filter (fun i => decide (i.unit ∈ rev))

/-- What follows a change of the real world: the boundaries whose work is done show their content, and the effects that
  are not deferred run (sec-commitbatch step 7, sec-createboundarycontent step 5). -/
def post (A : App V) (st : St V) : St V :=
  let σ := world A st
  let rev := revealL st.recs (rootUnit :: units A σ) st.rev
  let es := liveEffs A σ rev
  { st with rev := rev, effs := es.map (fun i => (effRec σ st.effs i).1),
            log := st.log ++ (rev.drop st.rev.length).map .reveal ++
              (es.filter (fun i => (effRec σ st.effs i).2)).map (fun i => .eff i.id (i.p.eval (env σ i.loc))) }

/-- The latest batch included in the view of `c` (sec-commitbatch, step 5.a). -/
def nearest (bs : List (Batch V)) (c : Batch V) : Option (Batch V) := (bs.filter (earlier c)).getLast?

/-- Step 3 of CommitBatch (sec-commitbatch): `b` replaced a run of `a` that had requested its abort signal
  (async.abort.discard-outcome). -/
def conflict (b a : Batch V) : Bool :=
  earlier b a && b.runs.any (fun r => r.inst.sig && (look a.runs r.inst.path).isSome)

/-- A batch in conflict with an earlier one, and the latest such batch. (sec-commitbatch step 3) -/
def findConflict (bs : List (Batch V)) : Option (Batch V × Batch V) :=
  bs.findSome? (fun b => ((bs.filter (conflict b)).getLast?).map (fun a => (b, a)))

/-- One step of settlement (sec-commitbatch): the immediate merge of step 3; or a batch without blocking pending work
  is merged into the latest batch that its view includes (step 5) or committed (steps 6 to 8). Then every batch is
  validated in its new view (step 9). -/
def advance (A : App V) (st : St V) : Option (St V) :=
  match findConflict st.bs with
  | some (b, a) => some (validate A (mergeB st a b))
  | none =>
    match st.bs.find? (ready st.rev) with
    | some c =>
      match nearest st.bs c with
      | some a => some (validate A (mergeB st a c))
      | none => some (validate A (post A (commitB A st c)))
    | none => none

/-- Settlement with fuel (sec-settlerun, step 5). -/
def stab (A : App V) : Nat → St V → St V
  | 0, st => st
  | n + 1, st =>
    match advance A st with
    | none => st
    | some st' => stab A n st'

/-- Settlement: every step closes a batch. (sec-settlerun, step 5) -/
def settle (A : App V) (st : St V) : St V := stab A st.bs.length st

/-- Record the outcome of a run (sec-settlerun, steps 1 to 4). -/
def setOut (x : RId V) (o : Out V) (r : Run V) : Run V :=
  if r.rid = x ∧ r.out = none then { r with out := some o } else r

/-- Whether `x` is a pending run that is not obsolete (sec-settlerun, step 2; async.abort.discard-outcome): some world has it
  and its signal is not aborted, or it is the latest run of an await block, whose promise the block uses. -/
def pendingRid (st : St V) (x : RId V) : Bool :=
  let p := fun (r : Run V) => decide (r.rid = x) && r.out.isNone
  (!decide (x ∈ st.aborted) && (st.recs.any p || st.aw.any p || st.bs.any (fun b => b.runs.any p))) || (look st.aw x.path).any p

/-- Record the outcome of a run in every world that has it. (sec-settlerun) -/
def record (st : St V) (x : RId V) (o : Out V) : St V :=
  { st with recs := st.recs.map (setOut x o), aw := st.aw.map (setOut x o), bs := st.bs.map (fun b => { b with runs := b.runs.map (setOut x o) }),
            log := st.log ++ [.settle x o] }

/-- A new batch (sec-ensurebatch). -/
def addBatch (st : St V) (t : Nat) (ws : List (Nat × V)) : St V :=
  { st with clock := t + 1,
            bs := st.bs ++ [{ id := t, ids := [t], ws := (dedup ws).map (fun p => ⟨p.1, p.2, t⟩), runs := [] }] }

/-- The machine (sec-async-commit, sec-settlerun): an update creates a batch, which is validated in its view; the
  outcome of a run that no world has any more is discarded (sec-settlerun step 2). -/
def step (A : App V) (st : St V) : Event V → St V
  | .update t ws => if st.clock ≤ t then settle A (validate A (addBatch st t ws)) else st
  | .settle x o => if pendingRid st x then settle A (post A (record st x o)) else st

/-- The state in which `mount` has evaluated the async expressions of the content (sec-async-initial). -/
def mounted (A : App V) : St V :=
  let rs := (asyncs A (sg A [])).map (mkRun (sg A []) 0 0)
  { done := [], recs := rs, aw := rs.filter isOp, rev := [], effs := [], bs := [], aborted := [], log := rs.map .start, nseq := 1, clock := 1 }

/-- The state after `mount` (async.initial.root-waits, async.pending.only-if-pending). -/
def init (A : App V) : St V := post A (mounted A)

/-- Run a list of inputs. (sec-annex-d-async) -/
def exec (A : App V) (st : St V) : List (Event V) → St V
  | [] => st
  | e :: es => exec A (step A st e) es

/-- The state after `unmount` has destroyed the component (sec-unmount): it has no content, no batch and no effect any
  more, and the signals of all the evaluations that some world had are aborted (async.abort.destroy). -/
def unmount (st : St V) : St V :=
  { st with recs := [], aw := [], rev := [], effs := [], bs := [],
            aborted := st.aborted ++ lost (st.recs ++ st.aw ++ (st.bs.map (·.runs)).flatten) [] }

/-- The states that can be reached from `mount`. (sec-async-initial) -/
inductive Reach (A : App V) : St V → Prop where
  | init : Reach A (init A)
  | step {st : St V} (e : Event V) : Reach A st → Reach A (step A st e)

/-- What an await block shows (sec-async-await-block): its pending branch, its then branch with the value, or its
  catch branch with the reason. -/
inductive AwTok (V : Type) where
  | pending
  | thn (v : V)
  | cat (e : V)
  deriving DecidableEq, Repr

/-- The branch of an await block for the state of the promise of its run. (async.expr.await-block) -/
def awTok : Option (Out V) → AwTok V
  | none => .pending
  | some (.ok v) => .thn v
  | some (.err e) => .cat e

/-- A token of the DOM. An async expression and an await block carry their place, and so does the `pending` snippet of a
  boundary. `hole` is an async expression without a value; `thrown` is one whose promise rejected: reading it throws
  (async.error.boundary). (sec-async-template-instantiation) -/
inductive DTok (V : Type) where
  | openE | closeE
  | tag (v : V)
  | val (p : Path V) (v : V)
  | thrown (p : Path V) (e : V)
  | hole (p : Path V)
  | aw (p : Path V) (t : AwTok V)
  | snippet (u : Path V)
  | count (n : Nat)
  deriving DecidableEq, Repr

/-- What an async expression shows for its outcome. (async.expr.value) -/
def valTok (p : Path V) : Option (Out V) → DTok V
  | none => .hole p
  | some (.ok v) => .val p v
  | some (.err e) => .thrown p e

/-- The DOM of a template for the signal values `σ`, the outcomes `out` of the runs, the branches `aw` that the await blocks
  show, the boundaries `rev` that show their content and the counts of `$effect.pending()` of the boundaries `n` (sec-async-template-instantiation,
  sec-createboundarycontent). -/
def render (A : App V) (σ : Sig → V) (out : Path V → Option (Out V)) (aw : Path V → AwTok V) (rev : Path V → Bool) (n : Path V → Nat) :
    T V → Ctx V → List (DTok V)
  | .nil, _ => []
  | .seq a b, c => render A σ out aw rev n a (c.push .l) ++ render A σ out aw rev n b (c.push .r)
  | .el t, c => .openE :: render A σ out aw rev n t (c.push .inn) ++ [.closeE]
  | .tag p, c => [.tag (p.eval (env σ c.loc))]
  | .aexp _ _ _, c => [valTok c.path (out c.path)]
  | .ifb p t e, c =>
    if A.truthy (p.eval (env σ c.loc)) then render A σ out aw rev n t (c.push .tt) else render A σ out aw rev n e (c.push .ff)
  | .each p k t e, c =>
    match A.items (p.eval (env σ c.loc)) with
    | [] => render A σ out aw rev n e (c.push .els)
    | v :: vs => (v :: vs).zipIdx.flatMap (fun x => render A σ out aw rev n t (c.item k x.1 x.2))
  | .awb _ _ _, c => [.aw c.path (aw c.path)]
  | .bnd s t, c => if s && !rev c.path then [.snippet c.path] else render A σ out aw rev n t (c.bnd s)
  | .eff _ _, _ => []
  | .cnt, c => [.count (n c.nb)]

/-- The outcome of the run at a place of the real world. (sec-settlerun) -/
def outAt (st : St V) (p : Path V) : Option (Out V) := (look st.recs p).bind (·.out)

/-- The branch that the await block at a place shows: that of its latest evaluation (await.latest). -/
def awShown (st : St V) (p : Path V) : AwTok V := awTok ((look st.aw p).bind (·.out))

/-- The DOM (async.initial.root-waits): nothing until the root shows, then the template for the committed values. The
  branches `aw` of the await blocks and the counts `n` of `$effect.pending()` are parameters, because they do not wait
  for batches (await.pending, async.effect-pending.count). -/
def domWith (A : App V) (st : St V) (aw : Path V → AwTok V) (n : Path V → Nat) : Option (List (DTok V)) :=
  if [] ∈ st.rev then some (render A (world A st) (outAt st) aw (fun u => decide (u ∈ st.rev)) n A.tmpl Ctx.root) else none

/-- The pending runs of async expressions whose nearest boundary is `B` (async.effect-pending.count); the runs of the
  operands of await blocks are not counted (async.expr.await-block). -/
def counted (st : St V) (B : Path V) : List (Run V) :=
  ((st.bs.map (·.runs)).flatten ++ st.recs).filter
    (fun r => r.inst.kind == .expr && r.out.isNone && decide (r.inst.nb = B))

/-- `$effect.pending()` read in the boundary `B` (async.effect-pending.count). -/
def pendingIn (st : St V) (B : Path V) : Nat := (counted st B).length

/-- The DOM (sec-async-initial, sec-createawaitblock, async.effect-pending.count). -/
def dom (A : App V) (st : St V) : Option (List (DTok V)) := domWith A st (awShown st) (pendingIn st)

/-! ## The server -/

/-- The part of a template that the server evaluates: not the content of a boundary with a `pending` snippet, which is
  rendered instead (async.ssr.pending). -/
def srvT : T V → T V
  | .seq a b => .seq (srvT a) (srvT b)
  | .el t => .el (srvT t)
  | .ifb p t e => .ifb p (srvT t) (srvT e)
  | .each p k t e => .each p k (srvT t) (srvT e)
  | .bnd s t => .bnd s (if s then .nil else srvT t)
  | t => t

/-- A server render: the runs that it has started, all at once (async.ssr.concurrent). -/
def srvInit (A : App V) : List (Run V) :=
  ((walk A (sg A []) (srvT A.tmpl) Ctx.root).filter Inst.isAsync).map (mkRun (sg A []) 0 0)

/-- The states of a server render: promises settle in any order (async.ssr.await-render). -/
inductive SReach (A : App V) : List (Run V) → Prop where
  | init : SReach A (srvInit A)
  | settle {rs : List (Run V)} (x : RId V) (o : Out V) : SReach A rs → SReach A (rs.map (setOut x o))

/-- The body: nothing while an async expression is pending (async.ssr.await-render); the operand of an await block is
  not waited for, and the block is rendered as for any thenable: its pending branch (await.server.pending). -/
def srvBody (A : App V) (rs : List (Run V)) : Option (List (DTok V)) :=
  if rs.all (fun r => !(r.inst.kind == .expr) || r.out.isSome) then
    some (render A (sg A [])
      (fun p => (look rs p).bind (·.out)) (fun _ => .pending) (fun _ => false) (fun _ => 0)
      A.tmpl Ctx.root)
  else none

end

end SvelteAsync.Full.Pkg08Async07
