/-
  Annex D.9 (SvelteAsync), work package 08-async-12: async expressions at every position of a template
  (async.suspending.positions).

  The machine of package 08-async-07 has templates whose blocks are created and destroyed, but whose conditions,
  collections, keys, tags, props and arguments are synchronous: only expression tags and the operands of await
  blocks are async. Here every expression of a template can be an async expression: expression tags, `{@html}`,
  the attributes, spreads, `class:` and `style:` directives of an element (of `svelte:window`, `svelte:document`,
  `svelte:body`, `svelte:boundary` and `svelte:element` too), the tag of `svelte:element`, the conditions of
  `{#if}` and `{:else if}`, collections, keys, the operands of await blocks, props, arguments of `{@render}` and
  the initializers of `{@const}`. So which content exists is a function of the signals and of the outcomes of the
  async expressions that the blocks read (`walk`).

  An async expression is a whole program (`Prg`): it reads, awaits an operand, continues with the outcome, reads
  again and so on (async.expr.context-restored), and it may contain any number of awaits.

  A table is the list of the runs of the async expressions that exist for some values of the signals. The real world
  has one, and so has every open batch, for its view (sec-async-batch-view). A table is always computed from the
  template (`table`), from the outside in; runs are taken over from the tables that the view includes while the values
  that they read are those of the view, and are started otherwise.

  Reused from the other models: writes and their order (`W`, `srcVal`, `dedup`) and the synchronous reactivity
  (`SvelteReactivity.trueVal`).

  Simplifications (sec-annex-d-async): no forks, `$state.eager`, abort signals, effects or transitions; components and
  snippets are expanded at their use (their content is a parameter of the template); a rejection shows as `thrown`
  at the position of the expression, and what a boundary does with it is the subject of `Row08Fail.lean`; the
  expressions of synchronous positions do not throw.
-/
import SvelteAsync.FullBasic

namespace SvelteAsync.Pkg08Async12

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (W srcVal dedup)

/-- The outcome of a promise (sec-settlerun). -/
inductive Out (V : Type) where
  | ok (v : V)
  | err (e : V)
  deriving DecidableEq, Repr

/-- What reading something gives: nothing yet (an async `{@const}` whose run is pending), a value, or the reason with
  which its promise rejected, which the read throws (sec-settlerun, step 3). -/
abbrev Ent (V : Type) := Option (Out V)

/-- What an expression reads (sec-async-dependency-tracking): a signal, or a local of the template, the innermost one
  being `0`: an item of an `{#each}` block, the value of a then or catch branch, a `{@const}`, a prop of a component or
  a parameter of a snippet. -/
inductive Rd where
  | sig (s : Sig)
  | loc (n : Nat)
  deriving DecidableEq, Repr

/-- The body of an async expression (sec-createasyncexpression): it reads, awaits operands and continues with what it
  gets; the continuations are arbitrary functions (sec-annex-d-core-javascript). -/
inductive Prg (V : Type) where
  | pure (v : V)
  | throw (e : V)
  | read (k : Rd) (c : V → Prg V)
  | awt (v : V) (c : V → Prg V)

/-- A synchronous expression. (sec-async-dependency-tracking) -/
inductive SPrg (V : Type) where
  | pure (v : V)
  | read (k : Rd) (c : V → SPrg V)

/-- The position of an expression in a template (sec-async-suspending-positions). An attribute, a `style:` directive
  and a prop can have several expressions, `part` counts them; `this` is the tag of `svelte:element`; `arg n` is the
  argument `n` of a `{@render}` tag, from 0 on. -/
inductive Pos where
  | text | html
  | attr (name : String) (part : Nat) | spread | cls (name : String) | sty (name : String) (part : Nat)
  | this
  | ifTest | each | key | await
  | arg (n : Nat)
  | const
  | unit
  deriving DecidableEq, Repr

/-- An expression of a template: synchronous, or an async expression (sec-async-expressions) with the locals that it
  uses, for which it waits before it starts (`uses`; only an async `{@const}` can make it wait). -/
inductive Ex (V : Type) where
  | sync (p : SPrg V)
  | asy (uses : List Nat) (p : Prg V)

/-- A template (sec-async-template-instantiation):
  * `text e`: `{e}`; `html e`: `{@html e}`;
  * `el k ats t`: an element `k` with the expressions `ats` of its start tag and the content `t`; `svelte:head`,
    `svelte:window`, `svelte:document` and `svelte:body` too;
  * `dyn e ats t`: `<svelte:element this={e} ...>`;
  * `ifb e t f`: `{#if e}t{:else}f{/if}`, where `f` is an `ifb` for `{:else if}`;
  * `each e k t f`: `{#each e as item}t{:else}f{/each}`, keyed by the item if `k`; `keyb e t`: `{#key e}t{/key}`;
  * `awb us p t0 t1 t2`: `{#await p}t0{:then v}t1{:catch e}t2{/await}` (sec-async-await-block);
  * `gate es t`: a component with the props `es` and the content `t`, or a `{@render}` tag with the
    arguments `es` and the body `t` of the snippet; the values of `es` are the innermost locals of `t`;
  * `konst e t`: `{@const x = e}` followed by `t`, which can read `x`;
  * `bnd s ats t`: a `svelte:boundary` with the attributes `ats`, and with a `pending` snippet if `s`;
  * `nil` and `seq`: nothing, and two parts one after the other. -/
inductive T (V : Type) where
  | nil
  | seq (a b : T V)
  | text (e : Ex V)
  | html (e : Ex V)
  | el (k : String) (ats : List (Pos × Ex V)) (t : T V)
  | dyn (e : Ex V) (ats : List (Pos × Ex V)) (t : T V)
  | ifb (e : Ex V) (t f : T V)
  | each (e : Ex V) (keyed : Bool) (t f : T V)
  | keyb (e : Ex V) (t : T V)
  | awb (us : List Nat) (p : Prg V) (t0 t1 t2 : T V)
  | gate (es : List (Pos × Ex V)) (t : T V)
  | konst (e : Ex V) (t : T V)
  | bnd (snip : Bool) (ats : List (Pos × Ex V)) (t : T V)

/-- A step on the way from the root of a template to a part of it: the `n`-th expression of a node (`at`), the
  boundary itself (`unit`), its content (`inn`), a branch, an item of an `{#each}` block (an item of a keyed one is
  named by its value and the number of equal items before it), the value of a `{#key}` block or the tag of a
  `svelte:element`: another value is other content (sec-async-template-instantiation). -/
inductive Step (V : Type) where
  | at (n : Nat)
  | unit | l | r | inn | tt | ff | els | aw0 | aw1 | aw2
  | item (v : V) (k : Nat)
  | idx (n : Nat)
  | key (v : V)
  deriving DecidableEq, Repr

/-- The place of an instance, innermost step first; `[]` is the root boundary (sec-addpendingwork, step 2). -/
abbrev Path (V : Type) := List (Step V)

/-- What an instance is: an async expression, the operand of an await block, or a boundary with a `pending` snippet.
  (sec-async-template-instantiation) -/
inductive Kind where
  | expr | op | unit
  deriving DecidableEq, Repr

/-- An instance of the content that the blocks select: its place, its position in the source, what it is, its
  expression, the places of the enclosing boundaries with a `pending` snippet (innermost first, the root last,
  sec-addpendingwork step 4), and the locals that it can read. -/
structure Inst (V : Type) where
  path : Path V
  pos : Pos
  kind : Kind
  uses : List Nat
  p : Prg V
  units : List (Path V)
  loc : List (Ent V)

/-- The surroundings of a part of the template. (sec-async-template-instantiation) -/
structure Ctx (V : Type) where
  path : Path V
  units : List (Path V)
  loc : List (Ent V)

/-- A component: its deriveds and the initial values of its sources; what JavaScript does with the value of a
  condition or a tag (`truthy`) and of a collection (`items`); which operands of `await` are not thenables (`imm`):
  parameters (sec-annex-d-core-javascript); and its template. -/
structure App (V : Type) where
  g : Graph V
  init : Nat → V
  truthy : V → Bool
  items : V → List V
  imm : V → Bool
  tmpl : T V

variable {V : Type}

/-! ## The evaluation of expressions -/

/-- What an evaluation has found: it read `k` and got `e`, or it looked whether the local `u` has a value
  (sec-async-dependency-tracking). -/
inductive Dep (V : Type) where
  | val (k : Rd) (e : Ent V)
  | rdy (u : Nat) (b : Bool)
  deriving DecidableEq, Repr

/-- The state of an evaluation: its promise has settled, it awaits an operand, or it needs a local that has no value
  yet. (sec-async-terms) -/
inductive PSt (V : Type) where
  | done (o : Out V)
  | wait (v : V)
  | stuck
  deriving DecidableEq, Repr

/-- What a read of the value of an evaluation gives. (sec-settlerun, steps 3 and 4) -/
def PSt.ent : PSt V → Ent V
  | .done o => some o
  | _ => none

/-- Whether the promise of the evaluation has settled. (sec-settlerun) -/
def PSt.isDone (s : PSt V) : Bool := s.ent.isSome

/-- What an evaluation did so far: what it read, the operands that it awaited, and its state.
  (sec-createasyncexpression, step 2.b) -/
structure Res (V : Type) where
  deps : List (Dep V)
  ops : List V
  st : PSt V

/-- The evaluation of an async expression that has received the outcomes `ans` of the operands that it awaited
  (sec-createasyncexpression, async.expr.context-restored): reads give what `o` says, before and after an `await`; an
  `await` of an operand that is not a thenable (`imm`) gives the operand; one of a thenable gives its outcome, once
  there is one, and a rejection is thrown. -/
def go (imm : V → Bool) (o : Rd → Ent V) : Prg V → List (Out V) → Res V
  | .pure v, _ => ⟨[], [], .done (.ok v)⟩
  | .throw e, _ => ⟨[], [], .done (.err e)⟩
  | .read k c, ans =>
    match o k with
    | none => ⟨[.val k none], [], .stuck⟩
    | some (.err e) => ⟨[.val k (some (.err e))], [], .done (.err e)⟩
    | some (.ok v) =>
      let r := go imm o (c v) ans
      { r with deps := .val k (some (.ok v)) :: r.deps }
  | .awt v c, ans =>
    if imm v then go imm o (c v) ans
    else match ans with
      | [] => ⟨[], [v], .wait v⟩
      | .err e :: _ => ⟨[], [v], .done (.err e)⟩
      | .ok w :: as =>
        let r := go imm o (c w) as
        { r with ops := v :: r.ops }

/-- An evaluation starts once every local that the expression uses has a value. (sec-createasyncexpression) -/
def eval (imm : V → Bool) (o : Rd → Ent V) (uses : List Nat) (p : Prg V) (ans : List (Out V)) : Res V :=
  let ds := uses.map (fun u => Dep.rdy u (o (.loc u)).isSome)
  if uses.all (fun u => (o (.loc u)).isSome) then
    let r := go imm o p ans
    { r with deps := ds ++ r.deps }
  else ⟨ds, [], .stuck⟩

/-- The value of a synchronous expression: none while it needs a local that has no value yet, and the reason if it
  reads one whose promise rejected. (sec-async-template-instantiation) -/
def evalS (o : Rd → Ent V) : SPrg V → Ent V
  | .pure v => some (.ok v)
  | .read k c => match o k with
    | some (.ok v) => evalS o (c v)
    | e => e

/-! ## The content that the blocks select -/

/-- The surroundings one step further in. (sec-async-template-instantiation) -/
def Ctx.push (c : Ctx V) (s : Step V) : Ctx V := { c with path := s :: c.path }

/-- The surroundings one step further in, with the locals `es`. (sec-async-template-instantiation) -/
def Ctx.bind (c : Ctx V) (s : Step V) (es : List (Ent V)) : Ctx V := { c with path := s :: c.path, loc := es ++ c.loc }

/-- The surroundings of the content of a boundary (sec-addpendingwork, step 4). -/
def Ctx.bnd (c : Ctx V) (snip : Bool) : Ctx V :=
  { c with path := .inn :: c.path, units := if snip then (.unit :: c.path) :: c.units else c.units }

/-- An instance in the surroundings `c`. (sec-async-template-instantiation) -/
def Ctx.inst (c : Ctx V) (n : Nat) (pos : Pos) (k : Kind) (us : List Nat) (p : Prg V) : Inst V :=
  { path := .at n :: c.path, pos := pos, kind := k, uses := us, p := p, units := c.units, loc := c.loc }

/-- The instance of a boundary with a `pending` snippet. (sec-async-pending-snippet) -/
def Ctx.unitInst [Inhabited V] (c : Ctx V) : Inst V :=
  { path := .unit :: c.path, pos := .unit, kind := .unit, uses := [], p := .pure default, units := c.units, loc := [] }

/-- The surroundings of the template of the component: the root boundary. (async.effect-pending.root) -/
def Ctx.root : Ctx V := { path := [], units := [[]], loc := [] }

/-- The items of a collection, each with its index and the number of equal items before it. (sec-each-block) -/
def occs [DecidableEq V] (l : List V) : List (V × Nat × Nat) :=
  l.zipIdx.map (fun x => (x.1, x.2, (l.take x.2).count x.1))

/-- The step to the content for an item. (sec-each-block) -/
def itemStep (keyed : Bool) (x : V × Nat × Nat) : Step V := if keyed then .item x.1 x.2.2 else .idx x.2.1

/-- The values, if all are there and none is a reason. (sec-async-template-instantiation) -/
def allOk : List (Ent V) → Option (List V)
  | [] => some []
  | some (.ok v) :: es => (allOk es).map (v :: ·)
  | _ => none

/-- The first reason. (async.error.boundary) -/
def firstErr : List (Ent V) → Option V
  | [] => none
  | some (.err e) :: _ => some e
  | _ :: es => firstErr es

section
variable [Inhabited V]

/-- What reads give for the signal values `σ` and the locals `loc`. (sec-async-dependency-tracking) -/
def env (σ : Sig → V) (loc : List (Ent V)) : Rd → Ent V
  | .sig s => some (.ok (σ s))
  | .loc n => (loc[n]?).getD (some (.ok default))

/-- The instance of the `n`-th expression of a node, if it is async. (sec-createasyncexpression) -/
def insE (c : Ctx V) (n : Nat) (pos : Pos) : Ex V → List (Inst V)
  | .sync _ => []
  | .asy us p => [c.inst n pos .expr us p]

/-- What a read of the value of the `n`-th expression of a node gives; `ch` gives the states of the evaluations.
  (sec-async-template-instantiation) -/
def entE (σ : Sig → V) (ch : Inst V → PSt V) (c : Ctx V) (n : Nat) (pos : Pos) : Ex V → Ent V
  | .sync p => evalS (env σ c.loc) p
  | .asy us p => (ch (c.inst n pos .expr us p)).ent

/-- The instances of the expressions of a node, from the `n`-th on: all are evaluated at the same time
  (async.expr.concurrent). -/
def insL (c : Ctx V) : Nat → List (Pos × Ex V) → List (Inst V)
  | _, [] => []
  | n, x :: xs => insE c n x.1 x.2 ++ insL c (n + 1) xs

/-- The values of the expressions of a node, from the `n`-th on. (sec-async-template-instantiation) -/
def entL (σ : Sig → V) (ch : Inst V → PSt V) (c : Ctx V) : Nat → List (Pos × Ex V) → List (Ent V)
  | _, [] => []
  | n, x :: xs => entE σ ch c n x.1 x.2 :: entL σ ch c (n + 1) xs

variable [DecidableEq V]

/-- The instances of the content that a template selects for the signal values `σ` and the states `ch` of the
  evaluations (sec-async-template-instantiation, async.expr.untaken-branch). The content of a block, of a component, of a
  snippet or of a `svelte:element` exists only once every expression of the node has a value; the content of an element
  does not wait for its attributes, and what follows a `{@const}` does not wait for it unless it uses it. -/
def walk (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) : T V → Ctx V → List (Inst V)
  | .nil, _ => []
  | .seq a b, c => walk A σ ch a (c.push .l) ++ walk A σ ch b (c.push .r)
  | .text e, c => insE c 0 .text e
  | .html e, c => insE c 0 .html e
  | .el _ ats t, c => insL c 0 ats ++ walk A σ ch t (c.push .inn)
  | .dyn e ats t, c => insE c 0 .this e ++
    match entE σ ch c 0 .this e with
    | some (.ok v) =>
      if A.truthy v then insL (c.push (.key v)) 0 ats ++ walk A σ ch t ((c.push (.key v)).push .inn) else []
    | _ => []
  | .ifb e t f, c => insE c 0 .ifTest e ++
    match entE σ ch c 0 .ifTest e with
    | some (.ok v) => if A.truthy v then walk A σ ch t (c.push .tt) else walk A σ ch f (c.push .ff)
    | _ => []
  | .each e k t f, c => insE c 0 .each e ++
    match entE σ ch c 0 .each e with
    | some (.ok v) =>
      match A.items v with
      | [] => walk A σ ch f (c.push .els)
      | x :: xs => (occs (x :: xs)).flatMap (fun y => walk A σ ch t (c.bind (itemStep k y) [some (.ok y.1)]))
    | _ => []
  | .keyb e t, c => insE c 0 .key e ++
    match entE σ ch c 0 .key e with
    | some (.ok v) => walk A σ ch t (c.push (.key v))
    | _ => []
  | .awb us p t0 t1 t2, c => c.inst 0 .await .op us p ::
    match ch (c.inst 0 .await .op us p) with
    | .wait _ => walk A σ ch t0 (c.push .aw0)
    | .done (.ok v) => walk A σ ch t1 (c.bind .aw1 [some (.ok v)])
    | .done (.err e) => walk A σ ch t2 (c.bind .aw2 [some (.ok e)])
    | .stuck => []
  | .gate es t, c => insL c 0 es ++
    match allOk (entL σ ch c 0 es) with
    | some vs => walk A σ ch t (c.bind .inn (vs.map (fun v => some (.ok v))))
    | none => []
  | .konst e t, c => insE c 0 .const e ++ walk A σ ch t (c.bind .inn [entE σ ch c 0 .const e])
  | .bnd s ats t, c => insL c 0 ats ++ (if s then [c.unitInst] else []) ++ walk A σ ch t (c.bnd s)

/-! ## Runs and tables -/

/-- The identity of a run: the number of the validation that started it, and the place of its expression.
  (sec-async-terms) -/
structure RId (V : Type) where
  seq : Nat
  path : Path V
  deriving DecidableEq, Repr

/-- A run (sec-async-terms): its identity, the batch that started it (`0`: the mount), its expression, the outcomes of
  the operands that it awaited so far, and the signal values of the world that has it. -/
structure Run (V : Type) where
  rid : RId V
  bid : Nat
  inst : Inst V
  ans : List (Out V)
  view : Sig → V

/-- What the run did so far (sec-createasyncexpression, step 2.b): the evaluation of its expression with the signal
  values of its world. -/
def Run.res (A : App V) (r : Run V) : Res V := eval A.imm (env r.view r.inst.loc) r.inst.uses r.inst.p r.ans

/-- Whether an evaluation found what `o` says. (sec-async-batch-view: validation) -/
def okD (o : Rd → Ent V) (ds : List (Dep V)) : Bool :=
  ds.all (fun d => match d with
    | .val k e => decide (o k = e)
    | .rdy u b => (o (.loc u)).isSome == b)

/-- Whether everything that `r` has read is the same for the instance `i` and the signal values `σ`.
  (sec-async-batch-view: validation) -/
def okR (A : App V) (σ : Sig → V) (i : Inst V) (r : Run V) : Bool := okD (env σ i.loc) (r.res A).deps

/-- The run at the place `p`. (sec-createasyncexpression) -/
def look (rs : List (Run V)) (p : Path V) : Option (Run V) := rs.find? (fun r => decide (r.inst.path = p))

/-- The run `r`, taken over for the instance `i` in the world with the signal values `σ`. (sec-async-batch-view) -/
def take (σ : Sig → V) (i : Inst V) (r : Run V) : Run V := { r with inst := i, view := σ }

/-- A new run of the instance `i` (sec-createasyncexpression, step 2.d). -/
def fresh (σ : Sig → V) (seq bid : Nat) (i : Inst V) : Run V := ⟨⟨seq, i.path⟩, bid, i, [], σ⟩

/-- The run of `i` in a world with the signal values `σ` (sec-async-batch-view: validation, sec-createasyncexpression).
  `base` are the runs of the worlds that its view includes, `own` those that it had; `useBase` and `useOwn` say which of
  them can be used at all. A run of `base` that read the values of the view is used; otherwise its own run, if it did
  and is not an outdated copy of one of `base`. In every other case a new run starts. -/
def pick (A : App V) (σ : Sig → V) (useOwn useBase : Run V → Bool) (own base : List (Run V)) (seq bid : Nat)
    (i : Inst V) : Run V :=
  match base.find? (fun r => decide (r.inst.path = i.path) && (okR A σ i r && useBase r)) with
  | some b => take σ i b
  | none =>
    match look own i.path with
    | some o =>
      if okR A σ i o && useOwn o && !base.any (fun r => decide (r.rid = o.rid) && useBase r) then take σ i o
      else fresh σ seq bid i
    | none => fresh σ seq bid i

/-- Whether an instance is evaluated: it is not a boundary. (sec-createasyncexpression) -/
def Inst.isAsync (i : Inst V) : Bool := i.kind != .unit

/-- The states of the evaluations according to a table; an expression without a run has no value. (sec-async-terms) -/
def states (A : App V) (rs : List (Run V)) (i : Inst V) : PSt V :=
  match look rs i.path with
  | some r => (r.res A).st
  | none => .stuck

/-- The instances of the component for the signal values `σ` and the states `ch`. (sec-async-template-instantiation) -/
def insts (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) : List (Inst V) := walk A σ ch A.tmpl Ctx.root

/-- The table of a world (sec-async-batch-view): the template is walked from the outside in, and every async expression
  in the content that is found gets its run; the values of the runs decide what the content is. -/
def table (A : App V) (σ : Sig → V) (f : Inst V → Run V) : List (Run V) :=
  ((insts A σ (fun i => ((f i).res A).st)).filter Inst.isAsync).map f

/-! ## The machine -/

/-- An open batch: its id, the ids of the batches merged into it, its writes and its table (sec-async-commit). -/
structure Batch (V : Type) where
  id : Nat
  ids : List Nat
  ws : List (W V)
  runs : List (Run V)

/-- An event of the log: a run awaits an operand (`call`: the run, as it was then, and the operand); the promise of the
  operand settles; a batch is committed; a boundary shows its content. (sec-createasyncexpression, sec-settlerun,
  sec-commitbatch, sec-createboundarycontent) -/
inductive Ev (V : Type) where
  | call (r : Run V) (v : V)
  | settle (x : RId V × Nat) (o : Out V)
  | commit (ids : List Nat)
  | reveal (u : Path V)

/-- The state: the committed writes, the table of the real world, the evaluations of the operands of await blocks
  since a batch is open (async.expr.await-block-latest), the boundaries that show their content (`[]`: the root), the open
  batches in the order of their creation, the promises that have settled, the log, the number of the next validation,
  and a lower bound for the id of the next batch. (sec-async-commit) -/
structure St (V : Type) where
  done : List (W V)
  recs : List (Run V)
  aw : List (Run V)
  rev : List (Path V)
  bs : List (Batch V)
  gone : List (RId V × Nat)
  log : List (Ev V)
  nseq : Nat
  clock : Nat

/-- An input: an update that writes sources (one batch, created at time `t`), or the settlement of the promise that
  a run awaits: the run and the number of the operand (sec-settlerun). -/
inductive Event (V : Type) where
  | update (t : Nat) (ws : List (Nat × V))
  | settle (x : RId V × Nat) (o : Out V)

/-- The id and the writes of a batch, all that views depend on. (sec-async-batch-view) -/
def Batch.key (b : Batch V) : Nat × List (W V) := (b.id, b.ws)

/-- Whether an earlier batch `a` overlaps `b`, so that the view of `b` includes it (sec-async-batch-view). -/
def incl (b a : Nat × List (W V)) : Bool :=
  decide (a.1 < b.1) && b.2.any (fun w => a.2.any (fun w' => decide (w'.src = w.src)))

/-- The signal values for a list of writes. (sec-async-commit) -/
def sg (A : App V) (ws : List (W V)) : Sig → V := trueVal A.g ⟨srcVal A.init ws, fun _ => 0⟩

/-- The signal values of the real world. (sec-async-commit) -/
def world (A : App V) (st : St V) : Sig → V := sg A st.done

/-- The signal values in the view of a batch: its writes and those of the batches included in its view, over the
  committed ones (sec-async-batch-view). -/
def viewK (A : App V) (done : List (W V)) (ks : List (Nat × List (W V))) (b : Nat × List (W V)) : Sig → V :=
  sg A (b.2 ++ ((ks.filter (incl b)).map (·.2)).flatten ++ done)

/-- The view of the batch `b` (async.batch.view). -/
def view (A : App V) (st : St V) (b : Batch V) : Sig → V := viewK A st.done (st.bs.map Batch.key) b.key

/-- The runs that the view of `b` includes: those of the included batches, the latest first, then those of the real
  world. (sec-async-batch-view) -/
def baseOf (recs : List (Run V)) (acc : List (Batch V)) (b : Batch V) : List (Run V) :=
  ((acc.filter (fun a => incl b.key a.key)).reverse.map (·.runs)).flatten ++ recs

/-- What a run awaits: the run and the number of the operand. (sec-async-terms) -/
def Run.cid (r : Run V) : RId V × Nat := (r.rid, r.ans.length)

/-- Whether the run awaits its operand `x`. (sec-settlerun) -/
def waits (A : App V) (x : RId V × Nat) (r : Run V) : Bool :=
  decide (r.cid = x) && (match (r.res A).st with | .wait _ => true | _ => false)

/-- Whether the run awaits a promise that has settled: the operand of an await block in the real world, while the batch
  that makes the content for the outcome is open (see `record`). (sec-async-await-block) -/
def late (A : App V) (gone : List (RId V × Nat)) (r : Run V) : Bool := waits A r.cid r && decide (r.cid ∈ gone)

/-- Whether the batch was made for the outcome of the operand of an await block: it has no writes.
  (sec-async-await-block) -/
def Batch.inner (b : Batch V) : Bool := b.ws.isEmpty

/-- Which of its own runs a batch can use: those that it started and, if it was made for the outcome of an await block,
  the others that it has; not those that the real world has not brought up to date. (sec-async-batch-view) -/
def useOwn (A : App V) (gone : List (RId V × Nat)) (b : Batch V) (r : Run V) : Bool :=
  !late A gone r && (decide (r.bid ∈ b.ids) || b.inner)

/-- Which runs of the worlds that its view includes a batch can use. (sec-async-batch-view) -/
def useBase (A : App V) (gone : List (RId V × Nat)) (b : Batch V) (r : Run V) : Bool := !(b.inner && late A gone r)

/-- The table of `b` in its view, validated again (sec-commitbatch, steps 1 and 9). -/
def valB (A : App V) (st : St V) (seq : Nat) (acc : List (Batch V)) (b : Batch V) : List (Run V) :=
  table A (view A st b)
    (pick A (view A st b) (useOwn A st.gone b) (useBase A st.gone b) b.runs (baseOf st.recs acc b) seq b.id)

/-- Validate the batches in their order; `acc` are those that are validated already. (sec-async-batch-view) -/
def valL (A : App V) (st : St V) : Nat → List (Batch V) → List (Batch V) → List (Batch V)
  | _, acc, [] => acc
  | seq, acc, b :: bs => valL A st (seq + 1) (acc ++ [{ b with runs := valB A st seq acc b }]) bs

/-- Whether the call `x` with the operand `v` is in the log. (sec-createasyncexpression) -/
def called (log : List (Ev V)) (x : RId V × Nat) (v : V) : Bool :=
  log.any (fun e => match e with | .call r w => decide (r.cid = x ∧ w = v) | _ => false)

/-- Log the operand that the run `r` awaits, if the call is not in the log yet. (sec-createasyncexpression) -/
def logCall (A : App V) (r : Run V) (log : List (Ev V)) : List (Ev V) :=
  match (r.res A).st with
  | .wait v => if called log r.cid v then log else log ++ [.call r v]
  | _ => log

/-- Log the operands that the runs `rs` await. (sec-createasyncexpression) -/
def logCalls (A : App V) : List (Run V) → List (Ev V) → List (Ev V)
  | [], log => log
  | r :: rs, log => logCalls A rs (logCall A r log)

/-- Whether a run is that of the operand of an await block. (async.expr.await-block) -/
def isOp (r : Run V) : Bool := r.inst.kind == .op

/-- The runs of all worlds. (sec-async-batch-view) -/
def held (st : St V) : List (Run V) := st.recs ++ (st.bs.map (·.runs)).flatten

/-- Validate the real world: content that waits for a boundary grows when a run settles (sec-createboundarycontent).
  (sec-async-batch-view) -/
def valW (A : App V) (st : St V) : St V :=
  let rs := table A (world A st) (pick A (world A st) (fun _ => true) (fun _ => true) st.recs [] st.nseq 0)
  { st with recs := rs, nseq := st.nseq + 1, log := logCalls A rs st.log,
            aw := rs.filter (fun r => isOp r && decide (r.rid.seq = st.nseq)) ++ st.aw }

/-- Validate every open batch in its view (sec-commitbatch, steps 1 and 9.b). -/
def validate (A : App V) (st : St V) : St V :=
  let bs := valL A st st.nseq [] st.bs
  let rs := (bs.map (·.runs)).flatten
  { st with bs := bs, nseq := st.nseq + st.bs.length, log := logCalls A rs st.log,
            aw := rs.filter (fun r => isOp r && decide (st.nseq ≤ r.rid.seq)) ++ st.aw }

/-- Whether an instance is in content that shows if the boundaries `rev` show their content.
  (sec-createboundarycontent) -/
def Inst.vis (rev : List (Path V)) (i : Inst V) : Bool := i.units.all (fun u => decide (u ∈ rev))

/-- Whether the run holds up a batch: it is the run of an async expression in content that shows, and it has no
  outcome. The operand of an await block never does (async.expr.await-block, sec-addpendingwork). -/
def blocks (A : App V) (rev : List (Path V)) (r : Run V) : Bool :=
  r.inst.kind == .expr && r.inst.vis rev && !(r.res A).st.isDone

/-- Whether a batch has no blocking pending work left (sec-commitbatch, step 4). -/
def ready (A : App V) (rev : List (Path V)) (b : Batch V) : Bool := b.runs.all (fun r => !blocks A rev r)

/-- The boundary that `mount` creates, as an instance (sec-async-initial). -/
def rootUnit : Inst V := { path := [], pos := .unit, kind := .unit, uses := [], p := .pure default, units := [], loc := [] }

/-- Whether the boundary `u` shows its content now: it does not yet, the content around it does, and nothing that would
  show with it is pending (sec-createboundarycontent, step 5, async.pending.nearest). -/
def shows (A : App V) (recs : List (Run V)) (rev : List (Path V)) (u : Inst V) : Bool :=
  !decide (u.path ∈ rev) && u.vis rev && recs.all (fun r => !blocks A (rev ++ [u.path]) r)

/-- Show the content of the boundaries `us` that are ready, the outer ones first (sec-createboundarycontent). -/
def revealL (A : App V) (recs : List (Run V)) : List (Inst V) → List (Path V) → List (Path V)
  | [], rev => rev
  | u :: us, rev => revealL A recs us (if shows A recs rev u then rev ++ [u.path] else rev)

/-- The boundaries with a `pending` snippet in the real world. (sec-createboundarycontent) -/
def units (A : App V) (σ : Sig → V) (rs : List (Run V)) : List (Inst V) :=
  (insts A σ (states A rs)).filter (fun i => i.kind == .unit)

/-- The boundaries whose work is done show their content (sec-createboundarycontent, step 5). -/
def reveal (A : App V) (st : St V) : St V :=
  let rev := revealL A st.recs (rootUnit :: units A (world A st) st.recs) st.rev
  { st with rev := rev, log := st.log ++ (rev.drop st.rev.length).map .reveal }

/-- MergeBatch(c, a) (sec-mergebatch). -/
def mergeB (st : St V) (a c : Batch V) : St V :=
  let m := { a with ids := a.ids ++ c.ids, ws := c.ws ++ a.ws, runs := c.runs ++ a.runs }
  { st with bs := (st.bs.filter (fun x => decide (x.id ≠ c.id))).map (fun x => if x.id = a.id then m else x) }

/-- CommitBatch, steps 6 and 7 (sec-commitbatch): the writes and the table of `c` become those of the real world. A
  boundary that the new content does not have is destroyed. -/
def commitB (A : App V) (st : St V) (c : Batch V) : St V :=
  let σ := sg A (c.ws ++ st.done)
  { st with done := c.ws ++ st.done, recs := c.runs,
            rev := st.rev.filter (fun u => decide (u = []) || (units A σ c.runs).any (fun i => decide (i.path = u))),
            bs := st.bs.filter (fun x => decide (x.id ≠ c.id)), log := st.log ++ [.commit c.ids] }

/-- The latest batch included in the view of `c` (sec-commitbatch, step 5.a). -/
def nearest (bs : List (Batch V)) (c : Batch V) : Option (Batch V) := (bs.filter (fun a => incl c.key a.key)).getLast?

/-- One step of settlement (sec-commitbatch): a batch without blocking pending work is merged into the latest batch
  that its view includes (step 5) or committed (steps 6 to 8), and every batch is validated in its new view (step 9). -/
def advance (A : App V) (st : St V) : Option (St V) :=
  match st.bs.find? (ready A st.rev) with
  | some c =>
    match nearest st.bs c with
    | some a => some (validate A (mergeB st a c))
    | none => some (validate A (reveal A (commitB A st c)))
  | none => none

/-- Settlement with fuel (sec-settlerun, step 5). -/
def stab (A : App V) : Nat → St V → St V
  | 0, st => st
  | n + 1, st =>
    match advance A st with
    | none => st
    | some st' => stab A n st'

/-- The version of `r` in the worlds, if one still has it: its signal values may be other ones. (sec-async-await-block) -/
def sync (st : St V) (r : Run V) : Run V :=
  match ((st.bs.map (·.runs)).flatten ++ st.recs).find? (fun s => decide (s.rid = r.rid)) with
  | some s => s
  | none => r

/-- The end of an input: when no batch is open, the evaluations for the committed values are the latest ones
  (async.expr.await-block-latest). -/
def finish (A : App V) (st : St V) : St V :=
  let aw := if st.bs.isEmpty then st.recs.filter isOp else st.aw.map (sync st)
  { st with aw := aw, log := logCalls A aw st.log }

/-- Settlement: every step closes a batch. (sec-settlerun, step 5) -/
def settle (A : App V) (st : St V) : St V := finish A (stab A st.bs.length st)

/-- The run `r` after the settlement of `x` (sec-settlerun, step 4): if it awaits it, it goes on with the outcome. -/
def answer (A : App V) (x : RId V × Nat) (o : Out V) (r : Run V) : Run V :=
  if waits A x r then { r with ans := r.ans ++ [o] } else r

/-- Whether `x` is a pending promise of a run that is not obsolete (sec-settlerun, step 2): a world has the run, or it is
  an evaluation of the operand of an await block, which can be the one that the block shows. -/
def pendingC (A : App V) (st : St V) (x : RId V × Nat) : Bool :=
  !decide (x ∈ st.gone) && (held st ++ st.aw).any (waits A x)

/-- Record the outcome of a promise in every world (sec-settlerun). For the operand of an await block in the real world,
  the other branch is a change of the content: it is made by a batch without writes, which waits for the async
  expressions of the new branch, if there are any (sec-async-await-block). -/
def record (A : App V) (st : St V) (x : RId V × Nat) (o : Out V) : St V :=
  let st' : St V := { st with aw := st.aw.map (answer A x o), gone := x :: st.gone, log := st.log ++ [.settle x o] }
  if st.recs.any (fun r => isOp r && waits A x r) then
    { st' with bs := st.bs ++ [⟨st.clock, [st.clock], [], st.recs.map (answer A x o)⟩], clock := st.clock + 1 }
  else
    { st' with recs := st.recs.map (answer A x o),
               bs := st.bs.map (fun b => { b with runs := b.runs.map (answer A x o) }) }

/-- A new batch with the writes of an update (sec-ensurebatch). -/
def addBatch (st : St V) (t : Nat) (ws : List (Nat × V)) : St V :=
  { st with clock := t + 1,
            bs := st.bs ++ [{ id := t, ids := [t], ws := (dedup ws).map (fun p => ⟨p.1, p.2, t⟩), runs := [] }] }

/-- The machine (sec-async-commit, sec-settlerun): an update creates a batch, which is validated in its view; the
  outcome of a promise that no world waits for any more is discarded (sec-settlerun step 2). -/
def step (A : App V) (st : St V) : Event V → St V
  | .update t ws => if st.clock ≤ t then settle A (validate A (addBatch st t ws)) else st
  | .settle x o => if pendingC A st x then settle A (validate A (reveal A (valW A (record A st x o)))) else st

/-- The state in which `mount` has started the async expressions of the content (sec-async-initial). -/
def st0 : St V :=
  { done := [], recs := [], aw := [], rev := [], bs := [], gone := [], log := [], nseq := 1, clock := 1 }

/-- The state after `mount` (async.initial.root-waits, async.pending.only-if-pending). -/
def init (A : App V) : St V := finish A (reveal A (valW A st0))

/-- Run a list of inputs. (sec-annex-d-async) -/
def exec (A : App V) (st : St V) : List (Event V) → St V
  | [] => st
  | e :: es => exec A (step A st e) es

/-- The states that can be reached from `mount`. (sec-async-initial) -/
inductive Reach (A : App V) : St V → Prop where
  | init : Reach A (init A)
  | step {st : St V} (e : Event V) : Reach A st → Reach A (step A st e)

/-! ## The DOM -/

/-- A token of the DOM (sec-async-template-instantiation):
  * `use pos p v`: the expression at the position `pos` and the place `p` has the value `v`, and its node uses it: a
    text, an attribute, the branch that is shown, a prop...;
  * `thrown`: its promise rejected (async.error.boundary); `hole`: it has no value yet;
  * `open_ k` and `close`: an element, whose tokens follow; the element of a `svelte:element` has the empty name;
  * `promise p s`: the await block at `p` shows the branch for the state `s` of a promise; `other p s`: the same, for an
    evaluation in an open batch (async.expr.await-block-latest);
  * `snippet u`: the `pending` snippet of the boundary `u`. -/
inductive DTok (V : Type) where
  | open_ (k : String) | close
  | use (pos : Pos) (p : Path V) (v : V)
  | thrown (pos : Pos) (p : Path V) (e : V)
  | hole (pos : Pos) (p : Path V)
  | promise (p : Path V) (s : PSt V)
  | other (p : Path V) (s : PSt V)
  | snippet (u : Path V)
  deriving DecidableEq, Repr

/-- What a node shows for its expression. (async.expr.value) -/
def tokOf (pos : Pos) (p : Path V) : Ent V → DTok V
  | some (.ok v) => .use pos p v
  | some (.err e) => .thrown pos p e
  | none => .hole pos p

/-- What a node shows for its expressions, from the `n`-th on. (async.expr.value) -/
def tokL (σ : Sig → V) (ch : Inst V → PSt V) (c : Ctx V) : Nat → List (Pos × Ex V) → List (DTok V)
  | _, [] => []
  | n, x :: xs => tokOf x.1 (.at n :: c.path) (entE σ ch c n x.1 x.2) :: tokL σ ch c (n + 1) xs

/-- The DOM of a template for the signal values `σ`, the states `ch` of the evaluations, the boundaries `rev` that show
  their content, and the await blocks that show the branch of an evaluation in an open batch (`alt`)
  (sec-async-template-instantiation, sec-createboundarycontent, sec-async-await-block). -/
def render (A : App V) (σ : Sig → V) (ch : Inst V → PSt V) (rev : List (Path V)) (alt : Path V → Option (PSt V)) :
    T V → Ctx V → List (DTok V)
  | .nil, _ => []
  | .seq a b, c => render A σ ch rev alt a (c.push .l) ++ render A σ ch rev alt b (c.push .r)
  | .text e, c => [tokOf .text (.at 0 :: c.path) (entE σ ch c 0 .text e)]
  | .html e, c => [tokOf .html (.at 0 :: c.path) (entE σ ch c 0 .html e)]
  | .el k ats t, c => .open_ k :: tokL σ ch c 0 ats ++ render A σ ch rev alt t (c.push .inn) ++ [.close]
  | .dyn e ats t, c => tokOf .this (.at 0 :: c.path) (entE σ ch c 0 .this e) ::
    match entE σ ch c 0 .this e with
    | some (.ok v) =>
      if A.truthy v then
        .open_ "" :: tokL σ ch (c.push (.key v)) 0 ats ++ render A σ ch rev alt t ((c.push (.key v)).push .inn) ++ [.close]
      else []
    | _ => []
  | .ifb e t f, c => tokOf .ifTest (.at 0 :: c.path) (entE σ ch c 0 .ifTest e) ::
    match entE σ ch c 0 .ifTest e with
    | some (.ok v) => if A.truthy v then render A σ ch rev alt t (c.push .tt) else render A σ ch rev alt f (c.push .ff)
    | _ => []
  | .each e k t f, c => tokOf .each (.at 0 :: c.path) (entE σ ch c 0 .each e) ::
    match entE σ ch c 0 .each e with
    | some (.ok v) =>
      match A.items v with
      | [] => render A σ ch rev alt f (c.push .els)
      | x :: xs => (occs (x :: xs)).flatMap (fun y => render A σ ch rev alt t (c.bind (itemStep k y) [some (.ok y.1)]))
    | _ => []
  | .keyb e t, c => tokOf .key (.at 0 :: c.path) (entE σ ch c 0 .key e) ::
    match entE σ ch c 0 .key e with
    | some (.ok v) => render A σ ch rev alt t (c.push (.key v))
    | _ => []
  | .awb us p t0 t1 t2, c =>
    match alt (.at 0 :: c.path) with
    | some s => [.other (.at 0 :: c.path) s]
    | none => .promise (.at 0 :: c.path) (ch (c.inst 0 .await .op us p)) ::
      match ch (c.inst 0 .await .op us p) with
      | .wait _ => render A σ ch rev alt t0 (c.push .aw0)
      | .done (.ok v) => render A σ ch rev alt t1 (c.bind .aw1 [some (.ok v)])
      | .done (.err e) => render A σ ch rev alt t2 (c.bind .aw2 [some (.ok e)])
      | .stuck => []
  | .gate es t, c => tokL σ ch c 0 es ++
    match allOk (entL σ ch c 0 es) with
    | some vs => render A σ ch rev alt t (c.bind .inn (vs.map (fun v => some (.ok v))))
    | none => []
  | .konst e t, c => tokOf .const (.at 0 :: c.path) (entE σ ch c 0 .const e) ::
    render A σ ch rev alt t (c.bind .inn [entE σ ch c 0 .const e])
  | .bnd s ats t, c => tokL σ ch c 0 ats ++
    if s && !decide ((.unit :: c.path) ∈ rev) then [.snippet (.unit :: c.path)] else render A σ ch rev alt t (c.bnd s)

/-- The latest evaluation of the operand of the await block at the place `p`: validations are numbered in their order.
  (async.expr.await-block-latest) -/
def latestAt (p : Path V) : List (Run V) → Option (Run V)
  | [] => none
  | r :: rs => match latestAt p rs with
    | some l => if r.rid.path = p ∧ l.rid.seq < r.rid.seq then some r else some l
    | none => if r.rid.path = p then some r else none

/-- The state of the promise that an await block shows instead of that of its run in the real world: that of the latest
  evaluation of its operand, if a batch is open and this is another one (async.expr.await-block-latest). -/
def altOf (A : App V) (st : St V) (p : Path V) : Option (PSt V) :=
  if st.bs.isEmpty then none
  else match latestAt p st.aw, look st.recs p with
    | some l, some r => if l.rid = r.rid then none else some (l.res A).st
    | _, _ => none

/-- The DOM (async.initial.root-waits): nothing until the root shows, then the template for the committed values and the
  outcomes of the runs of the real world. -/
def dom (A : App V) (st : St V) : Option (List (DTok V)) :=
  if [] ∈ st.rev then some (render A (world A st) (states A st.recs) st.rev (altOf A st) A.tmpl Ctx.root) else none

end

end SvelteAsync.Pkg08Async12
