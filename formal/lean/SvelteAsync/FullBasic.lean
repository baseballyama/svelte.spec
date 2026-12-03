/-
  Annex D.9 (SvelteAsync), the extended model (sec-annex-d-async-full): the vocabulary of the
  model of asynchronous reactivity with async deriveds and chained `await`, top-level `await`
  in the instance script (script steps), several boundaries with and without `pending` snippets
  in a nested template, abort signals requested with `getAbortSignal()` and the immediate merge
  of step 3 of CommitBatch, and (in `FullSSR.lean`) asynchronous server rendering and hydration.

  The model of `Basic.lean` is not changed: this file defines a second machine, in the namespace
  `SvelteAsync.Full`, that reuses its writes (`W`), its run identities (`Rid`), `latest`, `srcVal`
  and `dedup`, and the synchronous reactivity of `SvelteReactivity` (`trueVal`). Forks are not
  part of the extended machine; they are covered by the model of `Basic.lean`.
-/
import SvelteCore
import SvelteReactivity.Basic
import SvelteAsync.Basic

namespace SvelteAsync.Full

open SvelteReactivity (Sig Graph trueVal)
open SvelteAsync (W Rid latest srcVal dedup)

/-- What an expression can read (sec-async-dependency-tracking, sec-async-derived): a signal of
  the synchronous reactivity (a source or a synchronous derived, sec-reactivity-signals), or the
  async signal of the async expression or async derived `k` (sec-createasyncexpression: the
  value of an async derived, or of a top-level `await` of the instance script, read by a later
  expression). -/
inductive Key where
  | sig (s : Sig)
  | asy (k : Nat)
  deriving DecidableEq, Repr

/-- A program that reads keys (sec-async-dependency-tracking): the request of an async expression
  or async derived, or a synchronous template expression. `read k c` reads `k` and continues with
  the value read; reads are dynamic, as in JavaScript. JavaScript itself is never modelled: the
  continuations are arbitrary functions (sec-annex-d-core-javascript). -/
inductive KProg (V : Type) where
  | pure (v : V)
  | read (k : Key) (c : V → KProg V)

namespace KProg

variable {V : Type}

/-- The result of a program when every read of `k` is answered by `o k`
  (sec-async-dependency-tracking). -/
def eval (o : Key → V) : KProg V → V
  | pure v => v
  | read k c => eval o (c (o k))

/-- Running a program with a partial oracle: the keys it reads with the values it read (its
  dependencies, sec-async-dependency-tracking) and its result, or `none` if it reads a key that
  has no value yet. Reading the async signal of an async derived that is pending suspends the
  reader until it has a value (sec-async-derived, sec-async-template-instantiation). -/
def run (po : Key → Option V) : KProg V → Option (List (Key × V) × V)
  | pure v => some ([], v)
  | read k c =>
    match po k with
    | none => none
    | some x =>
      match run po (c x) with
      | none => none
      | some (d, v) => some ((k, x) :: d, v)

/-- Every key that the program can read, on every path, satisfies `P`. Used for the
  well-formedness of components (`App.WF`): the requests of async expressions read only earlier
  async signals of enclosing content.
  (sec-async-dependency-tracking, sec-annex-d-async-full-model) -/
def Reads (P : Key → Prop) : KProg V → Prop
  | pure _ => True
  | read k c => P k ∧ ∀ x, Reads P (c x)

/-- The key at which a program stops when it is run with the partial oracle `po`: the first key
  that it reads and that has no value in `po`, or `none` if it runs to its end
  (sec-async-dependency-tracking; sec-async-derived: an evaluation that reads a pending async
  signal waits for it). -/
def waitsOn (po : Key → Option V) : KProg V → Option Key
  | pure _ => none
  | read k c =>
    match po k with
    | none => some k
    | some x => waitsOn po (c x)

end KProg

/-- A token of the template (sec-async-template-instantiation), a nested template written as a
  well-bracketed list:
  * `tag p`: an expression tag `{e}` whose expression `p` is synchronous; it may read the value
    of async deriveds (sec-async-derived);
  * `aexp j`: an expression tag `{await ...}`, the async expression `j` (sec-async-expressions);
  * `openE n` and `closeE`: an element `n` and its end;
  * `openB B` and `closeB`: a `svelte:boundary` `B` and its end (sec-svelte-boundary,
    sec-async-pending). -/
inductive Tok (V : Type) where
  | tag (p : KProg V)
  | aexp (j : Nat)
  | openE (n : String)
  | closeE
  | openB (b : Nat)
  | closeB

/-- A token of the DOM that a template shows: a text (`none` for an async expression without a
  value), an element and its end, or the `pending` snippet of boundary `B` in place of its content
  (sec-createboundarycontent, step 3). -/
inductive DTok (V : Type) where
  | val (v : Option V)
  | openE (n : String)
  | closeE
  | pend (b : Nat)
  deriving DecidableEq, Repr

/-- A component in async mode with async deriveds, script steps and boundaries
  (sec-async, sec-annex-d-async-full-model):
  * `g`, `init`: the synchronous deriveds and the initial values of the sources, as in `App`;
  * `nA`, `req`: the async expressions and async deriveds `0 .. nA - 1` and their requests, which
    read signals and earlier async signals (sec-async-derived, sec-async-dependency-tracking);
  * `sig j`: the evaluation of `j` calls `getAbortSignal()` before its first `await`
    (sec-getabortsignal);
  * `gate j`: the async deriveds and top-level awaits of the instance script that precede `j` in
    the steps of the script (sec-async-script-steps): the first evaluation of `j` starts only
    once they have settled (async.script.sequential);
  * `nB`, boundaries `0 .. nB - 1`, `0` being the root boundary created by `mount`
    (sec-addpendingwork, step 2); `snip B`: boundary `B` has a `pending` snippet;
  * `pb j`: the nearest boundary of `j` that has a `pending` snippet, or `0`
    (sec-addpendingwork, step 4); `nb j`: the nearest boundary of `j`
    (async.effect-pending.count); `rpar B`: the nearest boundary with a `pending` snippet, or
    `0`, that encloses boundary `B`;
  * `tmpl`: the template. -/
structure App (V : Type) where
  g : Graph V
  init : Nat → V
  nA : Nat
  req : Nat → KProg V
  sig : Nat → Bool := fun _ => false
  gate : Nat → List Nat := fun _ => []
  nB : Nat := 1
  snip : Nat → Bool := fun _ => false
  pb : Nat → Nat := fun _ => 0
  nb : Nat → Nat := fun _ => 0
  rpar : Nat → Nat := fun _ => 0
  tmpl : List (Tok V) := []

variable {V : Type}

/-- Whether boundary `B` is a unit of revealing: the root boundary, or a boundary with a
  `pending` snippet (sec-createboundarycontent). The content of a unit is shown once its own
  pending work has settled (async.initial.root-waits, async.pending.initial). -/
def App.unit (A : App V) (B : Nat) : Bool := B == 0 || A.snip B

/-- `U` is `B` or a unit that encloses unit `B` (sec-async-pending). -/
inductive AncU (A : App V) : Nat → Nat → Prop where
  | refl (B : Nat) : AncU A B B
  | up {U B : Nat} : B ≠ 0 → AncU A U (A.rpar B) → AncU A U B

/-- The nearest unit of the content at the top of a stack of open template tokens, the root unit
  `0` if no token is open (sec-async-pending, sec-addpendingwork step 4). A frame is the nearest
  unit and the nearest boundary of the content of an open token. -/
def curU : List (Nat × Nat) → Nat
  | [] => 0
  | f :: _ => f.1

/-- The nearest boundary of the content at the top of a stack of open template tokens, the root
  boundary `0` if no token is open (sec-addpendingwork step 2, async.effect-pending.count). -/
def curB : List (Nat × Nat) → Nat
  | [] => 0
  | f :: _ => f.2

/-- The template is consistent with the attributes of the program (sec-async-template-instantiation,
  sec-async-pending, sec-addpendingwork steps 2 and 4), for the stack `stk` of the frames of the
  open tokens:
  * an expression tag reads only the async signals of async deriveds whose unit encloses the unit
    of the tag (an expression can read the async deriveds of its component and of enclosing
    content, sec-async-derived);
  * an await expression `j` is placed in its unit `pb j` and in its nearest boundary `nb j`;
  * a boundary `B` is not the root, and if it has a `pending` snippet, the unit that encloses it
    is the unit of its position (`rpar B`).
  Closing tokens pop the stack; the template is not otherwise required to be well bracketed. -/
def App.TmplOK (A : App V) : List (Nat × Nat) → List (Tok V) → Prop
  | _, [] => True
  | stk, .tag p :: ts =>
    p.Reads (fun key => ∀ k, key = .asy k → k < A.nA ∧ AncU A (A.pb k) (curU stk)) ∧ A.TmplOK stk ts
  | stk, .aexp j :: ts => j < A.nA ∧ A.pb j = curU stk ∧ A.nb j = curB stk ∧ A.TmplOK stk ts
  | stk, .openE _ :: ts => A.TmplOK ((curU stk, curB stk) :: stk) ts
  | stk, .closeE :: ts => A.TmplOK stk.tail ts
  | stk, .openB B :: ts =>
    B ≠ 0 ∧ B < A.nB ∧ (A.snip B = true → A.rpar B = curU stk) ∧
      A.TmplOK ((if A.snip B then B else curU stk, B) :: stk) ts
  | stk, .closeB :: ts => A.TmplOK stk.tail ts

/-- Well-formedness of a component (sec-annex-d-async-full-model):
  * the units form a tree with the root `0` (`rpar B < B`);
  * every async expression is in a unit, and the request of `j` reads only async signals `k`
    with `k < j` whose unit encloses the unit of `j` (an expression can read async deriveds of
    its own component and of enclosing content; script steps are ordered, sec-async-script-steps);
  * the gates of `j` are earlier, in a unit that encloses the unit of `j`;
  * the template is consistent with `pb`, `nb`, `rpar` and `snip` (`App.TmplOK`). -/
structure App.WF (A : App V) : Prop where
  rpar_lt : ∀ B, B ≠ 0 → A.rpar B < B
  rpar_unit : ∀ B, A.unit (A.rpar B) = true
  root : 0 < A.nB
  pb_unit : ∀ j, j < A.nA → A.pb j < A.nB ∧ A.unit (A.pb j) = true
  reads : ∀ j, (A.req j).Reads (fun key => ∀ k, key = .asy k → k < j ∧ AncU A (A.pb k) (A.pb j))
  gate : ∀ j, ∀ g ∈ A.gate j, g < j ∧ AncU A (A.pb g) (A.pb j)
  tmpl : A.TmplOK [] A.tmpl

/-- A run of an async expression (sec-async-terms, sec-createasyncexpression): its identity,
  the keys its request read with the values it read, its request, its outcome (`none` while it is
  pending), and whether its evaluation is *blocked*: it reads an async signal that has no value
  yet in its view (sec-async-derived), or, for a first evaluation in a script, an earlier step has
  not settled (sec-runscriptsteps). A blocked run has started no asynchronous operation. -/
structure Run (V : Type) where
  rid : Rid
  deps : List (Key × V)
  req : V
  out : Option V
  blk : Bool

/-- The committed value of an async expression, with the run that produced it
  (sec-commitbatch, step 6). -/
structure Shown (V : Type) where
  rid : Rid
  req : V
  val : V
  deps : List (Key × V)

/-- A batch that has not been committed (sec-async-commit): its id (creation time, at least 1),
  the ids of the batches merged into it (async.settled.merged), its writes, its current run of
  each async expression it has evaluated, and the next sequence number of a run. -/
structure Batch (V : Type) where
  id : Nat
  ids : List Nat
  ws : List (W V)
  runs : List (Run V)
  nseq : Nat

/-- An event of the log:
  * `commit ids`: a batch is committed (sec-commitbatch, step 6);
  * `abort r`: the abort signal of run `r` is aborted (sec-getabortsignal);
  * `start r`: run `r` of content that is not shown yet starts its operation
    (sec-createasyncexpression, step 2);
  * `settle r`: the promise of run `r` settles while it is pending (sec-settlerun);
  * `reveal B`: unit `B` shows its content (sec-createboundarycontent, step 5). -/
inductive Ev where
  | commit (ids : List Nat)
  | abort (r : Rid)
  | start (r : Rid)
  | settle (r : Rid)
  | reveal (b : Nat)
  deriving DecidableEq, Repr

/-- The state of the extended machine:
  * `done`, `shown`, `bs`, `log`, `clock`, `hist`: as in `St`;
  * `rev`: the units that show their content (sec-createboundarycontent);
  * `held`: the runs of the async expressions of units that do not show their content yet; they
    are evaluated in the real world, and the unit waits for them (sec-createboundarycontent,
    step 5); they hold up no batch (sec-addpendingwork);
  * `hseq`: the next sequence number of a held run (held runs have batch id `0`). -/
structure St (V : Type) where
  done : List (W V)
  shown : Nat → Option (Shown V)
  bs : List (Batch V)
  rev : List Nat
  held : List (Run V)
  hseq : Nat
  log : List Ev
  clock : Nat
  hist : List (W V)

/-- An input: an update that writes sources (one batch created at time `t`, sec-async-commit),
  or the settlement of the promise of run `r` with `v` (sec-settlerun). -/
inductive Event (V : Type) where
  | update (t : Nat) (ws : List (Nat × V))
  | resolve (r : Rid) (v : V)

/-- The current run of expression `j` in a list of runs (sec-createasyncexpression, step 2.d). -/
def ownRun (rs : List (Run V)) (j : Nat) : Option (Run V) := rs.find? (fun r => decide (r.rid.expr = j))

/-- Whether batch `a` writes a source that batch `c` writes (sec-async-commit: they overlap). -/
def inter (a c : Batch V) : Bool := c.ws.any (fun w => a.ws.any (fun w' => decide (w'.src = w.src)))

/-- Whether `a` is included in the view of `b`: an earlier batch that overlaps it
  (sec-async-batch-view). -/
def earlier (b a : Batch V) : Bool := decide (a.id < b.id) && inter a b

/-- The writes of the batches included in the view of `b` (sec-async-batch-view). -/
def folded (st : St V) (b : Batch V) : List (W V) :=
  ((st.bs.filter (earlier b)).map (·.ws)).flatten

/-- Consistency of recorded dependencies with a partial oracle: every key read has the value that
  was read (sec-async-dependency-tracking). -/
def cons [DecidableEq V] (po : Key → Option V) (deps : List (Key × V)) : Bool :=
  deps.all (fun p => decide (po p.1 = some p.2))

section
variable [Inhabited V]

/-- The values of the signals of the synchronous reactivity for given source values
  (sec-annex-d-lean-values). -/
def ov (A : App V) (s : Nat → V) : Sig → V := trueVal A.g ⟨s, fun _ => 0⟩

/-- The source values of the real world (sec-async-commit). -/
def sigma (A : App V) (st : St V) : Nat → V := srcVal A.init st.done

/-- The view of batch `b`: its writes, over those of the batches included in its view, over the
  committed writes (sec-async-batch-view). -/
def view (A : App V) (st : St V) (b : Batch V) : Nat → V := srcVal A.init (b.ws ++ folded st b ++ st.done)

/-- The own view of batch `b`: its writes over the committed writes; it decides which expressions
  depend on a change of the batch (sec-async-commit). -/
def ownView (A : App V) (st : St V) (b : Batch V) : Nat → V := srcVal A.init (b.ws ++ st.done)

/-- The real world as a total oracle (sec-async-commit): the committed source values, the
  meanings of the deriveds, and the committed values of the async signals. -/
def K (A : App V) (st : St V) : Key → V
  | .sig s => ov A (sigma A st) s
  | .asy k => match st.shown k with
    | some c => c.val
    | none => default

/-- The partial oracle of batch `b` for source values `s` (its view or its own view): signals have
  their values for `s`; the async signal of `k` has the outcome of the run of `k` in `b` if `b`
  has one (none while it is pending), and otherwise its committed value
  (sec-async-batch-view, sec-settlerun step 4). -/
def bO (A : App V) (st : St V) (s : Nat → V) (b : Batch V) : Key → Option V
  | .sig x => some (ov A s x)
  | .asy k => match ownRun b.runs k with
    | some r => r.out
    | none => (st.shown k).map (·.val)

/-- The partial oracle of content that does not show yet (held runs `hl`): the real world, where
  the async signals of shown content have their committed values, and the others the outcomes of
  their held runs (sec-createboundarycontent). -/
def hO (A : App V) (st : St V) (hl : List (Run V)) : Key → Option V
  | .sig x => some (ov A (sigma A st) x)
  | .asy k =>
    if A.pb k ∈ st.rev then (st.shown k).map (·.val)
    else match ownRun hl k with
      | some r => r.out
      | none => none

/-- The DOM tokens shown by the template (sec-async-template-instantiation,
  sec-createboundarycontent): synchronous tags show their value in the oracle `ko`, async
  expressions their value `aval j`, a boundary with a `pending` snippet that does not show its
  content (`revd`) shows the snippet, and its content is skipped. `d` counts the open tokens of
  skipped content. -/
def renderT (snip : Nat → Bool) (ko : Key → V) (aval : Nat → Option V) (revd : Nat → Bool) :
    List (Tok V) → Nat → List (DTok V)
  | [], _ => []
  | t :: ts, d + 1 =>
    match t with
    | .openE _ | .openB _ => renderT snip ko aval revd ts (d + 2)
    | .closeE | .closeB => renderT snip ko aval revd ts d
    | _ => renderT snip ko aval revd ts (d + 1)
  | t :: ts, 0 =>
    match t with
    | .tag p => .val (some (p.eval ko)) :: renderT snip ko aval revd ts 0
    | .aexp j => .val (aval j) :: renderT snip ko aval revd ts 0
    | .openE n => .openE n :: renderT snip ko aval revd ts 0
    | .closeE => .closeE :: renderT snip ko aval revd ts 0
    | .openB B =>
      if snip B && !revd B then .pend B :: renderT snip ko aval revd ts 1
      else renderT snip ko aval revd ts 0
    | .closeB => renderT snip ko aval revd ts 0

/-- The template rendered as `renderT`, but evaluated with a partial oracle `po`: a tag shows the
  result of its expression, `none` if the expression reads a key without a value, and an await
  expression `j` shows the value of its async signal in `po` (sec-async-template-instantiation).
  Used to state that the DOM is computed from one state, with no missing value. -/
def renderO (snip : Nat → Bool) (po : Key → Option V) (revd : Nat → Bool) :
    List (Tok V) → Nat → List (DTok V)
  | [], _ => []
  | t :: ts, d + 1 =>
    match t with
    | .openE _ | .openB _ => renderO snip po revd ts (d + 2)
    | .closeE | .closeB => renderO snip po revd ts d
    | _ => renderO snip po revd ts (d + 1)
  | t :: ts, 0 =>
    match t with
    | .tag p => .val ((p.run po).map (·.2)) :: renderO snip po revd ts 0
    | .aexp j => .val (po (.asy j)) :: renderO snip po revd ts 0
    | .openE n => .openE n :: renderO snip po revd ts 0
    | .closeE => .closeE :: renderO snip po revd ts 0
    | .openB B =>
      if snip B && !revd B then .pend B :: renderO snip po revd ts 1
      else renderO snip po revd ts 0
    | .closeB => renderO snip po revd ts 0

/-- The real world as a partial oracle (sec-async-commit): the committed source values, the
  meanings of the deriveds, and the committed values of the async signals, `none` for an async
  signal without a committed value. -/
def PK (A : App V) (st : St V) : Key → Option V
  | .sig x => some (ov A (sigma A st) x)
  | .asy k => (st.shown k).map (·.val)

/-- The DOM of the client (async.initial.root-waits, sec-createboundarycontent): nothing until the
  root content is shown, then the template rendered with the real world. -/
def dom (A : App V) (st : St V) : Option (List (DTok V)) :=
  if 0 ∈ st.rev then
    some (renderT A.snip (K A st) (fun j => (st.shown j).map (·.val)) (fun B => decide (B ∈ st.rev)) A.tmpl 0)
  else none

end

/-- Whether the run `r` read values that the oracle `po` still gives (for a started run), or is
  still blocked in `po` (for a blocked run) (sec-async-batch-view: validation). -/
def okRun [DecidableEq V] (A : App V) (po : Key → Option V) (r : Run V) : Bool :=
  if r.blk then ((A.req r.rid.expr).run po).isNone else cons po r.deps

/-- The gates of `j` have values in `po` (sec-runscriptsteps, step 3). -/
def gateOk (A : App V) (po : Key → Option V) (j : Nat) : Bool := (A.gate j).all (fun g => (po (.asy g)).isSome)

section
variable [Inhabited V]

/-- A new run of expression `j` with identity `rid`, evaluated with the partial oracle `po`
  (sec-createasyncexpression, steps 2.b to 2.e): started if its request has a value in `po`,
  blocked otherwise. -/
def mkRun (A : App V) (po : Key → Option V) (rid : Rid) : Run V :=
  match (A.req rid.expr).run po with
  | some (d, v) => { rid := rid, deps := d, req := v, out := none, blk := false }
  | none => { rid := rid, deps := [], req := default, out := none, blk := true }

/-- A new held run (first evaluation of content that does not show yet): also blocked until the
  gates of `j` have values (sec-runscriptsteps). -/
def mkHeld (A : App V) (po : Key → Option V) (rid : Rid) : Run V :=
  if gateOk A po rid.expr then mkRun A po rid
  else { rid := rid, deps := [], req := default, out := none, blk := true }

end

/-- Whether a held run is still valid in `po`: a started run read values that `po` gives; a
  blocked run is still blocked (sec-createboundarycontent, step 5). -/
def okHeld [DecidableEq V] (A : App V) (po : Key → Option V) (r : Run V) : Bool :=
  if r.blk then !(gateOk A po r.rid.expr && ((A.req r.rid.expr).run po).isSome) else cons po r.deps

/-- Whether batch `b` is ready to be committed or merged: no pending or blocked run
  (sec-commitbatch, step 4). -/
def ready (b : Batch V) : Bool := b.runs.all (fun r => r.out.isSome)

/-- Whether expression `j` has a started run in `rs` (it has requested its abort signal, if it
  calls `getAbortSignal()`, sec-getabortsignal). -/
def startedIn (rs : List (Run V)) (j : Nat) : Bool := rs.any (fun r => decide (r.rid.expr = j) && !r.blk)

/-- Step 3 of CommitBatch (sec-commitbatch): `b` evaluated again an expression that calls
  `getAbortSignal()` and that has a started run in the earlier batch `a` included in its view;
  the run of `a` is replaced and `b` must be merged into `a` at once (async.abort.discard-outcome). -/
def conflict (A : App V) (b a : Batch V) : Bool :=
  earlier b a && (List.range A.nA).any (fun j => A.sig j && startedIn a.runs j && startedIn b.runs j)

/-- `$effect.pending()` in boundary `B` (async.effect-pending.count): the number of started
  pending runs, of batches and of content that does not show yet, whose nearest boundary is `B`. -/
def pendingIn (A : App V) (st : St V) (B : Nat) : Nat :=
  let p := fun (r : Run V) => !r.blk && r.out.isNone && decide (A.nb r.rid.expr = B)
  (st.bs.map (fun b => (b.runs.filter p).length)).sum + (st.held.filter p).length

/-- A new batch (EnsureBatch, sec-ensurebatch). -/
def newBatch (t : Nat) (ws : List (Nat × V)) : Batch V :=
  { id := t, ids := [t], ws := (dedup ws).map (fun p => ⟨p.1, p.2, t⟩), runs := [], nseq := 0 }

end SvelteAsync.Full
