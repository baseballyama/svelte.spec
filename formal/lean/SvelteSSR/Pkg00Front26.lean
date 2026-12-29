/-
  Annex D.7 (SvelteSSR), work package 00-front-26: the machine for whole components with promises and exceptions
  (conformance.runtime.client, conformance.profile.hydration).

  The signals, the effect tree and the visit of one effect (`stp`) are those of package 00-front-22. This file has the
  scheduler around them, with what `{#await}` and boundaries need:

  * promises that the host settles, and the callbacks that wait for them (`regs`, `Mt.cb`);
  * the microtasks (`queue`) and the tasks of the runtime (`tasks`), which run in a microtask or in the next `flushSync()`,
    whichever comes first (`Mt.drain`): the flush of a batch, the pending fragment of an `{#await}` (sec-createawaitblock
    step 8.c.vi), a boundary that took an exception (sec-boundaryhandleerrornow step 3), and the content that replaces a hydrated
    pending snippet (svelte-boundary.hydrate.pending);
  * `switch`: UpdateBranchSlot for an `{#await}` or a boundary, at once: its state is written, and then only the
    blocks that select the fragment by it run (`focus`, the visits of `stp` with only these blocks marked);
  * `absorb`: what happens to the side effects of new content and of re-run effects if one of them threw. `scan` finds the first
    exception, the innermost new boundary around it that is able to handle errors (sec-invokeerrorboundary), drops what the
    program did not do after the exception, and adds the teardowns of the effects that had run (`unwind`). `raise` passes an
    exception on to the boundaries that existed before, and `Halt.threw` is the outcome if none handles it: the exception leaves
    `mount`, `hydrate`, `flushSync()` or the microtask.

  Content that throws is first created to its end by `inst`, in which an expression that throws has the value `undefined`, and
  is then removed again. Nothing that the program can see depends on it: `scan` drops its side effects, and evaluations
  have none.

  Simplifications: see spec/93-annex-d-formal/07-ssr.md.
-/
import SvelteSSR.Pkg00Front26Lang

namespace SvelteSSR.Pkg00Front26

open SvelteSSR SvelteRender SvelteSSR.Pkg00Front11 SvelteSSR.Pkg00Front19 SvelteSSR.Pkg00Front22 SvelteSSR.Pkg00Front23

set_option autoImplicit false

/-! ## The blocks of a tree -/

/-- An `{#await}` of the tree (sec-createawaitblock): its place, its variables, its expression, whether it has a catch clause. -/
structure Awt where
  L : Path
  val : Src
  st : Src
  ev : Src
  e : CE
  has : Bool
deriving Repr, Inhabited

/-- A boundary of the tree: its place, its variables, the function of `onerror`, whether it has a `failed` snippet. -/
structure Bnd where
  L : Path
  mode : Src
  err : Src
  req : Src
  onerror : Option (List CAct)
  hasF : Bool
deriving Repr, Inhabited

/-- The mark of an `{#await}`. -/
def toAwt (s : Spec) : Option Awt := if s.l = awaitM then match s.fn with
    | [.set a _, .set b _, .set c _, .log h e] => some ⟨s.t.1, a, b, c, e, h = 1⟩
    | _ => none
  else none

/-- The mark of a boundary. -/
def toBnd (s : Spec) : Option Bnd := if s.l = bndM then match s.fn with
    | .set a _ :: .set b _ :: .set c _ :: .log f _ :: as => some ⟨s.t.1, a, b, c, if f % 2 = 1 then some as else none, f / 2 = 1⟩
    | _ => none
  else none

/-- The `{#await}` blocks of a tree. -/
def awts (n : Nd) : List Awt := n.specs.filterMap toAwt

/-- The boundaries of a tree. -/
def bnds (n : Nd) : List Bnd := n.specs.filterMap toBnd

/-- Whether the boundary is able to handle errors (svelte-boundary.able). -/
def Bnd.able (b : Bnd) : Bool := b.onerror.isSome || b.hasF

/-- The mark of a `prog`: its place, its first cell, the number of its nested effects, its statements and those of its teardown function. The cells are: one that
    only its creation writes, one that is 1 while there is a teardown function, one for each nested effect, 1 while there is one, and one for each statement, 1 if the
    last run has evaluated it. -/
structure Prg where
  t : Tag
  c : Src
  nk : Nat
  code : List CAct
  td : List CAct
deriving Repr, Inhabited

/-- The mark of a `prog`. -/
def toPrg (s : Spec) : Option Prg := if s.l = prgM then match s.fn with
    | .set a _ :: .log nk _ :: .log n _ :: as => some ⟨s.t, a, nk, as.take n, as.drop n⟩
    | _ => none
  else none

/-- The effects with statements of a tree. -/
def prgs (n : Nd) : List Prg := n.specs.filterMap toPrg

/-- A cell. -/
def Prg.cell (P : Prg) (i : Nat) : Src := (P.c.1, P.c.2 + i)

/-- The cell for the nested effect `i`. -/
def Prg.kid (P : Prg) (i : Nat) : Src := P.cell (2 + i)

/-- The cell for the statement `i`. -/
def Prg.site (P : Prg) (i : Nat) : Src := P.cell (2 + P.nk + i)

/-- The variable is the cell of a nested effect. -/
def Prg.isKid (P : Prg) (s : Src) : Bool := decide (s.1 = P.c.1 ∧ P.c.2 + 2 ≤ s.2 ∧ s.2 < P.c.2 + 2 + P.nk)

/-- The effect that reads what the last run read, which stands for the effect of the program in the tree. -/
def Prg.reader (P : Prg) : Tag := (P.t.1 ++ [0], 0)

/-- The place `P` is in the block at `L`. -/
def under (L P : Path) : Bool := L.isPrefixOf P

/-- The innermost boundary around `P` that is able to handle errors, but not the one at `no` (step 2 of sec-invokeerrorboundary). -/
def nearest (no : Option Path) (P : Path) : List Bnd → Option Bnd
  | [] => none
  | b :: bs =>
    let r := nearest no P bs
    if b.able && under b.L P && no != some b.L then match r with
      | none => some b
      | some c => if c.L.length < b.L.length then some b else some c
    else r

mutual
/-- The places of the branches of the blocks. -/
def brsN : Nd → List Path
  | .text _ => []
  | .el _ _ _ kids => brsL kids
  | .blk _ L _ _ _ _ items => items.map (fun n => L ++ [n.key]) ++ brsL items
  | .item _ _ _ _ kids => brsL kids
  | .inst _ _ _ tpl _ => brsL tpl

/-- `brsN` of a list. -/
def brsL : List Nd → List Path
  | [] => []
  | n :: ns => brsN n ++ brsL ns
end

/-! ## Exceptions in the side effects -/

/-- What a guard logs is an exception (`Un.throw`), or it threw nothing. -/
def thrown : Val → Option Val
  | .list [c] => some (Val.ofCode c)
  | _ => none

/-- The exception that a side effect stands for, with the effect or script that threw it. -/
def markOf : Ev → Option (Tag × Val)
  | .log (some t) l v => if l = guardL then (thrown v).map fun x => (t, x) else none
  | _ => none

/-- The side effects before and after the first exception. -/
def splitMark : List Ev → Option (List Ev × (Tag × Val) × List Ev)
  | [] => none
  | e :: es => match markOf e with
    | some x => some ([], x, es)
    | none => (splitMark es).map fun r => (e :: r.1, r.2.1, r.2.2)

/-- The place of the effect or script that a side effect belongs to. -/
def evPath : Ev → Option Path
  | .log t _ _ => t.map (·.1)
  | .pre t _ | .run t _ _ | .stop t _ => some t.1

mutual
/-- The first dependency of `ds` that has changed is a derived that throws: the place of the derived whose run throws, and the exception. `n` bounds the deriveds on the way. -/
def askedD : Nat → CE → Deps → Sto → Option (Path × Val)
  | _, _, [], _ => none
  | n, e, d :: ds, S =>
    let S' := (subs e).op d.1 S
    if S'.ver d.1 = d.2 then askedD n e ds S' else (thrown (S'.val d.1).v).bind (inside n d.1 S)
termination_by n _ ds _ => (n, 1, ds.length)

/-- A derived that throws `v` is `maybe-dirty` too: IsDirty goes on with its dependencies, and it runs only if one of them has changed. -/
def inside : Nat → CE → Sto → Val → Option (Path × Val)
  | 0, _, _, _ => none
  | n + 1, .memo s e, S, v => some (((S.dd (.memo s e)).bind fun ds => askedD n e ds S).getD (s.1, v))
  | _ + 1, _, _, _ => none
termination_by n _ _ _ => (n, 0, 0)
end

/-- **The exception that IsDirty meets** (step 4 of sec-isdirty): it brings the deriveds of an effect that is `maybe-dirty` up to date, and one of them throws. -/
def asked (x : ENd) (S : Sto) : Option (Path × Val) := if x.x.st = .maybe then askedD (x.e.depth + 1) x.e x.x.deps S else none

/-- The effects whose function started. -/
def started (evs : List Ev) : List Tag := evs.filterMap fun
  | .pre t _ | .run t _ _ => some t
  | _ => none

/-- The effect that is visited. -/
def evPlace : Ev → Option Tag
  | .pre t _ | .stop t _ => some t
  | _ => none

/-- The effects whose teardown function ran. -/
def stopped (evs : List Ev) : List Tag := evs.filterMap fun
  | .stop t _ => some t
  | _ => none

/-- **The teardowns when an exception of `t` leaves the content at `R`** (sec-createeffect, sec-destroyeffect): of the effects in it that had completed their run,
    those of the innermost branch around `t` first, and in each branch in the order of the tree. `evs` are the side
    effects of the creation up to the exception. -/
def unwind (n : Nd) (R : Path) (t : Tag) (evs : List Ev) : List Ev :=
  let done := (started evs).filter fun x => under R x.1 && x != t && !(stopped evs).contains x
  let brs := brsN n
  let level := fun (x : Tag) => (brs.filter fun b => under b t.1 && under b x.1).length
  (List.range (brs.length + 1)).reverse.flatMap fun d => (done.filter fun x => level x = d).flatMap fun x =>
    ((n.ends.find? fun y => y.spec.t = x && y.spec.td).map fun y => Ev.stop x y.spec.l).toList

/-- **Exceptions while content is created** (sec-createboundary step 3, svelte-boundary.catch.render): `n` is the tree with the
    new content, and `news` are its boundaries. Each exception goes to the innermost new boundary around it: what comes later in
    this boundary did not happen, and what comes after the boundary did. The result has the side effects (with a note where a boundary
    took an exception), the boundaries that took one, in order, and the exception that no new boundary took: creation ended there. -/
def scan (n : Nd) (news : List Bnd) : Nat → List Ev → List Ev → List Ev × List (Bnd × Val) × Option (Tag × Val)
  | 0, a, evs => (a ++ evs, [], none)
  | k + 1, a, evs => match splitMark evs with
    | none => (a ++ evs, [], none)
    | some (b, (t, v), c) => match nearest none t.1 news with
      | none => (a ++ b ++ unwind n [] t (a ++ b), [], some (t, v))
      | some x =>
        let r := scan n news k (a ++ b ++ [.log (some (x.L, 0)) tookL v] ++ unwind n x.L t (a ++ b)) (c.filter fun e => !((evPath e).elim false (under x.L)))
        (r.1, (x, v) :: r.2.1, r.2.2)

/-- The teardowns when a boundary destroys its content (step 1 of sec-boundaryhandleerrornow), without the effects `ex`, whose
    teardown has already run. -/
def contentStops (n : Nd) (b : Bnd) (ex : List Tag) : List Ev :=
  (n.ends.filter fun x => under b.L x.spec.t.1 && !ex.contains x.spec.t).flatMap ENd.stop

/-! ## The state of the machine -/

/-- A task of the runtime (sec-boundaryhandleerrornow, sec-createawaitblock step 8.c.vi): the flush of the batch, the pending
    fragment for a run of an `{#await}`, a boundary that took an exception, the content of a boundary whose pending snippet was
    hydrated. `born` tells a boundary from one that was destroyed and had the same place (`W.born`). -/
inductive Task where
  | flush
  | pend (L : Path) (run : Nat)
  | fail (L : Path) (born : Nat) (v : Val)
  | show (L : Path) (born : Nat)
deriving Repr

/-- A microtask: the callback of a promise for a run of the `{#await}` at a place, the tasks of the runtime, if nothing ran them
    since, or the tick of a binding of `value` after an `input` event, which flushes everything (sec-tick, bind.value.resync). -/
inductive Mt where
  | cb (n : Nat) (L : Path) (run : Nat)
  | drain (gen : Nat)
  | tick
deriving Repr

/-- A run of the function of an `{#await}`: its number, the value of the expression, whether it was settled. -/
structure Run where
  id : Nat
  v : Val
  done : Bool
deriving Repr, Inhabited

/-- Why an operation ended before its end: an exception that no boundary handled left it, or a flush reached the limit of
    batch.depth-limit (the bound of the model). -/
inductive Halt where
  | threw (v : Val)
  | depth
deriving Repr, DecidableEq

/-- The machine. `dead`: it is unmounted. `sync`: a `flushSync()` runs. `batch`: there is a current batch. `runs` has the last run
    of the `{#await}` at each place, `proms` how a promise was settled, and `regs` the callbacks that wait for one. -/
structure W where
  /-- the values before the first write of the batch ([[Previous]], sec-batch) -/
  prev : Sto := .empty
  /-- the values that teardown functions see while a flush runs (TeardownView, sec-teardown-view) -/
  seen : Option Sto := none
  /-- the boundaries whose content is being destroyed, because they took an exception -/
  dying : List Path := []
  S : Sto
  t : Nd
  dead : Bool := false
  evs : List Ev := []
  halt : Option Halt := none
  batch : Bool := false
  sync : Bool := false
  tasks : List Task := []
  queue : List Mt := []
  gen : Nat := 0
  next : Nat := 0
  runs : List (Path × Run) := []
  proms : List (Nat × Bool × Val) := []
  regs : List (Nat × Path × Nat) := []
  /-- the blocks that RunEagerBlocks has re-run since the last commit, in the order of their first re-run: that of [[CommitActions]] -/
  cq : List BName := []
  /-- an effect has been scheduled in the batch that is being traversed, which is then traversed again (step 5.d of sec-processbatch) -/
  more : Bool := false
  /-- the function of an effect has written a variable during this traversal -/
  wrote : Bool := false
  /-- the boundaries whose reset function has been called in the event that is being dispatched (`resetH` of package 00-front-27) -/
  used : List Src := []

/-- More side effects. -/
def W.add (w : W) (evs : List Ev) : W := { w with evs := w.evs ++ evs }

/-- The signals and the tree. -/
def W.m (w : W) : M := ⟨w.S, w.t⟩

/-- The same with other signals and another tree, and the lists of [[Reactions]] that this tree needs (`Sto.sync` of package 00-front-22). -/
def W.at (w : W) (m : M) : W := { w with S := m.S.sync m.t, t := m.t }

/-- The same for a write outside of a flush, which changes no list of [[Reactions]]. -/
def W.put (w : W) (m : M) : W := { w with S := m.S, t := m.t }

/-- A task of the runtime: it runs in a microtask, or before `flushSync()` returns. -/
def W.push (w : W) (t : Task) : W :=
  { w with tasks := w.tasks ++ [t], queue := if w.tasks.isEmpty && !w.sync then w.queue ++ [.drain w.gen] else w.queue }

/-- A binding waits for the next tick. -/
def W.tick (w : W) : W := { w with queue := w.queue ++ [.tick] }

/-- There is a batch from now on, which a microtask flushes (sec-scheduleflush). -/
def W.ensure (w : W) : W := if w.batch then w else
  let w := { w with batch := true, prev := w.S }
  if w.sync then w else w.push .flush

/-- The `{#await}` at a place, if it is not destroyed. -/
def W.awt (w : W) (L : Path) : Option Awt := if w.dead then none else (awts w.t).find? (·.L == L)

/-- The boundary at a place, if it is not destroyed. -/
def W.bnd (w : W) (L : Path) : Option Bnd := if w.dead then none else (bnds w.t).find? (·.L == L)

/-- When the boundary was created: the version of a variable that only its creation writes. -/
def W.born (w : W) (b : Bnd) : Nat := w.S.ver (.get b.req)

/-- The boundary at a place, if it is the one for which a task was queued: the task of a destroyed boundary does nothing. -/
def W.same (w : W) (L : Path) (i : Nat) : Option Bnd := (w.bnd L).filter fun b => w.born b = i

/-! ## Changes of a block at once -/

/-- A write of the runtime to one of its variables, with the marks (sec-internalset). -/
def wr (p : Phase) (s : Src) (v : Val) (m : M) : M :=
  let r := m.S.set (.get s) ⟨v, none⟩
  ⟨r.1, m.t.map (markM p m.S r.2)⟩

/-- The block selects its branch by the variable `s`. -/
def selects (s : Src) : CE → Bool
  | .eq (.get x) _ => x = s
  | _ => false

/-- Only the blocks that select by `s` wait for a visit. -/
def aimM (s : Src) : Mk :=
  ⟨(todoM false).r, fun r => { r with x := { r.x with todo := selects s r.e } }, (todoM false).e⟩

/-- Visits until none waits, at most `n`. -/
def go (p : Phase) : Nat → M → M × List Ev
  | 0, m => (m, [])
  | n + 1, m => match stp none m.S m.t with
    | none => (m, [])
    | some q =>
      let r := go p n ⟨q.S, q.n (markM p m.S q.ws)⟩
      (r.1, q.evs ++ r.2)

/-- The order of the tests of the traversal is kept while other blocks run: their marks are put aside (`eag` is not used in a traversal), -/
def stashM : Mk :=
  let g : Eff → Eff := fun x => { x with todo := false, eag := if x.todo then some 2 else x.eag }
  ⟨fun r => { r with x := g r.x }, fun r => { r with x := g r.x }, fun x => { x with x := g x.x }⟩

/-- and come back. -/
def unstashM : Mk :=
  let g : Eff → Eff := fun x => { x with todo := x.eag == some 2, eag := if x.eag = some 2 then none else x.eag }
  ⟨fun r => { r with x := g r.x }, fun r => { r with x := g r.x }, fun x => { x with x := g x.x }⟩

/-- `switch` when nothing else waits for a visit. -/
def switch0 (p : Phase) (ws : List (Src × Val)) (s : Src) (m : M) : M × List Ev :=
  let m1 := ws.foldl (fun m x => wr p x.1 x.2 m) m
  go p (m1.t.size + 1) ⟨m1.S, m1.t.map (aimM s)⟩

/-- **UpdateBranchSlot at once** (sec-updatebranchslot): the variables `ws` are written, and then the blocks that select by `s` run. In a traversal the effects that still wait
    for a visit wait for it afterwards, too. -/
def switch (p : Phase) (ws : List (Src × Val)) (s : Src) (m : M) : M × List Ev :=
  if p = .trav then
    let q := switch0 p ws s ⟨m.S, m.t.map stashM⟩
    (⟨q.1.S, q.1.t.map unstashM⟩, q.2)
  else switch0 p ws s m

/-- The mode of a boundary that shows nothing. -/
def gone : Val := .num 1

/-- A boundary takes an exception (sec-boundaryhandleerrornow): it destroys what it shows, whose teardowns are not among the
    side effects of this, and queues its task. -/
def takes (p : Phase) (b : Bnd) (v : Val) (w : W) : W :=
  (w.at (switch p [(b.mode, gone)] b.mode w.m).1).push (.fail b.L (w.born b) v)

/-- The boundaries of the tree `o` whose content can throw to them: a pending snippet that was rendered is not content of its own
    boundary (svelte-boundary.catch.update). -/
def W.holders (w : W) (o : Nd) : List Bnd := if w.dead then [] else (bnds o).filter fun b => (w.S.val (.get b.mode)).v != .num 3

/-- **The boundary that takes an exception of a derived** (step 4 of sec-handleerror, svelte-boundary.catch.update-outside-derived): `v` was thrown at `P` and
    has passed the deriveds with the numbers `Val.notes`. The innermost of them whose owner has a boundary around it passes it there, and the code that read it goes on.
    A derived whose instance is not in the tree `o` throws it to its reader. -/
def W.owned (w : W) (o : Nd) (P : Path) (v : Val) : Option Bnd := (Val.notes 8 v).1.findSome? fun m =>
  (o.specs.find? fun s => s.l = ownM && under s.t.1 P && match s.fn with
    | [.log i _] => i = m
    | _ => false).bind fun s => nearest none s.t.1 (w.holders o)

/-- The derived that threw belongs to a component that is not in the tree any more: InvokeErrorBoundary does nothing (step 1 of sec-invokeerrorboundary), so the code that read it goes on with
    `undefined`. This is so when a function reads the derived again after its exception has removed the content that the function belongs to. -/
def W.orphan (w : W) (v : Val) : Bool := (Val.notes 8 v).1.head?.any fun m => !(w.t.specs.any fun s => s.l = ownM && match s.fn with
    | [.log i _] => i = m
    | _ => false)

/-- The boundary `b` of the tree `o` takes an exception: first the teardown functions of its content run (`f` is what follows from side effects). One of them can throw
    too; the same boundary takes that exception (reactivity.error.teardown). -/
def catches (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (ex : List Tag) (b : Bnd) (v : Val) (w : W) : W :=
  if w.dying.contains b.L then w.push (.fail b.L (w.born b) (plain v)) else
  if (w.S.val (.get b.mode)).v = gone then w else
  let w1 := f o (contentStops o b ex) { w with dying := b.L :: w.dying }
  let w2 := { w1 with dying := w.dying }
  if w2.halt.isSome then w2 else takes p b (plain v) w2

/-- **InvokeErrorBoundary for the boundaries of the tree `o`** (sec-invokeerrorboundary): the boundary around the owner of the derived that threw (`W.owned`), or else the
    innermost one around `P` that is able to handle errors takes the exception, or it is the outcome. `ex` are the effects whose teardown has run. -/
def raise (f : Nd → List Ev → W → W) (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) : W :=
  match (w.owned o P v).or (nearest no P (w.holders o)) with
  | none => { w with halt := some (.threw (plain v)) }
  | some b => catches f p o ex b v w

/-- An `{#await}` ran its function: the place and the value of its expression. -/
def awaitOf : Ev → Option (Path × Val)
  | .log (some t) l v => if l = awaitL then some (t.1, v) else none
  | _ => none

/-- **An exception that IsDirty meets does not reach the effect that is asked** (sec-handleerror, svelte-boundary.catch.update-outside-derived): the boundary around the owner of the derived takes it,
    or it leaves the flush. -/
def refuse (f : Nd → List Ev → W → W) (p : Phase) (P : Path) (y : Path × Val) (w : W) : W :=
  match (w.owned w.t P y.2).or (nearest none y.1 (w.holders w.t)) with
  | some b => catches f p w.t [] b y.2 w
  | none => { w with halt := some (.threw (plain y.2)) }

/-- A side effect that starts something of a `prog`, or gives the function of a handler: its effect ran or it is destroyed, or the condition of a handler
    was evaluated. -/
def stirs : Ev → Bool
  | .pre _ l => l = readL
  | .stop _ l => l = prgM
  | .log _ l _ => l = latchL
  | _ => false

/-- Side effects that need `absorb`. -/
def loud (evs : List Ev) : Bool := evs.any fun e => (markOf e).isSome || (awaitOf e).isSome || stirs e

/-- The callbacks of a run of an `{#await}` with the promise `n` (steps 8.c.iv to vi of sec-createawaitblock): they wait, or a
    microtask calls one if the promise is settled. While a component is hydrated (`hy`), the pending fragment is there already. -/
def W.listen (w : W) (hy : Bool) (L : Path) (n : Nat) : W :=
  let i := w.next
  let w := { w with next := i + 1, runs := (L, ⟨i, .prom n, false⟩) :: w.runs.filter (·.1 != L) }
  let w := if (w.proms.lookup n).isSome then { w with queue := w.queue ++ [.cb n L i] } else { w with regs := w.regs ++ [(n, L, i)] }
  if hy then w else w.push (.pend L i)

/-- An `{#await}` has run its function, with the value `x.2` (steps 8.c and 8.d of sec-createawaitblock). `f` is what follows from
    the side effects of a change. -/
def hear (f : Nd → List Ev → W → W) (hy : Bool) (p : Phase) (w : W) (x : Path × Val) : W := match w.halt, w.awt x.1 with
  | none, some a => match x.2 with
    | .prom n => w.listen hy x.1 n
    | v =>
      -- step 8.d: not a thenable
      let w := { w with next := w.next + 1, runs := (x.1, ⟨w.next, v, true⟩) :: w.runs.filter (·.1 != x.1) }
      if (w.S.val (.get a.st)).v = .num 2 && (w.S.val (.get a.val)).v = v then w else
      -- in RunEagerBlocks the branch is created outside of the document until the commit, as that of any other block
      if p = .user then w.put (wr p a.st (.num 2) (wr p a.val v w.m)) else
      let w := { w with more := w.more || decide ((w.S.val (.get a.st)).v = Val.num 2) }
      let q := switch p [(a.val, v), (a.st, .num 2)] a.st w.m
      f w.t q.2 (w.at q.1)
  | _, _ => w

/-! ## Effects with statements -/

/-- The values that a teardown function reads (sec-teardown-view): during a flush those from before the writes that led to it. -/
def W.view (w : W) : Sto := match w.seen with
  | none => w.S
  | some q => ⟨fun c => if q.ver c = 0 then w.S.val c else q.val c, w.S.ver, fun _ => none, w.S.now, []⟩

/-- The value of an expression in a function (`td`: a teardown function), and what the run read. -/
def W.look (w : W) (td : Bool) (e : CE) : W × V × Deps :=
  if td then (w, (Pkg00Front22.run e w.view).2.1, []) else let q := Pkg00Front22.run e w.S; ({ w with S := q.1 }, q.2.1, q.2.2)

/-- The signal `c` as in `S`. -/
def copy (c : CE) (S q : Sto) : Sto := { q with val := fun d => if d = c then S.val c else q.val d, ver := fun d => if d = c then S.ver c else q.ver d }

/-- The values without that of the signal `c`: a teardown function then reads the current one. -/
def Sto.without (c : CE) (q : Sto) : Sto := { q with ver := fun d => if d = c then 0 else q.ver d }

/-- The writes `ws` were made in the state `S`. RecordPreviousValue (sec-recordpreviousvalue): the batch keeps the value from before its first write, and the view has that value, also if a
    teardown function had removed it (`W.assign`). -/
def W.saw (S : Sto) (ws : List CE) (w : W) : W := ws.foldl (fun w c =>
  let q := if w.prev.ver c = 0 then copy c S w.prev else w.prev
  { w with prev := q, seen := w.seen.map (copy c q) }) w

/-- An assignment in a function that the runtime calls (sec-internalset, sec-capture). The value that a teardown function writes is the one that later teardown functions
    read, until another function writes the variable (sec-teardownwrite, effect.teardown.write). -/
def W.assign (p : Phase) (td : Bool) (s : Src) (x : V) (w : W) : W :=
  let w := { (if p = .out then w.ensure else w) with wrote := w.wrote || decide (p = Phase.trav) }
  let r := w.S.set (.get s) x
  if td then { w with S := r.1, t := w.t.map (markM p w.S r.2), prev := if w.prev.ver (.get s) = 0 then copy (.get s) w.S w.prev else w.prev, seen := w.seen.map (Sto.without (.get s)) }
  else { w.saw w.S r.2 with S := r.1, t := w.t.map (markM p w.S r.2) }

/-- The user effects of a nested effect that a user effect has created run in the next batch (reactivity.effect.nested-user-order): they are `dirty`, and the next batch has them. -/
def laterM (L : Path) : Mk :=
  ⟨id, id, fun x => if x.spec.k = .user && under L x.spec.t.1 && x.x.st = .dirty then { x with x := { x.x with nx := some .dirty } } else x⟩

/-- The state of a run: the machine, the statements that were evaluated, the exception that ended it, the reads with the versions that they had, and the writes. -/
structure PS where
  w : W
  done : List Nat := []
  err : Option Val := none
  rd : Deps := []
  ws : List CE := []

/-- An exception that no boundary has handled inside of a call is one of the function that made the call. -/
def PS.caught (a : PS) : PS := match a.w.halt, a.err with
  | some (.threw v), none => { a with w := { a.w with halt := none }, err := some v }
  | _, _ => a

/-- The content of a boundary is created anew (sec-createboundarycontent), or its failed snippet, in place of what it shows. `f` is what follows from side effects. -/
def show1 (f : Nd → Option Path → List Ev → W → W) (p : Phase) (no : Option Path) (b : Bnd) (mode : Nat) (w : W) : W :=
  let q := switch p [(b.mode, .num mode)] b.mode w.m
  f w.t no q.2 (w.ensure.at q.1)

/-- `reset()` (svelte-boundary.reset): the failed snippet is removed and the content is created anew, at once. A second call for the
    same exception does nothing. -/
def reset1 (f : Nd → Option Path → List Ev → W → W) (p : Phase) (b : Bnd) (w : W) : W :=
  if (w.S.val (.get b.mode)).v = .num 2 then
    let q := switch p [(b.mode, gone)] b.mode w.m
    let w1 := f w.t none q.2 (w.at q.1)
    if w1.halt.isSome then w1.ensure else show1 f p none b 0 w1
  else w.add [.log none noopL .undef]

/-- **The statements `as` without the first `k` of the function of an effect** (`td`: of its teardown function), from the number `i` on. The jumps are those of handlers (`encL` of package
    00-front-25). An assignment to the cell of a nested effect creates it (effect.pre.immediate, sec-createusereffect), and one to the variable of a reset function calls it. -/
def execP (f : Nd → List Ev → W → W) (p : Phase) (td : Bool) (P : Prg) : Nat → Nat → List CAct → PS → PS
  | _, _, [], a => a
  | k + 1, i, c :: as, a => execP f p td P (match c with | .log l _ => if l = guardL then k + 1 else k | _ => k) (i + 1) as a
  | 0, i, .skip :: as, a => execP f p td P 0 (i + 1) as a
  | 0, i, .set s e :: as, a =>
    if a.w.halt.isSome || a.err.isSome then a else
    if P.isKid s then
      let q := switch p [(s, .num 1)] s a.w.m
      let q := if p = .user then (⟨q.1.S, q.1.t.map (laterM P.t.1)⟩, q.2) else q
      execP f p td P 0 (i + 1) as { a with w := f a.w.t q.2 (a.w.at q.1) }.caught
    else match (bnds a.w.t).find? (·.req = s) with
    | some b => execP f p td P 0 (i + 1) as { a with w := reset1 (fun o _ evs w => f o evs w) p b a.w }.caught
    | none =>
      let q := a.w.look td e
      execP f p td P 0 (i + 1) as { a with w := q.1.assign p td s q.2.1, ws := a.ws ++ (q.1.S.set (.get s) q.2.1).2 }
  | 0, i, .log l e :: as, a =>
    if a.w.halt.isSome || a.err.isSome then a else
    let q := a.w.look td e
    let a := { a with w := q.1, done := i :: a.done, rd := a.rd ++ q.2.2 }
    if l = guardL then match thrown q.2.1.v with
      | none => execP f p td P 0 (i + 1) as a
      | some v => match a.w.owned a.w.t P.t.1 v with
        | some b => execP f p td P 0 (i + 1) as { a with w := catches f p a.w.t [] b v a.w }
        | none => if a.w.orphan v then execP f p td P 0 (i + 1) as a else { a with err := some v }
    else match l % 8 with
      | 0 => execP f p td P 0 (i + 1) as { a with w := a.w.add [.log (some P.reader) (l / 8) q.2.1.v] }
      | 4 => { a with err := some (.num (l / 8)) }
      | 5 => execP f p td P (if q.2.1.v.truthy then 0 else l / 8) (i + 1) as a
      | 6 => execP f p td P (l / 8) (i + 1) as a
      | _ => execP f p td P 0 (i + 1) as a

/-- **RunTeardown** (sec-runteardown), if the last run returned a function. Its exception goes to the boundary around the effect. -/
def runTd (f : Nd → List Ev → W → W) (p : Phase) (w : W) (P : Prg) : W :=
  if w.halt.isNone && decide ((w.S.val (.get (P.cell 1))).v = .num 1) then
    let a := execP f p true P 0 0 P.td { w := w.put (wr p (P.cell 1) .undef w.m) }
    match a.err with
    | none => a.w
    | some v => raise f p a.w.t none [] P.t.1 v a.w
  else w

/-- The effect of a `prog` reads what the run has read (`sites`), and has run. `nx` is the mark that the next batch had for it, and `own` whether the run has
    changed what it read (sec-scheduleselfinvalidation). -/
def W.track (p : Phase) (s : Spec) (nx own : Option Stat) (w : W) : W := if s.k = .pre ∨ s.k = .user then
  let r := runFn (some s.t) (s.k != .pre) s.fn w.S
  let o := keepNx own (selfNx r.S (fnExp s.fn) r.deps r.ws)
  let x : Eff := if p = .user then ⟨.clean, keepNx nx o, r.deps, false, none⟩ else ⟨o.getD .clean, nx, r.deps, false, none⟩
  ({ w with more := w.more || (decide (p = .trav) && o.isSome) } : W).at ⟨r.S, w.t.map (withE (markM p w.S r.ws) s true x)⟩
  else w

/-- Writes of the runtime to its cells. -/
def W.cells (p : Phase) (ss : List Src) (v : Val) (w : W) : W := ss.foldl (fun w s => w.put (wr p s v w.m)) w

/-- The `prog` is in the tree, and is the one that was created with the version `n`. -/
def W.has (w : W) (P : Prg) (n : Nat) : Bool := !w.dead && (prgs w.t).any (·.t = P.t) && w.S.ver (.get P.c) = n

/-- The mark of a `prog` has run: from now on its teardown function runs when it is destroyed. -/
def W.settle (P : Prg) (w : W) : W := match w.t.specs.find? fun s => s.t = P.t && s.l = prgM && s.k = .destroy with
  | some s => w.put ⟨w.S, w.t.map (withE .id s true ⟨.clean, none, [], false, none⟩)⟩
  | none => w

/-- Before the function runs (steps 3 and 4 of sec-runeffect): the nested effects of the last run are destroyed in the order of their creation, then the teardown function runs. The
    effect depends on nothing now. -/
def before (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (s : Spec) (nx : Option Stat) (w : W) : W :=
  runTd f p ((List.range P.nk).foldl (fun w i =>
    if w.halt.isNone && decide ((w.S.val (.get (P.kid i))).v = .num 1) then f w.t (switch p [(P.kid i, .undef)] (P.kid i) w.m).2 (w.at (switch p [(P.kid i, .undef)] (P.kid i) w.m).1)
    else w) ((w.cells p ((List.range P.code.length).map P.site) .undef).track p s nx none)) P

/-- The end of the run `a` (steps 6 to 9 of sec-updatereaction): the effect depends on what the run has read, if it is still there (`on`). -/
def commitP (p : Phase) (P : Prg) (s : Spec) (nx : Option Stat) (on : Bool) (a : PS) : W :=
  if on then (a.w.cells p (a.done.reverse.map P.site) (.num 1)).track p s nx (selfNx a.w.S (fnExp P.code) a.rd a.ws) else a.w

/-- Then the exception goes to the boundary around the effect, unless the effect is destroyed (reactivity.error.effect-destroyed); or there is a teardown function from now on, which runs
    at once if the effect is destroyed (step 8 of sec-runeffect). -/
def finish (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (s : Spec) (on : Bool) (err : Option Val) (w : W) : W := match err with
  | some v => if w.halt.isSome || !on then w else raise f p w.t none [s.t] P.t.1 v w
  | none => if P.td.isEmpty || w.halt.isSome then w else
    if on then (w.put (wr p (P.cell 1) (.num 1) w.m)).settle P else runTd f p (w.put (wr p (P.cell 1) (.num 1) w.m)) P

/-- **RunEffect for a `prog`** (sec-runeffect, sec-updatereaction), whose effect in the tree is `s`. The last component are the sources that it wrote. -/
def runPrg (f : Nd → List Ev → W → W) (p : Phase) (P : Prg) (s : Spec) (w : W) : W × List CE :=
  let n := w.S.ver (.get P.c)
  let nx := ((w.t.ends.find? fun x => decide (x.spec = s)).bind (·.x.nx))
  let w := before f p P s nx w
  if w.halt.isSome || !w.has P n then (w, []) else
  let a := execP f p false P 0 0 P.code { w := w }
  let on := a.w.has P n
  (finish f p P s on a.err (commitP p P s nx on a), a.ws)

/-- The function of a handler attribute next to a spread attribute is chosen when the attributes are updated: its variable gets the condition. -/
def latch (p : Phase) (w : W) (t : Tag) (v : Val) : W := match w.t.ends.find? fun x => x.spec.t = t && x.spec.l = latchL with
  | some x => match x.spec.fn with
    | .set s _ :: _ => w.put (wr p s v w.m)
    | _ => w
  | none => w

/-- What the runtime does for a side effect, in their order. `o` is the tree before them. The function of a `$effect.pre` with statements, and a teardown function, run here; a boundary of
    `news` that took an exception destroys its content; an `{#await}` waits for its promise; an exception of a derived goes to the boundary around its owner. -/
def deed (f : Nd → List Ev → W → W) (hy : Bool) (p : Phase) (o : Nd) (news : List Bnd) (w : W) (e : Ev) : W := match e with
  | .pre t l => if l = readL then match (prgs w.t).find? (·.reader = t), w.t.ends.find? (·.spec.t = t) with
      | some P, some x => (runPrg f p P x.spec w).1
      | _, _ => w
    else w.add [e]
  | .stop t l => if l = prgM then match (prgs o ++ prgs w.t).find? (·.t = t) with
      | some P => runTd f p w P
      | none => w
    else w.add [e]
  | .log (some t) l v =>
    if l = tookL then match news.find? (·.L == t.1) with
      | some b =>
        let w := ((prgs w.t).filter fun P => under b.L P.t.1).foldl (runTd f p) (w.add [e])
        if w.halt.isSome then w else takes p b (plain v) w
      | none => w.add [e]
    else if l = awaitL then hear f hy p (w.add [e]) (t.1, v)
    else if l = latchL then latch p w t v
    else if l = ownM then match w.owned o t.1 v with
      | some b => catches f p o [t] b v w
      | none => w
    else w.add [e]
  | _ => w.add [e]

/-- The side effect belongs to the content of a boundary that has just been destroyed: it did not happen. -/
def W.mute (w : W) (e : Ev) : Bool := match e with
  | .stop _ _ => false
  | _ => match evPath e with
    | none => false
    | some P => (bnds w.t).any fun b => under b.L P && (w.S.val (.get b.mode)).v = gone

/-- The teardown function of the last run of the effect `t` of `o`. -/
def lastStop (o : Nd) (t : Option Tag) : List Ev := ((o.ends.find? fun x => some x.spec.t = t).map fun x => (Ev.stop x.spec.t x.spec.l, x.spec.td)).toList.filterMap fun x =>
  if x.2 then some x.1 else none

/-- The place of the effect whose function had the side effect. -/
def evTag : Ev → Option Tag
  | .log t _ _ => t
  | _ => none

/-- One after the other, until an exception leaves the operation. `t` is an effect that its own function has destroyed, by an exception of a derived: the function goes on, and then
    the teardown function that it returns runs (step 8.b of sec-runeffect). -/
def deeds (g : W → Ev → W) (o : Nd) : Option Tag → List Ev → W → W
  | t, [], w => if w.halt.isSome then w else w.add (lastStop o t)
  | t, e :: es, w => if w.halt.isSome then w else
    if t.isSome && evTag e = t then deeds g o t es (g w e) else
    let w := w.add (lastStop o t)
    if w.mute e then deeds g o none es w else
    deeds g o (match e with
      | .log t l _ => if l = ownM then t else none
      | _ => none) es (g w e)

/-- An exception of a derived that the boundary around its owner takes does not end the code that read it: it gets another label. -/
def W.ownEv (w : W) (o : Nd) (e : Ev) : Ev := match e, markOf e with
  | .log t _ _, some x => if (w.owned o x.1.1 x.2).isSome then .log t ownM x.2 else e
  | _, _ => e

/-- **What follows from side effects** in which effects threw, an `{#await}` ran its function, or an effect with statements ran or was destroyed. `o` is the tree before them, and `no` a
    boundary that does not handle an exception that leaves the new content. The first argument bounds the nesting. -/
def absorb (hy : Bool) (p : Phase) : Nat → Nd → Option Path → List Ev → W → W
  | 0, _, _, _, w => { w with halt := some .depth }
  | k + 1, o, no, evs, w =>
    if !loud evs then w.add evs else
    let f := fun o evs w => absorb hy p k o none evs w
    let old := bnds o
    let news := (bnds w.t).filter fun b => !old.any (·.L == b.L)
    let r := scan w.t news evs.length [] (evs.map (w.ownEv o))
    let w := deeds (deed f hy p o news) w.t none r.1 w
    match r.2.2, w.halt with
    | some x, none =>
      let w := ((prgs w.t).filter fun P => !(prgs o).any (·.t = P.t)).foldl (runTd f p) w
      if w.halt.isSome then w else raise f p o no (started evs) x.1.1 x.2 w
    | _, _ => w

/-- A bound of the nesting of `absorb`. -/
def deepest : Nat := 64

/-! ## Batches -/

/-- The user effects that a visit with the tree `t` afterwards has collected (sec-traverseeffecttree): the visited one, or those that were created, in the order of the tree. -/
def collected (c tags : List Spec) (t : Nd) : List Spec := c ++ t.ends.filterMap fun x =>
  if !c.contains x.spec && (tags.contains x.spec || (!x.ran && !x.x.todo)) then some x.spec else none

/-- The effects in the functions of effects wait for a visit if one of the effects around them does: the traversal passes only over branches in which nothing is scheduled
    (reactivity.effect.traversal-skips-clean-branches), and a nested effect is in no branch of its own. `ps` are the places of the outermost effects that wait. -/
def enterM (ps : List Path) : Mk :=
  ⟨id, id, fun x => if x.spec.l = readL && ps.any (under · x.spec.t.1) then { x with x := { x.x with todo := true } } else x⟩

/-- The start of a traversal (`resN` of package 00-front-22). -/
def enter (t : Nd) : Nd :=
  let t := resN (t.any fun _ x => x.busy) t
  t.map (enterM (t.ends.filterMap fun x => if x.spec.l = readL && x.x.todo then some x.spec.t.1.dropLast else none))

/-- The visits of a round (`visits` of package 00-front-22). A write of the runtime schedules the effects that it reaches in this batch, which is then traversed again. One of the function
    of an effect does not: those that the traversal has visited already run in the next batch, after the user effects of this one (reactivity.effect.invalidated-during-traversal). -/
def visitsE : Nat → W → List Spec → Bool → W × List Spec × Bool
  | 0, w, c, again => (w, c, again)
  | n + 1, w, c, again => match stp none w.S w.t with
    | none => (w, c, again)
    | some q =>
      let w' := w.at ⟨q.S, q.n (markM .trav w.S q.ws)⟩
      match (w.t.ends.find? fun x => (q.evs.head?.bind evPlace) = some x.spec.t).bind fun x => (asked x w.S).map (x.spec.t.1, ·) with
      | some y =>
        let w' := refuse (fun o evs w => absorb false .trav deepest o none evs w) .trav y.1 y.2 w'
        if w'.halt.isSome then (w', c, true) else visitsE n w' c true
      | none =>
      let again := again || q.again || w.t.any fun e x => hits w.S q.ws e x.deps && x.st != .dirty
      if loud q.evs then
        let w2 := absorb false .trav deepest w.t none q.evs w'
        let c' := collected c q.tags w2.t
        if w2.halt.isSome then (w2, c', true) else visitsE n w2 c' again
      else visitsE n (w'.add q.evs) (collected c q.tags w'.t) again

/-- Step 5 of ProcessBatch (sec-processbatch): rounds until no effect is scheduled in the batch, at most `n`. What the functions of effects have written during the last traversal schedules
    the effects that it had visited before in the next batch. -/
def roundsE : Nat → W → W × List Spec
  | 0, w => ({ w with halt := some .depth }, [])
  | n + 1, w =>
    let o := visitsE w.t.size { w with t := enter w.t, more := false, wrote := false } [] false
    if o.1.halt.isSome then (o.1, [])
    else if o.2.2 || o.1.more || (!o.1.wrote && o.1.t.waitT) then roundsE n o.1
    else (o.1, o.2.1)

/-- The statements of a function up to the one that throws, with the exception (step 5 of sec-updatereaction). `h` says whether an exception ends the function: one of a
    derived that the boundary around its owner takes does not. -/
def cutFn (h : Val → Bool) : List CAct → Sto → List CAct × Option Val
  | [], _ => ([], none)
  | .log l e :: as, S =>
    let q := Pkg00Front22.run e S
    match if l = guardL then (thrown q.2.1.v).filter h else none with
    | some v => ([.log l e], some v)
    | none => let r := cutFn h as q.1; (.log l e :: r.1, r.2)
  | .set s e :: as, S =>
    let q := Pkg00Front22.run e S
    let r := cutFn h as (q.1.set (.get s) q.2.1).1
    (.set s e :: r.1, r.2)
  | .skip :: as, S => let r := cutFn h as S; (.skip :: r.1, r.2)

/-- Every exception ends the function. -/
def ends1 : Val → Bool := fun _ => true

/-- A guard of a block that a user effect has marked, and that throws now. One that was dirty before waits for the next batch (reactivity.effect.eager-block). -/
def alarm (w : W) : Option (Path × Val) := w.t.ends.findSome? fun x =>
  if (x.spec.l = guardB || x.spec.l = guardK) && x.x.st != .dirty && x.x.nx.isSome then
    x.spec.fn.findSome? fun
      | .log _ e => (thrown (pv w.S e).v).map fun v => (x.spec.t.1, v)
      | _ => none
  else none

/-- The branch is that of `{@attach e}` with a value that changes (`managed` of package 00-front-25). -/
def isManaged : List Tm → Bool
  | [.comp _ script _] => script.any fun
    | .state (.lit (.prom n)) => n = 4294967295
    | _ => false
  | _ => false

mutual
/-- The blocks that stand for such an attachment. -/
def aside : Nd → List BName
  | .text _ => []
  | .el _ _ _ kids => asideL kids
  | .blk b L _ born _ _ items => (if isManaged (b.body 0) then [(L, born)] else []) ++ asideL items
  | .item _ _ _ _ kids => asideL kids
  | .inst _ _ _ tpl _ => asideL tpl

/-- `aside` of a list. -/
def asideL : List Nd → List BName
  | [] => []
  | n :: ns => aside n ++ asideL ns
end

/-- The next block of RunEagerBlocks: the first one of the list `o` that is still to run (`nextE` of package 00-front-22). Blocks
    that only the change of an `{#await}` or a boundary has marked are not in the list; they come last, in tree order. An attachment is no block, and waits for the next batch. -/
def nextB (t : Nd) (o : List BName) : Option (BName × List BName) :=
  let o' := fun o : List BName => o.filter fun k => !(aside t).contains k
  (nextE t (o' o)).or (nextE t (o' t.eags))

mutual
/-- The effects that are in no branch that is skipped. -/
def here : Nd → List ENd
  | .text _ => []
  | .el _ _ _ kids => hereL kids
  | .blk _ _ _ _ _ _ items => hereL items
  | .item _ _ _ h kids => if h then [] else hereL kids
  | .inst _ _ pres tpl lates => pres ++ hereL tpl ++ lates

/-- `here` of a list. -/
def hereL : List Nd → List ENd
  | [] => []
  | n :: ns => here n ++ hereL ns
end

/-- An `{#await}` that the writes of a user effect have marked, outside of the branches that are skipped, and with no block around it that is still to
    run (step 1.b of sec-runeagerblocks). -/
def W.woken (w : W) : Option Spec := ((here w.t).find? fun x =>
  x.spec.l = awaitL && x.x.st != .dirty && x.x.nx.isSome && !w.t.eags.any fun b => under b.1 x.spec.t.1).map (·.spec)

/-- Only the effect `s` waits for a visit, now. -/
def wakeM (s : Spec) : Mk :=
  ⟨(todoM false).r, (todoM false).b, fun x => if x.spec = s then { x with x := { x.x.next with todo := true } } else (todoM false).e x⟩

/-- The names in `a` that are not in `b`. -/
def newB (a b : List BName) : List BName := a.filter fun k => !b.contains k

/-- The block that the step for `k` re-runs: its outermost ancestor that is still to run, or `k` itself. -/
def outer (t : Nd) (k : BName) : BName := (t.eags.find? fun b => under b.1 k.1).getD k

/-- A block has recorded its commit action (sec-updatebranchslot): once, at the place of the first time. -/
def W.commits (w : W) (k : BName) : W := { w with cq := if w.cq.contains k then w.cq else w.cq ++ [k] }

mutual
/-- The record of the block with the name `k`. -/
def recN (k : BName) : Nd → Option Rec
  | .text _ => none
  | .el _ _ _ kids => recL k kids
  | .blk _ L _ born _ r items => if (L, born) = k then some r else recL k items
  | .item _ _ _ _ kids => recL k kids
  | .inst _ _ _ tpl _ => recL k tpl

/-- `recN` in a list. -/
def recL (k : BName) : List Nd → Option Rec
  | [] => none
  | n :: ns => (recN k n).or (recL k ns)
end

/-- The expression of the block `k` makes a new array: its variable changes, so that this run has another array than the last one, although nothing that the
    expression of the program reads has changed. -/
def renew (k : BName) (w : W) : W := match (recN k w.t).map (fun r : Rec => r.e) with
  | some (CE.un .key (.cond (.eq (.get z) (.lit (.prom n))) _ _)) =>
    if n = freshP then w.put (wr .user z (if (w.S.val (.get z)).v = .undef then .num 1 else .undef) w.m) else w
  | _ => w

/-- What follows from side effects, for the first time. -/
def after (hy : Bool) (p : Phase) (o : Nd) (evs : List Ev) (w : W) : W := absorb hy p deepest o none evs w

/-- RunEagerBlocks (sec-runeagerblocks, `eloop` of package 00-front-22), at most `n` re-runs, in the order `o` in which MarkReactions
    found the blocks. A block whose expression throws passes the exception on. An `{#await}` is a block too: it evaluates its expression, waits for the
    promise or selects its then clause, and the blocks of its clauses follow at once. -/
def eagerE : Nat → List BName → W → W
  | 0, _, w => w
  | n + 1, o, w =>
    if w.halt.isSome then w else match alarm w with
    | some (P, v) => eagerE n o (raise (after false .user) .user w.t none [] P v w)
    | none => match w.woken with
      | some s =>
        let q := go .user 1 ⟨w.S, w.t.map (wakeM s)⟩
        let w' := absorb false .user deepest w.t none q.2 (w.at q.1)
        eagerE n (newB w'.t.eags w.t.eags ++ o) w'
      | none => match nextB w.t o with
        | none => w
        | some (k, ks) =>
          let w := renew (outer w.t k) w
          match stp (some k) w.S w.t with
          | none => w
          | some q => eagerE n (k :: ks ++ w.S.eager q.ws)
              (absorb false .user deepest w.t none q.evs ((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩))

/-- A bound of the re-runs. -/
def eagers (w : W) : Nat := (w.t.size + 1) * (w.t.size + 1)

/-- The side effects of a function, one after the other; an exception of a derived that did not end it goes to the boundary around the owner of the derived, and a reset function
    that it called at the place `rs` creates the content of its boundary. If the effect is destroyed by that, the teardown function that it returns runs at the end (step 8.b of sec-runeffect). -/
def tell (f : Nd → List Ev → W → W) (p : Phase) (s : Spec) : Nat → List (Nat × Bnd) → List Ev → W → W
  | i, rs, evs, w =>
    let w := (rs.filter fun x => x.1 = i).foldl (fun w x => if w.halt.isSome then w else reset1 (fun o _ evs w => f o (evs.filter fun e => match e with | .stop t _ => t != s.t | _ => true) w) p x.2 w) w
    match evs with
    | [] => if w.halt.isNone && s.td && (w.t.find s).isNone then w.add [.stop s.t s.l] else w
    | e :: es => if w.halt.isSome then w else tell f p s (i + 1) rs es (match markOf e with
      | none => w.add [e]
      | some x => match w.owned w.t s.t.1 x.2 with
        | some b => catches f p w.t [s.t] b x.2 w
        | none => w)

/-- The calls of reset functions in a function: how many side effects come before them, and the boundary. -/
def resetsOf (w : W) : Nat → List CAct → List (Nat × Bnd)
  | _, [] => []
  | i, .set s _ :: as => ((bnds w.t).find? (·.req = s)).toList.map (i, ·) ++ resetsOf w i as
  | i, .log _ _ :: as => resetsOf w (i + 1) as
  | i, .skip :: as => resetsOf w i as

/-- **The turn of a user effect** (step 1 of sec-runusereffects, `turn` of package 00-front-22). If its function throws, the exception
    goes to the innermost boundary around the effect. The function of a `prog` is that of `runPrg`. -/
def turnE (w : W) (s : Spec) : W := if w.halt.isSome then w else match w.t.find s with
  | none => w
  | some x =>
    if x.x.st = .dirty && x.x.nx = some .dirty then w else
    let d := dec x.e x.x w.S
    if !d.2 || s.k = .destroy then w.at (turn w.m s).1
    else match asked x w.S with
    | some y => refuse (after false .user) .user s.t.1 y { w with S := d.1.sync w.t }
    | none =>
      let S := d.1.sync w.t
      match (prgs w.t).find? fun P => s.l = readL && P.reader = s.t with
      | some P =>
        let r := runPrg (after false .user) .user P s ({ w with S := S }.add [.run s.t s.l w.t.dom])
        let w := if r.1.halt.isSome then r.1 else eagerE (eagers r.1) (S.eager r.2) r.1
        { w with t := w.t.map calmM }
      | none =>
      let c := cutFn (fun v => (w.owned w.t s.t.1 v).isNone) s.fn S
      let r := runFn (some s.t) true c.1 S
      let rs := resetsOf w 0 c.1
      let w1 := (w.saw S r.ws).add (x.stop ++ [.run s.t s.l w.t.dom])
      let w := match c.2 with
        | none =>
          let ds := if s.k = .user then r.deps else []
          tell (after false .user) .user s 0 rs r.evs
            (w1.at ⟨r.S, w.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)⟩)
        | some v =>
          let m : M := ⟨r.S, w.t.map (markM .user S r.ws)⟩
          let w := tell (after false .user) .user { s with td := false } 0 rs (r.evs.filter fun e => decide ((markOf e).map (·.2) ≠ some v)) (w1.at m)
          if w.halt.isSome then w else raise (after false .user) .user w.t none [s.t] s.t.1 v w
      let w := eagerE (eagers w) (S.eager r.ws) w
      { w with t := w.t.map calmM }

mutual
/-- The commit action of the block `k` alone (step 8 of sec-processbatch): what `comN` does for it. -/
def comB (k : BName) : Nd → List Ev × Nd
  | .text r => ([], .text r)
  | .el tag as click kids => let q := comBL k kids; (q.1, .el tag as click q.2)
  | .blk b L env n p r items =>
    if (L, n) = k then
      if p then (stopL (items.filter fun n => !(b.keys r.v.v).contains n.key), .blk b L env n false r (pick (b.keys r.v.v) items))
      else ([], .blk b L env n p r items)
    else let q := comBL k items; (q.1, .blk b L env n p r q.2)
  | .item i n s h kids => if h then ([], .item i n s h kids) else let q := comBL k kids; (q.1, .item i n s h q.2)
  | .inst L n pres tpl lates => let q := comBL k tpl; (q.1, .inst L n pres q.2 lates)

/-- `comB` in a list. -/
def comBL (k : BName) : List Nd → List Ev × List Nd
  | [] => ([], [])
  | n :: ns => let x := comB k n; let y := comBL k ns; (x.1 ++ y.1, x.2 :: y.2)
end

/-- The side effects of the commit (step 8 of sec-processbatch): the teardowns of the branches that leave the document, block by block in the order `cq` in
    which the blocks recorded their [[CommitActions]], then those of the other blocks. The document afterwards is that of `comN`. -/
def comEvs (cq : List BName) (n : Nd) : List Ev :=
  let r := cq.foldl (fun r k => let q := comB k r.2; (r.1 ++ q.1, q.2)) (([], n) : List Ev × Nd)
  r.1 ++ (comN r.2).1

/-- ProcessBatch (sec-processbatch), with at most `k` rounds. -/
def batchE (k : Nat) (w : W) : W :=
  let o := roundsE k { w with t := w.t.map openM, seen := some w.prev }
  if o.1.halt.isSome then o.1 else
  let c := comN o.1.t
  let w := after false .out o.1.t (comEvs o.1.cq o.1.t) ({ o.1 with cq := [] }.at ⟨o.1.S, c.2⟩)
  o.2.foldl turnE { w with prev := w.S }

/-- FlushBatch (sec-flushbatch): batches until nothing waits, at most `k`. -/
def flushE (r : Nat) : Nat → W → W
  | 0, w => if w.t.waits then { w with halt := some .depth } else { w with batch := false, seen := none }
  | k + 1, w => if w.halt.isSome then w else if w.t.waits then flushE r k (batchE r w) else { w with batch := false, seen := none }

/-! ## Tasks -/

/-- The content of a boundary is created anew (sec-createboundarycontent), or its failed snippet, in place of what it shows. -/
def reveal (no : Option Path) (b : Bnd) (mode : Nat) (w : W) : W := show1 (absorb false .out deepest) .out no b mode w

/-- A function that the runtime calls outside of a reaction, up to where it throws. -/
def callE (fn : List CAct) (w : W) : W × Option Val :=
  let c := cutFn ends1 fn w.S
  let r := runFn none true c.1 w.S
  let evs := r.evs.filter fun e => match e with
    | .log _ l _ => l != guardL
    | _ => true
  (if r.ws.isEmpty then (w.put ⟨r.S, w.t⟩).add evs else (w.ensure.put ⟨r.S, w.t.map (markM .out w.S r.ws)⟩).add evs, c.2)

/-- The error of a call of the reset function while `onerror` runs. -/
def resetErr : Val := .str "svelte_boundary_reset_onerror"

/-- A task of the runtime. For `fail` this is BoundaryFail (sec-boundaryfail). `f` is what follows when a pending clause is shown: the task
    calls `flushSync()`, unless one is running. -/
def task (f : W → W) (k : Nat) (w : W) (t : Task) : W := if w.halt.isSome then w else match t with
  | .flush => if w.batch then flushE k k w else w
  | .pend L i => match w.awt L, w.runs.lookup L with
    | some a, some r => if r.id = i && !r.done then
        let q := switch .out [(a.st, .num 1)] a.st w.m
        f (absorb false .out deepest w.t none q.2 (w.ensure.at q.1))
      else w
    | _, _ => w
  | .show L i => match w.same L i with
    | some b => reveal none b 0 w
    | none => w
  | .fail L i v => match w.same L i with
    | none => w
    | some b =>
      let w := w.ensure.at (wr .out b.err v w.m)
      let q := match b.onerror with
        | some fn =>
          -- a call of the reset function in `onerror` is an error (svelte-boundary.reset-in-onerror)
          let r := callE (fn.takeWhile fun a => match a with | .set s _ => decide (s ≠ b.req) | _ => true) w
          (r.1, r.2.or (if fn.any fun a => match a with | .set s _ => decide (s = b.req) | _ => false then some resetErr else none))
        | none => (w, none)
      match q.2 with
      | some u => raise (after false .out) .out q.1.t (some b.L) [] b.L u q.1
      | none => if b.hasF then reveal (some b.L) b 2 q.1 else q.1

/-- The tasks that are queued run, in their order (sec-term-microtask). -/
def drain (f : W → W) (k : Nat) (w : W) : W := w.tasks.foldl (task f k) { w with tasks := [], gen := w.gen + 1 }

/-- `flushSync()` (sec-flushsync): tasks and batches until there is none, at most `n`. -/
def syncE (k : Nat) : Nat → W → W
  | 0, w => if w.tasks.isEmpty && !w.batch then w else { w with halt := some .depth }
  | n + 1, w => if w.halt.isSome then w else if !w.tasks.isEmpty then syncE k n (drain id k w)
    else if w.batch then syncE k n (flushE k k w) else w

/-- `flushSync()` from outside of a flush. -/
def flushSync (k : Nat) (w : W) : W := { syncE k k { w with sync := true } with sync := w.sync }

/-- The run of the `{#await}` at a place is settled. -/
def W.finish (w : W) (L : Path) : W :=
  { w with runs := w.runs.map fun (x : Path × Run) => if x.1 = L then (x.1, { x.2 with done := true }) else x }

/-- The end of the callback of a promise. An exception that no boundary has handled destroys the content whose creation threw it. A promise that is rejected without a catch clause passes the
    reason to the boundary around the block (`ok`: it does not). -/
def gone1 (a : Awt) (ok : Bool) (v : Val) (w : W) : W :=
  if w.halt.isSome then w.at (switch .out [(a.st, .num 0)] a.st w.m).1
  else if ok then w else raise (after false .out) .out w.t none [] a.L v w

/-- The then clause with the value of the promise, or the catch clause with the reason (steps 8.c.iv and v of
    sec-createawaitblock). Without a catch clause the reason is an exception of the block. -/
def arrive (a : Awt) (ok : Bool) (v : Val) (w : W) : W :=
  let q := switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m
  let w := absorb false .out deepest w.t none q.2 (w.ensure.at q.1)
  gone1 a (ok || a.has) v w

/-- **A callback of a promise** (onFulfilled and onRejected of sec-createawaitblock): if its run is the last one and the block is not destroyed, the block shows
    the then or the catch clause (`arrive`), and everything is flushed. -/
def settled (k : Nat) (n : Nat) (L : Path) (i : Nat) (w : W) : W := match w.awt L, w.runs.lookup L, w.proms.lookup n with
  | some a, some r, some (ok, v) => if r.id != i then w else
    let w := arrive a ok v (w.finish L)
    let w' := flushSync k { w with halt := none }
    { w' with halt := w.halt.or w'.halt }
  | _, _, _ => w

/-- The microtasks run until there is none, at most `n`. -/
def microE (k : Nat) : Nat → W → W
  | 0, w => if w.queue.isEmpty then w else { w with halt := some .depth }
  | n + 1, w => if w.halt.isSome then w else match w.queue with
    | [] => w
    | .cb p L i :: q => microE k n (settled k p L i { w with queue := q })
    | .tick :: q => microE k n (flushSync k { w with queue := q })
    | .drain g :: q => microE k n (if g = w.gen then drain (flushSync k) k { w with queue := q } else { w with queue := q })

/-! ## Operations -/

/-- `reset()` (svelte-boundary.reset): the failed snippet is removed and the content is created anew, at once. A second call for the
    same exception does nothing. -/
def reset (b : Bnd) (w : W) : W := reset1 (absorb false .out deepest) .out b w

/-- The function of a handler: a statement that names the reset function of a boundary calls it. -/
def handler : List CAct → W → W
  | [], w => w
  | a :: as, w => if w.halt.isSome then w else
    match a with
    | .set s _ => match (bnds w.t).find? (·.req = s) with
      | some b => handler as (reset b w)
      | none => handler as (callE [a] w).1
    | _ => handler as (callE [a] w).1

/-- An operation: one of package 00-front-11, a promise that is settled, or the microtasks. -/
inductive OpE where
  | op (o : Op)
  | settle (n : Nat) (ok : Bool) (v : Val)
  | micro (k : Nat)
deriving Repr

/-- The operation. An event runs the functions of `dispatch` (package 00-front-23). -/
def OpE.run (o : OpE) (w : W) : W := if w.halt.isSome then w else match o with
  | .op (.flush k) => flushSync k w
  | .micro k => microE k k w
  | .settle n ok v => if (w.proms.lookup n).isSome then w else
    { w with proms := (n, ok, v) :: w.proms, regs := w.regs.filter (·.1 != n)
             queue := w.queue ++ (w.regs.filter (·.1 = n)).map fun x => .cb n x.2.1 x.2.2 }
  | .op .unmount => if w.dead then w else { after false .out w.t w.t.stop { w with dead := true } with dead := true, batch := false }
  | .op (.write x v) => if w.dead then w else w.ensure.put (wr .out x v w.m)
  | .op o => match w.dead, o.fires with
    | false, some e => handler (dispatch e (w.t.handlers [])).flatten w
    | _, _ => w

/-- The children of the target, without comments. -/
def W.dom (w : W) : List (DNode Unit) := if w.dead then [] else w.t.dom

/-- The side effects of the program: those with a label of the translation are left out. -/
def visible (evs : List Ev) : List Ev := evs.filter fun
  | .log _ l _ | .pre _ l | .run _ l _ | .stop _ l => l < guardL

/-- The operations one after the other: for each one the side effects, the children of the target, and the outcome. -/
def runE : List OpE → W → W × List (List Ev × List (DNode Unit) × Option Halt)
  | [], w => (w, [])
  | o :: os, w =>
    let w1 := o.run { w with evs := [] }
    let r := runE os w1
    (r.1, (visible w1.evs, w1.dom, w1.halt) :: r.2)

/-- A tree without anything. -/
def bare : Nd := .inst [] 0 [] [] []

/-- `mount` or `hydrate` after the content was created: the exceptions and the `{#await}` blocks in it. -/
def begin (hy : Bool) (h : Src) (S : Sto) (n : Nd) (evs : List Ev) : W :=
  let w : W := ({ S := S, t := n : W }).ensure
  let w := absorb hy .out deepest bare none evs w
  if hy then (bnds w.t).foldl (fun w b => if (w.S.val (.get b.mode)).v = .num 3 then w.push (.show b.L (w.born b)) else w) (w.at (wr .out h (.bool false) w.m)) else w

/-- `mount(component, { target, props })`: `hy` for the program that `hydrate` runs. -/
def mountE (hy thr : Bool) (p : AppY) : W :=
  let r := Pkg00Front22.inst (p.lower hy thr).lower.tm [] [] .empty
  begin hy p.hyVar (r.S.sync r.n) r.n r.evs

/-- `hydrate(component, { target, props })` on a target with the children `ns`. -/
def hydrateE (M : Markers) (thr : Bool) (p : AppY) (ns : List (DNode Unit)) (hs : List (List (DNode Unit)) := []) : Option W :=
  (Pkg00Front22.hydrateApp M (p.lower true thr).lower ns hs).bind fun h => h.1.tree.map fun n => begin true p.hyVar h.1.S n h.2

/-- The first exception that server rendering meets: those of scripts and of the template, not those of `$effect.pre` functions, which
    do not run (effect.server), nor those of `{#key}` expressions. -/
def serverThrow (n : Nd) (evs : List Ev) : Option Val :=
  (evs.filterMap markOf).findSome? fun x =>
    if n.ends.any fun y => y.spec.t = x.1 && y.spec.l != guardB && y.spec.l != guardT then none else some (plain x.2)

/-- `render(component, { props })` without `transformError` (sec-render, svelte-boundary.server.default-rethrow): the HTML, or the
    exception. -/
def renderE (M : Markers) (thr : Bool) (p : AppY) : Except Val Str :=
  let r := Pkg00Front22.inst (p.lower true thr true).lower.tm [] [] .empty
  match serverThrow r.n r.evs with
  | some v => .error v
  | none => .ok (Pkg00Front22.render M (p.lower true thr).lower)

end SvelteSSR.Pkg00Front26
