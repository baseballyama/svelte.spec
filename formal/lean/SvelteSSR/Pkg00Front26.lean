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

/-- The effects whose function started. -/
def started (evs : List Ev) : List Tag := evs.filterMap fun
  | .pre t _ | .run t _ _ => some t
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

/-- A microtask: the callback of a promise for a run of the `{#await}` at a place, or the tasks of the runtime, if nothing ran them
    since. -/
inductive Mt where
  | cb (n : Nat) (L : Path) (run : Nat)
  | drain (gen : Nat)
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

/-- There is a batch from now on, which a microtask flushes (sec-scheduleflush). -/
def W.ensure (w : W) : W := if w.batch then w else
  let w := { w with batch := true }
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

/-- **UpdateBranchSlot at once** (sec-updatebranchslot): the variables `ws` are written, and then the blocks that select by `s` run. -/
def switch (p : Phase) (ws : List (Src × Val)) (s : Src) (m : M) : M × List Ev :=
  let m1 := ws.foldl (fun m x => wr p x.1 x.2 m) m
  go p (m1.t.size + 1) ⟨m1.S, m1.t.map (aimM s)⟩

/-- The mode of a boundary that shows nothing. -/
def gone : Val := .num 1

/-- A boundary takes an exception (sec-boundaryhandleerrornow): it destroys what it shows, whose teardowns are not among the
    side effects of this, and queues its task. -/
def takes (p : Phase) (b : Bnd) (v : Val) (w : W) : W :=
  (w.at (switch p [(b.mode, gone)] b.mode w.m).1).push (.fail b.L (w.born b) v)

/-- The boundaries of the tree `o` whose content can throw to them: a pending snippet that was rendered is not content of its own
    boundary (svelte-boundary.catch.update). -/
def W.holders (w : W) (o : Nd) : List Bnd := (bnds o).filter fun b => (w.S.val (.get b.mode)).v != .num 3

/-- **InvokeErrorBoundary for the boundaries of the tree `o`** (sec-invokeerrorboundary): the innermost one around `P` that is able
    to handle errors takes the exception, or it is the outcome. `ex` are the effects whose teardown has run. -/
def raise (p : Phase) (o : Nd) (no : Option Path) (ex : List Tag) (P : Path) (v : Val) (w : W) : W :=
  match nearest no P (w.holders o) with
  | none => { w with halt := some (.threw v) }
  | some b => takes p b v (w.add (contentStops o b ex))

/-- An `{#await}` ran its function: the place and the value of its expression. -/
def awaitOf : Ev → Option (Path × Val)
  | .log (some t) l v => if l = awaitL then some (t.1, v) else none
  | _ => none

/-- Side effects that need `absorb`. -/
def loud (evs : List Ev) : Bool := evs.any fun e => (markOf e).isSome || (awaitOf e).isSome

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
      let q := switch p [(a.val, v), (a.st, .num 2)] a.st w.m
      f w.t q.2 (w.at q.1)
  | _, _ => w

/-- What the runtime does for a side effect of new content, in the order in which it is created, which is the order of the tasks: a
    boundary of `news` that took an exception destroys its content, and an `{#await}` waits for its promise. -/
def deed (f : Nd → List Ev → W → W) (hy : Bool) (p : Phase) (news : List Bnd) (w : W) (e : Ev) : W := match e with
  | .log (some t) l v =>
    if l = tookL then match news.find? (·.L == t.1) with
      | some b => takes p b v w
      | none => w
    else if l = awaitL then hear f hy p w (t.1, v) else w
  | _ => w

/-- **What follows from side effects** in which effects threw or an `{#await}` ran its function. `o` is the tree before them, and `no` a boundary that does not
    handle an exception that leaves the new content. The first argument bounds the nesting. -/
def absorb (hy : Bool) (p : Phase) : Nat → Nd → Option Path → List Ev → W → W
  | 0, _, _, _, w => { w with halt := some .depth }
  | k + 1, o, no, evs, w =>
    if !loud evs then w.add evs else
    let old := bnds o
    let r := scan w.t ((bnds w.t).filter fun b => !old.any (·.L == b.L)) evs.length [] evs
    let w := r.1.foldl (deed (fun o evs w => absorb hy p k o none evs w) hy p ((bnds w.t).filter fun b => !old.any (·.L == b.L))) (w.add r.1)
    match r.2.2, w.halt with
    | some x, none => raise p o no (started evs) x.1.1 x.2 w
    | _, _ => w

/-- A bound of the nesting of `absorb`. -/
def deepest : Nat := 64

/-! ## Batches -/

/-- The visits of a round (`visits` of package 00-front-22). A visit after which something is absorbed ends the round, and another one follows. -/
def visitsE : Nat → W → List Spec → Bool → W × List Spec × Bool
  | 0, w, c, again => (w, c, again)
  | n + 1, w, c, again => match stp none w.S w.t with
    | none => (w, c, again)
    | some q =>
      let w' := w.at ⟨q.S, q.n (markM .trav w.S q.ws)⟩
      let c' := c ++ q.tags.filter (!c.contains ·)
      if loud q.evs then (absorb false .trav deepest w.t none q.evs w', c', true)
      else visitsE n (w'.add q.evs) c' (again || q.again || w.t.any fun e x => hits w.S q.ws e x.deps && x.st != .dirty)

/-- Step 5 of ProcessBatch (sec-processbatch): rounds until no effect is scheduled, at most `n`. -/
def roundsE : Nat → W → W × List Spec
  | 0, w => ({ w with halt := some .depth }, [])
  | n + 1, w =>
    let o := visitsE w.t.size { w with t := resN (w.t.any fun _ x => x.busy) w.t } [] false
    if o.1.halt.isSome then (o.1, [])
    else if o.2.2 || o.1.t.waitT then roundsE n o.1
    else (o.1, o.2.1)

/-- The statements of a function up to the one that throws, with the exception (step 5 of sec-updatereaction). -/
def cutFn : List CAct → Sto → List CAct × Option Val
  | [], _ => ([], none)
  | .log l e :: as, S =>
    let q := Pkg00Front22.run e S
    match if l = guardL then thrown q.2.1.v else none with
    | some v => ([.log l e], some v)
    | none => let r := cutFn as q.1; (.log l e :: r.1, r.2)
  | .set s e :: as, S =>
    let q := Pkg00Front22.run e S
    let r := cutFn as (q.1.set (.get s) q.2.1).1
    (.set s e :: r.1, r.2)
  | .skip :: as, S => let r := cutFn as S; (.skip :: r.1, r.2)

/-- A guard of a block that is marked and throws now. -/
def alarm (w : W) : Option (Path × Val) := w.t.ends.findSome? fun x =>
  if (x.spec.l = guardB || x.spec.l = guardK) && (x.x.busy || x.x.nx.isSome) then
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
  x.spec.l = awaitL && (x.x.busy || x.x.nx.isSome) && !w.t.eags.any fun b => under b.1 x.spec.t.1).map (·.spec)

/-- Only the effect `s` waits for a visit, now. -/
def wakeM (s : Spec) : Mk :=
  ⟨(todoM false).r, (todoM false).b, fun x => if x.spec = s then { x with x := { x.x.next with todo := true } } else (todoM false).e x⟩

/-- The names in `a` that are not in `b`. -/
def newB (a b : List BName) : List BName := a.filter fun k => !b.contains k

/-- The block that the step for `k` re-runs: its outermost ancestor that is still to run, or `k` itself. -/
def outer (t : Nd) (k : BName) : BName := (t.eags.find? fun b => under b.1 k.1).getD k

/-- A block has recorded its commit action (sec-updatebranchslot): once, at the place of the first time. -/
def W.commits (w : W) (k : BName) : W := { w with cq := if w.cq.contains k then w.cq else w.cq ++ [k] }

/-- RunEagerBlocks (sec-runeagerblocks, `eloop` of package 00-front-22), at most `n` re-runs, in the order `o` in which MarkReactions
    found the blocks. A block whose expression throws passes the exception on. An `{#await}` is a block too: it evaluates its expression, waits for the
    promise or selects its then clause, and the blocks of its clauses follow at once. -/
def eagerE : Nat → List BName → W → W
  | 0, _, w => w
  | n + 1, o, w =>
    if w.halt.isSome then w else match alarm w with
    | some (P, v) => eagerE n o (raise .user w.t none [] P v w)
    | none => match w.woken with
      | some s =>
        let q := go .user 1 ⟨w.S, w.t.map (wakeM s)⟩
        let w' := absorb false .user deepest w.t none q.2 (w.at q.1)
        eagerE n (newB w'.t.eags w.t.eags ++ o) w'
      | none => match nextB w.t o with
        | none => w
        | some (k, ks) => match stp (some k) w.S w.t with
          | none => w
          | some q => eagerE n (k :: ks ++ w.S.eager q.ws)
              (absorb false .user deepest w.t none q.evs ((w.commits (outer w.t k)).at ⟨q.S, q.n (markM .user w.S q.ws)⟩))

/-- A bound of the re-runs. -/
def eagers (w : W) : Nat := (w.t.size + 1) * (w.t.size + 1)

/-- **The turn of a user effect** (step 1 of sec-runusereffects, `turn` of package 00-front-22). If its function throws, the exception
    goes to the innermost boundary around the effect. -/
def turnE (w : W) (s : Spec) : W := if w.halt.isSome then w else match w.t.find s with
  | none => w
  | some x =>
    let d := dec x.e x.x w.S
    if !d.2 || s.k = .destroy then w.at (turn w.m s).1
    else
      let S := d.1.sync w.t
      let c := cutFn s.fn S
      let r := runFn (some s.t) true c.1 S
      let w := w.add (x.stop ++ .run s.t s.l w.t.dom :: r.evs.filter fun e => (markOf e).isNone)
      let w := match c.2 with
        | none =>
          let ds := if s.k = .user then r.deps else []
          w.at ⟨r.S, w.t.map (withE (markM .user S r.ws) s true ⟨.clean, keepNx x.x.nx (selfNx r.S x.e ds r.ws), ds, false, none⟩)⟩
        | some v =>
          let m : M := ⟨r.S, w.t.map (markM .user S r.ws)⟩
          raise .user m.t none [s.t] s.t.1 v (w.at m)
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
  let o := roundsE k { w with t := w.t.map openM }
  if o.1.halt.isSome then o.1 else
  let c := comN o.1.t
  o.2.foldl turnE (({ o.1 with cq := [] }.at ⟨o.1.S, c.2⟩).add (comEvs o.1.cq o.1.t))

/-- FlushBatch (sec-flushbatch): batches until nothing waits, at most `k`. -/
def flushE (r : Nat) : Nat → W → W
  | 0, w => if w.t.waits then { w with halt := some .depth } else { w with batch := false }
  | k + 1, w => if w.halt.isSome then w else if w.t.waits then flushE r k (batchE r w) else { w with batch := false }

/-! ## Tasks -/

/-- The content of a boundary is created anew (sec-createboundarycontent), or its failed snippet, in place of what it shows. -/
def reveal (no : Option Path) (b : Bnd) (mode : Nat) (w : W) : W :=
  let q := switch .out [(b.mode, .num mode)] b.mode w.m
  absorb false .out deepest w.t no q.2 (w.ensure.at q.1)

/-- A function that the runtime calls outside of a reaction, up to where it throws. -/
def callE (fn : List CAct) (w : W) : W × Option Val :=
  let c := cutFn fn w.S
  let r := runFn none true c.1 w.S
  let evs := r.evs.filter fun e => match e with
    | .log _ l _ => l != guardL
    | _ => true
  (if r.ws.isEmpty then (w.put ⟨r.S, w.t⟩).add evs else (w.ensure.put ⟨r.S, w.t.map (markM .out w.S r.ws)⟩).add evs, c.2)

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
        | some fn => callE fn w
        | none => (w, none)
      match q.2 with
      | some u => raise .out q.1.t (some b.L) [] b.L u q.1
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

/-- The then clause with the value of the promise, or the catch clause with the reason (steps 8.c.iv and v of
    sec-createawaitblock). Without a catch clause the reason is an exception of the block. -/
def arrive (a : Awt) (ok : Bool) (v : Val) (w : W) : W :=
  let q := switch .out (if ok then [(a.val, v), (a.st, .num 2)] else [(a.ev, v), (a.st, .num 3)]) a.st w.m
  let w := absorb false .out deepest w.t none q.2 (w.ensure.at q.1)
  if ok || a.has || w.halt.isSome then w else raise .out w.t none [] a.L v w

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
    | .drain g :: q => microE k n (if g = w.gen then drain (flushSync k) k { w with queue := q } else { w with queue := q })

/-! ## Operations -/

/-- `reset()` (svelte-boundary.reset): the failed snippet is removed and the content is created anew, at once. A second call for the
    same exception does nothing. -/
def reset (b : Bnd) (w : W) : W :=
  if (w.S.val (.get b.mode)).v = .num 2 then
    let q := switch .out [(b.mode, gone)] b.mode w.m
    reveal none b 0 ((w.at q.1).add q.2)
  else w.add [.log none noopL .undef]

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
  | .op .unmount => if w.dead then w else { w.add w.t.stop with dead := true, batch := false }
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
    if n.ends.any fun y => y.spec.t = x.1 && y.spec.l != guardB && y.spec.l != guardT then none else some x.2

/-- `render(component, { props })` without `transformError` (sec-render, svelte-boundary.server.default-rethrow): the HTML, or the
    exception. -/
def renderE (M : Markers) (thr : Bool) (p : AppY) : Except Val Str :=
  let r := Pkg00Front22.inst (p.lower true thr true).lower.tm [] [] .empty
  match serverThrow r.n r.evs with
  | some v => .error v
  | none => .ok (Pkg00Front22.render M (p.lower true thr).lower)

end SvelteSSR.Pkg00Front26
