/-
  Annex D.1, package 07-reactivity-07: a machine for the order of the effects in a flush.

  The machine runs the algorithms of sec-reactivity-scheduling on a tree of effects that the runs build:
  ResolveRoots and TraverseEffectTree with the [[Status]] of branch effects, block effects that choose which
  branches exist, CollectedEffects and TraversalUpdates, RunUserEffects with EagerBlocks, [[Skipped]] and
  [[CommitActions]], the teardown view of a flush, and the elements of the document that template effects
  update and that effects read. Sources and deriveds are those of `MachineDerived.lean` (`XM.get`, `XM.setS`,
  `XM.upd`, `XM.reachB`), so the check of IsDirty is that of versions.

  Simplifications (sec-annex-d-lean-pkg-07-reactivity-07): one effect tree (the order between independent trees
  is implementation-defined); no root effect inside it; no exception of an effect; no `flushSync()` inside an
  effect; no paused effect; a teardown reads and logs but does not write; a block effect has only branches as
  children, in the order of their keys (an `{#if}`, or an `{#each}` whose keys stay in increasing order).

  Clause references: sec-reactivity-effect-records, sec-createeffect, sec-runeffect, sec-updatereaction,
  sec-weakenpreviousmarks, sec-commitdependencies, sec-scheduleselfinvalidation, sec-destroyeffect,
  sec-teardown-view, sec-recordpreviousvalue, sec-internalset, sec-markreactions, sec-scheduleeffect,
  sec-processbatch, sec-resolveroots, sec-traverseeffecttree, sec-runusereffects, sec-runeagerblocks,
  sec-flushbatch, sec-flush.
-/
import SvelteReactivity.MachineDerivedProofs

set_option linter.unusedSectionVars false

namespace SvelteReactivity.Pkg07Reactivity07

open SvelteReactivity SvelteReactivity.XM

/-- [[Kind]] of an effect (sec-reactivity-effect-kinds). -/
inductive Kd where
  | branch
  | block
  | render
  | pre
  | user
  deriving DecidableEq, Repr

/-- A teardown function (sec-runteardown): it reads signals in the teardown view and logs. -/
inductive Td (V X : Type) where
  | done
  | read (s : Sig) (k : Except X V → Td V X)
  | say (l : List (Option V)) (next : Td V X)

/-- The function [[Fn]] of an effect (sec-reactivity-effect-records). Besides reads, untracked reads and
  writes: `say` logs; `look n` reads the text of the element `n` of the document; `elem n` creates the element
  `n` of the branch that runs (instantiating a template); `text n` sets the text of the element `n` of the
  parent (a template effect); `spawn` is CreateEffect (sec-createeffect); `pick ks content` ends the function of
  a block effect, which selects the branches with the keys `ks` (sec-updatebranchslot, the items of an
  `{#each}`), where `content k` is the function of the branch with key `k`. -/
inductive Fn (V X : Type) where
  | ret (td : Td V X)
  | read (s : Sig) (k : Except X V → Fn V X)
  | readU (s : Sig) (k : Except X V → Fn V X)
  | write (i : Nat) (v : V) (next : Fn V X)
  | say (l : List (Option V)) (next : Fn V X)
  | look (n : Nat) (k : Option V → Fn V X)
  | elem (n : Nat) (v : V) (next : Fn V X)
  | text (n : Nat) (v : V) (next : Fn V X)
  | spawn (kd : Kd) (nm : Nat) (body : Fn V X) (next : Fn V X)
  | pick (ks : List Nat) (content : Nat → Fn V X)

/-- An effect record (sec-reactivity-effect-records). `path` is its position: the position of its parent and
  its place `key` among the children (for a branch of a block, its key); the order of the positions is the tree
  order (`preorder_sorted`). `shown` tells whether the content of a branch is in place in its parent. -/
structure ER (V X : Type) where
  kind : Kd
  nm : Nat
  parent : Option Nat
  key : Nat
  path : List Nat
  fn : Fn V X
  kids : List Nat
  cnt : Nat
  td : Td V X
  deps : List (Dep (Except X V))
  status : Status
  ran : Bool
  dead : Bool
  shown : Bool

/-- An element of the document: the branch whose template created it, its name, its text. -/
structure El (V : Type) where
  own : Nat
  lab : Nat
  txt : V

/-- What an eager re-run of block `block` adds to [[CommitActions]] and [[Skipped]] of the batch
  (sec-runeagerblocks): the keys that it selected (the other branches of the block are skipped, and destroyed at
  the commit), and the values that teardowns see instead of the teardown view: those written by the user
  effects that ran before the one that caused the re-run. -/
structure Act (V : Type) where
  block : Nat
  sel : List Nat
  ov : Nat → Option V

/-- An event (instrumentation, never read): the function of an effect is called; an effect or its teardown
  logs. -/
inductive Ev (V : Type) where
  | run (e : Nat)
  | say (e : Nat) (l : List (Option V))

/-- The state (sec-reactivity-agent-state): sources and deriveds `ds`; the effects; the elements; CurrentBatch
  (`bopen`, whether it is not null, with its [[Scheduled]] `sched`, [[Unprocessed]] `unproc`, [[Previous]]
  `prev`, and `acts`, which stands for [[Skipped]] and [[CommitActions]]); CollectedEffects `coll`;
  TraversalUpdates `upds`; whether a batch commits (`comm`: ViewBatch is a batch that no longer receives
  writes); EagerBlocks `eag` (those that wait, those that ran); `dfr`, the values for the teardowns of an eager
  re-run in progress; `early`, the values written by the effects that ran before in the RunUserEffects in
  progress; TeardownView `view` and the values `ov` that replace it; the runs in progress `stk`; the log. -/
structure St (V X : Type) where
  ds : DS V X Unit
  effs : Nat → ER V X
  next : Nat
  els : List (El V)
  bopen : Bool
  sched : List Nat
  unproc : List (Nat × Status)
  prev : Nat → Option (V × Nat)
  acts : List (Act V)
  coll : Option (List Nat)
  upds : Option (List Nat)
  comm : Bool
  eag : Option (List Nat × List Nat)
  dfr : Option (Nat → Option V)
  early : Nat → Option V
  view : Option (Nat → Option (V × Nat))
  ov : Nat → Option V
  stk : List Nat
  log : List (Ev V)
  /-- A loop ran out of fuel. -/
  stuck : Bool

/-- What a run has read outside `untrack` and written, and WriteVersion when it started (the run record of
  sec-updatereaction). -/
structure Run (V X : Type) where
  acc : List (Dep (Except X V))
  ws : List Nat
  start : Nat

variable {V X : Type}

/-- The initial state: no effect, no batch. -/
def St.init (vals : Nat → V) : St V X where
  ds := DS.init vals
  effs := fun _ => ⟨.pre, 0, none, 0, [], .ret .done, [], 0, .done, [], .clean, false, true, false⟩
  next := 0
  els := []
  bopen := false
  sched := []
  unproc := []
  prev := fun _ => none
  acts := []
  coll := none
  upds := none
  comm := false
  eag := none
  dfr := none
  early := fun _ => none
  view := none
  ov := fun _ => none
  stk := []
  log := []
  stuck := false

/-- Changes the record of effect `e`. -/
def St.up (st : St V X) (e : Nat) (f : ER V X → ER V X) : St V X :=
  { st with effs := fset st.effs e (f (st.effs e)) }

/-- Appends to the log. -/
def St.logs (st : St V X) (l : List (Ev V)) : St V X := { st with log := st.log ++ l }

/-! ### The tree -/

/-- The descendants of `e` and `e`, each after its own descendants (the order of the teardowns,
  sec-destroyeffect). -/
def desc (st : St V X) (e : Nat) : List Nat :=
  (st.effs e).kids.attach.flatMap (fun ⟨c, _⟩ => if e < c ∧ c < st.next then desc st c else []) ++ [e]
termination_by st.next - e
decreasing_by omega

/-- Tree order as sec-reactivity-effect-records defines it: a depth-first, pre-order traversal in which the
  children of an effect are visited in the order of [[Children]]. -/
def preorder (st : St V X) (e : Nat) : List Nat :=
  e :: (st.effs e).kids.attach.flatMap (fun ⟨c, _⟩ => if e < c ∧ c < st.next then preorder st c else [])
termination_by st.next - e
decreasing_by omega

/-- The ancestors of `e`, the nearest first. -/
def ancs (st : St V X) (e : Nat) : List Nat :=
  match (st.effs e).parent with
  | none => []
  | some p => if _h : p < e then p :: ancs st p else []
termination_by e

/-- Whether `e` is a branch in [[Skipped]] of the current batch: its block selected other branches in an
  eager re-run (sec-runeagerblocks). -/
def isSkip (st : St V X) (e : Nat) : Bool :=
  decide ((st.effs e).kind = .branch) && st.acts.any (fun a => decide ((st.effs e).parent = some a.block) && !a.sel.contains (st.effs e).key)

/-- Whether `e` is skipped by the current batch (sec-reactivity-batches): it is a branch in [[Skipped]] or a
  descendant of one. -/
def skipped (st : St V X) (e : Nat) : Bool := (e :: ancs st e).any (isSkip st)

/-- Whether the content of branch `e` is in the document: it and the branches around it are in place. -/
def visible (st : St V X) (e : Nat) : Bool :=
  (e :: ancs st e).all (fun a => !(st.effs a).dead && ((st.effs a).kind != .branch || (st.effs a).shown))

/-- The text of the element `n` of the document, if there is one. -/
def look (st : St V X) (n : Nat) : Option V :=
  (st.els.find? (fun x => x.lab == n && visible st x.own)).map (·.txt)

/-- Whether effect `e` has a child with key `k` (a branch of a block). -/
def hasKey (st : St V X) (e k : Nat) : Bool := (st.effs e).kids.any (fun c => (st.effs c).key == k)

/-- Inserts child `c` with key `k` into a list of children, in the order of the keys. -/
def insKid (keyOf : Nat → Nat) (k c : Nat) : List Nat → List Nat
  | [] => [c]
  | d :: l => if k < keyOf d then c :: d :: l else d :: insKid keyOf k c l

/-- The keys of `ks` in increasing order, each once. -/
def sortKeys (ks : List Nat) : List Nat := (List.range (ks.foldr max 0 + 1)).filter (fun k => ks.contains k)

/-- Steps 1, 2 and 6.a of CreateEffect (sec-createeffect): a new effect, child of `e` with key `k`. (It is
  appended to [[Children]] before its first run and not after: with no `flushSync()` in the run and no effect
  owned by a derived, its place is the same.) -/
def create (kd : Kd) (nm : Nat) (f : Fn V X) (e k : Nat) (st : St V X) : St V X :=
  let x := st.effs e
  let c := st.next
  { st with
    effs := fset (fset st.effs c ⟨kd, nm, some e, k, x.path ++ [k], f, [], 0, .done, [], .dirty, false, false, false⟩)
      e { x with kids := insKid (fun d => (st.effs d).key) k c x.kids, cnt := k + 1 }
    next := c + 1 }

section ops
variable [Inhabited V] [DecidableEq V] (g : XGraph V X Unit)

/-! ### Teardowns -/

/-- The value of source `i` that a teardown sees (sec-teardownvalue): that of TeardownView, if it has an entry,
  or the value that replaces the entry in an eager re-run and in the commit actions it records
  (sec-runeagerblocks); the current value otherwise. -/
def viewSrc (st : St V X) (i : Nat) : V :=
  match st.view with
  | none => st.ds.sval i
  | some w => match w i with
    | none => st.ds.sval i
    | some p => (st.ov i).getD p.1

/-- What a teardown logs, when its reads are answered by the sources and deriveds `d`. -/
def Td.outs : Td V X → DS V X Unit → List (List (Option V))
  | .done, _ => []
  | .read s k, d => let r := XM.get g s d; (k r.2).outs r.1
  | .say l next, d => l :: next.outs d

/-- RunTeardown (sec-runteardown): what the teardown of `e` logs; a derived is evaluated with the values of the
  sources that the teardown sees (sec-teardown-view). -/
def tdLog (st : St V X) (e : Nat) : List (Ev V) :=
  ((st.effs e).td.outs g (DS.init (viewSrc st))).map (.say e)

/-- DestroyEffect (sec-destroyeffect) of the effects `cs`, each with its descendants first. -/
def destroyAll (cs : List Nat) (st : St V X) : St V X :=
  let l := cs.flatMap (desc st)
  { st with
    effs := fun v => let x := st.effs v; if l.contains v then { x with dead := true } else x
    log := st.log ++ l.flatMap (tdLog g st) }

/-! ### Writes -/

/-- Whether MarkReactions from source `i` reaches effect `x` (sec-markreactions): a dependency of `x` is the
  source, or a derived that depends on it. -/
def reaches (d : DS V X Unit) (i : Nat) (x : ER V X) : Bool := x.deps.any (fun p => reachB d (.src i) p.sig)

/-- The status that MarkReactions(i, dirty) gives to a reaction with these dependencies: `dirty` for a direct
  dependency, `maybe-dirty` through a derived. -/
def markOf (i : Nat) (x : ER V X) : Status := if x.deps.any (fun p => p.sig == .src i) then .dirty else .maybeDirty

/-- The effects that MarkReactions(i, dirty) reaches and that are not `dirty`, except the active effect (steps
  1.a and 1.d of sec-markreactions). -/
def marked (act : Option Nat) (i : Nat) (st : St V X) : List Nat :=
  (List.range st.next).filter (fun v =>
    let x := st.effs v
    !x.dead && decide (some v ≠ act) && decide (x.status ≠ .dirty) && reaches st.ds i x)

/-- Sets the statuses of the effects `l`. -/
def setSt (l : List Nat) (f : ER V X → Status) (st : St V X) : St V X :=
  { st with effs := fun v => let x := st.effs v; if l.contains v then { x with status := f x } else x }

/-- Step 3.b of ScheduleEffect (sec-scheduleeffect): the pair for `e` in [[Unprocessed]]. -/
def addUn (l : List (Nat × Status)) (e : Nat) (s : Status) : List (Nat × Status) :=
  if l.any (fun p => p.1 == e) then l.map (fun p => if p.1 = e ∧ p.2 ≠ .dirty then (e, s) else p) else l ++ [(e, s)]

/-- Whether a write comes from outside any reaction (ActiveReaction is null, step 4 of sec-scheduleeffect). -/
def outside (act : Option Nat) (st : St V X) : Bool :=
  match act with
  | none => true
  | some a => decide ((st.effs a).kind = .branch)

/-- MarkReactions (sec-markreactions) for a write of user code to source `i` by the active effect `act`, with
  ScheduleEffect (sec-scheduleeffect):
  * during a traversal, the effects get their status and go to TraversalUpdates (step 1.d.ii);
  * while a batch commits, they go to [[Unprocessed]] of the current batch, with the status `maybe-dirty` (their
    own status for a run in progress), and the block effects go to EagerBlocks (step 1.d.i);
  * otherwise they are scheduled in the current batch (steps 4 to 6 of sec-scheduleeffect). -/
def mark (act : Option Nat) (i : Nat) (st : St V X) : St V X :=
  let l := marked act i st
  match st.upds with
  | some u => { setSt l (markOf i) st with upds := some (u ++ l) }
  | none =>
    if st.comm then
      let un := l.foldl (fun a e => addUn a e (if st.stk.contains e then markOf i (st.effs e) else .maybeDirty)) st.unproc
      match st.eag with
      | none => { st with unproc := un }
      | some (t, d) =>
        let bs := l.filter (fun v => decide ((st.effs v).kind = .block))
        { setSt bs (markOf i) st with
          unproc := un, eag := some (t ++ bs.filter (fun b => !(t.contains b || d.contains b)), d) }
    else
      { setSt l (fun x => if outside act st then .maybeDirty else markOf i x) st with sched := st.sched ++ l }

/-- RecordPreviousValue (sec-recordpreviousvalue), step 1. -/
def recPrev (st : St V X) (i : Nat) : Nat → Option (V × Nat) :=
  if st.prev i = none then fset st.prev i (some (st.ds.sval i, st.ds.sver i)) else st.prev

/-- InternalSet (sec-internalset): Set by user code, with the active effect `act`. -/
def write (act : Option Nat) (i : Nat) (v : V) (st : St V X) : St V X :=
  if g.srcEquals i v (st.ds.sval i) then st else
  mark act i { st with
    ds := setS g i v st.ds, bopen := true, prev := recPrev st i,
    view := st.view.map (fun w => fset w i (recPrev st i i)) }

/-! ### Runs -/

/-- ScheduleEffect (sec-scheduleeffect) of an effect at the end of its own run: it goes to [[Scheduled]] of the
  current batch. -/
def schedSelf (e : Nat) (s : Status) (st : St V X) : St V X :=
  { st.up e (fun x => { x with status := s }) with sched := st.sched ++ [e], bopen := true }

/-- Step 5 of RunEffect (sec-runeffect) and the call of the function. -/
def begin (e : Nat) (st : St V X) : St V X :=
  { st.up e (fun x => { x with status := .clean }) with stk := e :: st.stk, log := st.log ++ [.run e] }

/-- A new run record. -/
def Run.new (st : St V X) : Run V X := ⟨[], [], st.ds.wv⟩

/-- WeakenPreviousMarks (sec-weakenpreviousmarks). -/
def weaken (e : Nat) (r : Run V X) (st : St V X) : St V X :=
  if r.acc.any (fun d => match d.sig with | .src i => decide (r.start < st.ds.sver i) | .der _ => false) then st
  else { st.up e (fun x => { x with status := if x.status = .dirty then .maybeDirty else x.status }) with
         unproc := st.unproc.map (fun p => if p.1 = e then (e, .maybeDirty) else p) }

/-- ScheduleSelfInvalidation (sec-scheduleselfinvalidation), step 7.c of UpdateReaction. -/
def selfInval (e : Nat) (r : Run V X) (st : St V X) : St V X :=
  let x := st.effs e
  if x.status = .clean then
    if r.ws.any (fun i => x.deps.any (fun d => d.sig == .src i)) then schedSelf e .dirty st
    else if r.ws.any (fun i => reaches st.ds i x) then schedSelf e .maybeDirty st else st
  else st

/-- Step 7.d of UpdateReaction (sec-updatereaction): a dependency changed after it was read. -/
def recheck (e : Nat) (st : St V X) : St V X :=
  let x := st.effs e
  if x.status = .clean ∧ x.deps.any (fun d => decide (st.ds.curVer d.sig ≠ d.ver)) = true then schedSelf e .dirty st
  else st

/-- The end of a run that completes normally (step 7 of sec-updatereaction, sec-commitdependencies). A branch
  runs with ActiveReaction null, so it has no dependency. -/
def finish (e : Nat) (r : Run V X) (st : St V X) : St V X :=
  let r : Run V X := if (st.effs e).kind = .branch then { r with acc := [] } else r
  recheck e (selfInval e r (weaken e r
    { st.up e (fun x => { x with deps := r.acc, ran := true }) with stk := st.stk.tail }))

/-- CreateEffect of a user effect (step 4 of sec-createeffect): it is not run; it is appended to
  CollectedEffects during a traversal, and scheduled otherwise. -/
def enlist (c : Nat) (st : St V X) : St V X :=
  match st.coll with
  | some l => { st with coll := some (l ++ [c]) }
  | none => if st.comm then { st with unproc := addUn st.unproc c .maybeDirty, bopen := true }
    else { st with sched := st.sched ++ [c], bopen := true }

/-- UnskipBranch (sec-unskipbranch): the effects below the branches `cs` that are not `clean`, when the batch selects these branches again after
  it skipped them: RunUserEffects has passed over them, so they are scheduled in the current batch as `maybe-dirty`. The algorithm schedules the `clean` ones too, for which
  IsDirty is then false, so that they do not run. -/
def revalid (cs : List Nat) (st : St V X) : St V X :=
  let l := (cs.flatMap (desc st)).filter (fun v =>
    let x := st.effs v; !x.dead && decide (x.kind ≠ .branch) && decide (x.status ≠ .clean))
  let o := st.bopen || !l.isEmpty
  if st.comm then { st with bopen := o, unproc := l.foldl (fun a e => addUn a e .maybeDirty) st.unproc }
  else { st with bopen := o, sched := st.sched ++ l }

/-- UpdateBranchSlot (sec-updatebranchslot) for block `e`: the branches with the keys `ks` are in place, the
  others are destroyed. -/
def applySel (e : Nat) (ks : List Nat) (st : St V X) : St V X :=
  let x := st.effs e
  let keep := x.kids.filter (fun c => ks.contains (st.effs c).key)
  let st1 : St V X := { st with
    effs := fun v => let y := st.effs v
      if v = e then { y with kids := keep } else if keep.contains v then { y with shown := true } else y }
  destroyAll g (x.kids.filter (fun c => !ks.contains (st.effs c).key)) st1

/-- The end of the function of block `e`, which selects the keys `ks`: at once, or, in an eager re-run
  (sec-runeagerblocks), for the commit of the current batch. -/
def select (e : Nat) (ks : List Nat) (st : St V X) : St V X :=
  let again := (st.effs e).kids.filter (fun c => isSkip st c && ks.contains (st.effs c).key)
  let st := if again.isEmpty then st else revalid again st
  let old := st.acts.any (fun a => a.block == e)
  match (if (st.effs e).ran then st.dfr else none) with
  | some ov => { st with acts := if old then st.acts.map (fun a => if a.block = e then ⟨e, ks, ov⟩ else a)
                                  else st.acts ++ [⟨e, ks, ov⟩] }
  | none => applySel g e ks { st with acts := st.acts.filter (fun a => a.block != e) }

/-- Call(effect.[[Fn]]) for effect `e` (step 6 of sec-updatereaction) with the run record `r`. The effects that it
  creates run at once, except user effects (steps 4 and 5 of sec-createeffect); the writes of a nested run are
  added to those of the run around it (step 7.f). A block creates the branches it selects and does not have, in
  the order of their keys, before it selects. -/
def exec : Fn V X → Nat → Run V X → St V X → St V X × Run V X
  | .ret td, e, r, st => (st.up e (fun x => { x with td := td }), r)
  | .read s k, e, r, st =>
    let p := XM.get g s st.ds
    let r' := if (st.effs e).kind = .branch then r else { r with acc := recordX r.acc s (p.1.curVer s) p.2 }
    exec (k p.2) e r' { st with ds := p.1 }
  | .readU s k, e, r, st => let p := XM.get g s st.ds; exec (k p.2) e r { st with ds := p.1 }
  | .write i v next, e, r, st =>
    let st' := write g (some e) i v st
    let r' := if g.srcEquals i v (st.ds.sval i) = false ∧ (st.effs e).kind ≠ .branch ∧ (st'.effs e).status = .clean
      then { r with ws := r.ws ++ [i] } else r
    exec next e r' st'
  | .say l next, e, r, st => exec next e r (st.logs [.say e l])
  | .look n k, e, r, st => exec (k (look st n)) e r st
  | .elem n v next, e, r, st => exec next e r { st with els := st.els ++ [⟨e, n, v⟩] }
  | .text n v next, e, r, st =>
    exec next e r { st with
      els := st.els.map (fun x => if some x.own = (st.effs e).parent ∧ x.lab = n then { x with txt := v } else x) }
  | .spawn kd nm body next, e, r, st =>
    if (st.effs e).kind = .block then exec next e r st else
    let c := st.next
    let st1 := create kd nm body e (st.effs e).cnt st
    if kd = .user then exec next e r (enlist c st1) else
    let p := exec body c (Run.new st1) (begin c st1)
    exec next e (if kd = .branch then r else { r with ws := r.ws ++ p.2.ws }) (finish c p.2 p.1)
  | .pick ks content, e, r, st =>
    if (st.effs e).kind = .block then
      (select g e ks ((sortKeys ks).foldl (fun s k =>
        if hasKey s e k then s else
        let c := s.next
        let s1 := create .branch 0 (content k) e k s
        let p := exec (content k) c (Run.new s1) (begin c s1)
        finish c p.2 p.1) st), r)
    else (st, r)

/-- RunEffect (sec-runeffect) of an existing effect: its children are destroyed (those of a block effect are
  branches, which stay), its teardown runs, then its function. -/
def rerun (e : Nat) (st : St V X) : St V X :=
  let x := st.effs e
  let st1 := if x.kind = .block then st else destroyAll g x.kids (st.up e (fun x => { x with kids := [] }))
  let st2 := (st1.logs (tdLog g st1 e)).up e (fun x => { x with td := .done })
  let p := exec g x.fn e (Run.new st2) (begin e st2)
  finish e p.2 p.1

/-! ### Flush -/

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each derived brought up to date, until one has
  another version. -/
def checkDeps : List (Dep (Except X V)) → DS V X Unit → Bool × DS V X Unit
  | [], d => (false, d)
  | p :: l, d =>
    let d' := (XM.get g p.sig d).1
    if d'.curVer p.sig = p.ver then checkDeps l d' else (true, d')

/-- IsDirty (sec-isdirty). -/
def isDirty (e : Nat) (st : St V X) : Bool × St V X :=
  match (st.effs e).status with
  | .clean => (false, st)
  | .dirty => (true, st)
  | .maybeDirty =>
    let r := checkDeps g (st.effs e).deps st.ds
    if r.1 then (true, { st with ds := r.2 })
    else (false, { st with ds := r.2 }.up e (fun x => { x with status := .clean }))

/-- `markUp` with fuel. -/
def markUpN : Nat → St V X → Nat → St V X
  | 0, st, _ => st
  | n + 1, st, a => match (st.effs a).parent with
    | none => st
    | some p =>
      if p < a then
        if (st.effs p).kind = .branch then
          if (st.effs p).status = .clean then markUpN n (st.up p (fun x => { x with status := .dirty })) p else st
        else markUpN n st p
      else st

/-- Step 2.c of ResolveRoots (sec-resolveroots): the branches around `a` become `dirty`, up to the first that is
  not `clean`. -/
def markUp (st : St V X) (a : Nat) : St V X := markUpN (a + 1) st a

omit [Inhabited V] [DecidableEq V] in
theorem markUpN_eq : ∀ (n m : Nat) (st : St V X) (a : Nat), a < n → a < m → markUpN n st a = markUpN m st a
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m + 1, st, a, h, h' => by
    rw [markUpN, markUpN]
    split
    · rfl
    · split
      · rename_i hp
        rw [markUpN_eq n m _ _ (by omega) (by omega), markUpN_eq n m st _ (by omega) (by omega)]
      · rfl

omit [Inhabited V] [DecidableEq V] in
/-- `markUp` goes up as long as there is a parent. -/
theorem markUp_eq (st : St V X) (a : Nat) : markUp st a = match (st.effs a).parent with
  | none => st
  | some p =>
    if _h : p < a then
      if (st.effs p).kind = .branch then
        if (st.effs p).status = .clean then markUp (st.up p (fun x => { x with status := .dirty })) p else st
      else markUp st p
    else st := by
  rw [markUp, markUpN]
  split
  · rfl
  · split
    · rename_i hp
      rw [markUpN_eq a (_ + 1) _ _ hp (Nat.lt_succ_self _), markUpN_eq a (_ + 1) st _ hp (Nat.lt_succ_self _)]
      rfl
    · rfl

/-- ResolveRoots (sec-resolveroots). With one tree, the root is traversed if it is marked. -/
def resolve (st : St V X) : St V X :=
  st.sched.foldl (fun s e => if (s.effs e).dead || decide ((s.effs e).status = .clean) then s else markUp s e)
    { st with sched := [] }

/-- One step of TraverseEffectTree (sec-traverseeffecttree): the first effect of the list is visited, and its
  children, as they are after the visit, come before the rest. -/
def tstep : List Nat × St V X → List Nat × St V X
  | ([], st) => ([], st)
  | (e :: w, st) =>
    let x := st.effs e
    if x.dead then (w, st) else
    match x.kind with
    | .branch =>
      if x.status = .clean ∨ isSkip st e = true then (w, st)
      else (x.kids ++ w, st.up e (fun x => { x with status := .clean }))
    | .user =>
      (x.kids ++ w, { st with coll := st.coll.map (fun l => if l.contains e then l else l ++ [e]) })
    | _ =>
      let d := isDirty g e st
      let st' := if d.1 then rerun g e d.2 else d.2
      ((st'.effs e).kids ++ w, st')

/-- TraverseEffectTree, with fuel. -/
def trav : Nat → List Nat × St V X → List Nat × St V X
  | 0, c => c
  | _ + 1, ([], st) => ([], st)
  | n + 1, (e :: w, st) => trav n (tstep g (e :: w, st))

/-- One iteration of step 5 of ProcessBatch (sec-processbatch): ResolveRoots, the traversal, and step 5.d. -/
def round (n : Nat) (st : St V X) : St V X :=
  let c := trav g n ([0], resolve st)
  let s := { c.2 with stuck := c.2.stuck || !c.1.isEmpty }
  if s.sched.isEmpty then s else { s with sched := s.sched ++ s.coll.getD [], coll := some [] }

/-- Step 5 of ProcessBatch, with fuel. -/
def rounds (n : Nat) : Nat → St V X → St V X
  | 0, st => { st with stuck := st.stuck || !st.sched.isEmpty }
  | m + 1, st => if st.sched.isEmpty then st else rounds n m (round g n st)

/-- Steps 1 to 4 of ProcessBatch. -/
def openB (st : St V X) : St V X :=
  { st with
    effs := fun v => let x := st.effs v
      match st.unproc.find? (fun p => p.1 == v) with
      | none => x
      | some p => if x.status = .dirty then x else { x with status := p.2 }
    sched := st.sched ++ st.unproc.map (·.1)
    unproc := [], coll := some [], upds := some [], comm := false }

/-- Steps 6 and 7 of ProcessBatch: the batch no longer receives writes; the effects of TraversalUpdates that are
  not `clean` go to the next batch. -/
def closeB (st : St V X) : St V X :=
  let us := (st.upds.getD []).filter (fun e => decide ((st.effs e).status ≠ .clean))
  { st with
    bopen := !us.isEmpty, sched := [], prev := fun _ => none, acts := [], coll := none, upds := none, comm := true
    early := fun _ => none
    unproc := us.foldl (fun a e => addUn a e .maybeDirty) [] }

/-- One of the [[CommitActions]] (step 8 of ProcessBatch). -/
def applyAct (st : St V X) (a : Act V) : St V X :=
  if (st.effs a.block).dead then st
  else { applySel g a.block a.sel { st with ov := a.ov } with ov := fun _ => none }

/-- Step 1.c of RunEagerBlocks (sec-runeagerblocks) for one block. -/
def eagerRun (st : St V X) (c : Nat) : St V X :=
  if (st.effs c).dead || skipped st c then st else rerun g c st

/-- One step of the loop of RunEagerBlocks (sec-runeagerblocks): the first block that waits, after its
  ancestors in EagerBlocks. -/
def estep (st : St V X) : St V X :=
  match st.eag with
  | some (b :: t, d) =>
    let st0 := { st with eag := some (t, b :: d) }
    if (st.effs b).dead || skipped st b then st0 else
    let ch := (ancs st b).filter (fun a => t.contains a || d.contains a)
    let st1 := { st with eag := some (t.filter (fun a => !ch.contains a), b :: d.filter (fun a => !ch.contains a)) }
    (ch.reverse ++ [b]).foldl (eagerRun g) st1
  | _ => st

/-- RunEagerBlocks (sec-runeagerblocks), with fuel. -/
def eagerLoop : Nat → St V X → St V X
  | 0, st => { st with stuck := st.stuck || (match st.eag with | some (_ :: _, _) => true | _ => false) }
  | n + 1, st => match st.eag with
    | some (_ :: _, _) => eagerLoop n (estep g st)
    | _ => st

/-- Step 1 of RunUserEffects (sec-runusereffects) for effect `e`. -/
def userVisit (n : Nat) (st : St V X) (e : Nat) : St V X :=
  if (st.effs e).dead || skipped st e then st else
  let d := isDirty g e st
  if d.1 then
    let s := rerun g e { d.2 with eag := some ([], []) }
    let s := eagerLoop g n { s with dfr := some st.early }
    { s with eag := none, dfr := none,
             early := fun i => if s.ds.sver i ≠ st.ds.sver i then some (s.ds.sval i) else st.early i }
  else d.2

/-- Step 12 of ProcessBatch: the entries of TeardownView that the next batch does not share are removed. -/
def pruneV (st : St V X) : St V X :=
  { st with view := st.view.map (fun w i => match w i, st.prev i with
    | some a, some b => if a.2 = b.2 then some a else none
    | _, _ => none) }

/-- The state when the user effects of a batch start to run: steps 1 to 8 of ProcessBatch, given the state after
  step 5. -/
def commitB (st : St V X) : St V X := st.acts.foldl (applyAct g) (closeB st)

/-- ProcessBatch (sec-processbatch). -/
def process (n : Nat) (st : St V X) : St V X :=
  let s := rounds g n n (openB st)
  pruneV ((s.coll.getD []).foldl (userVisit g n) (commitB g s))

/-- Step 3 of FlushBatch (sec-flushbatch), with fuel. -/
def batches (n : Nat) : Nat → St V X → St V X
  | 0, st => { st with stuck := st.stuck || st.bopen }
  | m + 1, st => if st.bopen then batches n m (process g n st) else st

/-- Flush (sec-flush, sec-flushbatch). -/
def flush (n : Nat) (st : St V X) : St V X :=
  if st.bopen then { batches g n n { st with view := some st.prev } with view := none, comm := false } else st

/-- `mount` (sec-mount): the root of the tree with its content, which runs at once; the user effects wait for the
  flush. -/
def mount (f : Fn V X) (st : St V X) : St V X :=
  let st1 : St V X := { st with
    effs := fset st.effs st.next ⟨.branch, 0, none, 0, [], f, [], 0, .done, [], .dirty, false, false, false⟩
    next := st.next + 1 }
  let p := exec g f st.next (Run.new st1) (begin st.next st1)
  (finish st.next p.2 p.1).up st.next (fun x => { x with shown := true })

/-- An operation from outside any reaction, between flushes. -/
inductive Op (V : Type) where
  | set (i : Nat) (v : V)
  | flush

/-- Performs an operation. -/
def runOp (n : Nat) (st : St V X) : Op V → St V X
  | .set i v => write g none i v st
  | .flush => flush g n st

/-- The states between operations, for a program: the component `f` is mounted, then sources are written and
  the batches are flushed. -/
inductive Reach (f : Fn V X) (vals : Nat → V) (n : Nat) : St V X → Prop where
  | mount : Reach f vals n (mount g f (St.init vals))
  | step {st : St V X} (op : Op V) : Reach f vals n st → Reach f vals n (runOp g n st op)

end ops

end SvelteReactivity.Pkg07Reactivity07
