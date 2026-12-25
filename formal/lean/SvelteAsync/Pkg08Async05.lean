/-
  Annex D.9 (SvelteAsync), work package 08-async-05: fork objects, and abort signals across batches
  (async.fork.commit, async.fork.commit-promise, async.fork.commit-superseded, async.fork.commit-again,
  async.fork.discard-after-commit, async.fork.commit-discarded, async.fork.timing, async.fork.throws,
  async.abort.fork-speculative, async.abort.fork-commit, async.abort.rerun, async.abort.reason;
  sec-async-fork, sec-getabortsignal).

  The machine of `Pkg08Async03.lean` (`FSt`, `fstep`) has the batches of forks. This file adds what a
  program sees of them, and uses that machine as it is:

  * `TSt`: the machine with the committed evaluations that an evaluation of an open batch has replaced
    (`cm`). Together with the abort events of the machine they are the signals that the runtime has
    aborted (`Ab`, sec-getabortsignal);
  * `W`: the world of a program: that machine, the changes that have not been flushed, the fork objects,
    the promises that the calls of `commit()` returned, and the `AbortSignal` object of every evaluation;
  * `Fn`: the function that is passed to `fork()`: it reads and writes state, can throw, and can call
    `fork()` itself; `Code`: the code of an event handler or of an effect;
  * `forkW`, `commitW`, `discardW`: Fork(fn), and the methods of a fork object
    (sec-fork, sec-async-fork-client). `commitW` and `discardW` do not test whether the fork is still
    open before they reach for its batch: that a second `commit()`, and a `discard()` after a
    `commit()`, find no batch is a theorem, not a definition.
-/
import SvelteAsync.Pkg08Async03Super
import SvelteAsync.IntSignal
import SvelteAsync.Row08Destroy

namespace SvelteAsync.Full.Pkg08Async05

open SvelteReactivity (Sig)
open SvelteAsync (W Rid latest srcVal dedup)
open SvelteAsync.Full.Pkg08Async03
open SvelteAsync.Full.Conn (DSig openId Cmtd)
open SvelteAsync.Full.Row08 (ErrO)

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] [Inhabited V]

/-! ## The signals -/

/-- The machine with the committed evaluations whose signal has been aborted because an open batch has
  an evaluation of the same expression (sec-getabortsignal, async.abort.rerun). -/
structure TSt (V : Type) where
  s : Pkg08Async03.FSt V
  cm : List Rid := []

/-- The committed evaluations that an evaluation of an open batch replaces: those of the expressions
  that call `getAbortSignal()` and have a started run in an open batch that is not a fork
  (async.abort.rerun, async.abort.fork-commit). -/
def cmNow (A : App V) (st : St V) : List Rid :=
  (List.range A.nA).filterMap (fun j =>
    if A.sig j && st.bs.any (fun b => startedIn b.runs j) then (st.shown j).map (·.rid) else none)

/-- After an operation that gave `s`: the committed evaluations that are replaced now are recorded
  (sec-getabortsignal). -/
def mark (P : Comp V) (s : Pkg08Async03.FSt V) (cm : List Rid) : TSt V :=
  { s := s, cm := cm ++ (cmNow P.A s.st).filter (fun x => !decide (x ∈ cm)) }

/-- Settlement (`fstab`), recording the replaced evaluations after every operation. -/
def tstab (P : Comp V) : Nat → TSt V → TSt V
  | 0, t => t
  | n + 1, t =>
    match fadvance P t.s with
    | none => t
    | some s' => tstab P n (mark P s' t.cm)

/-- One input of the machine (`fstep`), recording the replaced evaluations after every operation. -/
def tstep (P : Comp V) (t : TSt V) (e : FEvent V) : TSt V :=
  let a := mark P (fstart P t.s e) t.cm
  let b := mark P (ffirst P t.s e) a.cm
  tstab P (measure P.A b.s.st) b

/-- Mounting (`finit`). -/
def tinit (P : Comp V) : TSt V := tstab P (measure P.A (finit0 P).st) (mark P (finit0 P) [])

/-- The runtime has aborted the signal of the evaluation `x` (sec-getabortsignal): the machine has
  replaced it in its batch or in the content that does not show yet, or by a merge; an operation of a
  fork has aborted it; or it was committed and has been replaced. -/
def Ab (t : TSt V) (x : Rid) : Prop := Ev.abort x ∈ t.s.st.log ∨ x ∈ t.s.flog ∨ x ∈ t.cm

/-- `Ab` as a list. -/
def aborts (t : TSt V) : List Rid := abortsOf t.s.st.log ++ t.s.flog ++ t.cm

theorem mem_aborts {t : TSt V} {x : Rid} : x ∈ aborts t ↔ Ab t x := by
  simp only [aborts, List.mem_append, mem_abortsOf, Ab, or_assoc]

/-! ## The code of a program -/

/-- What a call throws, or what a promise rejects with: the runtime errors of `fork()` and `commit()`,
  or the exception of the program (sec-fork). -/
inductive Err (V : Type) where
  | timing
  | discarded
  | user (v : V)
  deriving DecidableEq, Repr

/-- The code of the function that is passed to `fork()` (sec-fork step 5): it reads signals and writes
  sources, may throw (an exception of its own, or one that it has caught), and may call `fork()` itself, with
  the function `fn`; the continuation receives the error of that call, so that it may catch it. -/
inductive Fn (V : Type) where
  | done
  | throw (e : Err V)
  | read (x : Sig) (k : V → Fn V)
  | write (i : Nat) (v : V) (k : Fn V)
  | fork (fn : Fn V) (k : Except (Err V) Unit → Fn V)

/-- Step 2 of Fork(fn) (sec-fork, async.fork.timing): `eff` tells whether an effect is active, `inFork`
  whether the current batch is a fork. -/
def forkCheck (eff inFork : Bool) : Option (Err V) := if eff || inFork then some .timing else none

/-- The source values that code outside a batch, or in the function of a fork, sees: its own writes `ws`,
  made at time `t`, over the last writes that updates and committed forks have made (sec-fork step 5). -/
def outside (A : App V) (hist : List (W V)) (t : Nat) (ws : List (Nat × V)) : Nat → V :=
  srcVal A.init ((newBatch t ws).ws ++ hist)

/-- A write (sec-set): a value that the source already has is not a change. -/
def push (A : App V) (hist : List (W V)) (t : Nat) (ws : List (Nat × V)) (i : Nat) (v : V) : List (Nat × V) :=
  if outside A hist t ws i = v then ws else ws ++ [(i, v)]

/-- Run the function of a fork whose batch was created at time `t` (sec-fork step 5): the writes that it
  has made, and how it ended. -/
def Fn.run (A : App V) (hist : List (W V)) (t : Nat) : Fn V → List (Nat × V) → List (Nat × V) × Except (Err V) Unit
  | .done, ws => (ws, .ok ())
  | .throw e, ws => (ws, .error e)
  | .read x k, ws => (k (ov A (outside A hist t ws) x)).run A hist t ws
  | .write i v k, ws => k.run A hist t (push A hist t ws i v)
  | .fork _ k, ws =>
    match forkCheck false true with
    | some e => (k (.error e)).run A hist t ws
    | none => (k (.ok ())).run A hist t ws

/-! ## The world -/

/-- The state of a fork object (sec-async-fork-client). -/
inductive FSta where
  | active
  | committed
  | discarded
  deriving DecidableEq, Repr

/-- A fork object: the time at which its batch was created, the writes of the batch, its state, and
  whether the batch was discarded because a later batch wrote all of its sources
  (sec-commitbatch step 9.a). -/
structure FObj (V : Type) where
  id : Nat
  ws : List (W V)
  sta : FSta := .active
  gone : Bool := false

/-- The state of a promise that `commit()` returned (sec-async-fork-client). -/
inductive PSta (V : Type) where
  | pending
  | resolved
  | rejected (e : Err V)
  deriving DecidableEq, Repr

/-- The world of a program (sec-async-fork-client): the machine; the changes of the current batch that
  have not been flushed; the fork objects; the promises of the calls of `commit()`, each with its fork,
  in the order of the calls; and the `AbortSignal` object of every evaluation, whose reasons are values
  of the type `R` (sec-getabortsignal). -/
structure World (V R : Type) where
  t : TSt V
  cur : List (Nat × V) := []
  objs : List (FObj V) := []
  proms : List (Nat × PSta V) := []
  sigs : Rid → DSig R

/-- Step 9.a of CommitBatch for the fork `f` (sec-commitbatch): one of the batches `new` that have just
  been committed is later than `f` and has written every source that `f` writes. -/
def obsolete (new : List (List Nat)) (done : List (W V)) (f : Batch V) : Bool :=
  !f.ws.isEmpty && new.any (fun ids => decide (∀ i ∈ ids.head?, f.id < i) && !ids.isEmpty &&
    f.ws.all (fun w => done.any (fun d => decide (d.src = w.src) && decide (d.bid ∈ ids) && decide (f.id < d.bid))))

/-- The forks that the commits of an input discard (sec-commitbatch step 9.a). -/
def goneNow (st0 : St V) (s : Pkg08Async03.FSt V) : List Nat :=
  (s.forks.filter (obsolete ((commitsOf s.st.log).drop (commitsOf st0.log).length) s.st.done)).map (·.id)

/-- A promise of `commit()` after an operation (sec-async-fork-client step 3): it resolves when no open
  batch carries the batch of the fork any more. -/
def settleP (st : St V) (p : Nat × PSta V) : Nat × PSta V :=
  match p.2 with
  | .pending => (p.1, if openId st p.1 then .pending else .resolved)
  | _ => p

/-- The message of the reason with which the reference implementation aborts signals
  (async.abort.reason; the message is implementation-defined). -/
def staleMessage : String := "The reaction that called `getAbortSignal()` was re-run or destroyed"

variable {R : Type}

/-- An input of the machine in the world of a program: the machine, step 9.a of CommitBatch for the
  forks, the promises of `commit()`, and the signals, which the runtime aborts with a new `Error`
  object (sec-commitbatch, sec-async-fork-client, sec-getabortsignal, async.abort.reason). -/
def mstep (P : Comp V) (J : ErrO R) (w : World V R) (e : FEvent V) : World V R :=
  let t1 := tstep P w.t e
  let gone := goneNow w.t.s.st t1.s
  let t2 := gone.foldl (fun t i => tstep P t (.discard i)) t1
  { w with
    t := t2
    objs := w.objs.map (fun o => if o.id ∈ gone then { o with gone := true } else o)
    proms := w.proms.map (settleP t2.s.st)
    sigs := fun x => if x ∈ aborts t2 then (w.sigs x).signalAbort (J.newError staleMessage) else w.sigs x }

/-- The source values that code outside a batch reads, with the changes that are not flushed yet. -/
def World.val (P : Comp V) (w : World V R) : Nat → V := outside P.A w.t.s.st.hist w.t.s.st.clock w.cur

/-- A write to a source outside a fork (sec-set): a change of the current batch. -/
def writeW (P : Comp V) (w : World V R) (i : Nat) (v : V) : World V R :=
  { w with cur := push P.A w.t.s.st.hist w.t.s.st.clock w.cur i v }

/-- Flush() (sec-flush): the changes of the current batch become an update. -/
def flushW (P : Comp V) (J : ErrO R) (w : World V R) : World V R :=
  if w.cur.isEmpty then w else { mstep P J w (.input (.update w.t.s.st.clock w.cur)) with cur := [] }

/-- Fork(fn) (sec-fork), called while an effect is active (`eff`) or not: the result is the time of the
  new fork, which identifies the fork object, or the exception that the call throws.
  * step 2: `forkCheck`; step 3: `flushW`;
  * steps 4 and 5: the batch is created, and `fn` runs; if it throws, the batch is discarded and the
    exception is thrown again;
  * step 6: the batch is flushed speculatively (`FEvent.fork`); step 7: the fork object. -/
def forkW (P : Comp V) (J : ErrO R) (eff : Bool) (w : World V R) (fn : Fn V) : World V R × Except (Err V) Nat :=
  match forkCheck eff false with
  | some e => (w, .error e)
  | none =>
    let w1 := flushW P J w
    let n := w1.t.s.st.clock
    let r := fn.run P.A w1.t.s.st.hist n []
    let created : Pkg08Async03.FSt V := { w1.t.s with forks := w1.t.s.forks ++ [newBatch n r.1] }
    match r.2 with
    | .error e =>
      ({ w1 with t := { w1.t with s := { created with forks := created.forks.filter (fun f => decide (f.id ≠ n)) } } }, .error e)
    | .ok _ =>
      let w2 := mstep P J w1 (.fork n r.1)
      ({ w2 with objs := w2.objs ++ [{ id := n, ws := (newBatch n r.1).ws }] }, .ok n)

/-- The fork object of the fork created at time `n`. -/
def World.obj (w : World V R) (n : Nat) : Option (FObj V) := w.objs.find? (fun o => decide (o.id = n))

/-- The fork object after `commit()` or `discard()`: a fork that is committed or discarded stays so. -/
def FObj.become (n : Nat) (s : FSta) (o : FObj V) : FObj V :=
  if o.id = n ∧ o.sta = .active then { o with sta := s } else o

/-- `commit()` of the fork created at time `n` (sec-async-fork-client): its batch, if there is one,
  becomes an open batch and is flushed, and a promise is returned. The promise rejects if the fork was
  discarded; otherwise it resolves when no open batch carries the batch of the fork. -/
def commitW (P : Comp V) (J : ErrO R) (w : World V R) (n : Nat) : World V R :=
  match w.obj n with
  | none => w
  | some o =>
    let w1 := mstep P J w (.commitFork n)
    { w1 with
      objs := w1.objs.map (FObj.become n .committed)
      proms := w1.proms ++ [(n, if o.sta = .discarded then .rejected .discarded
        else if openId w1.t.s.st n then .pending else .resolved)] }

/-- `discard()` of the fork created at time `n` (sec-async-fork-client): its batch, if there is one that
  is still a fork, is discarded. -/
def discardW (P : Comp V) (J : ErrO R) (w : World V R) (n : Nat) : World V R :=
  match w.obj n with
  | none => w
  | some _ =>
    let w1 := mstep P J w (.discard n)
    { w1 with objs := w1.objs.map (FObj.become n .discarded) }

/-- The promise of the run `r` of an async expression settles with `v` (sec-settlerun). -/
def settleW (P : Comp V) (J : ErrO R) (w : World V R) (r : Rid) (v : V) : World V R :=
  mstep P J w (.input (.resolve r v))

/-- The world after mounting (sec-async-initial). -/
def initW (P : Comp V) (J : ErrO R) : World V R :=
  { t := tinit P
    sigs := fun x => if x ∈ aborts (tinit P) then DSig.fresh.signalAbort (J.newError staleMessage) else DSig.fresh }

/-! ## The code of handlers and effects -/

/-- Code that is not in the function of a fork: that of an event handler, or of an effect. A fork object
  is named by the time that `fork()` returned (sec-async-fork-client). -/
inductive Code (V : Type) where
  | done
  | throw (e : Err V)
  | read (x : Sig) (k : V → Code V)
  | write (i : Nat) (v : V) (k : Code V)
  | flush (k : Code V)
  | fork (fn : Fn V) (k : Except (Err V) Nat → Code V)
  | commit (n : Nat) (k : Code V)
  | discard (n : Nat) (k : Code V)

/-- Run code; `eff` tells whether an effect is active, as in the body of an `$effect`
  (sec-fork step 2). -/
def Code.run (P : Comp V) (J : ErrO R) (eff : Bool) : Code V → World V R → World V R × Except (Err V) Unit
  | .done, w => (w, .ok ())
  | .throw e, w => (w, .error e)
  | .read x k, w => (k (ov P.A (w.val P) x)).run P J eff w
  | .write i v k, w => k.run P J eff (writeW P w i v)
  | .flush k, w => k.run P J eff (flushW P J w)
  | .fork fn k, w => (k (forkW P J eff w fn).2).run P J eff (forkW P J eff w fn).1
  | .commit n k, w => k.run P J eff (commitW P J w n)
  | .discard n k, w => k.run P J eff (discardW P J w n)

/-- The worlds that a program can reach: by writes, flushes (`flushSync()`, or the microtask that
  flushes the current batch), calls of `fork()`, `commit()` and `discard()`, in handlers and in effects,
  and the settlement of runs (sec-async-fork-client). -/
inductive WReach (P : Comp V) (J : ErrO R) : World V R → Prop where
  | init : WReach P J (initW P J)
  | write {w : World V R} (i : Nat) (v : V) : WReach P J w → WReach P J (writeW P w i v)
  | flush {w : World V R} : WReach P J w → WReach P J (flushW P J w)
  | fork {w : World V R} (eff : Bool) (fn : Fn V) : WReach P J w → WReach P J (forkW P J eff w fn).1
  | commit {w : World V R} (n : Nat) : WReach P J w → WReach P J (commitW P J w n)
  | discard {w : World V R} (n : Nat) : WReach P J w → WReach P J (discardW P J w n)
  | settle {w : World V R} (r : Rid) (v : V) : WReach P J w → WReach P J (settleW P J w r v)

/-- Running code leads from a reachable world to a reachable world. -/
theorem run_reach {P : Comp V} {J : ErrO R} (eff : Bool) : ∀ (c : Code V) {w : World V R}, WReach P J w →
    WReach P J (c.run P J eff w).1
  | .done, _, h => h
  | .throw _, _, h => h
  | .read _ k, _, h => run_reach eff (k _) h
  | .write i v k, _, h => run_reach eff k (.write i v h)
  | .flush k, _, h => run_reach eff k (.flush h)
  | .fork fn k, _, h => run_reach eff (k _) (.fork eff fn h)
  | .commit n k, _, h => run_reach eff k (.commit n h)
  | .discard n k, _, h => run_reach eff k (.discard n h)

/-! ## The machine is that of `Pkg08Async03.lean` -/

/-- The states of the machine with its signals after mounting and after every input. -/
inductive TReach (P : Comp V) : TSt V → Prop where
  | init : TReach P (tinit P)
  | step {t : TSt V} (e : FEvent V) : TReach P t → TReach P (tstep P t e)

/-- The states of the machine with its signals between two operations (`FLoop`). -/
inductive TLoop (P : Comp V) : TSt V → Prop where
  | init : TLoop P (mark P (finit0 P) [])
  | start {t : TSt V} (e : FEvent V) : TReach P t → TLoop P (mark P (fstart P t.s e) t.cm)
  | first {t : TSt V} (e : FEvent V) : TReach P t →
      TLoop P (mark P (ffirst P t.s e) (mark P (fstart P t.s e) t.cm).cm)
  | next {t : TSt V} {s' : Pkg08Async03.FSt V} : TLoop P t → fadvance P t.s = some s' → TLoop P (mark P s' t.cm)

theorem tstab_s {P : Comp V} : ∀ (n : Nat) (t : TSt V), (tstab P n t).s = fstab P n t.s
  | 0, _ => rfl
  | n + 1, t => by
    simp only [tstab, fstab]
    cases h : fadvance P t.s with
    | none => rfl
    | some s' => exact tstab_s n _

/-- **The machine is that of `Pkg08Async03.lean`** (sec-annex-d-async). -/
theorem tstep_s (P : Comp V) (t : TSt V) (e : FEvent V) : (tstep P t e).s = Pkg08Async03.fstep P t.s e := tstab_s _ _

theorem tinit_s (P : Comp V) : (tinit P).s = Pkg08Async03.finit P := tstab_s _ _

theorem treach_freach {P : Comp V} {t : TSt V} (h : TReach P t) : Pkg08Async03.FReach P t.s := by
  induction h with
  | init => rw [tinit_s]; exact .init
  | step e _ ih => rw [tstep_s]; exact .step e ih

theorem tstab_loop {P : Comp V} : ∀ (n : Nat) {t : TSt V}, TLoop P t → TLoop P (tstab P n t)
  | 0, _, h => h
  | n + 1, t, h => by
    simp only [tstab]
    split
    · exact h
    · rename_i s' he; exact tstab_loop n (.next h he)

theorem treach_loop {P : Comp V} {t : TSt V} (h : TReach P t) : TLoop P t := by
  cases h with
  | init => exact tstab_loop _ .init
  | step e hr => exact tstab_loop _ (.first e hr)

theorem tloop_floop {P : Comp V} {t : TSt V} (h : TLoop P t) : FLoop P t.s := by
  induction h with
  | init => exact .init
  | start e hr => exact .start e (treach_freach hr)
  | first e hr => exact .first e (treach_freach hr)
  | next _ he ih => exact .next ih he

end SvelteAsync.Full.Pkg08Async05
