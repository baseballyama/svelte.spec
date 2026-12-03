/-
  Annex D.1, the extended machine (sec-annex-d-lean-machine-ext): the graph of sources and
  deriveds with untracked reads, exceptions as values, assignments to deriveds (writable
  deriveds), abort signals of the runs of deriveds and their disconnection.

  The machine of `Derived.lean` has deriveds whose programs only make tracked reads and always
  return a value. This machine generalizes the program of a derived (`XProg`): a read may be made
  inside `untrack` (sec-untrack), a program may throw (step 6 of sec-updatereaction), the result
  of a read is a value or the exception that the read throws (so a program may catch it), and a
  program may call `getAbortSignal()` (sec-getabortsignal). Deriveds may be assigned
  (AssignDerived, sec-assignderived). The machine keeps no [[Status]] and no [[Reactions]]: every
  derived is checked by comparing the versions of its dependencies, as the specification checks a
  derived that is not connected (step 4 of sec-isdirty, step 3 of sec-setderivedvalue); a derived
  whose abort signal was aborted on disconnection is `dirty` (`force`, step 2.b of
  sec-removereaction). Connection itself is decided by the effects (`MachineEffects.lean`).

  Clause references: sec-get, sec-adddependency, sec-untrack, sec-isdirty, sec-updatederived,
  sec-executederived, sec-updatereaction, sec-commitdependencies, sec-setderivedvalue,
  sec-assignderived, sec-internalset, sec-set, sec-removereaction, sec-reactivity-abort-runs.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity.XM

open SvelteReactivity

/-- The function [[Fn]] of a derived of the extended machine (sec-reactivity-derived-records),
  over values `V` and exceptions `X`:
  * `ret v`: the function returns `v`;
  * `throw x`: the function throws `x` (step 6 of sec-updatereaction completes abruptly);
  * `read s k`: Get(s) (sec-get), tracked; `k` receives the value read, or the exception that the
    read throws (step 5 of sec-get, a derived holding an error), so that the program may catch it
    or rethrow it;
  * `readU s k`: Get(s) inside `untrack` (sec-untrack, req untrack.reads): the read records no
    dependency;
  * `signal next`: `getAbortSignal()` (sec-getabortsignal): the run requests the abort signal of
    the derived (sec-reactivity-abort-runs).
  A derived has no write: CheckMutation (sec-checkmutation) rejects writes of deriveds, and the
  model has no owned sources. -/
inductive XProg (V X : Type) where
  | ret (v : V)
  | throw (x : X)
  | read (s : Sig) (k : Except X V → XProg V X)
  | readU (s : Sig) (k : Except X V → XProg V X)
  | signal (next : XProg V X)

/-- Why the abort signal of a run was aborted (sec-reactivity-abort-runs): the next run of the
  same reaction starts (step 5 of sec-updatereaction, req reactivity.abort.rerun), the effect is
  destroyed by DestroyEffectChildren (step 2.a of sec-destroyeffectchildren,
  req reactivity.abort.destroy), or the derived is disconnected (step 2.b of sec-removereaction,
  req reactivity.abort.disconnect). -/
inductive Why where
  | rerun
  | destroy
  | disconnect
  deriving DecidableEq, Repr

/-- A reaction, as the owner of an abort controller: a derived or an effect. -/
inductive Who where
  | der (k : Nat)
  | eff (e : Nat)
  deriving DecidableEq, Repr

/-- An abort of the controller of run `run` of reaction `who`, with the reason `reason`
  (sec-reactivity-abort-runs: aborting means calling `abort` with the stale reaction error, while
  ActiveReaction and ActiveEffect are null). -/
structure Abort (R : Type) where
  who : Who
  run : Nat
  why : Why
  reason : R

/-- The static part of the extended machine:
  * `fn`: the function of each derived;
  * `srcEq`: [[Equals]] of each source (sec-createsource), `none` for identity, as in
    `Graph.srcEq`;
  * `strictEq`: IsStrictlyEqual (ECMA-262), an oracle of the machine used by step 3 of
    AssignDerived; it is a parameter, never an axiom;
  * `stale`: the stale reaction error (sec-reactivity-abort-runs), an implementation-provided
    object, and `isError`, the ECMAScript test `reason instanceof Error`, an oracle;
  * `listenD k n`: the source writes that the abort listeners of run `n` of derived `k` make
    when the signal is aborted (req reactivity.abort.listener-writes). -/
structure XGraph (V X R : Type) where
  fn : Nat → XProg V X
  srcEq : Option (Nat → V → V → Bool) := none
  strictEq : V → V → Bool
  stale : R
  isError : R → Bool
  listenD : Nat → Nat → List (Nat × V) := fun _ _ => []

/-- Equals(v, old) of source `i` (step 1 of sec-internalset). -/
def XGraph.srcEquals {V X R : Type} [DecidableEq V] (g : XGraph V X R) (i : Nat) (v old : V) : Bool :=
  match g.srcEq with
  | none => decide (v = old)
  | some f => f i v old

/-- The state of the sources and deriveds of the extended machine (sec-reactivity-sources,
  sec-reactivity-derived-records, sec-reactivity-agent-state):
  * `sval`, `sver`: [[Value]] and [[Version]] of each source; `wv`: WriteVersion;
  * `dval`: [[Value]] and [[IsError]] of each derived (`none`: uninitialized), `dver`: its
    [[Version]], `deps`: its [[Deps]] (signal, version, and a ghost field: the value read);
  * `ureads`: ghost (not in the specification): the values that the last run of the derived read
    inside `untrack`, which no operation consults;
  * `asg`: the assigned-value mark (step 6 of sec-internalset, step 1 of sec-setderivedvalue);
  * `force`: [[Status]] is `dirty` because the signal of the derived was aborted on
    disconnection (step 2.b of sec-removereaction);
  * `conn`: [[Connected]], maintained by the effects;
  * `req`: whether the last run of the derived requested an abort signal, `runs`: the number of
    runs of the derived (the controller of the last run is the controller of run `runs - 1`);
  * `aborts`: the aborts of controllers so far (instrumentation, in order);
  * `lw`: the writes of abort listeners not performed yet (see `MachineEffects.lean`). -/
structure DS (V X R : Type) where
  sval : Nat → V
  sver : Nat → Nat
  wv : Nat
  dval : Nat → Option (Except X V)
  dver : Nat → Nat
  deps : Nat → List (Dep (Except X V))
  ureads : Nat → List (Dep (Except X V))
  asg : Nat → Bool
  force : Nat → Bool
  conn : Nat → Bool
  req : Nat → Bool
  runs : Nat → Nat
  aborts : List (Abort R)
  lw : List (Nat × V)

variable {V X R : Type}

/-- The initial state: the sources have the values `vals` and version 0, no derived has run. -/
def DS.init (vals : Nat → V) : DS V X R :=
  ⟨vals, fun _ => 0, 0, fun _ => none, fun _ => 0, fun _ => [], fun _ => [], fun _ => false,
   fun _ => false, fun _ => false, fun _ => false, fun _ => 0, [], []⟩

section
variable [Inhabited V]

/-- The current [[Value]] of a signal, with [[IsError]] (step 5 of sec-get): a source has a value,
  a derived its value or its error (`ok default` while uninitialized). -/
def DS.cur (st : DS V X R) : Sig → Except X V
  | .src i => .ok (st.sval i)
  | .der j => (st.dval j).getD (.ok default)

/-- The current [[Version]] of a signal. -/
def DS.curVer (st : DS V X R) : Sig → Nat
  | .src i => st.sver i
  | .der j => st.dver j

/-- The oracle that answers a read with the value recorded in a dependency list. -/
def oracleR (l : List (Dep (Except X V))) : Sig → Except X V :=
  fun s => (lookup l s).getD (.ok default)

end

namespace XProg

/-- The result of a program when every tracked read of `s` is answered by `o s` and every
  untracked read by `u s` (sec-updatereaction, sec-untrack). -/
def eval (o u : Sig → Except X V) : XProg V X → Except X V
  | ret v => .ok v
  | throw x => .error x
  | read s k => eval o u (k (o s))
  | readU s k => eval o u (k (u s))
  | signal next => eval o u next

/-- The signals that a program reads outside `untrack`, in order, with repetitions
  (sec-adddependency). -/
def treads (o u : Sig → Except X V) : XProg V X → List Sig
  | ret _ => []
  | throw _ => []
  | read s k => s :: treads o u (k (o s))
  | readU s k => treads o u (k (u s))
  | signal next => treads o u next

/-- The signals that a program reads inside `untrack`, in order. -/
def ureadsOf (o u : Sig → Except X V) : XProg V X → List Sig
  | ret _ => []
  | throw _ => []
  | read s k => ureadsOf o u (k (o s))
  | readU s k => s :: ureadsOf o u (k (u s))
  | signal next => ureadsOf o u next

/-- Whether the program calls `getAbortSignal()` (sec-getabortsignal). -/
def requests (o u : Sig → Except X V) : XProg V X → Bool
  | ret _ => false
  | throw _ => false
  | read s k => requests o u (k (o s))
  | readU s k => requests o u (k (u s))
  | signal _ => true

/-- Every derived that the program reads, tracked or not, on every path, has a number below `n`:
  the deriveds are numbered topologically (as `Prog.Below`, sec-annex-d-lean-acyclic). -/
def Below (n : Nat) : XProg V X → Prop
  | ret _ => True
  | throw _ => True
  | read s k => (∀ j, s = .der j → j < n) ∧ ∀ r, Below n (k r)
  | readU s k => (∀ j, s = .der j → j < n) ∧ ∀ r, Below n (k r)
  | signal next => Below n next

/-- A program of the fragment of the base machine (`Prog`): no untracked read, no throw, no
  `getAbortSignal()`, and its continuations ignore exceptions (`Plain`). -/
def Plain : XProg V X → Prop
  | ret _ => True
  | throw _ => False
  | read _ k => ∀ r, Plain (k r)
  | readU _ _ => False
  | signal _ => False

end XProg

/-- The graph is acyclic: every derived reads, on every path, only deriveds with a smaller number
  (sec-annex-d-lean-acyclic). -/
def XGraph.Acyclic (g : XGraph V X R) : Prop := ∀ d, (g.fn d).Below d

/-- Whether a new result `r` of a derived is the same as its value `o` (step 2 of
  sec-setderivedvalue): an error is always a change, and so is a new value of a derived that held
  an error; two values are the same when they are identical (the model's [[Equals]] of deriveds,
  see the simplifications). -/
def sameR [DecidableEq V] : Option (Except X V) → Except X V → Bool
  | some (.ok w), .ok v => decide (v = w)
  | _, _ => false

/-- AddDependency (sec-adddependency): a signal is recorded once per run, at its first read, with
  the version that the read saw (step 4 of sec-get) and, as a ghost, the value read. -/
def recordX (acc : List (Dep (Except X V))) (s : Sig) (ver : Nat) (x : Except X V) :
    List (Dep (Except X V)) :=
  if (lookup acc s).isSome then acc else acc ++ [⟨s, ver, x⟩]

/-- The result of a run of a derived: the state, the result, the tracked reads, the untracked
  reads (ghost) and whether `getAbortSignal()` was called. -/
structure RunRes (V X R : Type) where
  st : DS V X R
  res : Except X V
  acc : List (Dep (Except X V))
  uacc : List (Dep (Except X V))
  rq : Bool

/-- A handle for UpdateDerived on the deriveds with a smaller number (UpdateDerived is defined by
  well-founded recursion on the topological numbering, as `upd` in `Derived.lean`). -/
abbrev XRec (V X R : Type) (k : Nat) := (j : Nat) → j < k → DS V X R → DS V X R

section ops
variable [Inhabited V] [DecidableEq V] (g : XGraph V X R)

/-- Abort the controller of the last run of derived `k` if that run requested a signal
  (step 5 of sec-updatereaction, step 2.b of sec-removereaction): the abort, with the stale
  reaction error (req reactivity.abort.reason), is recorded, and the writes of the listeners are
  queued, to be performed with ActiveReaction null (req reactivity.abort.listener-writes). -/
def abortD (k : Nat) (why : Why) (st : DS V X R) : DS V X R :=
  if st.req k then
    { st with req := fset st.req k false,
              aborts := st.aborts ++ [⟨.der k, st.runs k - 1, why, g.stale⟩],
              lw := st.lw ++ g.listenD k (st.runs k - 1) }
  else st

/-- Get (sec-get) of `s` while derived `k` runs: a source is read directly; a derived with a
  smaller number is brought up to date (step 3.d) and its value or error is returned (step 5).
  A derived with a larger number does not occur in an acyclic graph. -/
def getIn (k : Nat) (rec : XRec V X R k) (s : Sig) (st : DS V X R) : DS V X R × Except X V :=
  match s with
  | .src i => (st, .ok (st.sval i))
  | .der j => if h : j < k then let st' := rec j h st; (st', st'.cur (.der j)) else (st, st.cur (.der j))

/-- Call(derived.[[Fn]]) inside UpdateReaction (sec-updatereaction) for derived `k`: the program
  runs, performing Get for each read; the tracked reads are recorded (AddDependency), the
  untracked reads are not (they are kept as a ghost). -/
def runX (k : Nat) (rec : XRec V X R k) :
    XProg V X → List (Dep (Except X V)) → List (Dep (Except X V)) → Bool → DS V X R → RunRes V X R
  | .ret v, acc, uacc, rq, st => ⟨st, .ok v, acc, uacc, rq⟩
  | .throw x, acc, uacc, rq, st => ⟨st, .error x, acc, uacc, rq⟩
  | .read s k', acc, uacc, rq, st =>
    let r := getIn k rec s st
    runX k rec (k' r.2) (recordX acc s (r.1.curVer s) r.2) uacc rq r.1
  | .readU s k', acc, uacc, rq, st =>
    let r := getIn k rec s st
    runX k rec (k' r.2) acc (recordX uacc s (r.1.curVer s) r.2) rq r.1
  | .signal next, acc, uacc, _, st => runX k rec next acc uacc true st

/-- Step 4.b of IsDirty (sec-isdirty): the dependencies in order, each derived brought up to
  date, stopping at the first whose version differs. -/
def checkDepsX (k : Nat) (rec : XRec V X R k) : List (Dep (Except X V)) → DS V X R → Bool × DS V X R
  | [], st => (false, st)
  | d :: rest, st =>
    match d.sig with
    | .src i => if st.sver i = d.ver then checkDepsX k rec rest st else (true, st)
    | .der j =>
      if h : j < k then
        let st' := rec j h st
        if st'.dver j = d.ver then checkDepsX k rec rest st' else (true, st')
      else (true, st)

/-- IsDirty (sec-isdirty) of derived `k`: a derived that never ran, or whose status is `dirty`
  (`force`), is dirty; otherwise its dependencies are checked. For an assigned derived, step 2
  ("a dependency of the run that produced the derived's previous value was written after the
  assignment") is the same check, since AssignDerived brings the derived up to date first (step 2
  of sec-assignderived), so its dependencies have the recorded versions when it is assigned. -/
def isDirtyX (k : Nat) (rec : XRec V X R k) (st : DS V X R) : Bool × DS V X R :=
  if (st.dval k).isNone || st.force k then (true, st) else checkDepsX k rec (st.deps k) st

/-- CommitDependencies (sec-commitdependencies) and SetDerivedValue (sec-setderivedvalue) for
  derived `k` after a run: its dependencies are the tracked reads; the assigned-value mark and a
  `dirty` status are cleared; the result is stored with a new version unless it is the same as the
  value (step 2), an exception being always a change. -/
def commitX (k : Nat) (r : RunRes V X R) : DS V X R :=
  let st := r.st
  let st1 := { st with deps := fset st.deps k r.acc, ureads := fset st.ureads k r.uacc,
                       asg := fset st.asg k false, force := fset st.force k false,
                       req := fset st.req k r.rq, runs := fset st.runs k (st.runs k + 1) }
  if sameR (st1.dval k) r.res then st1
  else { st1 with dval := fset st1.dval k (some r.res), dver := fset st1.dver k (st1.wv + 1),
                  wv := st1.wv + 1 }

/-- ExecuteDerived (sec-executederived) and UpdateReaction (sec-updatereaction) for derived `k`:
  the signal of the previous run is aborted (step 5), the function runs, and its dependencies and
  value are committed. -/
def executeX (k : Nat) (rec : XRec V X R k) (st : DS V X R) : DS V X R :=
  commitX k (runX k rec (g.fn k) [] [] false (abortD g k .rerun st))

/-- One step of UpdateDerived (sec-updatederived). -/
def updStepX (k : Nat) (rec : XRec V X R k) (st : DS V X R) : DS V X R :=
  let r := isDirtyX k rec st
  if r.1 then executeX g k rec r.2 else r.2

/-- UpdateDerived (sec-updatederived), by well-founded recursion on the numbering. -/
def upd (k : Nat) (st : DS V X R) : DS V X R :=
  updStepX g k (fun j _ st' => upd j st') st
termination_by k

theorem upd_eq (k : Nat) (st : DS V X R) :
    upd g k st = updStepX g k (fun j _ st' => upd g j st') st := by
  rw [upd]

/-- Get (sec-get) from outside any reaction: a derived is brought up to date and its value or
  error is returned (steps 3.d and 5). -/
def get (s : Sig) (st : DS V X R) : DS V X R × Except X V :=
  match s with
  | .src i => (st, .ok (st.sval i))
  | .der j => let st' := upd g j st; (st', st'.cur (.der j))

/-- InternalSet (sec-internalset), steps 1 and 5, of source `i`: an equal value is not a change;
  otherwise the value and a new version are stored. (Batches, MarkReactions and the writes of a
  run are added by `MachineEffects.lean`.) -/
def setS (i : Nat) (v : V) (st : DS V X R) : DS V X R :=
  if g.srcEquals i v (st.sval i) then st
  else { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1 }

/-- Step 4 of AssignDerived (sec-assignderived), steps 5 and 6 of InternalSet (sec-internalset): the
  derived holds `w`, with a new version and the assigned-value mark. -/
def ovr (st : DS V X R) (d : Nat) (w : V) : DS V X R :=
  { st with dval := fset st.dval d (some (.ok w)), dver := fset st.dver d (st.wv + 1),
            wv := st.wv + 1, asg := fset st.asg d true }

/-- Steps 3 and 4 of AssignDerived (sec-assignderived) on the derived brought up to date: if `w` is
  strictly equal to its value, which is not an error, nothing happens; otherwise `ovr`. -/
def assignStep (st1 : DS V X R) (d : Nat) (w : V) : DS V X R :=
  match st1.dval d with
  | some (.ok w') => if g.strictEq w w' then st1 else ovr st1 d w
  | _ => ovr st1 d w

/-- AssignDerived(d, w) (sec-assignderived): the derived is brought up to date (step 2), then
  `assignStep`. Its dependencies are those of the evaluation of step 2. -/
def assign (d : Nat) (w : V) (st : DS V X R) : DS V X R :=
  assignStep g (upd g d st) d w

/-- Steps 2.a and 2.b of RemoveReaction (sec-removereaction) for derived `k`: it is no longer
  connected, and if its last run requested an abort signal, the signal is aborted and its status
  becomes `dirty` (req reactivity.abort.disconnect). -/
def disconnectD (k : Nat) (st : DS V X R) : DS V X R :=
  let st1 := { st with conn := fset st.conn k false }
  if st.req k then { abortD g k .disconnect st1 with force := fset st1.force k true } else st1

/-- Whether signal `s` reaches signal `x` through the recorded dependencies: `s` is `x`, or `s` is a
  derived one of whose recorded dependencies (with a smaller number, or a source) reaches `x`. A
  change of `x` invalidates exactly the signals that reach it (sec-markreactions, in the closed form
  of sec-annex-d-lean-operations). -/
def reachB (st : DS V X R) (x : Sig) : Sig → Bool
  | .src i => decide (Sig.src i = x)
  | .der j => decide (Sig.der j = x) ||
      (st.deps j).any (fun d => match d.sig with
        | .src i => decide (Sig.src i = x)
        | .der m => if _h : m < j then reachB st x (.der m) else false)
termination_by s => match s with | .src _ => 0 | .der j => j + 1

/-- A decidable form of "up to date" (`fresh` of `MachineDerivedProofs.lean`, sec-isdirty). -/
def freshB (st : DS V X R) : Sig → Bool
  | .src _ => true
  | .der j => (st.dval j).isSome && !st.force j &&
      (st.deps j).all (fun d => decide (st.curVer d.sig = d.ver) && match d.sig with
        | .src _ => true
        | .der m => if _h : m < j then freshB st (.der m) else false)
termination_by s => match s with | .src _ => 0 | .der j => j + 1

end ops

end SvelteReactivity.XM
