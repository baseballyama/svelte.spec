/-
  Annex D.1, package 05-derived-effects-03: a machine whose deriveds are created while it runs and have
  an owner (sec-reactivity-derived-records, sec-evaluatederived).

  The machines of `Derived.lean` and `MachineDerived.lean` have a fixed graph of deriveds without owners.
  Here a derived is an object made by CreateDerived: it records the current effect as its owner. The
  effects form a tree with error boundaries; an effect can be destroyed or paused. A derived may read
  any derived, itself included: the numbering of the deriveds means nothing.

  JavaScript functions are programs (`Prog`), as in `MachineDerived.lean`. UpdateDerived recurses through
  programs that may be cyclic, so it is defined by recursion on the free depth of the call stack of the
  host: with no depth left it throws `overflow` (the `RangeError` of a host). The theorems hold for every
  depth.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived, sec-executederived,
  sec-updatereaction, sec-commitdependencies, sec-setderivedvalue, sec-handleerror,
  sec-invokeerrorboundary, sec-teardownvalue, sec-runteardown, sec-initializederiveddeclarator.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity.Pkg05DerivedEffects03

open SvelteReactivity

/-- A JavaScript function that reads signals and creates deriveds, over values `V` and exceptions `X`:
  * `ret v`, `throw x`: the function returns or throws;
  * `read s k`: Get(s) (sec-get); `k` receives the value, or the exception that the read throws, so the
    function may catch it;
  * `readU s k`: Get(s) inside `untrack` (sec-untrack);
  * `create fn k`: `const d = $derived.by(fn)` (sec-initializederiveddeclarator); `k` receives `d`;
  * `say v next`: `console.log(v)`. -/
inductive Prog (V X : Type) where
  | ret (v : V)
  | throw (x : X)
  | read (s : Sig) (k : Except X V → Prog V X)
  | readU (s : Sig) (k : Except X V → Prog V X)
  | create (fn : Prog V X) (k : Nat → Prog V X)
  | say (v : V) (next : Prog V X)

/-- An element of [[Deps]] (sec-reactivity-derived-records): a signal and the version recorded. -/
structure Dp where
  sig : Sig
  ver : Nat
  deriving DecidableEq, Repr

/-- The record of a derived (sec-reactivity-derived-records): [[Fn]], [[Owner]], [[Value]] with
  [[IsError]] (`none`: [[HasRun]] is false), [[Version]] and [[Deps]]. -/
structure DR (V X : Type) where
  fn : Prog V X
  owner : Option Nat
  val : Option (Except X V)
  ver : Nat
  deps : List Dp

/-- The kinds of effects that the machine tells apart: a user effect (`$effect`), the effect of an error
  boundary (`handles`: it has an `onerror` handler or a `failed` snippet), and any other effect (a
  root, a branch, the effect of a component). -/
inductive EK where
  | user
  | boundary (handles : Bool)
  | plain
  deriving DecidableEq, Repr

/-- The record of an effect: its kind, [[Parent]], whether it has completed its first run, whether it
  is destroyed, whether it is inert (paused, sec-pauseeffect), for a boundary the error that its
  failed content shows, its function, its teardown function and [[Deps]]. -/
structure ER (V X : Type) where
  kind : EK
  parent : Option Nat
  ran : Bool := false
  dead : Bool := false
  inert : Bool := false
  failed : Option X := none
  fn : Prog V X
  td : Option (Prog V X) := none
  deps : List Dp := []

/-- What happened, in order. `eval d` and `done d` enclose an evaluation of the function of `d`;
  `upd d r` ends an UpdateDerived of `d` that throws `r` or completes normally (`none`); `warn d` ends
  one that emitted `derived_inert` (step 2 of sec-executederived); `muted d` ends one that emits nothing,
  because the derived is still clean since the last warning (step 2.b). `rd s r` is the end of a Get made by
  a function, with its result. `fail b x`: boundary `b` handles `x`. -/
inductive Ev (V X : Type) where
  | eval (d : Nat)
  | done (d : Nat)
  | upd (d : Nat) (r : Option X)
  | warn (d : Nat)
  | muted (d : Nat)
  | rd (s : Sig) (r : Except X V)
  | create (d : Nat) (owner : Option Nat)
  | fail (b : Nat) (x : X)
  | say (v : V)
  | run (e : Nat)
  | td (e : Nat)
  | out (r : Except X V)

/-- The state: the sources ([[Value]], [[Version]]), WriteVersion, the deriveds `0 .. nd - 1`, the
  effects `0 .. ne - 1`, the teardown view (`old`: the entries of sources, `cache`: the cached values of
  deriveds, sec-teardownvalue), the inert deriveds that are clean since a warning (`muted`, step 2.b of
  sec-executederived), whether an effect is running, and the log. -/
structure St (V X : Type) where
  sval : Nat → V
  sver : Nat → Nat
  wv : Nat
  ders : Nat → DR V X
  nd : Nat
  effs : Nat → ER V X
  ne : Nat
  old : Nat → Option (V × Nat)
  cache : Nat → Option (Except X V × Nat)
  muted : Nat → Bool
  running : Bool
  log : List (Ev V X)

/-- The parameters: `undefined`; IsStrictlyEqual, an oracle; whether experimental async mode is on; the
  exceptions `derived_references_self`, the one that the host throws instead outside development mode
  (implementation-defined, sec-annex-e-05-derived-effects), and the one for an exhausted call stack;
  the mode; whether a derived is connected (sec-reactivity-connection), which decides only whether step 2.b
  of ExecuteDerived makes it clean: the theorems hold for every such function. `noSignal` stands for a read of a derived that does not exist, which JavaScript has no
  way to express. -/
structure Cfg (V X : Type) where
  undef : V
  eqv : V → V → Bool
  async : Bool
  dev : Bool
  referencesSelf : X
  hostError : X
  overflow : X
  noSignal : X
  conn : St V X → Nat → Bool

variable {V X : Type}

/-- The exception of step 3 of ExecuteDerived: `derived_references_self` in development mode, the
  implementation-defined one otherwise (req derived.self-reference). -/
def Cfg.selfErr (c : Cfg V X) : X := if c.dev then c.referencesSelf else c.hostError

def St.emit (st : St V X) (e : Ev V X) : St V X := { st with log := st.log ++ [e] }

/-- The current [[Version]] of a signal. -/
def St.curVer (st : St V X) : Sig → Nat
  | .src i => st.sver i
  | .der d => (st.ders d).ver

/-- Whether a signal exists. -/
def St.has (st : St V X) : Sig → Bool
  | .src _ => true
  | .der d => decide (d < st.nd)

/-- The owner of a derived is an effect that is destroyed or inert (step 2 of sec-executederived). -/
def St.stopped (st : St V X) : Option Nat → Bool
  | none => false
  | some o => (st.effs o).dead || (st.effs o).inert

def St.isDead (st : St V X) : Option Nat → Bool
  | none => false
  | some o => (st.effs o).dead

/-! ### Errors -/

/-- Whether effect `e` is `b` or a descendant of `b`. A parent has a smaller number than its children. -/
def under (effs : Nat → ER V X) (b e : Nat) : Bool :=
  decide (e = b) || match (effs e).parent with
    | none => false
    | some p => if _h : p < e then under effs b p else false
termination_by e

/-- Step 2 of InvokeErrorBoundary (sec-invokeerrorboundary) from effect `e` up: the boundary that
  handles the exception, or `none` if it is thrown (step 2.a.i or step 3). A boundary without a handler
  fails to handle it. -/
def climb (effs : Nat → ER V X) (e : Nat) : Option Nat :=
  let up := match (effs e).parent with
    | none => none
    | some p => if _h : p < e then climb effs p else none
  match (effs e).kind with
  | .boundary handles =>
    if (effs e).dead then up
    else if !(effs e).ran then none
    else if handles then some e else up
  | _ => up
termination_by e

/-- The boundary handles an exception (sec-svelte-boundary): its content is destroyed at once and it
  shows its failed content with the exception. -/
def failB (b : Nat) (x : X) (st : St V X) : St V X :=
  { st with
    effs := fun e =>
      if e = b then { st.effs e with failed := some x }
      else if under st.effs b e then { st.effs e with dead := true } else st.effs e,
    log := st.log ++ [.fail b x] }

/-- The result of HandleError (sec-handleerror): the exception itself (step 2), `undefined` (step 5), or
  the exception is thrown (steps 3 and 4). -/
inductive HE where
  | keep
  | undef
  | thrown
  deriving DecidableEq, Repr

/-- HandleError(x) with ActiveEffect `ae` (sec-handleerror, sec-invokeerrorboundary). -/
def handleErr (ae : Option Nat) (x : X) (st : St V X) : St V X × HE :=
  match ae with
  | none => (st, .keep)
  | some e =>
    if !(st.effs e).ran && (st.effs e).kind != .user then (st, .thrown)
    else if (st.effs e).dead then (st, .undef)
    else match climb st.effs e with
      | some b => (failB b x st, .undef)
      | none => (st, .thrown)

/-! ### Running a function -/

/-- [[Reads]] and [[ReadVersions]] of a run record (sec-updatereaction): the signals in the order of
  their first read, each with the version seen, `none` while every read of it completed abruptly. -/
abbrev Acc := List (Sig × Option Nat)

/-- AddDependency (sec-adddependency). -/
def note (acc : Acc) (s : Sig) : Acc := if acc.any (fun p => decide (p.1 = s)) then acc else acc ++ [(s, none)]

/-- Step 4 of Get (sec-get). -/
def stamp (acc : Acc) (s : Sig) (v : Option Nat) : Acc :=
  acc.map (fun p => if p.1 = s then (p.1, p.2.or v) else p)

/-- Steps 2 to 6 of Get (sec-get): the state, the value or the exception, and the version seen (`none` if
  step 3 completed abruptly). -/
abbrev Reader (V X : Type) := Sig → St V X → St V X × Except X V × Option Nat

/-- The end of the call of a function. -/
structure Res (V X : Type) where
  st : St V X
  res : Except X V
  acc : Acc
  own : List Nat

/-- CreateDerived (step 4 of sec-initializederiveddeclarator): the owner is the current effect; the
  function is not called. -/
def createD (fn : Prog V X) (ae : Option Nat) (st : St V X) : St V X :=
  { st with ders := fset st.ders st.nd ⟨fn, ae, none, 0, []⟩, nd := st.nd + 1,
            log := st.log ++ [.create st.nd ae] }

/-- Whether step 1 of Get (sec-get) records a dependency: there is an active reaction (`trk`), the
  current effect is not destroyed, and the signal was not created by this run (`own`). -/
def tracks (trk : Bool) (ae : Option Nat) (own : List Nat) (s : Sig) (st : St V X) : Bool :=
  trk && !st.isDead ae && st.has s && match s with
    | .src _ => true
    | .der d => !decide (d ∈ own)

/-- Call of a function (step 6 of sec-updatereaction) with ActiveEffect `ae`; `trk`: there is an active
  reaction. `own` are the owned sources of the run: outside async mode, the deriveds that it creates
  (step 4.b of sec-initializederiveddeclarator). -/
def runP (c : Cfg V X) (rd : Reader V X) (trk : Bool) (ae : Option Nat) :
    Prog V X → Acc → List Nat → St V X → Res V X
  | .ret v, acc, own, st => ⟨st, .ok v, acc, own⟩
  | .throw x, acc, own, st => ⟨st, .error x, acc, own⟩
  | .read s k, acc, own, st =>
    let r := rd s st
    runP c rd trk ae (k r.2.1)
      (if tracks trk ae own s st then stamp (note acc s) s r.2.2 else acc) own (r.1.emit (.rd s r.2.1))
  | .readU s k, acc, own, st =>
    let r := rd s st
    runP c rd trk ae (k r.2.1) acc own (r.1.emit (.rd s r.2.1))
  | .create fn k, acc, own, st =>
    runP c rd trk ae (k st.nd) acc (if c.async || !trk then own else own ++ [st.nd]) (createD fn ae st)
  | .say v next, acc, own, st => runP c rd trk ae next acc own (st.emit (.say v))

/-- Step 3 of CommitDependencies (sec-commitdependencies) for a derived. The recorded version is the one that the
  dependency has when the run ends; no code of this machine writes, so the version that the run read, if it
  has one, is that version. -/
def resolve (st : St V X) (acc : Acc) : List Dp := acc.map (fun p => ⟨p.1, p.2.getD (st.curVer p.1)⟩)

/-- Step 2 of SetDerivedValue (sec-setderivedvalue): whether the new result keeps the value. -/
def sameV (c : Cfg V X) : Option (Except X V) → Except X V → Bool
  | some (.ok w), .ok v => c.eqv v w
  | _, _ => false

/-- CommitDependencies and SetDerivedValue (sec-commitdependencies, sec-setderivedvalue). -/
def commit (c : Cfg V X) (d : Nat) (acc : Acc) (r : Except X V) (st : St V X) : St V X :=
  let old := st.ders d
  if sameV c old.val r then
    { st with ders := fset st.ders d { old with deps := resolve st acc } }
  else
    { st with ders := fset st.ders d { old with deps := resolve st acc, val := some r, ver := st.wv + 1 },
              wv := st.wv + 1 }

/-! ### Bringing a derived up to date -/

/-- The result of IsDirty (sec-isdirty). -/
inductive Chk (X : Type) where
  | clean
  | dirty
  | abrupt (x : X)

/-- UpdateDerived, with the deriveds being evaluated and those whose dependencies are being checked. -/
abbrev Rec (V X : Type) := List Nat → List Nat → Nat → St V X → St V X × Option X

/-- Step 4 of IsDirty (sec-isdirty): the dependencies in order, each brought up to date, up to the first
  whose version is not the one recorded. -/
def checkDeps (upd : Nat → St V X → St V X × Option X) : List Dp → St V X → St V X × Chk X
  | [], st => (st, .clean)
  | p :: rest, st =>
    match p.sig with
    | .src i => if st.sver i = p.ver then checkDeps upd rest st else (st, .dirty)
    | .der e =>
      match upd e st with
      | (st', some x) => (st', .abrupt x)
      | (st', none) => if (st'.ders e).ver = p.ver then checkDeps upd rest st' else (st', .dirty)

/-- IsDirty (sec-isdirty) of a derived. Steps 1 and 3 are not modelled, because the machine keeps no
  [[Status]]: a connected derived whose source was written is dirty without a check of the dependencies
  before that source. For an inert derived that is clean since a warning, see `warnS`. -/
def isDirty (upd : Nat → St V X → St V X × Option X) (d : Nat) (st : St V X) : St V X × Chk X :=
  if (st.ders d).val.isNone then (st, .dirty) else checkDeps upd (st.ders d).deps st

/-- The [[Value]] of a derived, with [[IsError]]. -/
def DR.cur (c : Cfg V X) (r : DR V X) : Except X V := r.val.getD (.ok c.undef)

/-- Steps 3, 5 and 6 of Get (sec-get). -/
def getM (c : Cfg V X) (upd : Nat → St V X → St V X × Option X) : Reader V X := fun s st =>
  match s with
  | .src i => (st, .ok (st.sval i), some (st.sver i))
  | .der d =>
    if d < st.nd then
      match upd d st with
      | (st', some x) => (st', .error x, none)
      | (st', none) => (st', (st'.ders d).cur c, some (st'.ders d).ver)
    else (st, .error c.noSignal, none)

/-- Steps 7 and 8 of UpdateReaction (sec-updatereaction) for derived `d` with owner `o`, after the call
  of its function. -/
def finishD (c : Cfg V X) (d : Nat) (o : Option Nat) (r : Res V X) : St V X × Option X :=
  match r.res with
  | .ok v => (commit c d r.acc (.ok v) r.st, none)
  | .error x =>
    match handleErr o x r.st with
    | (st, .keep) => (commit c d r.acc (.error x) st, none)
    | (st, .undef) => (commit c d r.acc (.ok c.undef) st, none)
    | (st, .thrown) => (commit c d r.acc (.error x) st, some x)

/-- Whether a signal is derived `d` or depends on it through at most `n` recorded edges. -/
def leads (st : St V X) (d : Nat) : Nat → Sig → Bool
  | _, .src _ => false
  | 0, .der m => decide (m = d)
  | n + 1, .der m => decide (m = d) || (st.ders m).deps.any (fun p => leads st d n p.sig)

/-- Whether a derived is connected (sec-reactivity-connection): a live effect depends on it, directly or
  through deriveds, or an effect is running (step 3.a of sec-get; an effect that reads it inside
  `untrack` does not connect it, which this function ignores). The command uses it for `Cfg.conn`. -/
def connected (st : St V X) (d : Nat) : Bool :=
  st.running || (List.range st.ne).any (fun e =>
    (st.effs e).ran && !(st.effs e).dead && (st.effs e).deps.any (fun p => leads st d st.nd p.sig))

/-- Step 2 of ExecuteDerived (sec-executederived): the warning; then a connected derived is clean, so that
  the next updates emit nothing until a write marks it again (`write`). -/
def warnS (c : Cfg V X) (d : Nat) (st : St V X) : St V X :=
  if st.muted d && c.conn st d then st.emit (.muted d)
  else { st with muted := fset st.muted d (c.conn st d) }.emit (.warn d)

/-- ExecuteDerived (sec-executederived) outside a teardown. `stk`: the deriveds being evaluated; `chk`:
  those whose dependencies are being checked. -/
def exec (c : Cfg V X) (rec : Rec V X) (stk chk : List Nat) (d : Nat) (st : St V X) : St V X × Option X :=
  let r := st.ders d
  if st.stopped r.owner && r.val.isSome then (warnS c d st, none)
  else if d ∈ stk then (st.emit (.upd d (some c.selfErr)), some c.selfErr)
  else
    let q := finishD c d r.owner (runP c (getM c (rec (d :: stk) chk)) true r.owner r.fn [] [] (st.emit (.eval d)))
    ((q.1.emit (.done d)).emit (.upd d q.2), q.2)

/-- One step of UpdateDerived (sec-updatederived). A derived whose dependencies are being checked is not
  checked again: the update throws the exception of step 3 of ExecuteDerived. The algorithm of the
  specification checks it again; it reaches the same dependency, and so step 3 for a derived that is being
  evaluated, or it never ends (a derived that depends on itself). -/
def updStep (c : Cfg V X) (rec : Rec V X) (stk chk : List Nat) (d : Nat) (st : St V X) : St V X × Option X :=
  if d ∈ chk then (st.emit (.upd d (some c.selfErr)), some c.selfErr)
  else
    match isDirty (rec stk (d :: chk)) d st with
    | (st', .abrupt x) => (st'.emit (.upd d (some x)), some x)
    | (st', .clean) => (st'.emit (.upd d none), none)
    | (st', .dirty) => exec c rec stk chk d st'

/-- UpdateDerived (sec-updatederived) with a free call depth of `n`. -/
def updD (c : Cfg V X) : Nat → Rec V X
  | 0, _, _, d, st => (st.emit (.upd d (some c.overflow)), some c.overflow)
  | n + 1, stk, chk, d, st => updStep c (updD c n) stk chk d st

/-- Get (sec-get) from code that no derived called. -/
def get (c : Cfg V X) (n : Nat) : Reader V X := getM c (updD c n [] [])

/-! ### The teardown view -/


/-- The value and the version of source `i` in the teardown view (step 2 of sec-teardownvalue). -/
def St.tsrc (st : St V X) (i : Nat) : V × Nat := (st.old i).getD (st.sval i, st.sver i)

/-- The version of a signal in the teardown view, for a derived that has a cached value. -/
def St.tver (st : St V X) : Sig → Nat
  | .src i => (st.tsrc i).2
  | .der d => ((st.cache d).map (·.2)).getD 0

/-- Get while a teardown runs (step 2 of sec-get). -/
def getT (c : Cfg V X) (upd : Nat → St V X → St V X × Option X) : Reader V X := fun s st =>
  match s with
  | .src i => (st, .ok (st.tsrc i).1, some (st.tsrc i).2)
  | .der d =>
    if d < st.nd then
      match upd d st with
      | (st', some x) => (st', .error x, none)
      | (st', none) =>
        match st'.cache d with
        | some h => (st', h.1, some h.2)
        | none => (st', .error c.noSignal, none)
    else (st, .error c.noSignal, none)

/-- Step 3.b of TeardownValue (sec-teardownvalue): the versions of the dependencies in the view. -/
def checkT (upd : Nat → St V X → St V X × Option X) : List Dp → St V X → St V X × Chk X
  | [], st => (st, .clean)
  | p :: rest, st =>
    match p.sig with
    | .src i => if (st.tsrc i).2 = p.ver then checkT upd rest st else (st, .dirty)
    | .der e =>
      match upd e st with
      | (st', some x) => (st', .abrupt x)
      | (st', none) => if st'.tver (.der e) = p.ver then checkT upd rest st' else (st', .dirty)

def hold (d : Nat) (h : Except X V × Nat) (st : St V X) : St V X := { st with cache := fset st.cache d (some h) }

/-- The version of the result of step 3.c of TeardownValue (sec-teardownvalue). -/
def heldVer (c : Cfg V X) (r : DR V X) (acc : Acc) (v : Except X V) : Nat :=
  let m := acc.foldl (fun m p => max m (p.2.getD 0)) 0
  if sameV c r.val v && decide (r.ver < m) then r.ver else m

/-- Step 3.c of TeardownValue (sec-teardownvalue): ExecuteDerived while InTeardown is true: step 2 of
  sec-executederived does not apply, and the result is stored in the view only. -/
def execT (c : Cfg V X) (rec : Rec V X) (stk chk : List Nat) (d : Nat) (st : St V X) : St V X × Option X :=
  let r := st.ders d
  if d ∈ stk then (st.emit (.upd d (some c.selfErr)), some c.selfErr)
  else
    let q := runP c (getT c (rec (d :: stk) chk)) true r.owner r.fn [] [] (st.emit (.eval d))
    let fin (st : St V X) (v : Except X V) : St V X × Option X :=
      (((hold d (v, heldVer c r q.acc v) st).emit (.done d)).emit (.upd d none), none)
    match q.res with
    | .ok v => fin q.st (.ok v)
    | .error x =>
      match handleErr r.owner x q.st with
      | (st, .keep) => fin st (.error x)
      | (st, .undef) => fin st (.ok c.undef)
      | (st, .thrown) => ((st.emit (.done d)).emit (.upd d (some x)), some x)

/-- One step of TeardownValue (step 3 of sec-teardownvalue) for derived `d`. -/
def updTStep (c : Cfg V X) (rec : Rec V X) (stk chk : List Nat) (d : Nat) (st : St V X) : St V X × Option X :=
  if (st.cache d).isSome then (st, none)
  else if d ∈ chk then (st.emit (.upd d (some c.selfErr)), some c.selfErr)
  else
    match (if (st.ders d).val.isNone then (st, Chk.dirty) else checkT (rec stk (d :: chk)) (st.ders d).deps st) with
    | (st', .abrupt x) => (st'.emit (.upd d (some x)), some x)
    | (st', .clean) => ((hold d ((st'.ders d).cur c, (st'.ders d).ver) st').emit (.upd d none), none)
    | (st', .dirty) => execT c rec stk chk d st'

/-- TeardownValue of a derived (sec-teardownvalue) with a free call depth of `n`; the value is cached. -/
def updT (c : Cfg V X) : Nat → Rec V X
  | 0, _, _, d, st => (st.emit (.upd d (some c.overflow)), some c.overflow)
  | n + 1, stk, chk, d, st => updTStep c (updT c n) stk chk d st

/-- RunTeardown (sec-runteardown): the teardown function `p` of effect `e` runs with InTeardown true, a
  new teardown view and no active reaction. -/
def runTd (c : Cfg V X) (n : Nat) (e : Nat) (p : Prog V X) (st : St V X) : St V X × Except X V :=
  let r := runP c (getT c (updT c n [] [])) false none p [] [] ({ st with cache := fun _ => none }.emit (.td e))
  ({ r.st with cache := fun _ => none }, r.res)

/-! ### Operations -/

/-- The operations of the code around the machine:
  * `eff parent kind fn td`: an effect is created; a user effect runs in the next flush;
  * `scope e p`: the code `p` runs with no active reaction and with ActiveEffect `e`: the initialization
    of a component or the function of a root effect (`some e`), an event handler or the top level of a
    module (`none`). The result, or the exception that escapes, is logged;
  * `finish e`: the first run of `e` completes;
  * `write i v`: InternalSet of a source; `flush`: Flush;
  * `destroy e`: DestroyEffect; `pause e`: PauseEffect (sec-pauseeffect). -/
inductive Op (V X : Type) where
  | eff (parent : Option Nat) (kind : EK) (fn : Prog V X) (td : Option (Prog V X))
  | scope (e : Option Nat) (p : Prog V X)
  | finish (e : Nat)
  | write (i : Nat) (v : V)
  | flush
  | destroy (e : Nat)
  | pause (e : Nat)

/-- Whether a signal is source `i` or depends on it through at most `n` recorded edges. -/
def reaches (st : St V X) (i : Nat) : Nat → Sig → Bool
  | _, .src j => decide (j = i)
  | 0, .der _ => false
  | n + 1, .der d => (st.ders d).deps.any (fun p => reaches st i n p.sig)

/-- InternalSet (sec-internalset) of source `i`: the deriveds that depend on it are marked
  (sec-markreactions), so those that were clean since a warning are not any more; the view of teardowns keeps the value from before the
  batch (sec-teardown-view). -/
def write (c : Cfg V X) (i : Nat) (v : V) (st : St V X) : St V X :=
  if c.eqv v (st.sval i) then st
  else { st with sval := fset st.sval i v, sver := fset st.sver i (st.wv + 1), wv := st.wv + 1,
                 muted := fun d => st.muted d && !reaches st i (st.nd + 1) (.der d),
                 old := if (st.old i).isSome then st.old else fset st.old i (some (st.sval i, st.sver i)) }

/-- Changes the status of an effect and of its descendants. -/
def markUnder (f : ER V X → ER V X) (e : Nat) (st : St V X) : St V X :=
  { st with effs := fun a => if under st.effs e a then f (st.effs a) else st.effs a }

/-- The teardown functions of effect `e` and of its descendants that have run and are live, in order. -/
def tds (e : Nat) (st : St V X) : List (Nat × Prog V X) :=
  (List.range st.ne).filterMap (fun a =>
    if under st.effs e a && !(st.effs a).dead && (st.effs a).ran then (st.effs a).td.map (a, ·) else none)

def runTds (c : Cfg V X) (n : Nat) : List (Nat × Prog V X) → St V X → St V X
  | [], st => st
  | (e, p) :: rest, st =>
    let r := runTd c n e p st
    runTds c n rest (match r.2 with | .ok _ => r.1 | .error x => r.1.emit (.out (.error x)))

/-- A derived that is disconnected is not clean any more (step 2.c of sec-removereaction). -/
def dropMuted (c : Cfg V X) (st : St V X) : St V X := { st with muted := fun d => st.muted d && c.conn st d }

/-- DestroyEffect (sec-destroyeffect) outside a flush: the teardown functions see the current values. -/
def destroy (c : Cfg V X) (n : Nat) (e : Nat) (st : St V X) : St V X :=
  let kept := st.old
  let st' := runTds c n (tds e st) (markUnder (fun r => { r with dead := true }) e { st with old := fun _ => none })
  dropMuted c { st' with old := kept }

/-- PauseEffect (sec-pauseeffect): the effect and its descendants become inert. -/
def pause (e : Nat) (st : St V X) : St V X := markUnder (fun r => { r with inert := true }) e st

/-- The teardown function of an effect that runs again (sec-runeffect). -/
def tdAgain (c : Cfg V X) (n : Nat) (e : Nat) (st : St V X) : St V X :=
  match (st.effs e).ran, (st.effs e).td with
  | true, some p => (runTd c n e p st).1
  | _, _ => st

/-- RunEffect (sec-runeffect) of user effect `e`: its teardown function, then its function. -/
def runE (c : Cfg V X) (n : Nat) (e : Nat) (st : St V X) : St V X × Option X :=
  let r := st.effs e
  let q := runP c (get c n) true (some e) r.fn [] [] ({ tdAgain c n e st with running := true }.emit (.run e))
  let fin (st : St V X) : St V X :=
    dropMuted c
      { st with effs := fset st.effs e { st.effs e with ran := true, deps := resolve st q.acc }, running := false }
  match q.res with
  | .ok _ => (fin q.st, none)
  | .error x =>
    match handleErr (some e) x q.st with
    | (st, .thrown) => (fin st, some x)
    | (st, _) => (fin st, none)

/-- One effect of a flush (sec-flushbatch): it runs if it has not run, or if it is dirty. -/
def visit (c : Cfg V X) (n : Nat) (e : Nat) (st : St V X) : St V X × Option X :=
  let r := st.effs e
  if r.kind != .user || r.dead || r.inert then (st, none)
  else if !r.ran then runE c n e st
  else match checkDeps (updD c n [] []) r.deps st with
    | (st', .clean) => (st', none)
    | (st', .abrupt x) => (st', some x)
    | (st', .dirty) => if (st'.effs e).dead then (st', none) else runE c n e st'

def visits (c : Cfg V X) (n : Nat) : List Nat → St V X → St V X
  | [], st => st
  | e :: rest, st =>
    match visit c n e st with
    | (st', none) => visits c n rest st'
    | (st', some x) => st'.emit (.out (.error x))

/-- One operation, with a free call depth of `n`. -/
def step (c : Cfg V X) (n : Nat) : Op V X → St V X → St V X
  | .eff parent kind fn td, st =>
    { st with effs := fset st.effs st.ne { kind := kind, parent := parent, fn := fn, td := td }, ne := st.ne + 1 }
  | .scope e p, st =>
    let r := runP c (get c n) false e p [] [] st
    r.st.emit (.out r.res)
  | .finish e, st => { st with effs := fset st.effs e { st.effs e with ran := true } }
  | .write i v, st => write c i v st
  | .flush, st => { visits c n (List.range st.ne) st with old := fun _ => none }
  | .destroy e, st => destroy c n e st
  | .pause e, st => pause e st

def steps (c : Cfg V X) (n : Nat) : List (Op V X) → St V X → St V X
  | [], st => st
  | o :: rest, st => steps c n rest (step c n o st)

/-- The state before anything is created. -/
def init (c : Cfg V X) (vals : Nat → V) : St V X :=
  { sval := vals, sver := fun _ => 0, wv := 0, ders := fun _ => ⟨.ret c.undef, none, none, 0, []⟩, nd := 0,
    effs := fun _ => { kind := .plain, parent := none, fn := .ret c.undef }, ne := 0,
    old := fun _ => none, cache := fun _ => none, muted := fun _ => false, running := false, log := [] }

end SvelteReactivity.Pkg05DerivedEffects03
