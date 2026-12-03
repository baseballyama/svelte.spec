/-
  Annex D.1: deriveds. Get, IsDirty, UpdateDerived, ExecuteDerived, SetDerivedValue, and
  connection: the [[Reactions]] lists, [[Connected]], Reconnect and RemoveReaction.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived,
  sec-executederived, sec-updatereaction, sec-commitdependencies, sec-setderivedvalue,
  sec-reactivity-connection, sec-reconnect, sec-removereaction.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity

/-- The state of all deriveds (sec-reactivity-derived-records), plus WriteVersion
  (sec-reactivity-agent-state) and the [[Reactions]] of every signal. Sources are kept apart
  (`Src`): the operations on deriveds receive the source values read-only, which is the
  content of CheckMutation (sec-checkmutation) for deriveds: a derived never writes a
  source. -/
structure DSt (V : Type) where
  /-- [[Value]]; `none` is the *uninitialized* marker. -/
  val : Nat → Option V
  /-- [[Version]] -/
  ver : Nat → Nat
  /-- [[Deps]] -/
  deps : Nat → List (Dep V)
  /-- [[Status]] -/
  status : Nat → Status
  /-- Instrumentation (not in the spec): how many times the function of each derived ran. -/
  runs : Nat → Nat
  /-- WriteVersion: the last version allocated (sec-newversion). -/
  wv : Nat
  /-- [[Connected]] of each derived (sec-reactivity-connection). -/
  conn : Nat → Bool
  /-- [[Reactions]] of each signal, source or derived. -/
  rx : Sig → List Rx

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- Current [[Version]] of a signal. -/
def curVer (σ : Src V) (ds : DSt V) : Sig → Nat
  | .src i => σ.ver i
  | .der j => ds.ver j

/-- Current [[Value]] of a signal (the uninitialized marker reads as `default`). -/
def curVal (σ : Src V) (ds : DSt V) : Sig → V
  | .src i => σ.val i
  | .der j => (ds.val j).getD default

/-- The signals of a dependency list. -/
def sigs (l : List (Dep V)) : List Sig := l.map (·.sig)

/-! ### Reactions lists and connection -/

/-- Append `r` to `s.[[Reactions]]` unless it is there already (step 3.a of Reconnect,
  step 4.a of CommitDependencies). -/
def addRx (ds : DSt V) (s : Sig) (r : Rx) : DSt V :=
  if r ∈ ds.rx s then ds else { ds with rx := sset ds.rx s (ds.rx s ++ [r]) }

/-- Remove `r` from `s.[[Reactions]]` (step 1 of RemoveReaction). -/
def dropRx (ds : DSt V) (s : Sig) (r : Rx) : DSt V :=
  { ds with rx := sset ds.rx s ((ds.rx s).filter (fun r' => r' != r)) }

/-- Steps 2.a and 2.c of RemoveReaction for derived `j`: it is no longer connected, and if
  it has run, its status becomes `maybe-dirty` if it has dependencies, `clean` otherwise.
  (Abort signals, step 2.b, and owned effects, step 2.d, are not modelled.) -/
def disconnect (ds : DSt V) (j : Nat) : DSt V :=
  { ds with conn := fset ds.conn j false,
            status := if (ds.val j).isSome then
              fset ds.status j (if (ds.deps j).isEmpty then .clean else .maybeDirty)
              else ds.status }

/-- RemoveReaction(der j, r) (sec-removereaction). Step 2.e recurses into the dependencies
  of `j`; the recursion is guarded by the topological numbering (dependencies of `j` that
  are deriveds have smaller numbers, an invariant of the reachable states). -/
def removeDer (rm : Variant) (stk : Stk) (j : Nat) (r : Rx) (ds : DSt V) : DSt V :=
  let ds1 := dropRx ds (.der j) r
  if (ds1.rx (.der j)).isEmpty && !inRuns rm stk (.der j) then
    let ds2 := disconnect ds1 j
    (ds2.deps j).foldl (fun acc d =>
      match d.sig with
      | .src i => dropRx acc (.src i) (.der j)
      | .der j' => if _h : j' < j then removeDer rm stk j' (.der j) acc else acc) ds2
  else ds1
termination_by j

/-- RemoveReaction(signal, reaction) (sec-removereaction). -/
def removeR (rm : Variant) (stk : Stk) (s : Sig) (r : Rx) (ds : DSt V) : DSt V :=
  match s with
  | .src i => dropRx ds (.src i) r
  | .der j => removeDer rm stk j r ds

/-- Reconnect(derived) (sec-reconnect), without step 1 (owned effects are not modelled). -/
def recon (j : Nat) (ds : DSt V) : DSt V :=
  let ds1 := { ds with conn := fset ds.conn j true }
  (ds1.deps j).foldl (fun acc d =>
    let acc := addRx acc d.sig (.der j)
    match d.sig with
    | .src _ => acc
    | .der j' => if _h : j' < j then (if acc.conn j' then acc else recon j' acc) else acc) ds1
termination_by j

/-- Step 3 of Get (sec-get) around UpdateDerived `u` of derived `j`, for a read made while a
  reaction runs; `act` says whether that reaction is connected. -/
def connGet (act : Bool) (j : Nat) (u : DSt V → DSt V) (ds : DSt V) : DSt V :=
  let sc := act && !ds.conn j
  let ds1 := if sc then { ds with conn := fset ds.conn j true } else ds
  let ds2 := u ds1
  if sc && (ds.val j).isSome then recon j ds2 else ds2

/-- A handle for UpdateDerived on deriveds with a smaller index (used to define UpdateDerived
  by well-founded recursion on the topological numbering). It receives the runs in
  progress. -/
abbrev Rec (V : Type) (k : Nat) := Stk → (j : Nat) → j < k → DSt V → DSt V

section ops
variable (g : Graph V) (σ : Src V)

/-- Get (sec-get), steps 1 and 3-5, for a read made while derived `k` is evaluated, with
  the runs in progress `stk` (whose first element already contains the signal read:
  AddDependency, step 1, comes first). The dependency is recorded separately (`record`). -/
def getBelow (k : Nat) (rec : Rec V k) (stk : Stk) (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    if h : j < k then
      let ds' := connGet (ds.conn k) j (rec stk j h) ds
      (ds', (ds'.val j).getD default)
    else (ds, (ds.val j).getD default)

/-- AddDependency (sec-adddependency): a signal is recorded once per run, at its first read. -/
def record (acc : List (Dep V)) (s : Sig) (ver : Nat) (x : V) : List (Dep V) :=
  if (lookup acc s).isSome then acc else acc ++ [⟨s, ver, x⟩]

/-- Call(reaction.[[Fn]]) inside UpdateReaction (sec-updatereaction) for a derived:
  run the program, performing Get for each read and recording the reads.
  Returns the new state, the value, and the run's [[Reads]] with their versions. -/
def runProg (get : List (Dep V) → Sig → DSt V → DSt V × V) :
    Prog V → List (Dep V) → DSt V → DSt V × V × List (Dep V)
  | .pure v, acc, ds => (ds, v, acc)
  | .read s k, acc, ds =>
    let r := get acc s ds
    runProg get (k r.2) (record acc s (curVer σ r.1 s) r.2) r.1

/-- Whether the new value `v` of derived `k` is equal to its value `o` by the derived's equality
  function (step 2 of sec-setderivedvalue); a derived that never ran has no value to keep. -/
def derSame (k : Nat) (v : V) : Option V → Bool
  | some w => g.derEquals k v w
  | none => false

/-- CommitDependencies (sec-commitdependencies) followed by SetDerivedValue
  (sec-setderivedvalue) for derived `k`, whose run read `acc`; `stk` are the runs in
  progress around it. A new version is allocated only when the value is not equal to the
  previous one by the derived's equality function (step 2 of sec-setderivedvalue,
  reactivity.version.derived-keeps-version); an equal value is not stored. -/
def commitDer (stk : Stk) (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) : DSt V :=
  let old := sigs (ds.deps k)
  let new := sigs acc
  let ds1 := { ds with deps := fset ds.deps k acc }
  let ds2 := if ds1.conn k then
      let ds' := new.foldl (fun a s => if s ∈ old then a else addRx a s (.der k)) ds1
      old.foldl (fun a s => if s ∈ new then a else removeR g.variant (new :: stk) s (.der k) a) ds'
    else ds1
  let ds3 := if derSame g k v (ds2.val k) = true then ds2 else
    { ds2 with val := fset ds2.val k (some v), ver := fset ds2.ver k (ds2.wv + 1), wv := ds2.wv + 1 }
  { ds3 with status := fset ds3.status k (if ds3.conn k || acc.isEmpty then .clean else .maybeDirty),
             runs := fset ds3.runs k (ds3.runs k + 1) }

/-- Step 4.b of IsDirty (sec-isdirty): check the dependencies in order, bringing each
  derived up to date, and stop at the first whose version differs. -/
def checkDeps (k : Nat) (rec : Rec V k) (stk : Stk) : List (Dep V) → DSt V → Bool × DSt V
  | [], ds => (false, ds)
  | d :: rest, ds =>
    match d.sig with
    | .src i => if σ.ver i = d.ver then checkDeps k rec stk rest ds else (true, ds)
    | .der j =>
      if h : j < k then
        let ds' := rec stk j h ds
        if ds'.ver j = d.ver then checkDeps k rec stk rest ds' else (true, ds')
      else (true, ds)

/-- IsDirty (sec-isdirty) for derived `k`; step 5 sets the status to clean only if `k` is
  connected. -/
def isDirtyDer (k : Nat) (rec : Rec V k) (stk : Stk) (ds : DSt V) : Bool × DSt V :=
  match ds.status k with
  | .clean => (false, ds)
  | .dirty => (true, ds)
  | .maybeDirty =>
    if (ds.val k).isNone then (true, ds) else
    let r := checkDeps σ k rec stk (ds.deps k) ds
    if r.1 then (true, r.2)
    else (false, { r.2 with status := if r.2.conn k then fset r.2.status k .clean else r.2.status })

/-- ExecuteDerived (sec-executederived) for derived `k`. -/
def executeDer (k : Nat) (rec : Rec V k) (stk : Stk) (ds : DSt V) : DSt V :=
  let r := runProg σ (fun acc s => getBelow σ k rec ((sigs acc ++ [s]) :: stk) s) (g.fn k) [] ds
  commitDer g stk k r.2.2 r.2.1 r.1

/-- One step of UpdateDerived (sec-updatederived). -/
def updStep (k : Nat) (rec : Rec V k) (stk : Stk) (ds : DSt V) : DSt V :=
  let r := isDirtyDer σ k rec stk ds
  if r.1 then executeDer g σ k rec stk r.2 else r.2

/-- UpdateDerived (sec-updatederived), with the runs in progress `stk`. -/
def upd (stk : Stk) (k : Nat) (ds : DSt V) : DSt V :=
  updStep g σ k (fun stk' j _ ds' => upd stk' j ds') stk ds
termination_by k

theorem upd_eq (stk : Stk) (k : Nat) (ds : DSt V) :
    upd g σ stk k ds = updStep g σ k (fun stk' j _ ds' => upd g σ stk' j ds') stk ds := by
  rw [upd]

/-- Get (sec-get) from outside any reaction (ActiveReaction is null: nothing is recorded,
  nothing is connected, no run is in progress). Returns the new state and the value. -/
def get (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    let ds' := upd g σ [] j ds
    (ds', (ds'.val j).getD default)

end ops

end SvelteReactivity
