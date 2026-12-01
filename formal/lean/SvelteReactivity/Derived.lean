/-
  Annex D.1: deriveds. Get, IsDirty, UpdateDerived, ExecuteDerived, SetDerivedValue.

  Clause references: sec-get, sec-adddependency, sec-isdirty, sec-updatederived,
  sec-executederived, sec-updatereaction, sec-commitdependencies, sec-setderivedvalue.
-/
import SvelteReactivity.Basic

namespace SvelteReactivity

/-- The state of all deriveds (sec-reactivity-derived-records), plus WriteVersion
  (sec-reactivity-agent-state). Sources are kept apart (`Src`): the operations on
  deriveds receive the sources read-only, which is the content of CheckMutation
  (sec-checkmutation) for deriveds: a derived never writes a source. -/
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

variable {V : Type} [Inhabited V] [DecidableEq V]

/-- Current [[Version]] of a signal. -/
def curVer (σ : Src V) (ds : DSt V) : Sig → Nat
  | .src i => σ.ver i
  | .der j => ds.ver j

/-- Current [[Value]] of a signal (the uninitialized marker reads as `default`). -/
def curVal (σ : Src V) (ds : DSt V) : Sig → V
  | .src i => σ.val i
  | .der j => (ds.val j).getD default

/-- A handle for UpdateDerived on deriveds with a smaller index (used to define UpdateDerived
  by well-founded recursion on the topological numbering). -/
abbrev Rec (V : Type) (k : Nat) := (j : Nat) → j < k → DSt V → DSt V

section ops
variable (g : Graph V) (σ : Src V)

/-- Get (sec-get), steps 3-5, for a read made while derived `k` is evaluated.
  The dependency is recorded separately (`record`). -/
def getBelow (k : Nat) (rec : Rec V k) (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    if h : j < k then
      let ds' := rec j h ds
      (ds', (ds'.val j).getD default)
    else (ds, (ds.val j).getD default)

/-- AddDependency (sec-adddependency): a signal is recorded once per run, at its first read. -/
def record (acc : List (Dep V)) (s : Sig) (ver : Nat) (x : V) : List (Dep V) :=
  if (lookup acc s).isSome then acc else acc ++ [⟨s, ver, x⟩]

/-- Call(reaction.[[Fn]]) inside UpdateReaction (sec-updatereaction) for a derived:
  run the program, performing Get for each read and recording the reads.
  Returns the new state, the value, and the run's [[Reads]] with their versions. -/
def runProg (get : Sig → DSt V → DSt V × V) :
    Prog V → List (Dep V) → DSt V → DSt V × V × List (Dep V)
  | .pure v, acc, ds => (ds, v, acc)
  | .read s k, acc, ds =>
    let r := get s ds
    runProg get (k r.2) (record acc s (curVer σ r.1 s) r.2) r.1

/-- CommitDependencies (sec-commitdependencies) followed by SetDerivedValue
  (sec-setderivedvalue) for derived `k`: a new version is allocated only when the value
  is not equal to the previous one (reactivity.version.derived-keeps-version). -/
def commitDer (k : Nat) (acc : List (Dep V)) (v : V) (ds : DSt V) : DSt V :=
  let ds := if ds.val k = some v then ds else
    { ds with val := fset ds.val k (some v), ver := fset ds.ver k (ds.wv + 1), wv := ds.wv + 1 }
  { ds with deps := fset ds.deps k acc, status := fset ds.status k .clean,
            runs := fset ds.runs k (ds.runs k + 1) }

/-- Step 4.b of IsDirty (sec-isdirty): check the dependencies in order, bringing each
  derived up to date, and stop at the first whose version differs. -/
def checkDeps (k : Nat) (rec : Rec V k) : List (Dep V) → DSt V → Bool × DSt V
  | [], ds => (false, ds)
  | d :: rest, ds =>
    match d.sig with
    | .src i => if σ.ver i = d.ver then checkDeps k rec rest ds else (true, ds)
    | .der j =>
      if h : j < k then
        let ds' := rec j h ds
        if ds'.ver j = d.ver then checkDeps k rec rest ds' else (true, ds')
      else (true, ds)

/-- IsDirty (sec-isdirty) for derived `k`. -/
def isDirtyDer (k : Nat) (rec : Rec V k) (ds : DSt V) : Bool × DSt V :=
  match ds.status k with
  | .clean => (false, ds)
  | .dirty => (true, ds)
  | .maybeDirty =>
    if (ds.val k).isNone then (true, ds) else
    let r := checkDeps σ k rec (ds.deps k) ds
    if r.1 then (true, r.2) else (false, { r.2 with status := fset r.2.status k .clean })

/-- ExecuteDerived (sec-executederived) for derived `k`. -/
def executeDer (k : Nat) (rec : Rec V k) (ds : DSt V) : DSt V :=
  let r := runProg σ (getBelow σ k rec) (g.fn k) [] ds
  commitDer k r.2.2 r.2.1 r.1

/-- One step of UpdateDerived (sec-updatederived). -/
def updStep (k : Nat) (rec : Rec V k) (ds : DSt V) : DSt V :=
  let r := isDirtyDer σ k rec ds
  if r.1 then executeDer g σ k rec r.2 else r.2

/-- UpdateDerived (sec-updatederived). -/
def upd (k : Nat) (ds : DSt V) : DSt V :=
  updStep g σ k (fun j _ ds' => upd j ds') ds
termination_by k

theorem upd_eq (k : Nat) (ds : DSt V) :
    upd g σ k ds = updStep g σ k (fun j _ ds' => upd g σ j ds') ds := by
  rw [upd]

/-- Get (sec-get) from outside any derived (the read of a top-level reaction, an effect,
  or code with no ActiveReaction). Returns the new state and the value. -/
def get (s : Sig) (ds : DSt V) : DSt V × V :=
  match s with
  | .src i => (ds, σ.val i)
  | .der j =>
    let ds' := upd g σ j ds
    (ds', (ds'.val j).getD default)

end ops

end SvelteReactivity
