/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-13): when `beforeUpdate` and `afterUpdate`
  callbacks run (sec-legacy-lifecycle), from the syntax of the components.

  This file has the effect machine. It is the machine of `LegacyFullLifecycle` (batches of
  sec-processbatch, MarkReactions of sec-markreactions in legacy mode), generalized in one point:
  the sources that an effect reads are a function of the values of the sources at the run. So the
  update signals (sec-legacy-lifecycle-client) can be computed from the state of the instance (the
  store subscriptions that exist, the state nested in the current props) instead of being given.
  The state also records the values of the sources at the last run of each effect.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.LegacyFullLifecycle

namespace SvelteLegacy.Pkg91AnnexBLegacy13

open SvelteLegacy.LegacyFull (Phase markNext setAt)

/-- The values of the sources; `none` while a source does not exist. -/
abbrev Env (S V : Type) := S → Option V

/-- A system of effects in tree order (sec-reactivity-effect-kinds): their number, which are `user`
    effects, which entries are not effects but run once at creation (the instance scripts), the
    sources that a run with the given values reads, and the writes that it makes. -/
structure Sys (S V : Type) where
  n : Nat
  user : Nat → Bool
  once : Nat → Bool
  reads : Nat → Env S V → List S
  body : Nat → Env S V → List (S × V)

/-- The state of the machine (sec-processbatch, sec-markreactions): the values, the effects that are
    dirty in this batch and in the next, the dependencies recorded by the last run of each effect
    (sec-commitdependencies), the values at the start of that run, and the runs so far. -/
structure MState (S V : Type) where
  env : Env S V
  stale : Nat → Bool
  next : Nat → Bool
  deps : Nat → List S
  last : Nat → Option (Env S V)
  trace : List Nat

variable {S V : Type} [DecidableEq S] [DecidableEq V]

/-- The values after the write `w`. -/
def upd (env : Env S V) (w : S × V) : Env S V := fun s => if s = w.1 then some w.2 else env s

/-- The values after the writes `ws`. -/
def applyW (env : Env S V) (ws : List (S × V)) : Env S V := ws.foldl upd env

/-- Whether a write of effect `i` in phase `ph` makes effect `j` run in the current batch
    (sec-markreactions, sec-processbatch, sec-scheduleeffect step 3), as `LegacyFull.markNow`. -/
def markNow (M : Sys S V) : Phase → Nat → Nat → Bool
  | .create, _, _ => true
  | .traverse, i, j => decide (i < j) || M.user j
  | .user, _, _ => false

/-- A write made by effect `i`, or by code outside every effect (`i = M.n`), in phase `ph`
    (sec-internalset): nothing happens if the source already has the value; otherwise every effect
    that recorded the source is marked, except `i` (MarkReactions step 1.a). -/
def write1 (M : Sys S V) (ph : Phase) (i : Nat) (st : MState S V) (w : S × V) : MState S V :=
  if st.env w.1 = some w.2 then st
  else { st with
    env := upd st.env w
    stale := fun j => st.stale j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNow M ph i j)
    next := fun j => st.next j || (decide (j ≠ i) && decide (w.1 ∈ st.deps j) && markNext ph) }

/-- A run of effect `i` (sec-runeffect, sec-commitdependencies): it becomes clean, records what it
    reads, and makes its writes in order. -/
def runEff (M : Sys S V) (ph : Phase) (i : Nat) (st : MState S V) : MState S V :=
  (M.body i st.env).foldl (write1 M ph i)
    { st with
      stale := setAt st.stale i false
      next := setAt st.next i false
      deps := setAt st.deps i (M.reads i st.env)
      last := setAt st.last i (some st.env)
      trace := st.trace ++ [i] }

/-- A step of the traversal (sec-traverseeffecttree): a dirty effect that is not a user effect runs. -/
def travStep (M : Sys S V) (st : MState S V) (i : Nat) : MState S V :=
  if !M.user i && !M.once i && st.stale i then runEff M .traverse i st else st

/-- A step of RunUserEffects (sec-runusereffects): a dirty user effect runs. -/
def userStep (M : Sys S V) (st : MState S V) (i : Nat) : MState S V :=
  if M.user i && !M.once i && st.stale i then runEff M .user i st else st

/-- A step of the creation of the instances (sec-createeffect step 5): an entry that is not a user
    effect runs when it is created. -/
def createStep (M : Sys S V) (st : MState S V) (i : Nat) : MState S V :=
  if !M.user i then runEff M .create i st else st

/-- The traversal of a batch. -/
def traverse (M : Sys S V) (st : MState S V) : MState S V := (List.range M.n).foldl (travStep M) st

/-- The user effects of a batch. -/
def userPhase (M : Sys S V) (st : MState S V) : MState S V := (List.range M.n).foldl (userStep M) st

/-- The end of a batch (sec-processbatch steps 7 and 11). -/
def endBatch (st : MState S V) : MState S V := { st with stale := st.next, next := fun _ => false }

/-- One batch (sec-processbatch). -/
def batch (M : Sys S V) (st : MState S V) : MState S V := endBatch (userPhase M (traverse M st))

/-- Whether an effect is dirty. -/
def pending (M : Sys S V) (st : MState S V) : Bool :=
  (List.range M.n).any fun i => st.stale i && !M.once i

/-- A flush (sec-flushbatch): batches until no effect is dirty, at most `fuel` of them. -/
def flush (M : Sys S V) : Nat → MState S V → MState S V
  | 0, st => st
  | f + 1, st => if pending M st then flush M f (batch M st) else st

/-- The state before `mount`. -/
def start (env : Env S V) : MState S V :=
  { env, stale := fun _ => true, next := fun _ => false, deps := fun _ => [],
    last := fun _ => none, trace := [] }

/-- The synchronous part of `mount` (sec-legacy-lifecycle-client). -/
def creation (M : Sys S V) (st : MState S V) : MState S V := (List.range M.n).foldl (createStep M) st

/-- Writes made outside of every effect (sec-internalset): an event handler, a store. -/
def external (M : Sys S V) (ws : List (S × V)) (st : MState S V) : MState S V :=
  ws.foldl (write1 M .create M.n) st

/-- The sources that the writes `ws`, made in order from `env`, change. -/
def changed : Env S V → List (S × V) → List S
  | _, [] => []
  | env, w :: ws => if env w.1 = some w.2 then changed env ws else w.1 :: changed (upd env w) ws

/-- Steps that each compute writes from the values left by the steps before. -/
def seqW : List (Env S V → List (S × V)) → Env S V → List (S × V)
  | [], _ => []
  | f :: fs, env => f env ++ seqW fs (applyW env (f env))

end SvelteLegacy.Pkg91AnnexBLegacy13
