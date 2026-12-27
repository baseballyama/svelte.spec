/-
  Annex D (SvelteLegacy, package 91-annex-b-legacy-16): the update signals of legacy component
  instances (sec-legacy-lifecycle-client), with the deriveds of the props as the runtime keeps them.

  The programs, their static semantics and what each statement writes are those of
  `Pkg91AnnexBLegacy13`, with bound props (`Pkg91AnnexBLegacy16Lang`). The machine of this file is another one. Every location has a version
  (sec-createsource); the derived of a prop and the comparison of the props of an immutable instance
  record the versions that they read and are computed when they are read or checked
  (sec-updatederived), not when a signal changes; a run of an effect records its signals step by
  step, with the versions at its end (sec-commitdependencies); and a marked effect runs only if one
  of its signals, brought up to date, has another version (sec-isdirty). So a prop that two writers
  change and change back is not changed.

  See spec/93-annex-d-formal/11-legacy.md.
-/
import SvelteLegacy.Pkg91AnnexBLegacy16Lang

namespace SvelteLegacy.Pkg91AnnexBLegacy16

open SvelteLegacy.LegacyFull (Phase setAt)
open Pkg91AnnexBLegacy07 (Val O seq)
open Pkg91AnnexBLegacy13

/-! ## Versions and deriveds -/

/-- The last computation of a derived (sec-commitdependencies): the signals that it read and the
    versions at that time. -/
structure DRec where
  deps : List Src
  seen : Src → Nat

/-- The values, the version of each location (sec-createsource), and the last computation of each
    derived, by its location. -/
structure Mem where
  env : E
  wv : Src → Nat
  der : Src → Option DRec

/-- InternalSet (sec-internalset): a location that gets another content gets another version. -/
def Mem.write (m : Mem) (w : Src × Cell) : Mem :=
  if m.env w.1 = some w.2 then m
  else { m with env := Pkg91AnnexBLegacy13.upd m.env w, wv := fun s => if s = w.1 then m.wv s + 1 else m.wv s }

/-- A write of a statement. If the location is that of a derived (an assignment by a component to its own
    prop, sec-assignderived), the assigned value holds until a signal that the derived read is written
    (sec-isdirty step 2). -/
def Mem.assign (m : Mem) (w : Src × Cell) : Mem :=
  let m' := m.write w
  { m' with der := fun s => if s = w.1 then (m'.der s).map fun r => { r with seen := m'.wv } else m'.der s }

/-- The names of the props of an instance: its attributes and its declared props. -/
def propNames (p : Prog) (i : Nat) : List String := (p.args i).map Prod.fst ++ (p.comp i).props

/-- The location of a derived: the value of a prop, or the version of the props of an immutable instance. -/
def tgt (p : Prog) (l : Lab) : Src :=
  match l.role with
  | .prop k => .prop l.i (((p.args l.i)[k]?.map Prod.fst).getD "")
  | _ => .ver l.i

/-- The deriveds and variables that the computation of a derived reads in every state. -/
def dneeds (p : Prog) (l : Lab) : List Src :=
  match l.role with
  | .prop k => match (argsAt p l)[k]? with
    | some a => a.2.refs.flatMap (sig p a.1)
    | none => []
  | _ => (argsAt p l).flatMap (fun a => a.2.refs.flatMap (sig p a.1)) ++ (propNames p l.i).map (Src.prop l.i)

/-- The signals that the computation of a derived reads. The version of the props reads every prop, so also
    the signals of the expression of each attribute. -/
def dreads (p : Prog) (l : Lab) (env : E) : List Src :=
  match l.role with
  | .prop _ => derReads p l env
  | _ => derReads p l env ++ (propNames p l.i).map (Src.prop l.i)

/-- The values of the props of an instance. -/
def props (p : Prog) (i : Nat) (env : E) : List Val := (propNames p i).map fun x => valOf env (.prop i x)

/-- What the computation of a derived writes: the value of the attribute, with the equality of the instance
    (sec-createlegacyprop); or, if some prop is not StrictEquals to its value at the previous comparison, the
    values of the props and one more version (sec-legacy-lifecycle-client). -/
def compW (p : Prog) (l : Lab) (env : E) : W :=
  match l.role with
  | .prop _ => bodyL p .client l env
  | _ =>
    if propsChanged (env (.prev l.i)) (props p l.i env) then
      [(.prev l.i, .vals (props p l.i env)),
       (.ver l.i, match env (.ver l.i) with
          | some (.val v n) => .val v (n + 1)
          | _ => .val (.num 0) 0)]
    else []

/-- Whether a signal that a computation read has another version now. -/
def DRec.outdated (r : DRec) (wv : Src → Nat) : Bool := r.deps.any fun s => decide (wv s ≠ r.seen s)

/-- ExecuteDerived (sec-executederived). -/
def comp (p : Prog) (l : Lab) (m : Mem) : Mem :=
  let m' := (compW p l m.env).foldl Mem.write m
  { m' with der := fun s => if s = tgt p l then some ⟨dreads p l m.env, m.wv⟩ else m'.der s }

/-- UpdateDerived (sec-updatederived), when the deriveds that it reads are up to date: it is computed if it
    never was, or if a signal that it read has another version. -/
def recomp (p : Prog) (l : Lab) (m : Mem) : Mem :=
  match m.der (tgt p l) with
  | some r => if r.outdated m.wv then comp p l m else m
  | none => comp p l m

/-- Brings the deriveds among `need` up to date (sec-isdirty step 4, sec-get): first those that they read.
    The list has the deriveds in reverse tree order, and a derived reads only deriveds before it in tree
    order. -/
def ensureR (p : Prog) : List Lab → List Src → Mem → Mem
  | [], _, m => m
  | l :: ls, need, m =>
    if tgt p l ∈ need then recomp p l (ensureR p ls (dneeds p l ++ need) m) else ensureR p ls need m

/-- The deriveds of a program in reverse tree order. -/
def rders (p : Prog) : List Lab := (derLabs p).reverse

/-- Brings the signals `need` up to date. Only the deriveds among them that need it are computed. -/
def ensure (p : Prog) (need : List Src) (m : Mem) : Mem := ensureR p (rders p) need m

/-- The locations that the signals `need` depend on, directly or through the last computations of deriveds. -/
def closR (p : Prog) (der : Src → Option DRec) : List Lab → List Src → List Src
  | [], need => need
  | l :: ls, need =>
    if tgt p l ∈ need then
      closR p der ls (dneeds p l ++ (((der (tgt p l)).map (·.deps)).getD [] ++ need))
    else closR p der ls need

def clos (p : Prog) (der : Src → Option DRec) (need : List Src) : List Src := closR p der (rders p) need

/-! ## What the entries read and do -/

/-- The **update signals** of an instance (sec-legacy-lifecycle-client): the sources that exist for its
    legacy state, its implicitly declared bindings and its store subscriptions; and for the props, the
    signals that ReadNestedState of the props object reads and the deriveds of the declared props that the
    parent did not bind, or, in an immutable component, instead of all of these, the version of the props. -/
def signals (p : Prog) (l : Lab) (env : E) : List Src :=
  ((stateNames p l.i).map (Src.var l.i) ++ (p.comp l.i).subs.map (Src.sub l.i)).filter
      (fun s => (env s).isSome) ++
    if (p.comp l.i).immutable then [Src.ver l.i]
    else propSignals p l env ++ ((p.comp l.i).props.filter fun x => (bindOf p l.i x).isNone).map (Src.prop l.i)

/-- The signals that a statement of a function reads. -/
def stmtReads (p : Prog) (i : Nat) (env : E) : Stmt → List Src
  | .set _ e => sigC p i env e
  | .mut x _ e => sig p i x ++ sigC p i env e
  | .setStore _ e => sigC p i env e
  | .setField _ _ e => sigC p i env e

/-- A step of the code of an entry: the signals that it reads and what it then writes. -/
structure Step where
  reads : E → List Src
  writes : E → W

/-- The statements of a function. -/
def stmtSteps (p : Prog) (i : Nat) (ss : List Stmt) : List Step := ss.map fun s => ⟨(stmtReads p i · s), stmtW p i s⟩

/-- The calls of a list of callbacks: each one logs the values of its variables, and its statements run. -/
def callSteps (p : Prog) (i : Nat) (k : Kind) : Nat → List CB → List Step
  | _, [] => []
  | n, cb :: cbs => ⟨fun _ => cb.logs.flatMap (sig p i), logW (callOf p i k n cb)⟩ ::
      (stmtSteps p i cb.body ++ callSteps p i k (n + 1) cbs)

/-- The signals that an initializer reads. -/
def itemReads (p : Prog) (i : Nat) (env : E) : Item → List Src
  | .letD _ (.expr e) => sigT p i env e
  | _ => []

/-- The signals that a reactive statement `$: x = te` reads (sec-legacy-reactive-client): its dependencies, and
    the state nested in the value of a prop. (`Pkg91AnnexBLegacy13.sigR` reads that of an import too.) -/
def reactiveReads (p : Prog) (l : Lab) (k : Nat) (env : E) : List Src :=
  match (p.comp l.i).stmts[k]? with
  | some (_, .expr e) => e.refs.flatMap fun x => sig p l.i x ++
      (if (p.comp l.i).props.contains x then nested p env (valOf env (src p l.i x)) else [])
  | some (_, .sub s) => [.sub l.i s]
  | none => []

/-- What an entry reads before its code runs (sec-legacy-lifecycle-client): the update signals. -/
def obs (p : Prog) (l : Lab) (env : E) : List Src :=
  match l.role with
  | .before | .after => signals p l env
  | _ => []

/-- The code of an entry. The deriveds are not entries that run. -/
def steps (p : Prog) (l : Lab) : List Step :=
  let c := p.comp l.i
  match l.role with
  | .prop _ | .ver => []
  | .script =>
    ⟨fun _ => [], logW fun env => ⟨l.i, .script, 0, [], domOf env l.i⟩⟩ ::
      (((c.stmts.map Prod.fst).filter c.implicit).map (fun y => ⟨fun _ => [], implicitW l.i y⟩) ++
        c.script.map fun it => ⟨(itemReads p l.i · it), itemW p l.i it⟩)
  | .stmt k => [⟨reactiveReads p l k, bodyL p .client l⟩]
  | .tmpl => [⟨tmplReads p l, bodyL p .client l⟩]
  | .before => callSteps p l.i .before 0 (regs .client c).before
  | .mount => callSteps p l.i .mount 0 (regs .client c).mount
  | .after => callSteps p l.i .after 0 (regs .client c).after

/-- Whether an entry records what it reads: the script is not an effect that runs again, and the effect of
    the `onMount` callbacks calls them with Untrack (sec-onmount). -/
def Role.tracks : Role → Bool
  | .stmt _ | .before | .tmpl | .after => true
  | _ => false

/-- Whether an entry can run after its creation. -/
def Role.active : Role → Bool
  | .prop _ | .ver | .script => false
  | _ => true

/-! ## The machine -/

/-- The state: the locations, the effects that are marked (their status is not clean, sec-markreactions) and
    those that are scheduled for the next batch (sec-scheduleeffect step 3), the signals that the last run of each effect recorded and the versions at its end
    (sec-commitdependencies), and the runs so far, the last one first, with the values when the effect had
    read the update signals. -/
structure St where
  mem : Mem
  mark : Nat → Bool
  next : Nat → Bool
  deps : Nat → List Src
  snap : Nat → Option (Src → Nat)
  hist : List (Nat × E)

/-- The entry at position `e`. -/
def lab (p : Prog) (e : Nat) : Option Lab := (p.entries .client)[e]?

/-- Whether entry `e` is a user effect. -/
def isUser (p : Prog) (e : Nat) : Bool := ((lab p e).map (·.role.isUser)).getD false

/-- Whether entry `e` is an effect that can run again. -/
def isActive (p : Prog) (e : Nat) : Bool := ((lab p e).map fun l => Role.active l.role).getD false

/-- A write by `a` (an entry, or code outside of every effect) in a phase: if the content changes, every effect
    that depends on the location is marked, except `a` itself (sec-markreactions step 1.a). During the
    traversal of a batch the effect is marked at once, and scheduled for the next batch in case the traversal
    has passed it; while the user effects run it is only scheduled for the next batch (sec-scheduleeffect
    step 3, sec-processbatch step 7). -/
def wr (p : Prog) (a : Option Nat) (ph : Phase) (st : St) (w : Src × Cell) : St :=
  if st.mem.env w.1 = some w.2 then st
  else
    let hit := fun j => decide (a ≠ some j) && decide (w.1 ∈ clos p st.mem.der (st.deps j))
    { st with
      mem := st.mem.assign w
      mark := fun j => st.mark j || (hit j && decide (ph ≠ .user))
      next := fun j => st.next j || (hit j && decide (ph ≠ .create)) }

/-- A step of code: what it reads is brought up to date and recorded, and it writes. -/
def doStep (p : Prog) (a : Option Nat) (ph : Phase) (tracks : Bool) (st : St) (s : Step) : St :=
  let m := ensure p (s.reads st.mem.env) st.mem
  (s.writes m.env).foldl (wr p a ph)
    { st with
      mem := m
      deps := match a with
        | some e => if tracks then setAt st.deps e (st.deps e ++ s.reads m.env) else st.deps
        | none => st.deps }

/-- The start of a run of entry `e`: it becomes clean, reads the update signals and records them. -/
def begin (p : Prog) (e : Nat) (l : Lab) (st : St) : St :=
  let m := ensure p (obs p l st.mem.env) st.mem
  { st with
    mem := m
    mark := setAt st.mark e false
    deps := setAt st.deps e (obs p l m.env)
    hist := (e, m.env) :: st.hist }

/-- The end of a run of entry `e`: the versions of what it read are recorded. -/
def finish (e : Nat) (st : St) : St := { st with snap := setAt st.snap e (some st.mem.wv) }

/-- A run of entry `e` (sec-runeffect, sec-updatereaction). -/
def run (p : Prog) (ph : Phase) (e : Nat) (l : Lab) (st : St) : St :=
  finish e ((steps p l).foldl (doStep p (some e) ph (Role.tracks l.role)) (begin p e l st))

/-- Whether effect `e` has never run, or one of the signals that it recorded has another version. -/
def changed (st : St) (e : Nat) : Bool :=
  match st.snap e with
  | none => true
  | some v => (st.deps e).any fun s => decide (st.mem.wv s ≠ v s)

/-- IsDirty (sec-isdirty): the signals of a marked effect are brought up to date. -/
def check (p : Prog) (e : Nat) (st : St) : St :=
  { st with mem := ensure p (st.deps e) st.mem, mark := setAt st.mark e false }

/-- A visit of effect `e` in a batch: a marked effect is checked, and runs if a signal has changed. -/
def visit (p : Prog) (ph : Phase) (e : Nat) (st : St) : St :=
  match lab p e with
  | none => st
  | some l =>
    if Role.active l.role && st.mark e then
      if changed (check p e st) e then run p ph e l (check p e st) else check p e st
    else st

/-- The positions of the entries. -/
def size (p : Prog) : Nat := (p.entries .client).length

/-- The traversal of a batch (sec-traverseeffecttree). -/
def traverse (p : Prog) (st : St) : St :=
  (List.range (size p)).foldl (fun st e => if isUser p e then st else visit p .traverse e st) st

/-- Between the traversal and the user effects (sec-processbatch step 7): the effects marked during the
    traversal that are still not clean stay scheduled for the next batch. -/
def between (st : St) : St := { st with next := fun e => st.next e && st.mark e }

/-- The user effects of a batch (sec-runusereffects). -/
def userPhase (p : Prog) (st : St) : St :=
  (List.range (size p)).foldl (fun st e => if isUser p e then visit p .user e st else st) st

/-- The end of a batch: the next one marks the effects that are scheduled in it (sec-processbatch step 2). -/
def endBatch (st : St) : St := { st with mark := fun e => st.mark e || st.next e, next := fun _ => false }

/-! The state is made of functions, and each step adds a layer to them. `tabulate` replaces them by equal
    functions (`tabulate_eq`) that look in a table first, so that the executable is fast. -/

/-- A function with a table of some of its values. -/
def look {α β : Type} [DecidableEq α] (a : List (α × β)) (f : α → β) (s : α) : β :=
  match a.find? fun x => decide (x.1 = s) with
  | some x => x.2
  | none => f s

theorem look_eq {α β : Type} [DecidableEq α] (ks : List α) (f : α → β) :
    look (ks.map fun s => (s, f s)) f = f := by
  funext s
  unfold look
  split
  · rename_i x h
    have h1 := List.mem_of_find?_eq_some h
    have h2 := List.find?_some h
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp h1
    simp only [decide_eq_true_eq] at h2
    rw [h2]
  · rfl

/-- The locations of a program that the table has. -/
def keys (p : Prog) : List Src :=
  .log :: ((List.range p.insts.length).flatMap (fun i =>
      let c := p.comp i
      let xs := (c.lets ++ c.imports ++ (c.stmts.map Prod.fst).filter c.implicit).eraseDups
      [.ver i, .prev i, .dom i] ++ xs.map (src p i) ++ (propNames p i).eraseDups.map (Src.prop i) ++
        c.subs.eraseDups.map (Src.sub i)) ++
    p.stores.map (fun s => .store s.1) ++
    (List.range p.objs.length).flatMap fun r => (p.keys r).map (Src.field r))

def tabulate (p : Prog) (st : St) : St :=
  let ks := keys p
  let es := List.range (size p)
  let env := ks.map fun s => (s, st.mem.env s)
  let wv := ks.map fun s => (s, st.mem.wv s)
  let der := ks.map fun s => (s, st.mem.der s)
  let mark := es.map fun e => (e, st.mark e)
  let next := es.map fun e => (e, st.next e)
  let deps := es.map fun e => (e, st.deps e)
  let snap := es.map fun e => (e, st.snap e)
  { mem := ⟨look env st.mem.env, look wv st.mem.wv, look der st.mem.der⟩
    mark := look mark st.mark, next := look next st.next, deps := look deps st.deps, snap := look snap st.snap
    hist := st.hist }

theorem tabulate_eq (p : Prog) (st : St) : tabulate p st = st := by
  unfold tabulate
  simp only [look_eq]

/-- One batch (sec-processbatch). -/
def batch (p : Prog) (st : St) : St :=
  tabulate p (endBatch (userPhase p (between (traverse p st))))

/-- Whether an effect is marked. -/
def pending (p : Prog) (st : St) : Bool := (List.range (size p)).any fun e => isActive p e && st.mark e

/-- A flush (sec-flushbatch) of at most `f` batches. -/
def flush (p : Prog) : Nat → St → St
  | 0, st => st
  | f + 1, st => if pending p st then flush p f (batch p st) else st

/-- The state before `mount`. -/
def start (p : Prog) : St :=
  { mem := ⟨p.env0, fun _ => 0, fun _ => none⟩, mark := fun _ => true, next := fun _ => false,
    deps := fun _ => [], snap := fun _ => none, hist := [] }

/-- The creation of an entry: the scripts and the effects that are not user effects run. -/
def create (p : Prog) (st : St) (e : Nat) : St :=
  match lab p e with
  | none => st
  | some l => if l.role.isDer || l.role.isUser then st else tabulate p (run p .create e l st)

/-- The state after `mount` returns, before the first flush. -/
def mounted (p : Prog) : St := (List.range (size p)).foldl (create p) (start p)

/-- An event: its statements run outside of every effect. -/
def event (p : Prog) (ev : Pkg91AnnexBLegacy13.Ev) (st : St) : St :=
  tabulate p ((stmtSteps p (evStmts p ev).1 (evStmts p ev).2).foldl (doStep p none .create false) st)

/-- The states after each event and its flush. -/
def states (p : Prog) (f : Nat) : St → List Pkg91AnnexBLegacy13.Ev → List St
  | _, [] => []
  | st, ev :: evs => let st' := flush p f (event p ev st); st' :: states p f st' evs

/-- Server rendering (sec-legacy-lifecycle-server): the instances run in tree order, each entry once, without
    effects. A program whose reactive statements write a bound prop, for which the server renders the parent
    again, is outside of it. -/
def server (p : Prog) : E :=
  ((p.entries .server).foldl (fun (m : E × Unit) l =>
    let ws := bodyL p .server l m.1
    let tab := (keys p).map fun s => (s, applyW m.1 ws s)
    (look tab (applyW m.1 ws), ())) (p.env0, ())).1

theorem server_eq (p : Prog) :
    server p = (p.entries .server).foldl (fun env l => applyW env (bodyL p .server l env)) p.env0 := by
  unfold server
  simp only [look_eq]
  generalize p.env0 = env
  induction p.entries .server generalizing env with
  | nil => rfl
  | cons l ls ih => exact ih _

end SvelteLegacy.Pkg91AnnexBLegacy16
