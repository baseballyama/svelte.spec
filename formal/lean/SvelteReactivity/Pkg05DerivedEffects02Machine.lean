/-
  Annex D.1, package 05-derived-effects-02 (sec-derived-runtime-client, sec-derived-override,
  sec-derived-unsafe-mutation): a machine of deriveds and effects whose functions are programs over
  JavaScript values, with objects.

  The machine of `MachineDerived.lean` compares the results of deriveds by identity, its programs
  neither write nor create objects, and every derived exists from the start. This machine keeps its
  store (`XM.DS`: values, versions, [[Deps]], the assigned-value mark), its records of reads
  (`XM.recordX`), its Set (`XM.setS`) and its step 3 of AssignDerived (`XM.assignStep`), and adds
  * the values of `ValuesDomain.lean` (`JV P`: `undefined`, primitives of an oracle, objects by
    address) with StrictEquals (`jsEq`) as the [[Equals]] of sources and deriveds, so that `NaN`
    changes a derived on every evaluation, two objects are never equal, and `+0` equals `-0`;
  * a heap of plain objects, state proxies, and error objects, so that the identity of a returned
    object and of a thrown exception is part of the model;
  * one language of programs (`Code`) for the functions of deriveds and effects and for event
    handlers: reads, reads inside `untrack`, property reads and writes, assignments of state
    variables and deriveds, update expressions, object literals, `$state(...)`, state variables, and
    `getAbortSignal()`; a program receives the completion of each operation, so it may catch it;
  * declarations (`Decl`): `$derived(e)`, and `$derived.by(f)` for a callable and for a value that is
    not callable;
  * effects that run in flushes when a dependency changed.

  Clause references: sec-initializederiveddeclarator, sec-evaluatederived, sec-get,
  sec-adddependency, sec-isdirty, sec-updatederived, sec-executederived, sec-updatereaction,
  sec-commitdependencies, sec-setderivedvalue, sec-checkmutation, sec-assignderived,
  sec-internalset, sec-createstateproxy, sec-stateproxyget, sec-stateproxyset,
  sec-removereaction, sec-flushbatch, sec-strictequals.
-/
import SvelteReactivity.MachineDerivedProofs
import SvelteReactivity.ValuesDomain

namespace SvelteReactivity.Pkg05DerivedEffects02

open SvelteReactivity SvelteReactivity.Values

/-- A completion (ECMA-262): a value, or the value that was thrown. -/
abbrev Cmp (P : Type) := Except (JV P) (JV P)

instance {P : Type} : Inhabited (JV P) := ⟨.undef⟩

/-- An object of the heap; its address is its index (reactivity.equality.object-identity):
  * `plain ps`: an ordinary object with data properties (an object literal);
  * `proxy ver keys`: a state proxy (sec-state-proxy-records) whose [[Version]] is source `ver` and whose
    [[Sources]] has one source per property of its target, numbered from `ver + 1` (`propSrc`);
  * `err kind`: an error object, with the name of its constructor or the code of a runtime error. -/
inductive Obj (P : Type) where
  | plain (ps : List (String × JV P))
  | proxy (ver : Nat) (keys : List String)
  | err (kind : String)
  deriving DecidableEq, Repr

/-- The source of property `key` of a state proxy (sec-state-proxy-records). -/
def propSrc (ver : Nat) (keys : List String) (key : String) : Option Nat :=
  (keys.idxOf? key).map (fun i => ver + 1 + i)

/-- An operation of a program:
  * `get tracked s`: Get(s) (sec-get), inside `untrack` if `tracked` is false;
  * `prop o key`, `setProp o key v`: `o[key]` and `o[key] = v`;
  * `set i v`: an assignment to the state variable of source `i`: Set(i, CreateStateProxy(v));
  * `assign d v`: an assignment to a derived variable: AssignDerived(d, v) (sec-assignderived);
  * `update d pre inc`: `++d`, `d++`, `--d` or `d--` (sec-derived-override);
  * `obj ps`: an object literal; `state v`: `$state(v)`, whose value is CreateStateProxy(v);
  * `signal`: `getAbortSignal()` (sec-getabortsignal). -/
inductive Act (P : Type) where
  | get (tracked : Bool) (s : Sig)
  | prop (o : JV P) (key : String)
  | setProp (o : JV P) (key : String) (v : JV P)
  | set (i : Nat) (v : JV P)
  | assign (d : Nat) (v : JV P)
  | update (d : Nat) (pre inc : Bool)
  | obj (ps : List (String × JV P))
  | state (v : JV P)
  | signal

/-- The code of a function, with the functions that it calls inlined: it returns, throws, performs an
  operation and continues with its completion, or declares a state variable `let x = $state(v)` and
  continues with its source. -/
inductive Code (P : Type) where
  | ret (v : JV P)
  | throw (x : JV P)
  | act (a : Act P) (k : Cmp P → Code P)
  | var (v : JV P) (k : Nat → Code P)

/-- The initializer of a derived declaration (sec-initializederiveddeclarator): `$derived(e)`, where `c`
  evaluates `e`; `$derived.by(f)` where `f` evaluates to a function whose body is `c`; or
  `$derived.by(e)` where `e` evaluates to a value `v` that is not callable. -/
inductive Decl (P : Type) where
  | expr (c : Code P)
  | byFn (c : Code P)
  | byVal (v : JV P)

/-- A numeric value (ECMA-262 ToNumeric): a Number or a BigInt. -/
inductive Numeric (P : Type) where
  | num (p : P)
  | big (p : P)

/-- The numeric value as a value. -/
def Numeric.val {P : Type} : Numeric P → JV P
  | num p => .prim p
  | big p => .prim p

/-- The answers of ECMA-262 about primitives (an oracle): IsStrictlyEqual (`PrimOracle`), ToNumeric of a
  value (`none`: it throws a TypeError), and the addition of `1` or `-1` to a Number and of `1n` or
  `-1n` to a BigInt. -/
structure Ora (P : Type) extends PrimOracle P where
  toNumeric : JV P → Option (Numeric P)
  addNum : P → Bool → P
  addBig : P → Bool → P

/-- Evaluation of an update expression on a variable that holds `v` (ECMA-262, update expressions):
  the value of the expression and the value assigned to the variable, or `none` if ToNumeric throws.
  The operand is converted by ToNumeric, `1` or `1n` of the same type is added (or subtracted, `inc`
  false), and the expression is the new value if it is a prefix expression and the converted old value
  otherwise (derived.override.update). -/
def updateExpr {P : Type} (N : Ora P) (pre inc : Bool) (v : JV P) : Option (JV P × JV P) :=
  match N.toNumeric v with
  | none => none
  | some old =>
    let new : Numeric P := match old with
      | .num p => .num (N.addNum p inc)
      | .big p => .big (N.addBig p inc)
    some (if pre then new.val else old.val, new.val)

/-- The static part of the machine: the oracle, the declaration of each derived, and the functions of
  the effects. The deriveds of an acyclic graph are numbered so that each reads only deriveds with a
  smaller number (as `XGraph.Acyclic`). -/
structure Graph (P : Type) where
  N : Ora P
  decl : Nat → Decl P
  eff : Nat → Code P
  nEff : Nat

/-- The state of the sources, deriveds and objects:
  * `d`: values, versions, [[Deps]], the assigned-value mark, the `dirty` status and the number of
    evaluations (`XM.DS`);
  * `heap`: the objects; `nsrc`: the number of the next source;
  * `made`: whether the declaration of a derived was evaluated;
  * instrumentation (nothing consults it): `cuts d`, how often the abort signal of a run of `d` was
    aborted by a disconnection; `rd d`, how often a program read `d`; `asn d`, how often AssignDerived
    was performed on `d`; `last d`, the completion of the last evaluation of `d`. -/
structure St (P : Type) where
  d : XM.DS (JV P) (JV P) Unit
  heap : List (Obj P)
  nsrc : Nat
  made : Nat → Bool
  cuts : Nat → Nat
  rd : Nat → Nat
  asn : Nat → Nat
  last : Nat → Option (Cmp P)

/-- ActiveReaction while a program runs (sec-reactivity-agent-state): none (an event handler), an
  effect, or derived `k`. -/
inductive Mode where
  | none
  | effect
  | derived (k : Nat)
  deriving DecidableEq, Repr

/-- Whether ActiveReaction is a derived. -/
def Mode.isDer : Mode → Bool
  | .derived _ => true
  | _ => false

/-- The deriveds that a program may read: those with a number smaller than the running derived. A read of
  another one would be a cycle in the numbering (sec-derived-self-reference) and throws. -/
def Mode.below : Mode → Nat → Bool
  | .derived k, j => decide (j < k)
  | _, _ => true

/-- The run record of a running program (sec-updatereaction): its [[Reads]] with their versions
  (`acc`), its owned sources (sec-reactivity-owned-sources), and whether it requested an abort
  signal. -/
structure Run (P : Type) where
  acc : List (Dep (Cmp P)) := []
  own : List Nat := []
  rq : Bool := false

/-- The outcome of an operation or of a program. -/
structure Out (P : Type) where
  st : St P
  res : Cmp P
  run : Run P

variable {P : Type}

/-- The initial state: the sources `0 .. n - 1` hold `vals`, and no derived is declared. -/
def St.init (vals : List (JV P)) : St P :=
  ⟨XM.DS.init (fun i => vals.getD i .undef), [], vals.length, fun _ => false, fun _ => 0, fun _ => 0,
   fun _ => 0, fun _ => none⟩

/-- Throws a new error object. -/
def throwErr (kind : String) (st : St P) (r : Run P) : Out P :=
  ⟨{ st with heap := st.heap ++ [.err kind] }, .error (.obj st.heap.length), r⟩

/-- Pointwise values of new sources: source `b + i` holds the `i`-th value. -/
def allocVals (sval : Nat → JV P) (b : Nat) (vs : List (JV P)) : Nat → JV P :=
  fun i => if b ≤ i then (vs[i - b]?).getD (sval i) else sval i

/-- CreateStateProxy(v) (sec-createstateproxy): a plain object gives a new state proxy, whose [[Version]]
  is a new source and whose properties are new sources; any other value is returned as is. The sources
  are owned by the running program (step 3 of sec-createsource). -/
def proxify (v : JV P) (st : St P) (r : Run P) : St P × JV P × Run P :=
  match v with
  | .obj a =>
    match st.heap[a]? with
    | some (.plain ps) =>
      let n := st.nsrc
      ({ st with
          d := { st.d with sval := allocVals st.d.sval n (.undef :: ps.map (·.2)) }
          heap := st.heap ++ [.proxy n (ps.map (·.1))]
          nsrc := n + 1 + ps.length },
        .obj st.heap.length, { r with own := r.own ++ List.range' n (1 + ps.length) })
    | _ => (st, v, r)
  | _ => (st, v, r)

section
variable [DecidableEq P]

/-- The parameters of the store: StrictEquals for sources and for step 3 of AssignDerived
  (sec-strictequals). Its functions of deriveds are not used. -/
def store (N : Ora P) : XM.XGraph (JV P) (JV P) Unit :=
  { fn := fun _ => .ret .undef, srcEq := some (fun _ => jsEq N.toPrimOracle), strictEq := jsEq N.toPrimOracle,
    stale := (), isError := fun _ => false }

/-- CheckMutation(s) (sec-checkmutation): whether the write is rejected: a derived is the active reaction
  and `s` is not one of the sources that it created during this evaluation. -/
def rejects (m : Mode) (r : Run P) (s : Nat) : Bool := m.isDer && !(r.own.contains s)

/-- Set(i, v) (sec-internalset) after CheckMutation. A derived writes only its owned sources: their
  value changes, and the model gives them no new version, since no other reaction can have read them
  (see the simplifications). -/
def writeSrc (N : Ora P) (m : Mode) (i : Nat) (v : JV P) (st : St P) : St P :=
  if m.isDer then { st with d := { st.d with sval := fset st.d.sval i v } }
  else { st with d := XM.setS (store N) i v st.d }

/-- Whether a signal is an owned source of the run (sec-reactivity-owned-sources). -/
def Run.owns (r : Run P) : Sig → Bool
  | .src i => r.own.contains i
  | .der _ => false

/-- AddDependency (sec-adddependency): a tracked read of a running reaction is recorded with the version
  that it saw, unless the source is owned by the run (reactivity.owned.derived). -/
def note (m : Mode) (tracked : Bool) (s : Sig) (st : St P) (r : Run P) : Run P :=
  if tracked && (m != .none) && !(r.owns s) then
    { r with acc := XM.recordX r.acc s (st.d.curVer s) (st.d.cur s) }
  else r

/-- Get(s) (sec-get) by a running program: a derived is brought up to date by `up` (UpdateDerived) and its
  value is returned, or its error is thrown. A derived whose declaration was not evaluated is an
  uninitialized binding. -/
def readSig (up : Nat → St P → St P) (m : Mode) (tracked : Bool) (s : Sig) (st : St P) (r : Run P) : Out P :=
  match s with
  | .src i => ⟨st, .ok (st.d.sval i), note m tracked s st r⟩
  | .der j =>
    if !(st.made j) then throwErr "ReferenceError" st r
    else if !(m.below j) then throwErr "derived_references_self" st r
    else
      let st1 := up j { st with rd := fset st.rd j (st.rd j + 1) }
      ⟨st1, st1.d.cur (.der j), note m tracked s st1 r⟩

/-- AssignDerived(d, v) (sec-assignderived): CheckMutation (no derived is created during an evaluation in
  this model, so a derived is always rejected); then the derived is brought up to date (step 2), and steps
  3 and 4 are `XM.assignStep`. The value is not passed to CreateStateProxy. -/
def assignD (N : Ora P) (up : Nat → St P → St P) (m : Mode) (d : Nat) (v : JV P) (st : St P) (r : Run P) : Out P :=
  if m.isDer then throwErr "state_unsafe_mutation" st r
  else if !(st.made d) then throwErr "ReferenceError" st r
  else
    let st1 := up d { st with asn := fset st.asn d (st.asn d + 1) }
    ⟨{ st1 with d := XM.assignStep (store N) st1.d d v }, .ok v, r⟩

/-- Replaces the value of an own property, or adds it. -/
def putProp (ps : List (String × JV P)) (key : String) (v : JV P) : List (String × JV P) :=
  if ps.any (fun p => p.1 == key) then ps.map (fun p => if p.1 == key then (key, v) else p) else ps ++ [(key, v)]

/-- An operation of a program running with ActiveReaction `m`; `up` is UpdateDerived. -/
def step (N : Ora P) (up : Nat → St P → St P) (m : Mode) (a : Act P) (st : St P) (r : Run P) : Out P :=
  match a with
  | .get tracked s => readSig up m tracked s st r
  | .prop o key =>
    match o with
    | .obj a =>
      match st.heap[a]? with
      | some (.plain ps) => ⟨st, .ok ((ps.lookup key).getD .undef), r⟩
      | some (.proxy ver keys) =>
        match propSrc ver keys key with
        | some i => readSig up m true (.src i) st r
        | none => ⟨st, .ok .undef, r⟩
      | _ => ⟨st, .ok .undef, r⟩
    | .undef => throwErr "TypeError" st r
    | .prim _ => ⟨st, .ok .undef, r⟩
  | .setProp o key v =>
    match o with
    | .obj a =>
      match st.heap[a]? with
      | some (.plain ps) => ⟨{ st with heap := st.heap.set a (.plain (putProp ps key v)) }, .ok v, r⟩
      | some (.proxy ver keys) =>
        if rejects m r ver then throwErr "state_unsafe_mutation" st r
        else match propSrc ver keys key with
          | some i =>
            let q := proxify v st r
            ⟨writeSrc N m i q.2.1 q.1, .ok v, q.2.2⟩
          | none => ⟨st, .ok v, r⟩
      | _ => ⟨st, .ok v, r⟩
    | .undef => throwErr "TypeError" st r
    | .prim _ => ⟨st, .ok v, r⟩
  | .set i v =>
    if rejects m r i then throwErr "state_unsafe_mutation" st r
    else
      let q := proxify v st r
      ⟨writeSrc N m i q.2.1 q.1, .ok v, q.2.2⟩
  | .assign d v => assignD N up m d v st r
  | .update d pre inc =>
    let o := readSig up m true (.der d) st r
    match o.res with
    | .error x => ⟨o.st, .error x, o.run⟩
    | .ok old =>
      match updateExpr N pre inc old with
      | none => throwErr "TypeError" o.st o.run
      | some (res, new) =>
        let o' := assignD N up m d new o.st o.run
        ⟨o'.st, o'.res.map (fun _ => res), o'.run⟩
  | .obj ps => ⟨{ st with heap := st.heap ++ [.plain ps] }, .ok (.obj st.heap.length), r⟩
  | .state v => let q := proxify v st r; ⟨q.1, .ok q.2.1, q.2.2⟩
  | .signal => ⟨st, .ok .undef, { r with rq := true }⟩

/-- `let x = $state(v)`: a new source holding CreateStateProxy(v), owned by the running program. -/
def newVar (v : JV P) (st : St P) (r : Run P) : St P × Nat × Run P :=
  let q := proxify v st r
  ({ q.1 with d := { q.1.d with sval := fset q.1.d.sval q.1.nsrc q.2.1 }, nsrc := q.1.nsrc + 1 }, q.1.nsrc,
    { q.2.2 with own := q.2.2.own ++ [q.1.nsrc] })

/-- Runs a program (Call, step 6 of sec-updatereaction). -/
def exec (N : Ora P) (up : Nat → St P → St P) (m : Mode) : Code P → St P → Run P → Out P
  | .ret v, st, r => ⟨st, .ok v, r⟩
  | .throw x, st, r => ⟨st, .error x, r⟩
  | .act a k, st, r => let o := step N up m a st r; exec N up m (k o.res) o.st o.run
  | .var v k, st, r => let q := newVar v st r; exec N up m (k q.2.1) q.1 q.2.2

/-- Whether a new result of a derived is equal to its value (step 2 of sec-setderivedvalue): two values, by
  StrictEquals; an exception is always a change, and so is a value after an exception. -/
def same (N : Ora P) : Option (Cmp P) → Cmp P → Bool
  | some (.ok w), .ok v => jsEq N.toPrimOracle v w
  | _, _ => false

/-- CommitDependencies and SetDerivedValue (sec-commitdependencies, sec-setderivedvalue) for derived `k`
  after an evaluation: its dependencies are the recorded reads, an assigned value is discarded, and the
  result is stored with a new version unless it is equal to the value of the derived. -/
def commit (N : Ora P) (k : Nat) (o : Out P) : St P :=
  let s := o.st.d
  let s1 := { s with deps := fset s.deps k o.run.acc, asg := fset s.asg k false, force := fset s.force k false,
                     req := fset s.req k o.run.rq, runs := fset s.runs k (s.runs k + 1) }
  let s2 := if same N (s.dval k) o.res then s1
    else { s1 with dval := fset s.dval k (some o.res), dver := fset s.dver k (s.wv + 1), wv := s.wv + 1 }
  { o.st with d := s2, last := fset o.st.last k (some o.res) }

/-- Call of [[Fn]] of derived `k` (step 6 of sec-updatereaction): a value that is not callable throws a new
  TypeError (derived.not-callable). -/
def call (N : Ora P) (up : Nat → St P → St P) (k : Nat) (f : Decl P) (st : St P) : Out P :=
  match f with
  | .expr c => exec N up (.derived k) c st {}
  | .byFn c => exec N up (.derived k) c st {}
  | .byVal _ => throwErr "TypeError" st {}

/-- A signal is brought up to date (step 4.b.i of sec-isdirty): a source is, a derived is updated. -/
def bring (up : Nat → St P → St P) : Sig → St P → St P
  | .src _, st => st
  | .der j, st => up j st

/-- Step 4.b of IsDirty (sec-isdirty): the dependencies in order, each derived brought up to date, stopping
  at the first whose version differs from the recorded one. -/
def checkDeps (up : Nat → St P → St P) : List (Dep (Cmp P)) → St P → Bool × St P
  | [], st => (false, st)
  | e :: rest, st =>
    let st1 := bring up e.sig st
    if st1.d.curVer e.sig = e.ver then checkDeps up rest st1 else (true, st1)

/-- One step of UpdateDerived (sec-updatederived): IsDirty, then ExecuteDerived if it is true. -/
def updStep (g : Graph P) (up : Nat → St P → St P) (k : Nat) (st : St P) : St P :=
  let q := if (st.d.dval k).isNone || st.d.force k then (true, st) else checkDeps up (st.d.deps k) st
  if q.1 then commit g.N k (call g.N up k (g.decl k) q.2) else q.2

/-- UpdateDerived (sec-updatederived), by recursion on the numbering of the deriveds. -/
def upd (g : Graph P) (k : Nat) (st : St P) : St P :=
  updStep g (fun j st' => if _h : j < k then upd g j st' else st') k st
termination_by k

theorem upd_eq (g : Graph P) (k : Nat) (st : St P) :
    upd g k st = updStep g (fun j st' => if j < k then upd g j st' else st') k st := by
  rw [upd]; rfl

/-- The declaration of derived `d` (InitializeDerivedDeclarator, sec-initializederiveddeclarator): its record
  is created, whatever its initializer is (neither called nor checked), and the declaration completes
  normally. -/
def declare (d : Nat) (st : St P) : St P × Cmp P := ({ st with made := fset st.made d true }, .ok .undef)

/-- Steps 2.a and 2.b of RemoveReaction (sec-removereaction): when derived `d` loses its last reaction and
  its last evaluation requested an abort signal, the signal is aborted and `d` becomes `dirty`. -/
def disconnect (d : Nat) (st : St P) : St P :=
  if st.d.req d then
    { st with d := { st.d with force := fset st.d.force d true, req := fset st.d.req d false },
              cuts := fset st.cuts d (st.cuts d + 1) }
  else st

/-! ### Effects and flushes -/

/-- The state of a program with effects: the store, and for each effect its [[Deps]], whether it ran, and
  how many times. -/
structure W (P : Type) where
  st : St P
  edeps : Nat → List (Dep (Cmp P))
  eran : Nat → Bool
  eruns : Nat → Nat

/-- The initial state: no effect has run. -/
def W.init (vals : List (JV P)) : W P := ⟨St.init vals, fun _ => [], fun _ => false, fun _ => 0⟩

/-- RunEffect (sec-runeffect): the function runs, and its reads become its dependencies. -/
def runE (g : Graph P) (e : Nat) (w : W P) : W P :=
  let o := exec g.N (upd g) .effect (g.eff e) w.st {}
  { st := o.st, edeps := fset w.edeps e o.run.acc, eran := fset w.eran e true, eruns := fset w.eruns e (w.eruns e + 1) }

/-- The visit of effect `e` by a flush: it runs if IsDirty (sec-isdirty) is true for it: it never ran, or a
  dependency, brought up to date, does not have the recorded version. -/
def visit (g : Graph P) (w : W P) (e : Nat) : W P :=
  let q := if w.eran e then checkDeps (upd g) (w.edeps e) w.st else (true, w.st)
  if q.1 then runE g e { w with st := q.2 } else { w with st := q.2 }

/-- A round of a flush: every effect is visited, in order. -/
def round (g : Graph P) (w : W P) : W P := (List.range g.nEff).foldl (visit g) w

/-- A flush (sec-flushbatch): rounds, at most `n`, until one runs no effect. -/
def flush (g : Graph P) : Nat → W P → W P
  | 0, w => w
  | n + 1, w =>
    let w' := round g w
    if (List.range g.nEff).all (fun e => w'.eruns e == w.eruns e) then w' else flush g n w'

/-- An operation of a history: the declaration of a derived, code that runs outside any reaction (an event
  handler), a flush, or the disconnection of a derived. -/
inductive Op (P : Type) where
  | declare (d : Nat)
  | handler (c : Code P)
  | flush (n : Nat)
  | disconnect (d : Nat)

/-- Performs an operation: the new state and its completion. -/
def Op.run (g : Graph P) (w : W P) : Op P → W P × Cmp P
  | .declare d => let q := Pkg05DerivedEffects02.declare d w.st; ({ w with st := q.1 }, q.2)
  | .handler c => let o := exec g.N (upd g) .none c w.st {}; ({ w with st := o.st }, o.res)
  | .flush n => (Pkg05DerivedEffects02.flush g n w, .ok .undef)
  | .disconnect d => ({ w with st := Pkg05DerivedEffects02.disconnect d w.st }, .ok .undef)

/-- Performs the operations of a history in order. -/
def runOps (g : Graph P) (w : W P) (ops : List (Op P)) : W P := ops.foldl (fun w o => (o.run g w).1) w

end

end SvelteReactivity.Pkg05DerivedEffects02
